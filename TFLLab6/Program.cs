using System;
using System.Collections.Generic;
using System.Linq;

public class MinDKA
{
    private List<string> V; // Алфавит
    private List<string> Q; // Множество состояний
    private string s; // Начальное состояние
    private List<string> F; // Заключительные состояния
    private List<string>[,] D; // Матрица переходов
    private Dictionary<string, string> stateToClass; // Состояние -> класс эквивалентности
    private Dictionary<string, Dictionary<string, string>> transitions; // Новые переходы
    private List<string> minimizedStates; // Состояния минимального автомата
    private Dictionary<string, List<string>> equivalenceClasses; // Классы эквивалентности

    public MinDKA(List<string> V, List<string> Q, string s, List<string> F, List<string>[,] D)
    {
        this.V = V;
        this.Q = Q;
        this.s = s;
        this.F = F;
        this.D = D;

        WriteLine("=== МИНИМИЗАЦИЯ ДКА ПО МЕТОДИЧКЕ ===");
        WriteLine("Исходный автомат:");
        PrintOriginalAutomaton();

        // Выполнение минимизации при создании объекта
        Minimize();

        WriteLine("\nМинимальный автомат:");
        PrintMinimizedAutomaton();
    }

    private void Minimize()
    {
        WriteLine("\n--- Шаг 0: Добавление виртуальной вершины ---");

        // Оригинальные состояния
        var originalQ = new List<string>(Q);
        var originalF = new List<string>(F);
        var originalS = s;

        // Добавляем виртуальное состояние "0"
        Q.Insert(0, "0");

        // Создаем расширенную матрицу переходов
        int newSize = Q.Count;
        var newD = new List<string>[newSize, V.Count];

        // Копируем старые переходы (сдвигаем индексы на 1)
        for (int i = 0; i < originalQ.Count; i++)
        {
            for (int j = 0; j < V.Count; j++)
            {
                newD[i + 1, j] = D[i, j];
            }
        }

        // Добавляем переходы для виртуального состояния "0"
        for (int j = 0; j < V.Count; j++)
        {
            newD[0, j] = new List<string> { "0" }; // Из "0" всегда в "0"

            // Для всех остальных состояний: если перехода не было, добавляем в "0"
            for (int i = 1; i < newSize; i++)
            {
                if (newD[i, j] == null || newD[i, j].Count == 0)
                {
                    newD[i, j] = new List<string> { "0" };
                }
            }
        }

        D = newD;

        WriteLine("Добавлено виртуальное состояние: 0");
        WriteLine("Все неопределенные переходы направлены в состояние 0");

        // Восстанавливаем стартовое состояние
        s = originalS;

        WriteLine($"Новые состояния: {{{string.Join(", ", Q)}}}");

        // Шаг 1: Построение δ⁻¹ (обратных переходов)
        WriteLine("\n--- Шаг 1: Построение обратных переходов δ⁻¹ ---");
        var deltaInverse = BuildDeltaInverse();
        PrintDeltaInverse(deltaInverse);

        // Шаг 2: Поиск достижимых состояний
        WriteLine("\n--- Шаг 2: Поиск достижимых состояний ---");
        var reachable = FindReachableStates();
        WriteLine($"Достижимые состояния: {{{string.Join(", ", reachable)}}}");

        // Если только одно состояние, минимизация не нужна
        if (reachable.Count <= 1)
        {
            stateToClass = reachable.ToDictionary(state => state, state => state);
            minimizedStates = reachable;
            equivalenceClasses = minimizedStates.ToDictionary(state => state, state => new List<string> { state });
            BuildNewTransitions(minimizedStates);
            return;
        }

        // Шаг 3 и 4: Построение таблицы различимых состояний
        WriteLine("\n--- Шаг 3-4: Построение таблицы различимых состояний ---");
        var marked = BuildTable(reachable, deltaInverse);
        PrintMarkedTable(marked, reachable);

        // Шаг 5: Формирование классов эквивалентности
        WriteLine("\n--- Шаг 5: Формирование классов эквивалентности ---");
        stateToClass = BuildEquivalenceClasses(marked, reachable);

        // Шаг 6: Построение минимального автомата
        WriteLine("\n--- Шаг 6: Построение минимального автомата ---");
        BuildNewTransitions(minimizedStates);
    }

    // Шаг 1: Построение δ⁻¹
    private Dictionary<string, Dictionary<string, List<string>>> BuildDeltaInverse()
    {
        var deltaInverse = new Dictionary<string, Dictionary<string, List<string>>>();

        // Инициализируем структуру для всех состояний и символов
        foreach (var state in Q)
        {
            deltaInverse[state] = new Dictionary<string, List<string>>();
            foreach (var symbol in V)
            {
                deltaInverse[state][symbol] = new List<string>();
            }
        }

        // Заполняем обратные переходы
        for (int i = 0; i < Q.Count; i++)
        {
            string fromState = Q[i];
            for (int j = 0; j < V.Count; j++)
            {
                string symbol = V[j];
                if (D[i, j] != null)
                {
                    foreach (var toState in D[i, j])
                    {
                        if (!deltaInverse[toState][symbol].Contains(fromState))
                        {
                            deltaInverse[toState][symbol].Add(fromState);
                        }
                    }
                }
            }
        }

        return deltaInverse;
    }

    private void PrintDeltaInverse(Dictionary<string, Dictionary<string, List<string>>> deltaInverse)
    {
        foreach (var state in Q.OrderBy(s => s))
        {
            foreach (var symbol in V)
            {
                var predecessors = deltaInverse[state][symbol];
                if (predecessors.Count > 0 && predecessors.Any(p => p != "0"))
                {
                    WriteLine($" δ⁻¹({state}, {symbol}) = {{{string.Join(", ", predecessors)}}}");
                }
            }
        }
    }

    // Шаг 2: Поиск достижимых состояний
    private List<string> FindReachableStates()
    {
        HashSet<string> visited = new HashSet<string>();
        Stack<string> stack = new Stack<string>();
        stack.Push(s);
        visited.Add(s);

        while (stack.Count > 0)
        {
            string current = stack.Pop();
            foreach (string symbol in V)
            {
                string nextState = GetTransition(current, symbol);
                if (nextState != null && !visited.Contains(nextState))
                {
                    visited.Add(nextState);
                    stack.Push(nextState);
                }
            }
        }

        // Удаляем виртуальное состояние "0" из достижимых, если оно не нужно
        visited.Remove("0");
        return visited.ToList();
    }

    // Шаг 3-4: Построение таблицы различимых состояний
    private bool[,] BuildTable(List<string> reachable, Dictionary<string, Dictionary<string, List<string>>> deltaInverse)
    {
        int n = reachable.Count;
        bool[,] marked = new bool[n, n];
        Queue<Tuple<int, int>> queue = new Queue<Tuple<int, int>>();

        // mapping для индексов
        var indexMap = reachable.Select((state, idx) => new { state, idx })
                               .ToDictionary(x => x.state, x => x.idx);

        // Шаг 3: Инициализация - помечаем пары (финальное, нефинальное)
        WriteLine("Инициализация таблицы:");
        for (int i = 0; i < n; i++)
        {
            for (int j = i + 1; j < n; j++)
            {
                string state1 = reachable[i];
                string state2 = reachable[j];
                bool state1Final = F.Contains(state1);
                bool state2Final = F.Contains(state2);

                if (state1Final != state2Final)
                {
                    marked[i, j] = marked[j, i] = true;
                    queue.Enqueue(Tuple.Create(i, j));
                    WriteLine($"  Помечена пара: ({state1}, {state2}) - различимы пустой строкой");
                }
            }
        }

        // Шаг 4: Основной алгоритм
        WriteLine("\nОсновной алгоритм помечивания:");
        while (queue.Count > 0)
        {
            var pair = queue.Dequeue();
            int u = pair.Item1;
            int v = pair.Item2;
            string stateU = reachable[u];
            string stateV = reachable[v];

            WriteLine($"\nОбрабатываем помеченную пару: ({stateU}, {stateV})");

            foreach (string symbol in V)
            {
                // Получение всех обратных переходов
                var predU = deltaInverse[stateU][symbol];
                var predV = deltaInverse[stateV][symbol];

                // Фильтрация только достижимых состояний
                predU = predU.Where(p => reachable.Contains(p)).ToList();
                predV = predV.Where(p => reachable.Contains(p)).ToList();

                if (predU.Count > 0 || predV.Count > 0)
                {
                    WriteLine($"  Символ '{symbol}':");
                    if (predU.Count > 0) WriteLine($"    δ⁻¹({stateU}, {symbol}) = {{{string.Join(", ", predU)}}}");
                    if (predV.Count > 0) WriteLine($"    δ⁻¹({stateV}, {symbol}) = {{{string.Join(", ", predV)}}}");
                }

                // Для всех пар состояний, из которых можно прийти в (u,v)
                foreach (var r in predU)
                {
                    foreach (var s in predV)
                    {
                        if (indexMap.ContainsKey(r) && indexMap.ContainsKey(s))
                        {
                            int idxR = indexMap[r];
                            int idxS = indexMap[s];

                            // Упорядочиванивание индексов
                            if (idxR > idxS) (idxR, idxS) = (idxS, idxR);

                            if (!marked[idxR, idxS] && idxR != idxS)
                            {
                                marked[idxR, idxS] = marked[idxS, idxR] = true;
                                queue.Enqueue(Tuple.Create(idxR, idxS));
                                WriteLine($"    Помечаем пару: ({r}, {s}) -> добавлена в очередь");
                            }
                        }
                    }
                }
            }
        }

        return marked;
    }

    private void PrintMarkedTable(bool[,] marked, List<string> reachable)
    {
        WriteLine("\nФинальная таблица marked:");
        Write("    ");
        foreach (var state in reachable)
        {
            Write($"{state}  ");
        }
        WriteLine();

        for (int i = 0; i < reachable.Count; i++)
        {
            Write($"{reachable[i]}  ");
            for (int j = 0; j < reachable.Count; j++)
            {
                if (i == j)
                    Write(" -  ");
                else
                    Write(marked[i, j] ? "●  " : "○  ");
            }
            WriteLine();
        }
    }

    // Шаг 5: Формирование классов эквивалентности
    private Dictionary<string, string> BuildEquivalenceClasses(bool[,] marked, List<string> reachable)
    {
        var stateToClass = new Dictionary<string, string>();
        equivalenceClasses = new Dictionary<string, List<string>>();

        int n = reachable.Count;
        var indexMap = reachable.Select((state, idx) => new { state, idx })
                               .ToDictionary(x => x.state, x => x.idx);

        // Для всех состояний
        for (int i = 0; i < n; i++)
        {
            string currentState = reachable[i];
            if (stateToClass.ContainsKey(currentState)) continue;

            // Создаем новый класс с именем, представляющим все состояния класса
            string classRep = GetClassRepresentative(reachable, marked, i);
            equivalenceClasses[classRep] = new List<string> { currentState };
            stateToClass[currentState] = classRep;

            // Добавляем все эквивалентные состояния
            for (int j = i + 1; j < n; j++)
            {
                string otherState = reachable[j];
                if (!marked[i, j] && !stateToClass.ContainsKey(otherState))
                {
                    equivalenceClasses[classRep].Add(otherState);
                    stateToClass[otherState] = classRep;
                }
            }
        }

        minimizedStates = equivalenceClasses.Keys.ToList();

        WriteLine("Классы эквивалентности:");
        foreach (var cls in equivalenceClasses)
        {
            WriteLine($"  {cls.Key}: {{{string.Join(", ", cls.Value)}}}");
        }

        return stateToClass;
    }

    // Метод для получения представителя класса в формате {state1,state2,...}
    private string GetClassRepresentative(List<string> reachable, bool[,] marked, int startIndex)
    {
        var equivalentStates = new List<string> { reachable[startIndex] };

        for (int j = startIndex + 1; j < reachable.Count; j++)
        {
            if (!marked[startIndex, j])
            {
                equivalentStates.Add(reachable[j]);
            }
        }

        // Если класс содержит несколько состояний, используем формат {state1,state2,...}
        if (equivalentStates.Count > 1)
        {
            return $"{{{string.Join(",", equivalentStates)}}}";
        }

        // Если класс содержит одно состояние, используем его имя
        return equivalentStates[0];
    }

    // Шаг 6: Построение нового автомата
    private void BuildNewTransitions(List<string> newStates)
    {
        transitions = new Dictionary<string, Dictionary<string, string>>();

        foreach (string stateClass in newStates)
        {
            transitions[stateClass] = new Dictionary<string, string>();

            // Берем первое состояние из класса как представитель
            string representative = equivalenceClasses[stateClass].First();

            foreach (string symbol in V)
            {
                string nextState = GetTransition(representative, symbol);
                if (nextState != null && stateToClass.ContainsKey(nextState))
                {
                    string nextClass = stateToClass[nextState];
                    transitions[stateClass][symbol] = nextClass;
                }
            }
        }
    }

    // Вспомогательные методы
    private string GetTransition(string fromState, string symbol)
    {
        int fromIndex = Q.IndexOf(fromState);
        int symbolIndex = V.IndexOf(symbol);

        if (fromIndex >= 0 && symbolIndex >= 0 && D[fromIndex, symbolIndex] != null && D[fromIndex, symbolIndex].Count > 0)
        {
            string result = D[fromIndex, symbolIndex].First();
            return result == "0" ? null : result; // Игнорируем переходы в виртуальное состояние
        }
        return null;
    }

    private void PrintOriginalAutomaton()
    {
        WriteLine($"Состояния: {{{string.Join(", ", Q.Where(q => q != "0"))}}}");
        WriteLine($"Начальное состояние: {s}");
        WriteLine($"Заключительные состояния: {{{string.Join(", ", F)}}}");
        WriteLine($"Алфавит: {{{string.Join(", ", V)}}}");
        WriteLine("Переходы:");
        foreach (var state in Q.Where(q => q != "0"))
        {
            foreach (var symbol in V)
            {
                string nextState = GetTransition(state, symbol);
                if (nextState != null && nextState != "0")
                {
                    WriteLine($"  δ({state}, {symbol}) = {nextState}");
                }
            }
        }
    }

    private void PrintMinimizedAutomaton()
    {
        // Правильное определение заключительных состояний
        var finalStates = new List<string>();
        foreach (var stateClass in minimizedStates)
        {
            // Если класс содержит хотя бы одно исходное заключительное состояние
            if (equivalenceClasses[stateClass].Any(state => F.Contains(state)))
            {
                finalStates.Add(stateClass);
            }
        }

        WriteLine($"Состояния: {{{string.Join(", ", minimizedStates)}}}");
        WriteLine($"Начальное состояние: {stateToClass[s]}");
        WriteLine($"Заключительные состояния: {{{string.Join(", ", finalStates)}}}");
        WriteLine("Переходы:");
        foreach (var state in minimizedStates)
        {
            foreach (var symbol in V)
            {
                if (transitions.ContainsKey(state) && transitions[state].ContainsKey(symbol))
                {
                    string nextState = transitions[state][symbol];
                    WriteLine($"  δ({state}, {symbol}) = {nextState}");
                }
            }
        }
    }

    public bool Run(string stin, out string stexit)
    {
        if (string.IsNullOrEmpty(stin))
        {
            stexit = $"->{{{stateToClass[s]}}}";
            return F.Any(f => stateToClass[f] == stateToClass[s]);
        }

        string currentState = stateToClass[s];
        stexit = $"->{{{currentState}}}";

        foreach (char c in stin)
        {
            string symbol = c.ToString();
            if (transitions.ContainsKey(currentState) && transitions[currentState].ContainsKey(symbol))
            {
                string nextState = transitions[currentState][symbol];
                stexit += $"->({{{currentState}}},{symbol})->{{{nextState}}}";
                currentState = nextState;
            }
            else
            {
                stexit += "->(REJECTED)";
                return false;
            }
        }

        bool accepted = F.Any(f => stateToClass[f] == currentState);
        return accepted;
    }

    private void WriteLine(string text = "") => Console.WriteLine(text);
    private void Write(string text) => Console.Write(text);
}

class Program
{
    static void Main()
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;

        List<string> V = new List<string> { "0", "1" };
        List<string> Q = new List<string> { "A", "B", "C", "D", "E", "F" };
        string s = "A";
        List<string> F = new List<string> { "D", "F" };

        List<string>[,] D = new List<string>[6, 2];

        D[0, 0] = new List<string> { "B" }; // A -0-> B
        D[0, 1] = new List<string> { "C" }; // A -1-> C

        D[1, 0] = new List<string> { "D" }; // B -0-> D
        D[1, 1] = new List<string> { "E" }; // B -1-> E

        D[2, 0] = new List<string> { "D" }; // C -0-> D
        D[2, 1] = new List<string> { "E" }; // C -1-> E

        D[3, 0] = new List<string> { "D" }; // D -0-> D
        D[3, 1] = new List<string> { "F" }; // D -1-> F

        D[4, 0] = new List<string> { "E" }; // E -0-> E
        D[4, 1] = new List<string> { "F" }; // E -1-> F

        D[5, 0] = new List<string> { "F" }; // F -0-> F
        D[5, 1] = new List<string> { "D" }; // F -1-> D

        MinDKA automaton = new MinDKA(V, Q, s, F, D);

        WriteLine("\n" + new string('=', 50));
        WriteLine("ТЕСТИРОВАНИЕ АВТОМАТА");
        WriteLine(new string('=', 50));

        TestAutomaton(automaton);

        WriteLine("Нажмите любую клавишу для выхода...");
        Console.ReadKey();
    }

    static void TestAutomaton(MinDKA automaton)
    {
        string[] testStrings = {
            "",     // пустая строка
            "0",    // A->B->D
            "1",    // A->C->E  
            "00",   // A->B->D->D
            "01",   // A->B->D->F
            "10",   // A->C->E->E
            "11",   // A->C->E->F
            "000",  // A->B->D->D->D
            "010",  // A->B->D->F->F
            "101"   // A->C->E->F->D
        };

        foreach (string test in testStrings)
        {
            string path;
            bool accepted = automaton.Run(test, out path);
            string testDisplay = string.IsNullOrEmpty(test) ? "ε" : test;
            WriteLine($"Строка '{testDisplay}': {(accepted ? "ПРИНЯТА" : "ОТКЛОНЕНА")}");
            WriteLine($"Путь: {path}");
            WriteLine();
        }
    }

    static void WriteLine(string text = "") => Console.WriteLine(text);
}