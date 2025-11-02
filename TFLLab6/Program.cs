using static System.Console;
using System.Collections.Generic;
using System.Linq;

public class MinDKA
{
    private List<string> V; // Алфавит
    private List<string> Q; // Множество состояний
    private string s;       // Начальное состояние
    private List<string> F; // Заключительные состояния
    private List<string>[,] D; // Матрица переходов
    private Dictionary<string, string> stateToClass; // Состояние -> класс эквивалентности
    private Dictionary<string, Dictionary<string, string>> transitions; // Новые переходы
    private List<string> minimizedStates; // Состояния минимального автомата

    public MinDKA(List<string> V, List<string> Q, string s, List<string> F, List<string>[,] D)
    {
        this.V = V;
        this.Q = Q;
        this.s = s;
        this.F = F;
        this.D = D;

        WriteLine("Исходный автомат:");
        PrintOriginalAutomaton();

        // Выполнение минимизации при создании объекта
        Minimize();

        WriteLine("\nМинимальный автомат:");
        PrintMinimizedAutomaton();
    }

    private void PrintOriginalAutomaton()
    {
        WriteLine($"Состояния: {{{string.Join(", ", Q)}}}");
        WriteLine($"Начальное состояние: {s}");
        WriteLine($"Заключительные состояния: {{{string.Join(", ", F)}}}");
        WriteLine("Переходы:");
        foreach (var state in Q)
        {
            foreach (var symbol in V)
            {
                string nextState = GetTransition(state, symbol);
                if (nextState != null)
                {
                    WriteLine($"  δ({state}, {symbol}) = {nextState}");
                }
            }
        }
    }

    private void PrintMinimizedAutomaton()
    {
        var finalStates = minimizedStates.Where(state =>
            F.Any(f => stateToClass[f] == state)).ToList();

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

    private void Minimize()
    {
        // Находим достижимые состояния
        var reachable = FindReachableStates();
        WriteLine($"\nДостижимые состояния: {{{string.Join(", ", reachable)}}}");

        // Если только одно состояние, минимизация не нужна
        if (reachable.Count == 1)
        {
            stateToClass = reachable.ToDictionary(state => state, state => state);
            minimizedStates = reachable;
            BuildNewTransitions(minimizedStates);
            return;
        }

        // Инициализация таблицы различий
        int n = reachable.Count;
        bool[,] marked = new bool[n, n];
        Queue<Tuple<int, int>> queue = new Queue<Tuple<int, int>>();

        // Создаем mapping для индексов
        var indexMap = reachable.Select((state, idx) => new { state, idx })
                               .ToDictionary(x => x.state, x => x.idx);

        // Помечаем пары (финальное, нефинальное)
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
                }
            }
        }

        // Основной алгоритм минимизации
        while (queue.Count > 0)
        {
            var pair = queue.Dequeue();
            int i1 = pair.Item1;
            int i2 = pair.Item2;

            foreach (string symbol in V)
            {
                // Ищем состояния, из которых можно попасть в помеченную пару
                for (int i = 0; i < n; i++)
                {
                    string stateI = reachable[i];
                    string nextStateI = GetTransition(stateI, symbol);

                    if (nextStateI != null && indexMap.ContainsKey(nextStateI))
                    {
                        int nextIndexI = indexMap[nextStateI];

                        // Проверяем, ведет ли переход в помеченную пару
                        if (nextIndexI == i1 || nextIndexI == i2)
                        {
                            for (int j = 0; j < n; j++)
                            {
                                if (i != j && !marked[i, j])
                                {
                                    string stateJ = reachable[j];
                                    string nextStateJ = GetTransition(stateJ, symbol);

                                    if (nextStateJ != null && indexMap.ContainsKey(nextStateJ))
                                    {
                                        int nextIndexJ = indexMap[nextStateJ];

                                        // Если переходы ведут в разные состояния помеченной пары
                                        if ((nextIndexI == i1 && nextIndexJ == i2) ||
                                            (nextIndexI == i2 && nextIndexJ == i1))
                                        {
                                            marked[i, j] = marked[j, i] = true;
                                            queue.Enqueue(Tuple.Create(i, j));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Формируем классы эквивалентности
        stateToClass = new Dictionary<string, string>();
        var classes = new Dictionary<string, List<string>>();

        for (int i = 0; i < n; i++)
        {
            string currentState = reachable[i];
            if (stateToClass.ContainsKey(currentState)) continue;

            // Создаем новый класс
            string classRep = currentState;
            classes[classRep] = new List<string> { currentState };
            stateToClass[currentState] = classRep;

            // Добавляем все эквивалентные состояния
            for (int j = i + 1; j < n; j++)
            {
                string otherState = reachable[j];
                if (!marked[i, j] && !stateToClass.ContainsKey(otherState))
                {
                    classes[classRep].Add(otherState);
                    stateToClass[otherState] = classRep;
                }
            }
        }

        minimizedStates = classes.Keys.ToList();

        // Строим новые переходы
        BuildNewTransitions(minimizedStates);

        WriteLine("Классы эквивалентности:");
        foreach (var cls in classes)
        {
            WriteLine($"  {cls.Key}: {{{string.Join(", ", cls.Value)}}}");
        }
    }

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

        return visited.ToList();
    }

    private string GetTransition(string fromState, string symbol)
    {
        int fromIndex = Q.IndexOf(fromState);
        int symbolIndex = V.IndexOf(symbol);

        if (fromIndex >= 0 && symbolIndex >= 0 && D[fromIndex, symbolIndex] != null && D[fromIndex, symbolIndex].Count > 0)
        {
            return D[fromIndex, symbolIndex].First();
        }
        return null;
    }

    private void BuildNewTransitions(List<string> newStates)
    {
        transitions = new Dictionary<string, Dictionary<string, string>>();

        foreach (string stateClass in newStates)
        {
            transitions[stateClass] = new Dictionary<string, string>();

            // Берем первое состояние из класса как представитель
            string representative = stateToClass.First(x => x.Value == stateClass).Key;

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

    public bool Run(string stin, out string stexit)
    {
        if (string.IsNullOrEmpty(stin))
        {
            // Обработка пустой строки
            stexit = $"->{{{stateToClass[s]}}}";
            return F.Any(f => stateToClass[f] == stateToClass[s]);
        }

        string currentState = stateToClass[s];
        stexit = $"->{{{currentState}}}";

        foreach (char c in stin)
        {
            string symbol = c.ToString();

            if (transitions.ContainsKey(currentState) &&
                transitions[currentState].ContainsKey(symbol))
            {
                string nextState = transitions[currentState][symbol];
                stexit += $"->({{{currentState}}},{symbol})->{{{nextState}}}";
                currentState = nextState;
            }
            else
            {
                stexit += $"->(REJECTED)";
                return false;
            }
        }

        // Проверяем, является ли конечное состояние принимающим
        bool accepted = F.Any(f => stateToClass[f] == currentState);
        return accepted;
    }
}

class Program
{
    static void Main()
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        WriteLine("=== Минимизация ДКА ===");
        WriteLine("Автомат распознает строки, содержащие хотя бы одну 'a'");
        WriteLine();

        // Создаем автомат из задания
        List<string> V = new List<string> { "a", "b" };
        List<string> Q = new List<string> { "1", "1,2" };
        string s = "1";
        List<string> F = new List<string> { "1,2" };

        // Матрица переходов 2x2
        List<string>[,] D = new List<string>[2, 2];

        // Из состояния "1"
        D[0, 0] = new List<string> { "1,2" }; // 1 -a-> 1,2
        D[0, 1] = new List<string> { "1" };    // 1 -b-> 1

        // Из состояния "1,2"  
        D[1, 0] = new List<string> { "1,2" }; // 1,2 -a-> 1,2
        D[1, 1] = new List<string> { "1,2" }; // 1,2 -b-> 1,2

        // Создаем минимальный ДКА
        MinDKA automaton = new MinDKA(V, Q, s, F, D);

        WriteLine("\n" + new string('=', 50));
        WriteLine("ТЕСТИРОВАНИЕ НА ФИКСИРОВАННЫХ СТРОКАХ:");
        WriteLine(new string('=', 50));

        // Тестовые строки
        string[] testStrings = {
            "",       // пустая строка
            "a",      // содержит a
            "b",      // не содержит a
            "ab",     // содержит a
            "ba",     // содержит a  
            "aaa",    // содержит a
            "bbb",    // не содержит a
            "aba",    // содержит a
            "bab",    // содержит a
            "bbbbbb"  // не содержит a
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

        WriteLine("\n" + new string('=', 50));
        WriteLine("ИНТЕРАКТИВНОЕ ТЕСТИРОВАНИЕ:");
        WriteLine(new string('=', 50));
        WriteLine("Вводите строки для проверки (только символы 'a' и 'b')");
        WriteLine("Для выхода введите 'exit' или 'quit'");
        WriteLine();

        // Интерактивное тестирование
        while (true)
        {
            Write("Введите строку для проверки: ");
            string input = ReadLine()?.Trim().ToLower();

            if (string.IsNullOrEmpty(input))
            {
                WriteLine("Пустой ввод. Попробуйте снова.\n");
                continue;
            }

            if (input == "exit" || input == "quit")
            {
                WriteLine("Выход из программы.");
                break;
            }

            // Проверяем, что в строке только допустимые символы
            if (input.Any(c => c != 'a' && c != 'b'))
            {
                WriteLine("Ошибка: строка должна содержать только символы 'a' и 'b'");
                WriteLine("Попробуйте снова.\n");
                continue;
            }

            // Тестируем введенную строку
            string path;
            bool accepted = automaton.Run(input, out path);

            WriteLine($"\nРезультат проверки:");
            WriteLine($"Строка: '{input}'");
            WriteLine($"Результат: {(accepted ? "ПРИНЯТА" : "ОТКЛОНЕНА")}");
            WriteLine($"Путь обработки: {path}");
            WriteLine(new string('-', 40));
            WriteLine();
        }

        WriteLine("Нажмите любую клавишу для выхода...");
        ReadKey();
    }
}