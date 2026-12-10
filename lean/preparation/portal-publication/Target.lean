import Mathlib

-- Zero-based indices label the paper's Fibonacci numbers: 0 is F_1.
inductive OrderedZeckendorfAction where
  | switch
  | ones
  | twos
  | split (i : Nat)
  | merge (i : Nat)

inductive OrderedZeckendorfMove :
    Nat → OrderedZeckendorfAction → List Nat → List Nat → Prop where
  | switch (P S : List Nat) (i j : Nat) (h : j < i) :
      OrderedZeckendorfMove P.length .switch
        (P ++ [i, j] ++ S) (P ++ [j, i] ++ S)
  | ones (P S : List Nat) :
      OrderedZeckendorfMove P.length .ones (P ++ [0, 0] ++ S) (P ++ [1] ++ S)
  | twos (P S : List Nat) :
      OrderedZeckendorfMove P.length .twos (P ++ [1, 1] ++ S) (P ++ [0, 2] ++ S)
  | split (P S : List Nat) (i : Nat) :
      OrderedZeckendorfMove P.length (.split i)
        (P ++ [i + 2, i + 2] ++ S) (P ++ [i, i + 3] ++ S)
  | merge (P S : List Nat) (i : Nat) :
      OrderedZeckendorfMove P.length (.merge i)
        (P ++ [i, i + 1] ++ S) (P ++ [i + 2] ++ S)

def orderedZeckendorfPriority : OrderedZeckendorfAction → Nat
  | .switch => 0
  | .ones => 1
  | .twos => 2
  | .split _ => 2
  | .merge _ => 3

def orderedZeckendorfPreferred (p : Nat) (a : OrderedZeckendorfAction)
    (q : Nat) (b : OrderedZeckendorfAction) : Prop :=
  orderedZeckendorfPriority a < orderedZeckendorfPriority b ∨
    (orderedZeckendorfPriority a = orderedZeckendorfPriority b ∧
      (((orderedZeckendorfPriority a = 1 ∨ orderedZeckendorfPriority a = 3) ∧ p < q) ∨
        (orderedZeckendorfPriority a = 2 ∧ q < p)))

def orderedZeckendorfLGSMove (p : Nat) (a : OrderedZeckendorfAction)
    (s t : List Nat) : Prop :=
  OrderedZeckendorfMove p a s t ∧
    ∀ q b u, OrderedZeckendorfMove q b s u → ¬ orderedZeckendorfPreferred q b p a

def orderedZeckendorfStep (s t : List Nat) : Prop :=
  ∃ p a, OrderedZeckendorfMove p a s t

def orderedZeckendorfLGSStep (s t : List Nat) : Prop :=
  ∃ p a, orderedZeckendorfLGSMove p a s t

def orderedZeckendorfTerminal (s : List Nat) : Prop :=
  ∀ t, ¬ orderedZeckendorfStep s t

inductive OrderedZeckendorfRun (step : List Nat → List Nat → Prop) :
    List Nat → List Nat → Nat → Prop where
  | nil (s : List Nat) : OrderedZeckendorfRun step s s 0
  | cons {s t u : List Nat} {k : Nat} :
      step s t → OrderedZeckendorfRun step t u k → OrderedZeckendorfRun step s u (k + 1)

def wishpool_target_prop : Prop :=
  (∀ n : Nat, 0 < n → ∃ t k,
    OrderedZeckendorfRun orderedZeckendorfLGSStep (List.replicate n 0) t k ∧
      orderedZeckendorfTerminal t) ∧
  (∀ n : Nat, 0 < n → ∀ g gl h hl,
    OrderedZeckendorfRun orderedZeckendorfLGSStep (List.replicate n 0) g gl →
    orderedZeckendorfTerminal g →
    OrderedZeckendorfRun orderedZeckendorfStep (List.replicate n 0) h hl →
    orderedZeckendorfTerminal h → hl ≤ gl)
