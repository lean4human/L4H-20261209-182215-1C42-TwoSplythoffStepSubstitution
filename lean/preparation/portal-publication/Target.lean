import Mathlib

def twoSplythoffSorted (x y : ℕ) : ℕ × ℕ :=
  (min x y, max x y)

def twoSplythoffMove (p q : ℕ × ℕ) : Prop :=
  (∃ u v : ℕ, q = twoSplythoffSorted u v ∧
    ((u < p.1 ∧ v = p.2) ∨ (u = p.1 ∧ v < p.2))) ∨
  (∃ x y : ℕ, 0 < x ∧ x ≤ p.1 ∧ 0 < y ∧ y ≤ p.2 ∧
    max x y - min x y < 2 ∧
    (q = twoSplythoffSorted (p.1 - x) (p.2 - y) ∨
      ((x = p.1 ∨ y = p.2) ∧ 0 < q.1 ∧ q.1 ≤ q.2 ∧
        q.1 + q.2 = (p.1 - x) + (p.2 - y))))

def twoSplythoffIsListed (positions : ℕ → ℕ × ℕ) (p : ℕ × ℕ) : Prop :=
  p = (0, 0) ∨ ∃ n : ℕ, positions n = p

def twoSplythoffLosingTable (positions : ℕ → ℕ × ℕ) : Prop :=
  (∀ n : ℕ, (positions n).1 ≤ (positions n).2 ∧ positions n ≠ (0, 0)) ∧
  StrictMono (fun n => (positions n).1) ∧
  (∀ p : ℕ × ℕ, p.1 ≤ p.2 →
    (twoSplythoffIsListed positions p ↔
      ¬ ∃ q : ℕ × ℕ, twoSplythoffMove p q ∧ twoSplythoffIsListed positions q))

def twoSplythoffStep (positions : ℕ → ℕ × ℕ) (n : ℕ) : ℤ × ℤ :=
  (((positions (n + 1)).1 : ℤ) - (positions n).1,
   ((positions (n + 1)).2 : ℤ) - (positions n).2)

def twoSplythoffImageStart (σ : Fin 3 → List (Fin 3)) (word : ℕ → Fin 3) : ℕ → ℕ
  | 0 => 0
  | n + 1 => twoSplythoffImageStart σ word n + (σ (word n)).length

def wishpool_target_prop : Prop :=
  ∃ (positions : ℕ → ℕ × ℕ) (word : ℕ → Fin 3)
    (decode : Fin 3 → ℤ × ℤ) (σ : Fin 3 → List (Fin 3)),
    twoSplythoffLosingTable positions ∧
    Function.Injective decode ∧ Function.Surjective word ∧
    (∀ n : ℕ, decode (word n) = twoSplythoffStep positions n) ∧
    (∀ a : Fin 3, 0 < (σ a).length) ∧
    (∃ a : Fin 3, 1 < (σ a).length) ∧
    (∀ (n : ℕ) (j : Fin (σ (word n)).length),
      word (twoSplythoffImageStart σ word n + j.val) = (σ (word n)).get j)
