import Word
import Game

namespace TwoSplythoff

/-- A letter marks exactly the steps that skip one integer. -/
private def gapSequence (letter : Fin 3) (n : ℕ) := 1 + n + count letter n

private theorem gap_step (letter : Fin 3) (n : ℕ) :
    gapSequence letter (n + 1) =
      gapSequence letter n + (if word n = letter then 2 else 1) := by
  unfold gapSequence
  rw [count_succ]
  split <;> omega

private theorem gap_strict (letter : Fin 3) : StrictMono (gapSequence letter) :=
  strictMono_nat_of_lt_succ fun n => by rw [gap_step]; split <;> omega

private theorem gap_cover (letter : Fin 3) (x : ℕ) (hx : 0 < x) :
    (∃ n, gapSequence letter n = x) ∨
      (∃ n, word n = letter ∧ gapSequence letter n + 1 = x) := by
  let h : ∃ n, x < gapSequence letter n := ⟨x, by unfold gapSequence; omega⟩
  have hn : Nat.find h ≠ 0 := by
    intro he
    have hfind := Nat.find_spec h
    rw [he] at hfind
    change x < 1 at hfind
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hleft := Nat.find_min h (m := n) (by omega)
  have hright := Nat.find_spec h
  rw [hn, gap_step] at hright
  by_cases hsame : gapSequence letter n = x
  · exact Or.inl ⟨n, hsame⟩
  · have hw : word n = letter := by
      by_contra hw
      simp [hw] at hright
      omega
    exact Or.inr ⟨n, hw, by simp [hw] at hright; omega⟩

private theorem gap_disjoint (letter : Fin 3) (m k : ℕ) (hk : word k = letter) :
    gapSequence letter m ≠ gapSequence letter k + 1 := by
  intro h
  have hstep := gap_step letter k
  simp [hk] at hstep
  rcases le_or_gt m k with hmk | hkm
  · have := (gap_strict letter).monotone hmk
    omega
  · have hn : k + 1 ≤ m := hkm
    have := (gap_strict letter).monotone hn
    omega

-- The 1-gaps give B, and the 0-gaps give the half-sums.
private def A := gapSequence 1
private def B (n : ℕ) := 3 + n + start (start n)
private def D := gapSequence 0
private def S (n : ℕ) := 2 + n + start n

private theorem gap_A (n : ℕ) : A (start (start n) + 1) + 1 = B n := by
  unfold A B gapSequence
  rw [double_start_count_one]
  omega

private theorem gap_D (n : ℕ) : D (start n) + 1 = S n := by
  unfold D S gapSequence
  rw [start_count_zero]
  omega

private theorem A_step (n : ℕ) : A (n + 1) = A n + (if word n = 1 then 2 else 1) :=
  gap_step 1 n

private theorem B_step (n : ℕ) :
    B (n + 1) = B n + (if word n = 0 then 5 else if word n = 1 then 4 else 3) := by
  unfold B
  rw [double_start_delta]
  rcases letters (word n) with h | h | h <;> rw [h] <;> norm_num <;> omega

private theorem D_step (n : ℕ) : D (n + 1) = D n + (if word n = 0 then 2 else 1) :=
  gap_step 0 n

private theorem S_step (n : ℕ) : S (n + 1) = S n + (if word n = 2 then 2 else 3) := by
  unfold S
  rw [start_delta]
  split <;> omega

private theorem B_relation (n : ℕ) : B n = A n + 2 * D n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [A_step, B_step, D_step, ih]
    rcases letters (word n) with h | h | h <;> rw [h] <;>
      norm_num <;> omega

private theorem S_relation (n : ℕ) : A n + B n = 2 * S n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [A_step, B_step, S_step]
    rcases letters (word n) with h | h | h <;> rw [h] <;>
      norm_num <;> omega

def coordinates : LosingCoordinates where
  A := A
  B := B
  D := D
  S := S
  A_strict := gap_strict 1
  B_strict := strictMono_nat_of_lt_succ fun n => by
    rw [B_step]
    split <;> first | omega | split <;> omega
  D_strict := gap_strict 0
  A_pos := fun n => by unfold A gapSequence; omega
  D_pos := fun n => by unfold D gapSequence; omega
  B_eq := B_relation
  S_eq := S_relation
  coordinate_cover := fun x hx => by
    rcases gap_cover 1 x hx with h | ⟨k, hk, hx⟩
    · exact Or.inl h
    · obtain ⟨n, rfl⟩ := (word_one_iff k).mp hk
      exact Or.inr ⟨n, (gap_A n).symm.trans hx⟩
  coordinate_disjoint := fun n m => by
    rw [← gap_A m]
    exact gap_disjoint 1 _ _ ((word_one_iff _).mpr ⟨m, rfl⟩)
  diagonal_cover := fun x hx => by
    rcases gap_cover 0 x hx with h | ⟨k, hk, hx⟩
    · exact Or.inl h
    · obtain ⟨n, rfl⟩ := (word_zero_iff k).mp hk
      exact Or.inr ⟨n, (gap_D n).symm.trans hx⟩
  diagonal_disjoint := fun n m => by
    rw [← gap_D m]
    exact gap_disjoint 0 _ _ (word_start m)

def decode : Fin 3 → ℤ × ℤ := ![(1, 5), (2, 4), (1, 3)]

theorem decode_injective : Function.Injective decode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

theorem decode_step (n : ℕ) :
    decode (word n) = twoSplythoffStep coordinates.positions n := by
  change decode (word n) =
    (((A (n + 1) : ℤ) - A n), ((B (n + 1) : ℤ) - B n))
  rw [A_step, B_step]
  rcases letters (word n) with h | h | h <;> rw [h] <;>
    norm_num [decode, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem word_surjective : Function.Surjective word := by
  intro a
  rcases letters a with rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩

end TwoSplythoff
