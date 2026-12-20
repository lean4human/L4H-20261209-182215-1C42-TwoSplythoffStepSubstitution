import Target

namespace TwoSplythoff

/-- Coordinates and half-diagonals partition the positive naturals in pairs. -/
structure LosingCoordinates where
  A : ℕ → ℕ
  B : ℕ → ℕ
  D : ℕ → ℕ
  S : ℕ → ℕ
  A_strict : StrictMono A
  B_strict : StrictMono B
  D_strict : StrictMono D
  A_pos : ∀ n, 0 < A n
  D_pos : ∀ n, 0 < D n
  B_eq : ∀ n, B n = A n + 2 * D n
  S_eq : ∀ n, A n + B n = 2 * S n
  coordinate_cover : ∀ x > 0, (∃ n, A n = x) ∨ (∃ n, B n = x)
  coordinate_disjoint : ∀ n m, A n ≠ B m
  diagonal_cover : ∀ x > 0, (∃ n, D n = x) ∨ (∃ n, S n = x)
  diagonal_disjoint : ∀ n m, D n ≠ S m

namespace LosingCoordinates

variable (g : LosingCoordinates)

def positions (n : ℕ) : ℕ × ℕ := (g.A n, g.B n)

theorem A_lt_B (n : ℕ) : g.A n < g.B n := by
  have := g.D_pos n
  have := g.B_eq n
  omega

theorem B_pos (n : ℕ) : 0 < g.B n := (g.A_pos n).trans (g.A_lt_B n)

private theorem sorted_cases (x y : ℕ) :
    twoSplythoffSorted x y = (x, y) ∨ twoSplythoffSorted x y = (y, x) := by
  rcases le_total x y with h | h
  · exact Or.inl (by simp [twoSplythoffSorted, min_eq_left h, max_eq_right h])
  · exact Or.inr (by simp [twoSplythoffSorted, min_eq_right h, max_eq_left h])

private theorem sum_sorted (x y : ℕ) :
    (twoSplythoffSorted x y).1 + (twoSplythoffSorted x y).2 = x + y := by
  rcases sorted_cases x y with h | h <;> simp [h, Nat.add_comm]

private theorem move_decreases {p q : ℕ × ℕ} (h : twoSplythoffMove p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨u, v, rfl, h | h⟩ | ⟨x, y, hx, hxp, hy, hyp, _, h | h⟩
  · rw [sum_sorted]; omega
  · rw [sum_sorted]; omega
  · rw [h, sum_sorted]; omega
  · rcases h with ⟨_, _, _, h⟩; omega

private theorem no_move_zero (n : ℕ) :
    ¬ twoSplythoffMove (g.positions n) (0, 0) := by
  have hnA := g.A_pos n
  have hnB := g.B_pos n
  have hD := g.D_pos n
  have hB := g.B_eq n
  rintro (⟨u, v, hq, h⟩ | ⟨x, y, _, hx, _, hy, hd, hq | hq⟩)
  · rcases sorted_cases u v with h' | h' <;>
      rw [h', Prod.mk.injEq] at hq <;>
      rcases h with h | h <;> simp only [positions] at h <;> omega
  · have hs := sum_sorted (g.A n - x) (g.B n - y)
    change x ≤ g.A n at hx
    change y ≤ g.B n at hy
    change (0, 0) = twoSplythoffSorted (g.A n - x) (g.B n - y) at hq
    rw [← hq] at hs
    rw [Nat.max_def, Nat.min_def] at hd
    split at hd <;> omega
  · exact (Nat.lt_irrefl 0) hq.2.1

private theorem no_move_positions (n m : ℕ) :
    ¬ twoSplythoffMove (g.positions n) (g.positions m) := by
  intro move
  have hm : m < n := by
    have hd := move_decreases move
    change g.A m + g.B m < g.A n + g.B n at hd
    by_contra! h
    have ha := g.A_strict.monotone h
    have hb := g.B_strict.monotone h
    omega
  have hDn := g.D_pos n
  have hDm := g.D_pos m
  have hD := g.D_strict hm
  have hAn := g.A_pos n
  have hAm := g.A_pos m
  have hA := g.A_strict hm
  have hB := g.B_strict hm
  have hBn := g.B_eq n
  have hBm := g.B_eq m
  have hSm := g.S_eq m
  have hds : g.D n ≠ g.S m := g.diagonal_disjoint n m
  have hw := g.coordinate_disjoint n m
  have hv := g.coordinate_disjoint m n
  rcases move with ⟨u, v, hq, h⟩ | ⟨x, y, _, hx, _, hy, hd, h⟩
  · change (g.A m, g.B m) = twoSplythoffSorted u v at hq
    rcases sorted_cases u v with h' | h' <;>
      rw [h', Prod.mk.injEq] at hq <;>
      rcases h with h | h <;> simp only [positions] at h <;> omega
  · change x ≤ g.A n at hx
    change y ≤ g.B n at hy
    rw [Nat.max_def, Nat.min_def] at hd
    rcases h with hq | ⟨he, hp, _, hs⟩
    · change (g.A m, g.B m) =
        twoSplythoffSorted (g.A n - x) (g.B n - y) at hq
      rcases sorted_cases (g.A n - x) (g.B n - y) with h' | h' <;>
        rw [h', Prod.mk.injEq] at hq <;>
        split at hd <;> omega
    · change 0 < g.A m at hp
      change g.A m + g.B m = (g.A n - x) + (g.B n - y) at hs
      change x = g.A n ∨ y = g.B n at he
      rcases he with he | he <;> split at hd <;> omega

private theorem no_move_listed {p : ℕ × ℕ} (hp : twoSplythoffIsListed g.positions p) :
    ¬ ∃ q : ℕ × ℕ, twoSplythoffMove p q ∧ twoSplythoffIsListed g.positions q := by
  rintro ⟨q, hq, h | ⟨m, hm⟩⟩
  · rcases hp with hp | ⟨n, hn⟩
    · rw [hp, h] at hq
      exact (lt_irrefl _) (move_decreases hq)
    · exact g.no_move_zero n (hn ▸ (h.symm ▸ hq))
  · rcases hp with hp | ⟨n, hn⟩
    · rw [hp] at hq
      have := move_decreases hq
      simp at this
    · exact g.no_move_positions n m (hn ▸ (hm ▸ hq))

private theorem move_other (x y : ℕ) (hxy : x ≤ y)
    (h : ¬ twoSplythoffIsListed g.positions (x, y)) :
    ∃ q, twoSplythoffMove (x, y) q ∧ twoSplythoffIsListed g.positions q := by
  by_cases hx : x = 0
  · have hy : 0 < y := by
      by_contra! hy
      exact h (Or.inl (by simp [hx, Nat.eq_zero_of_le_zero hy]))
    refine ⟨(0, 0), Or.inl ⟨0, 0, by simp [twoSplythoffSorted], Or.inr ⟨hx.symm, hy⟩⟩,
      Or.inl rfl⟩
  rcases g.coordinate_cover x (Nat.pos_of_ne_zero hx) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hne : g.B n ≠ y := by
      intro he
      exact h (Or.inr ⟨n, Prod.ext hn he⟩)
    rcases lt_or_gt_of_ne hne with hy | hy
    · refine ⟨g.positions n, Or.inl ⟨x, g.B n, ?_, Or.inr ⟨rfl, hy⟩⟩,
        Or.inr ⟨n, rfl⟩⟩
      simp [← hn, positions, twoSplythoffSorted, min_eq_left (g.A_lt_B n).le,
        max_eq_right (g.A_lt_B n).le]
    · -- Round the diagonal difference down to an even number.
      let d := (y - x) / 2
      have hd : d < g.D n := by
        have := g.B_eq n
        dsimp [d]
        omega
      by_cases hz : d = 0
      · have hd2 : y - x < 2 := by dsimp [d] at hz; omega
        refine ⟨(0, 0), Or.inr ⟨x, y, by omega, le_rfl, by omega, le_rfl, ?_, Or.inl ?_⟩,
          Or.inl rfl⟩
        · simpa [max_eq_right hxy, min_eq_left hxy] using hd2
        · simp [twoSplythoffSorted]
      rcases g.diagonal_cover d (Nat.pos_of_ne_zero hz) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmn : m < n := g.D_strict.lt_iff_lt.mp (hm ▸ hd)
        have ha : g.A m < x := (g.A_strict hmn).trans_eq hn
        have hB := g.B_eq m
        have hd2 : 2 * d ≤ y - x ∧ y - x < 2 * d + 2 := by dsimp [d]; omega
        have hb : g.B m < y := by omega
        have hr : x - g.A m ≤ y - g.B m := by omega
        refine ⟨g.positions m, Or.inr ⟨x - g.A m, y - g.B m, by omega, by omega,
          by omega, by omega, ?_, Or.inl ?_⟩, Or.inr ⟨m, rfl⟩⟩
        · rw [max_eq_right hr, min_eq_left hr]
          omega
        · have h1 : x - (x - g.A m) = g.A m := by omega
          have h2 : y - (y - g.B m) = g.B m := by omega
          simp [positions, h1, h2, twoSplythoffSorted, min_eq_left (g.A_lt_B m).le,
            max_eq_right (g.A_lt_B m).le]
      · have hs := g.S_eq m
        have hd2 : y - x - 2 * d < 2 ∧ 2 * d ≤ y - x := by dsimp [d]; omega
        have hr : x ≤ y - 2 * d := by omega
        refine ⟨g.positions m, Or.inr ⟨x, y - 2 * d, by omega, le_rfl,
          by omega, by omega, ?_, Or.inr ⟨Or.inl rfl, g.A_pos m, (g.A_lt_B m).le, ?_⟩⟩,
          Or.inr ⟨m, rfl⟩⟩
        · rw [max_eq_right hr, min_eq_left hr]
          omega
        · change g.A m + g.B m = x - x + (y - (y - 2 * d))
          omega
  · have ha : g.A n < y := (g.A_lt_B n).trans_le (hn ▸ hxy)
    refine ⟨g.positions n, Or.inl ⟨x, g.A n, ?_, Or.inr ⟨rfl, ha⟩⟩,
      Or.inr ⟨n, rfl⟩⟩
    simp [← hn, positions, twoSplythoffSorted, min_eq_right (g.A_lt_B n).le,
      max_eq_left (g.A_lt_B n).le]

theorem losingTable : twoSplythoffLosingTable g.positions := by
  refine ⟨fun n => ⟨(g.A_lt_B n).le, ?_⟩, g.A_strict, ?_⟩
  · have ha := g.A_pos n
    change (g.A n, g.B n) ≠ (0, 0)
    simp only [ne_eq, Prod.mk.injEq]
    omega
  · rintro ⟨x, y⟩ hxy
    exact ⟨g.no_move_listed, fun h => by
      by_contra hl
      exact h (g.move_other x y hxy hl)⟩

end LosingCoordinates

end TwoSplythoff
