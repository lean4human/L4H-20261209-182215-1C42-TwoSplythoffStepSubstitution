import Target

namespace TwoSplythoff

def sub : Fin 3 → List (Fin 3) := ![[0, 1], [0, 2], [0]]

def expand (w : List (Fin 3)) : List (Fin 3) := w.flatMap sub

def iterate : ℕ → List (Fin 3)
  | 0 => [0]
  | n + 1 => expand (iterate n)

private theorem sub_pos (a : Fin 3) : 0 < (sub a).length := by
  fin_cases a <;> decide

private theorem expand_append (u v : List (Fin 3)) :
    expand (u ++ v) = expand u ++ expand v := by simp [expand]

private theorem expand_ne_nil {u : List (Fin 3)} (h : u ≠ []) : expand u ≠ [] := by
  cases u with
  | nil => contradiction
  | cons a t =>
    intro h
    change sub a ++ expand t = [] at h
    exact (List.ne_nil_of_length_pos (sub_pos a)) (List.append_eq_nil_iff.mp h).1

private theorem iterate_grows (n : ℕ) :
    ∃ u : List (Fin 3), u ≠ [] ∧ iterate (n + 1) = iterate n ++ u := by
  induction n with
  | zero => exact ⟨[1], by decide, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨expand u, expand_ne_nil hu, ?_⟩
    change expand (iterate (n + 1)) = iterate (n + 1) ++ expand u
    conv_lhs => rw [h, expand_append]
    rfl

private theorem length_iterate (n : ℕ) : n + 1 ≤ (iterate n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨u, hu, h⟩ := iterate_grows n
    have hn := List.length_pos_iff.mpr hu
    rw [h, List.length_append]
    omega

private theorem later_iterate {n m : ℕ} (h : n ≤ m) :
    ∃ u, iterate m = iterate n ++ u := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m hm ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, _, hv⟩ := iterate_grows m
    exact ⟨u ++ v, by rw [hv, hu, List.append_assoc]⟩

/-- The iterates are nested prefixes and the nth iterate contains index n. -/
def word (n : ℕ) : Fin 3 := (iterate n)[n]'(by have := length_iterate n; omega)

private theorem word_iterate {n k : ℕ} (hk : n ≤ k) :
    word n = (iterate k)[n]'(by have := length_iterate k; omega) := by
  obtain ⟨u, hu⟩ := later_iterate hk
  simp only [word]
  have h : n < (iterate n).length := by have := length_iterate n; omega
  simp [hu, List.getElem_append_left h]

def start (n : ℕ) : ℕ :=
  (List.range n |>.map (fun i => (sub (word i)).length)).sum

theorem start_zero : start 0 = 0 := rfl

theorem start_succ (n : ℕ) : start (n + 1) = start n + (sub (word n)).length := by
  simp [start, List.range_succ, List.sum_append]

theorem start_id (n : ℕ) : start n = twoSplythoffImageStart sub word n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start_succ, ih, twoSplythoffImageStart]

theorem start_strict : StrictMono start :=
  strictMono_nat_of_lt_succ fun n => by rw [start_succ]; exact Nat.lt_add_of_pos_right (sub_pos _)

theorem start_large (n : ℕ) : n ≤ start n := by
  induction n with
  | zero => omega
  | succ n ih => have := sub_pos (word n); rw [start_succ]; omega

private theorem take_snapshot {k n : ℕ} (h : n ≤ k) :
    (iterate k).take n = (List.range n).map word := by
  have hk := length_iterate k
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left (show n ≤ (iterate k).length by omega)]
  · intro i hi _
    have hi' : i < n := by
      rw [List.length_take, Nat.min_eq_left (show n ≤ (iterate k).length by omega)] at hi
      exact hi
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    exact (word_iterate (show i ≤ k by omega)).symm

private theorem split_iterate {k n : ℕ} (h : n ≤ k) :
    iterate k = (List.range n).map word ++ [word n] ++ (iterate k).drop (n + 1) := by
  have hk := length_iterate k
  have hn : n < (iterate k).length := by omega
  calc
    iterate k = (iterate k).take n ++ (iterate k).drop n :=
      (List.take_append_drop _ _).symm
    _ = _ := by
      rw [take_snapshot h, ← List.getElem_cons_drop hn, ← word_iterate h]
      simp [List.append_assoc]

private theorem expanded_prefix_length (n : ℕ) :
    (expand ((List.range n).map word)).length = start n := by
  simp [expand, List.length_flatMap, List.map_map, start, Function.comp_def]

theorem fixed (n : ℕ) (j : Fin (sub (word n)).length) :
    word (start n + j.val) = (sub (word n)).get j := by
  let i := start n + j.val
  let k := max n i
  have hnk : n ≤ k := le_max_left _ _
  have hik : i ≤ k + 1 := (le_max_right n i).trans (Nat.le_succ k)
  let p := expand ((List.range n).map word)
  let t := expand ((iterate k).drop (n + 1))
  have hp : p.length = start n := expanded_prefix_length n
  have he : iterate (k + 1) = p ++ sub (word n) ++ t := by
    change expand (iterate k) = _
    conv_lhs => rw [split_iterate hnk, expand_append, expand_append]
    simp [p, t, expand]
  have hj : i < (p ++ sub (word n)).length := by
    rw [List.length_append, hp]
    exact Nat.add_lt_add_left j.isLt _
  change word i = _
  rw [word_iterate hik]
  simp only [he, List.getElem_append_left hj]
  have hpi : p.length ≤ i := by dsimp [i]; omega
  rw [List.getElem_append_right hpi]
  have hdiff : i - p.length = j.val := by dsimp [i]; omega
  simp only [List.get_eq_getElem, hdiff]

private theorem block (f : ℕ → ℕ) (h0 : f 0 = 0) (hlarge : ∀ n, n ≤ f n)
    (x : ℕ) : ∃ n, f n ≤ x ∧ x < f (n + 1) := by
  let h : ∃ n, x < f n := ⟨x + 1, by have := hlarge (x + 1); omega⟩
  have positive : Nat.find h ≠ 0 := by
    intro hn
    have hs := Nat.find_spec h
    rw [hn, h0] at hs
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have left := Nat.find_min h (m := n) (by omega)
  have right := Nat.find_spec h
  rw [hn] at right
  exact ⟨n, Nat.le_of_not_gt left, right⟩

theorem start_block (x : ℕ) : ∃ n, start n ≤ x ∧ x < start (n + 1) :=
  block start start_zero start_large x

theorem word_start (n : ℕ) : word (start n) = 0 := by
  have h := fixed n ⟨0, sub_pos (word n)⟩
  have first (a : Fin 3) : (sub a).get ⟨0, sub_pos a⟩ = 0 := by
    fin_cases a <;> decide
  simpa only [Nat.add_zero, first] using h

private theorem word_second_zero {n : ℕ} (h : word n = 0) :
    word (start n + 1) = 1 := by
  have hj : 1 < (sub (word n)).length := by rw [h]; decide
  have second (a : Fin 3) (ha : a = 0) (hp : 1 < (sub a).length) :
      (sub a).get ⟨1, hp⟩ = 1 := by subst a; rfl
  exact (fixed n ⟨1, hj⟩).trans (second _ h hj)

private theorem word_second_one {n : ℕ} (h : word n = 1) :
    word (start n + 1) = 2 := by
  have hj : 1 < (sub (word n)).length := by rw [h]; decide
  have second (a : Fin 3) (ha : a = 1) (hp : 1 < (sub a).length) :
      (sub a).get ⟨1, hp⟩ = 2 := by subst a; rfl
  exact (fixed n ⟨1, hj⟩).trans (second _ h hj)

private theorem sub_len_zero : (sub 0).length = 2 := rfl
private theorem sub_len_one : (sub 1).length = 2 := rfl
private theorem sub_len_two : (sub 2).length = 1 := rfl

theorem letters (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> decide

theorem start_delta (n : ℕ) :
    start (n + 1) = start n + (if word n = 2 then 1 else 2) := by
  rw [start_succ]
  rcases letters (word n) with h | h | h <;> rw [h] <;> rfl

theorem word_zero_iff (x : ℕ) :
    word x = 0 ↔ ∃ n, x = start n := by
  constructor
  · intro hx
    obtain ⟨n, hlo, hhi⟩ := start_block x
    have hstep := start_delta n
    rcases le_iff_eq_or_lt.mp hlo with he | he
    · exact ⟨n, he.symm⟩
    · have hne : word n ≠ 2 := by
        intro h
        simp only [h, ↓reduceIte] at hstep
        omega
      have hx' : x = start n + 1 := by split at hstep <;> omega
      generalize hw : word n = w
      fin_cases w
      · rw [hx', word_second_zero hw] at hx
        exact (by decide : (1 : Fin 3) ≠ 0) hx |>.elim
      · rw [hx', word_second_one hw] at hx
        exact (by decide : (2 : Fin 3) ≠ 0) hx |>.elim
      · exact (hne hw).elim
  · rintro ⟨n, rfl⟩
    exact word_start n

/-- A 1 occurs as the second letter of the image of a 0. -/
theorem word_one_iff (x : ℕ) :
    word x = 1 ↔ ∃ n, x = start (start n) + 1 := by
  constructor
  · intro hx
    obtain ⟨k, hlo, hhi⟩ := start_block x
    have hstep := start_delta k
    rcases le_iff_eq_or_lt.mp hlo with he | he
    · rw [← he, word_start] at hx
      exact (by decide : (0 : Fin 3) ≠ 1) hx |>.elim
    · have hne : word k ≠ 2 := by
        intro h
        simp only [h, ↓reduceIte] at hstep
        omega
      have hx' : x = start k + 1 := by split at hstep <;> omega
      generalize hw : word k = w
      fin_cases w
      · obtain ⟨n, hn⟩ := (word_zero_iff k).mp hw
        exact ⟨n, by rw [hx', hn]⟩
      · rw [hx', word_second_one hw] at hx
        exact (by decide : (2 : Fin 3) ≠ 1) hx |>.elim
      · exact (hne hw).elim
  · rintro ⟨n, rfl⟩
    exact word_second_zero (word_start n)

def count (a : Fin 3) : ℕ → ℕ
  | 0 => 0
  | n + 1 => count a n + if word n = a then 1 else 0

theorem count_succ (a : Fin 3) (n : ℕ) :
    count a (n + 1) = count a n + if word n = a then 1 else 0 := rfl

theorem start_count_zero (n : ℕ) : count 0 (start n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start_succ]
    rcases letters (word n) with hw | hw | hw <;> rw [hw]
    · rw [sub_len_zero]
      change count 0 (start n + 1 + 1) = n + 1
      rw [count_succ, count_succ, word_start, word_second_zero hw]
      norm_num [ih]
    · rw [sub_len_one]
      change count 0 (start n + 1 + 1) = n + 1
      rw [count_succ, count_succ, word_start, word_second_one hw]
      norm_num [ih]
    · rw [sub_len_two, count_succ, word_start]
      norm_num [ih]

theorem double_start_count_one (n : ℕ) : count 1 (start (start n) + 1) = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hbase : start (start n + 1) = start (start n) + 2 := by
      rw [start_succ, word_start, sub_len_zero]
    have hcnt : count 1 (start (start n) + 2) = n + 1 := by
      change count 1 (start (start n) + 1 + 1) = n + 1
      rw [count_succ, word_second_zero (word_start n), ih]
      rfl
    rw [start_succ n]
    rcases letters (word n) with hw | hw | hw <;> rw [hw]
    · rw [sub_len_zero]
      change count 1 (start (start n + 1 + 1) + 1) = n + 1
      rw [start_succ, word_second_zero hw, sub_len_one, hbase]
      change count 1 (start (start n) + 2 + 1 + 1 + 1) = n + 1
      have h0 : word (start (start n) + 2) = 0 := by rw [← hbase, word_start]
      have h2 : word (start (start n) + 2 + 1) = 2 := by
        rw [← hbase, word_second_one (word_second_zero hw)]
      have h0' : word (start (start n) + 2 + 1 + 1) = 0 := by
        rw [show start (start n) + 2 + 1 + 1 = start (start n + 1 + 1) by
          rw [start_succ, word_second_zero hw, sub_len_one, hbase], word_start]
      rw [count_succ, count_succ, count_succ, h0', h2, h0, hcnt]
      norm_num
    · rw [sub_len_one]
      change count 1 (start (start n + 1 + 1) + 1) = n + 1
      rw [start_succ, word_second_one hw, sub_len_two, hbase]
      have h0 : word (start (start n) + 2) = 0 := by rw [← hbase, word_start]
      have h0' : word (start (start n) + 2 + 1) = 0 := by
        rw [show start (start n) + 2 + 1 = start (start n + 1 + 1) by
          rw [start_succ, word_second_one hw, sub_len_two, hbase], word_start]
      rw [count_succ, count_succ, h0', h0, hcnt]
      norm_num
    · rw [sub_len_two, hbase, count_succ, ← hbase, word_start, hbase, hcnt]
      norm_num

theorem double_start_delta (n : ℕ) :
    start (start (n + 1)) = start (start n) +
      (if word n = 0 then 4 else if word n = 1 then 3 else 2) := by
  have hbase : start (start n + 1) = start (start n) + 2 := by
    rw [start_succ, word_start, sub_len_zero]
  rw [start_succ n]
  rcases letters (word n) with hw | hw | hw <;> rw [hw]
  · rw [sub_len_zero]
    change start (start n + 1 + 1) = start (start n) + 4
    rw [start_succ, word_second_zero hw, sub_len_one, hbase]
  · rw [sub_len_one]
    change start (start n + 1 + 1) = start (start n) + 3
    rw [start_succ, word_second_one hw, sub_len_two, hbase]
  · exact hbase

end TwoSplythoff
