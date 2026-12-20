import Target
import Coordinates

open TwoSplythoff

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨coordinates.positions, word, decode, sub, coordinates.losingTable,
    decode_injective, word_surjective, decode_step, ?_, ?_, ?_⟩
  · intro a
    fin_cases a <;> decide
  · exact ⟨0, by decide⟩
  · intro n j
    simpa only [start_id n] using fixed n j
