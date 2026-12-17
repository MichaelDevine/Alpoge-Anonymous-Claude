import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



theorem aux_lem_13211 : auxDef_5188 := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, h_step_1004⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, aux_sym_8999⟩, ⟨hr0, aux_sym_3336, hj0⟩⟩ := hP (aux_sym_234 p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨aux_sym_989, v, aux_sym_6589⟩ := hb
  obtain ⟨aux_sym_7635, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨aux_sym_7167, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact aux_sym_989 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have aux_sym_5723 : ∀ f z, algHomDef_4 p f z → z ≠ 0 → AuxNs5534 (aux_sym_234 p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (h_step_1004 ⟨f, h⟩).1 hz
  have h_step_46285 : ∀ f z, algHomDef_4 p f z → f ∈ aux_sym_5398 (aux_sym_234 p) := fun f z hf => ((hφ f z).1 hf).1
  have aux_sym_4540 := aux_sym_5723 _ _ (hu aux_sym_7635) hi1
  have aux_sym_9435 := aux_sym_5723 _ _ (aux_sym_6589 aux_sym_7167) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul aux_sym_8999.1
  have h_step_52076 : s i0 ≠ 0 := right_ne_zero_of_mul aux_sym_8999.1
  have h_step_54076 : c (aux_sym_234 p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have h_step_36349 : r aux_sym_3336 ≠ 0 := right_ne_zero_of_mul hj0.1
  have h_step_51652 : u ≠ 0 := left_ne_zero_of_mul aux_sym_4540.1
  have h_step_54830 : s aux_sym_7635 ≠ 0 := right_ne_zero_of_mul aux_sym_4540.1
  have h_step_48820 : v ≠ 0 := left_ne_zero_of_mul aux_sym_9435.1
  have h_step_35421 : r aux_sym_7167 ≠ 0 := right_ne_zero_of_mul aux_sym_9435.1
  set w := u * c (aux_sym_234 p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (aux_sym_234 p) ^ k * r aux_sym_7167) * (v * r aux_sym_7167)⁻¹ := by
    rw [hw]; field_simp
  have aux_sym_5848 : w⁻¹ = (v * r aux_sym_3336) * (u0 * c (aux_sym_234 p) ^ k * r aux_sym_3336)⁻¹ * (u0 * s aux_sym_7635) * (u * s aux_sym_7635)⁻¹ := by
    rw [hw]; field_simp
  have h_step_25227 : w ∈ aux_sym_5398 (aux_sym_234 p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (h_step_46285 _ _ (hu i0)) aux_sym_8999.2.2) (hr0 aux_sym_7167)) aux_sym_9435.2.2
  have hwI : w⁻¹ ∈ aux_sym_5398 (aux_sym_234 p) := by
    rw [aux_sym_5848]
    exact mul_mem (mul_mem (mul_mem (h_step_46285 _ _ (aux_sym_6589 aux_sym_3336)) hj0.2.2) (hs0 aux_sym_7635)) aux_sym_4540.2.2
  have h_step_34755 : AuxNs5534 (aux_sym_234 p) w := ⟨div_ne_zero (mul_ne_zero h_step_51652 h_step_54076) h_step_48820, h_step_25227, hwI⟩
  have hω : φ ⟨w, h_step_25227⟩ ≠ 0 := (h_step_1004 ⟨w, h_step_25227⟩).2 h_step_34755
  refine ⟨(φ ⟨w, h_step_25227⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨h_step_54421, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨h_step_11864, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨h_step_19706, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨h_step_25814, hbe⟩ := (hφ _ _).1 (aux_sym_6589 j)
  rw [← hae, ← hbe]
  have aux_sym_5406 : (c (aux_sym_234 p) ^ k) ^ m * (η / c (aux_sym_234 p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (aux_sym_234 p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact h_step_54076 (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have aux_sym_8526 : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (aux_sym_234 p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (aux_sym_234 p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (aux_sym_234 p) ^ k) ^ m * (η / c (aux_sym_234 p) ^ m) ^ k) * G := by
          rw [aux_sym_5406]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (aux_sym_234 p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem h_step_19706 m⟩ : aux_sym_5398 (aux_sym_234 p)) =
      ⟨w, h_step_25227⟩ ^ m * (⟨v * r j, h_step_25814⟩ ^ m * ⟨η / c (aux_sym_234 p) ^ m, h_step_11864⟩ ^ k * ⟨G, h_step_54421⟩) :=
    Subtype.ext (by simpa using aux_sym_8526)
  have aux_sym_5060 := congrArg φ hsub
  simp only [map_mul, map_pow] at aux_sym_5060
  have h_step_10379 : φ ⟨(u * s i) ^ m, pow_mem h_step_19706 m⟩ = φ ⟨u * s i, h_step_19706⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [h_step_10379] at aux_sym_5060
  rw [aux_sym_5060]
  field_simp

end aux_sym_5167.AuxNs2369.AuxNs409
