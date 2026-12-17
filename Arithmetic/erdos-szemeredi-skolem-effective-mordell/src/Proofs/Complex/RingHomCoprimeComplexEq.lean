module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Complex

private lemma complex_exp_eq_lem_12 (M : ℕ) :
    complexExpDef_8 M 1 = exp (2 * Real.pi * I / ((M ^ 2 : ℕ) : ℂ)) := by
  simp [complexExpDef_8]

private lemma aux_lem_27422 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (complexExpDef_8 M 1) (M ^ 2) := by
  rw [complex_exp_eq_lem_12]
  exact isPrimitiveRoot_exp _ (pow_ne_zero 2 hM.ne')

private lemma eq_of_ring_hom_complex_lem_46 {M : ℕ} (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    {h_step_10285 : L} (h_step_48321 : IsPrimitiveRoot h_step_10285 (M ^ 2)) :
    ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2) ∧ i ζ = complexExpDef_8 M 1 := by
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hi : IsPrimitiveRoot (i h_step_10285) (M ^ 2) := h_step_48321.map_of_injective i.injective
  obtain ⟨j, -, hj⟩ :=
    hi.eq_pow_of_pow_eq_one (aux_lem_27422 hM).pow_eq_one
  have aux_sym_5060 : i (h_step_10285 ^ j) = complexExpDef_8 M 1 := by rw [map_pow, hj]
  refine ⟨h_step_10285 ^ j, ?_, aux_sym_5060⟩
  refine IsPrimitiveRoot.of_map_of_injective (f := i) ?_ i.injective
  rw [aux_sym_5060]
  exact aux_lem_27422 hM

private lemma coprime_eq_of_complex_lem_2 {M : ℕ} (hM : 0 < M) {z : ℂ}
    (hz : IsPrimitiveRoot z (M ^ 2)) :
    ∃ k : ℕ, Nat.Coprime k M ∧ z = complexExpDef_8 M k := by
  obtain ⟨k, -, hk, h_step_49685⟩ := (isPrimitiveRoot_iff z (M ^ 2) (pow_ne_zero 2 hM.ne')).1 hz
  refine ⟨k, Nat.Coprime.coprime_dvd_right (dvd_pow_self M two_ne_zero) hk, ?_⟩
  rw [← h_step_49685, complexExpDef_8, mul_div_assoc]

theorem aux_lem_15413 : ringHomCoprimeComplexDef := by
  intro M hM L _ i s ⟨h_step_10285, h_step_48321⟩
  obtain ⟨ζ, hζ, h_step_30604⟩ := eq_of_ring_hom_complex_lem_46 hM i h_step_48321
  obtain ⟨k, hk, h_step_54794⟩ := coprime_eq_of_complex_lem_2 hM (hζ.map_of_injective s.injective)
  refine ⟨⟨ζ, h_step_30604⟩, k, hk, fun ζ' hζ' => ?_⟩
  rw [i.injective (hζ'.trans h_step_30604.symm), h_step_54794]

end aux_sym_5167.aux_sym_6953
