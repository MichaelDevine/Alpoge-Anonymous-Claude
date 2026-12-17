module
public import Proofs.NumberField.NumberFieldMatrixFinrankEq42
public import Proofs.NumberField.NumberFieldMatrixSubmoduleEq14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_ennreal_eq_lem_3 (hb : ∀ j, b j = (ω j : L)) (deg : AuxNs273 A) (ℓ : Nat.Primes) (S : aux_sym_6979.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (aux_sym_3844.aux_sym_6360 S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := aux_sym_6979.aux_ne_lem_108 ω hb ℓ a ha S
  have h_step_33896 : ∀ S' : aux_sym_6979.W.M.Sub κ, aux_sym_6979.W.AuxNs457 S' →
      (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal = (N : ℝ) * aux_sym_3844.aux_sym_6360 S' := by
    intro S' hS'
    rw [aux_sym_6979.norm_ennreal_eq_lem_2 ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (aux_sym_3844.aux_le_lem_9167 _)]
  have hlg : ∀ S' : aux_sym_6979.W.M.Sub κ, |aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 S'| ≤ AuxStruct315.aux_decl_247 S S' := by
    intro S'
    have h := AuxStruct315.aux_le_lem_3476 S S'
    simpa only [aux_sym_3844.aux_eq_lem_4150] using h
  have h_step_45970 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have h_step_9145 : 0 < C := by positivity
  have key : (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal = (N : ℝ) * aux_sym_3844.aux_sym_6360 S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := aux_sym_6979.aux_lem_168 S (ε / C) (div_pos hε h_step_9145)
    have h1 := aux_sym_6979.norm_card_le_lem_5 ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := h_step_33896 S' hS'
    have aux_sym_1538 : 0 ≤ AuxStruct315.aux_decl_247 S S' := AuxStruct315.aux_le_lem_7355 _ _
    have h_step_41877 : C * AuxStruct315.aux_decl_247 S S' ≤ ε := by
      have := (lt_div_iff₀ h_step_9145).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * aux_sym_3844.aux_sym_6360 S' - (N : ℝ) * aux_sym_3844.aux_sym_6360 S| ≤ (N : ℝ) * AuxStruct315.aux_decl_247 S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h_step_45970, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 h_step_45970
    calc |(aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal - (N : ℝ) * aux_sym_3844.aux_sym_6360 S|
        = |((aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal - (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal) +
            ((N : ℝ) * aux_sym_3844.aux_sym_6360 S' - (N : ℝ) * aux_sym_3844.aux_sym_6360 S)| := by rw [h3]; ring_nf
      _ ≤ |(aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S).toReal - (aux_sym_6979.matrixEnnrealNnrealDef_4 ω ℓ a S').toReal| +
            |(N : ℝ) * aux_sym_3844.aux_sym_6360 S' - (N : ℝ) * aux_sym_3844.aux_sym_6360 S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * AuxStruct315.aux_decl_247 S S' + (N : ℝ) * AuxStruct315.aux_decl_247 S S' := add_le_add h1 h4
      _ ≤ C * AuxStruct315.aux_decl_247 S S' := by rw [hC]; nlinarith
      _ ≤ ε := h_step_41877
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul h_step_45970, ENNReal.ofReal_natCast]

end AuxNs3692

end aux_sym_9833.Field
