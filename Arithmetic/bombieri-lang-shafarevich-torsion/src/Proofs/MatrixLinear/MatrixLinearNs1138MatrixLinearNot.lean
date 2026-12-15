module
public import Proofs.CoreArithmetic.MatrixLinearNs1138CoreArithmeticEq
public import Proofs.MatrixLinear.MatrixLinearNs1138MatrixLinearEq
public import Proofs.PolynomialRings.MatrixLinearNs1138PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.MatrixLinearNs1138
open Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.SchemesCurvesPointsNs Arithmetic2.V Module

variable {k : Type} [Field k] {V : SchemesCurvesPointsNs k}

variable [NumberField k]

theorem matrix_linear_not_lem_14 (hP : LinIndepStruct10) (hE : PolynomialRingsStruct268) (hD : AbelianHeightsStruct226) (hC : SchemesCurvesNs524)
    (A : V.SchemesCurvesNs8) {y : V.K} (hy : Transcendental (IsAbsExistsPred276 A) y) : ¬ A.MatrixLinearNs2662 := by
  rintro ⟨c, hc, h_frequently_hyp⟩
  obtain ⟨q, s, 𝒜, -, h_zmod_eq_hyp_14⟩ := hE k V Unit fun _ => A
  choose a ha using h_zmod_eq_hyp_14 ()
  obtain ⟨C, h_step_hyp_9860⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (polynomial_rings_eq_lem_5910 hD 𝒜) (inf_place_fin_place_eq_zero_lem 𝒜)
  set n := V.dim
  obtain ⟨m, h_le_hyp_5840, hmM⟩ :=
    (h_frequently_hyp.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [submodule_abs_exists_lem_58] at h_le_hyp_5840
  have hm : 0 < m := by omega
  have h_abs_hyp_162 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (submoduleDef_2 A m) := by exact_mod_cast hpos.trans_le h_le_hyp_5840
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (submoduleDef_2 A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (submoduleDef_2 A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (submoduleDef_2 A m)).linearIndependent.map' (submoduleDef_2 A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.AbelianHeightsNs520 m (f i) := fun i => (Module.finBasis k (submoduleDef_2 A m) i).2
  have hind := matrix_linear_eq_of_lin_indep_lem_36 A hm f hf hs hy
  have hbound := h_step_hyp_9860 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => core_arithmetic_eq_lem_19780 A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have h_norm_mem_hyp : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h_le_hyp_5840 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := h_norm_mem_hyp
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end Arithmetic2.CompleteVarieties.MatrixLinearNs1138
