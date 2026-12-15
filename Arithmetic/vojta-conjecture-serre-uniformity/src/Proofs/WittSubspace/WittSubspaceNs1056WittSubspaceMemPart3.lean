module
public import Proofs.WittSubspace.WittSubspaceNs1056WittTeichmullerMvpoly
public import Proofs.WittSubspace.WittSubspaceNs1056WittProdEq
public import Proofs.WittSubspace.WittSubspaceNs1056WittSubspaceMemPart2
public import Proofs.MatrixLinear.WittSubspaceNs1056WittSubspaceMem
public import Proofs.WittSubspace.WittSubspaceNs1056DegreesMvpolyPoly212

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs154

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_subspace_mem_of_weighted_homog_lem {m N₀ D : ℕ} {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (primeDef_202 p (primeDef_54 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ IsSubmoduleAbsLePred p _ K 1 D := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  have hw : Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [primeDef_202, smul_eq_mul]
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [MatrixLinearNs1596.supp_sum_mem_lem_16]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ matrix_linear_eq_lem_7668]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem coeff_mem_of_witt_lem_24 (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    (wittWittDef p K r m g₀ θ v).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K l).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (1 / p ^ m) := fun l => by
    simpa using WittSubspaceNs864.coeff_mem_lem_132 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.mvpolyPolyDerivDef).coeff 0 -
      C ((θ u).coeff 0) * (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472).coeff 0 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _) (by simpa using witt_subspace_mem_lem_190 (WittSubspaceNs864.supp_coeff_sum_mem_lem_50 ((θ u).coeff 0)) (hu _))
  have mvpoly_poly_tot_deg_le_lem_206 := MatrixLinearNs1596.sum_prod_mem_lem_72 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at mvpoly_poly_tot_deg_le_lem_206
  rw [← WittVector.constantCoeff_apply]
  simp only [wittWittDef, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine WittSubspaceNs864.witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (WittSubspaceNs864.supp_coeff_sum_mem_lem_50 (g₀.coeff 0)) mvpoly_poly_tot_deg_le_lem_206)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard matrix_linear_eq_lem_7668.le

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (CoreArithmeticNs16 K dep)} {A B : ℝ}
    {s t : CoreArithmeticNs16 K dep} (hs : s ∈ IsSubmoduleAbsLePred p dep K ω B) (ht : t ∈ I * IsSubmoduleAbsLePred p dep K ω A) :
    s * t ∈ I * IsSubmoduleAbsLePred p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact witt_subspace_mem_lem_190 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end WittSubspaceNs154

open WittSubspaceNs154 in
theorem witt_subspace_eq_lem_2160 : WittSubspaceNs154 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hP hN h_eq_hyp_7178 hΛ hΓ hx0 hx1 h_nat_deg_hyp_52
  set y := wittWittDef p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) :=
    ![WittVector.teichmuller p c * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K CoreArithmeticNs2806.coreArithmeticDef_472) + Y * w] with hx
  set e : ArtinGaloisNs1088 p (Fin 2) (CoreArithmeticNs16 K (matrixLinearDef_134 r m)) := ![0, WittVector.map C c' * matrixLinearDef_780 p K r m ρ j₀ * w] with he
  have nat_deg_eq_of_mvpoly_poly_lem_12 : c ^ N₀ * ev K _ (wittMvpolyPolyDef_36 p K r m) P = ev K _ (x + e) P := by
    rw [← witt_subspace_eq_lem_164 p K (primeDef_54 2 (m + 1)) _ (wittMvpolyPolyDef_36 p K r m) c N₀ P hP]
    congr 1
    apply combinatorics_graph_eq_of_supp_zmod_lem_2
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, wittMvpolyPolyDef_36, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := witt_subspace_eq_lem_484 p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, wittMvpolyPolyDef_36, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show primeDef_54 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have deriv_coeff_nat_deg_le_lem_6 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_step_hyp_34514 := submodule_le_lem_30 p K r m k ρ j₀ c' P x w D Λ Γ (witt_subspace_mem_of_weighted_homog_lem hP hN) h_eq_hyp_7178 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_nat_deg_hyp_52
  have h_step_hyp_47460 : c ^ (p ^ m * D - N₀) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K 1 ((m + 1) * q * D) := by
    have h1 := abs_mem_lem_232 (abs_mem_lem_232 (coeff_mem_of_witt_lem_24 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine WittSubspaceNs864.witt_subspace_mem_lem_394 ?_ h1
    have matrix_linear_eq_lem_7668 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_exp_le_hyp_114 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ matrix_linear_eq_lem_7668]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_exp_le_hyp_114 (by positivity)
  have hmul := matrix_linear_mem_of_submodule_lem_122 h_step_hyp_47460 h_step_hyp_34514
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, deriv_coeff_nat_deg_le_lem_6, mul_assoc (c ^ (p ^ m * D - N₀)), nat_deg_eq_of_mvpoly_poly_lem_12, ← mul_sub]
  exact hmul

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
