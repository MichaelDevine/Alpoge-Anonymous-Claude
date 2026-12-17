import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixLinearMap27

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace AuxNs1671.aux_sym_2591
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671.S AuxNs1671.aux_sym_1764
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_5808 aux_sym_822 AuxNs382 aux_sym_9036 aux_sym_1179)
open aux_sym_9078.aux_sym_5475 (aux_sym_1184 sym)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 auxDef_11792 auxDef_13014 auxDef_11251 aux_sym_267 aux_sym_358 aux_sym_4028 aux_sym_9323 aux_sym_10858 aux_sym_8656 AuxNs4330 aux_sym_7858)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {χ χ' : aux_sym_3583 n ℚ} {φ φ' : aux_sym_3583 n ℂ → ℂ}
variable (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D)
include aux_sym_1524 h₀
variable {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) (a : AuxStruct182) (x : AuxStruct44)
include a x
omit h₀ in
theorem _root_.AuxNs5269.aux_sym_1796 {aux_sym_6518 : ℕ} : AuxNs5269.auxDef_8021 aux_sym_6518 := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, h_step_35953⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → aux_sym_3583 n ℚ, (∀ i, AuxStruct77 D μ₀ (χ i) fun μ => AuxNs6218.aux_sym_2838 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (AuxStruct77.aux_sym_176 (aux_lem_14992 aux_sym_1524 h₀ e a x M) (𝒟.α i.1) _).mul (aux_lem_18085 aux_sym_1524 h₀ e a x (b.aux_sym_5811 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.aux_sym_1008 g r).2.2.1 𝔲 _).1 ((e.aux_sym_4960.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => aux_eq_lem_3233 e v y
    simp only [aux_eq_lem_7805, aux_eq_lem_14408, q, aux_eq_lem_11288] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (AuxStruct77.aux_sym_39 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, AuxNs6218.aux_sym_2838 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (AuxStruct77.c _).mul (AuxStruct77.aux_sym_176 G β β.support)).aux_lem_87 aux_sym_1524 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], h_step_35953⟩
end AuxNs1671.aux_sym_2591
end
