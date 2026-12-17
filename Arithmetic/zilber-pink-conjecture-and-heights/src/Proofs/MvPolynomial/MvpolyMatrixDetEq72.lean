import Proofs.MvPolynomial.MvpolyMatrixLinearMap26

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S AuxNs1671.aux_sym_2591 AuxNs1671.aux_sym_1764 AuxNs1671.AuxNs6218 MvPolynomial
open aux_sym_2832 (aux_sym_9323 aux_sym_267)
open aux_sym_6671.aux_sym_10665 (aux_decl_156 aux_sym_364)
variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {χ χ' : aux_sym_3583 n ℚ} {φ φ' : aux_sym_3583 n ℂ → ℂ} {Γ : Subgroup (aux_sym_5527 n)}

variable (a : AuxStruct182) (aux_sym_1524 : auxDef_11238) (h₀ : μ₀ ∈ aux_sym_8060 D) {g r : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
include a aux_sym_1524 h₀
theorem aux_sym_7649 {q s M Λ} (aux_sym_10648 : AuxNs5404 e q s) (lw : Lw e M Λ Γ) (m : ℕ) (h : AuxNs1378 D μ₀ χ φ)
    (law : ∀ β ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ Λ, aux_sym_2832.AuxNs3229 β ∧ aux_sym_6671.auxDef_4889 B.D.L B.D.y₀ δ ∧ ∀ μ, ∀ μ' ∈ aux_sym_94 D μ₀, e.σ μ = aux_sym_192 β δ (e.σ μ') →
      φ μ = ((aux_sym_9078.den β.1 (e.σ μ').1).det * B.D.aux_sym_9256 (aux_sym_364 B.D δ) (e.σ μ').2 ^ q) ^ m * φ μ')
    (aux_sym_2926 : ∀ A : ℝ, ∃ C : ℝ, ∀ μ ∈ aux_sym_94 D μ₀, (∀ i j, |(aux_sym_9323 (e.σ μ).1 i j).im| ≤ A) →
      ‖φ μ‖ ^ 2 * (aux_sym_5730 (e.σ μ).1 * aux_decl_156 B.D (e.σ μ).2 ^ q) ^ m ≤ C) (aux_sym_6886 : ∀ μ ∈ aux_sym_94 D μ₀, 0 < aux_sym_5730 (e.σ μ).1 * aux_decl_156 B.D (e.σ μ).2 ^ q) :
    ∃ f, AuxNs2025 D μ₀ Γ (q * m) χ f ∧ ∀ μ F, AuxNs564 D μ₀ μ F → f F = φ μ / aux_sym_8367 s (of F) ^ m := by
  obtain ⟨f, p⟩ := h.ho
  have aux_sym_1850 : ∀ {b}, auxDef_4889 D μ₀ b → ∀ μ, μ = aux_sym_267 b *ᵥ aux_sym_267 b⁻¹ *ᵥ μ := fun h μ => by rw [mulVec_mulVec, (aux_sym_2239 h).2, one_mulVec]
  refine ⟨fun F => f F / aux_sym_8367 s F ^ m, ⟨fun F ⟨μ, c⟩ => ((p μ F c).1.fun_div ((complex_analytic_of_mvpoly_lem_16 s F).fun_pow m)
    (pow_ne_zero m (aux_sym_10648.ne μ F c))).analyticWithinAt, fun μ F c u d => ?_, fun γ hγ μ F c => ?_, fun t b μ F c => ?_, fun μ F c => ?_⟩,
    fun μ F c => congrArg (· / aux_sym_8367 s (of F) ^ m) (p μ F c).2⟩
  · change f (of F * u :) / aux_sym_8367 s (of F * u) ^ m * _ = f F / aux_sym_8367 s (of F) ^ m
    rw [aux_sym_10648.wt, (p μ F c).2, (p μ (of F * u :) ⟨c.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans c.2.2⟩).2, mul_pow,
      ← pow_mul, div_mul_eq_mul_div, mul_comm, mul_div_mul_left _ _ (pow_ne_zero _ d)]
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, c.2.1, Matrix.neg_mul]
  · obtain ⟨b, β, hβ, δ, hδ, ha, hr⟩ := lw γ hγ
    obtain ⟨aux_sym_6129, ia, l⟩ := law β hβ δ hδ
    have c' := aux_sym_53 (aux_sym_2239 b) c (aux_mem_lem_1275 aux_sym_1524 h₀ ⟨_, b⟩ c.1)
    have k := aux_sym_1850 b μ
    generalize aux_sym_267 (γ.1.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ μ = μ' at c' k
    rw [show aux_sym_267 (γ.1.map (Int.cast : ℤ → ℝ)) = γ.1.map Int.cast from Matrix.ext fun _ _ => ofReal_intCast _] at c' k
    obtain ⟨y, z⟩ := aux_sym_10648.law μ F c γ β δ aux_sym_6129 ia ha hr μ' c'.1 k
    have n0 := aux_sym_10648.ne μ F c
    change f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :) / aux_sym_8367 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) ^ m = f F / aux_sym_8367 s (of F) ^ m
    rw [mul_assoc] at z
    rw [(p _ _ c').2, (p μ F c).2, l μ μ' c'.1 y, ← z, mul_pow (aux_sym_8367 _ _), mul_comm (_ ^ m) (φ μ'),
      mul_div_mul_right _ _ (pow_ne_zero m (right_ne_zero_of_mul (z ▸ n0)))]
  · change f ((1 + ad D.L ℂ t)ᵀ * of F :) / aux_sym_8367 s ((1 + ad D.L ℂ t)ᵀ * of F) ^ m = _ * (f F / aux_sym_8367 s (of F) ^ m)
    rw [aux_sym_10648.idx μ F c t b, (p μ F c).2, ← mul_div_assoc, ← h.aux_sym_9982 t b μ c.1,
      (p _ _ (aux_sym_53 (aux_sym_3668 b) c (((aux_sym_1524 n D μ₀ h₀).2.1 μ c.1).1 _ ((G D ℂ 2).neg_mem b)))).2]
  · obtain ⟨C, b⟩ := aux_sym_2926 (∑ i, ∑ j, |(aux_sym_9323 (e.σ μ).1 i j).im|)
    refine ⟨1 + C / (‖aux_sym_8367 s (of F)‖ ^ 2 * (aux_sym_5730 (e.σ μ).1 * aux_decl_156 B.D (e.σ μ).2 ^ q)) ^ m, fun t ht => ?_⟩
    have c' := aux_sym_53 (aux_sym_2239 ht) c (aux_mem_lem_1275 aux_sym_1524 h₀ ⟨_, ht⟩ c.1)
    replace b := b _ c'.1 fun i j => (congrArg _ (congrFun (congrFun (aux_lem_32327 e a.G.f.fld_267 a.l.aux_sym_1008 a.l.aux_sym_8447
      ((aux_sym_1524 n D μ₀ h₀).1 _ _ ht ht).2 c.1) i) j)).trans_le (aux_le_lem_7593 (fun i j => abs_nonneg (aux_sym_9323 (e.σ μ).1 i j).im) i j)
    have n0 := norm_pos_iff.2 (aux_sym_10648.ne _ _ c')
    have p0 := aux_sym_6886 _ c'.1
    rw [← aux_sym_10648.nm μ F c t ht _ c'.1 (aux_sym_1850 ht μ)]
    refine aux_sym_10582 ?_
    change ‖f ((t.map ofReal)ᵀ * of F :) / aux_sym_8367 s ((t.map ofReal)ᵀ * of F) ^ m‖ ^ 2 ≤ _
    rw [show f ((t.map ofReal)ᵀ * of F :) = _ from (p _ _ c').2, norm_div, norm_pow, div_pow, mul_pow (_ ^ 2), pow_right_comm,
      ← mul_div_mul_right _ _ (pow_pos p0 m).ne']
    exact div_le_div_of_nonneg_right b (mul_pos (pow_pos (pow_pos n0 2) m) (pow_pos p0 m)).le
end AuxNs5875.AuxNs399
