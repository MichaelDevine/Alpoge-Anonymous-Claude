module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Corollaries
namespace AbelianHeightsNs244
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

private theorem abelian_heights_eq_lem_2408 {K : Type} [Field K] (W : WeierstrassCurve K)
    (P : W.toAffine.Point) (hP : P ≠ 0) (h2 : 2 • P ≠ 0) :
    twoCubic W (P.xRep 0) * (2 • P).xRep 0 =
      P.xRep 0 ^ 4 - W.b₄ * P.xRep 0 ^ 2 - 2 * W.b₆ * P.xRep 0 - W.b₈ := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · have hy : y ≠ W.toAffine.negY x y := fun hy =>
      h2 (by rw [two_nsmul, Affine.Point.add_self_of_Y_eq hy])
    have hd : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 :=
      (Affine.den_duplication_eq_zero_iff h.1).not.mpr hy
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    rw [Affine.addX_self_of_Y_ne h.1 hy]
    change (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) *
      ((x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) / (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))
      = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]

private theorem abelian_heights_eq_lem_2278 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  have h1 : v (a + b) ≤ max (v a) (v b) := core_arithmetic_eq_lem_15176 a b
  have h2 : v a ≤ max (v (a + b)) (v (-b)) := by
    simpa using core_arithmetic_eq_lem_15176 (a + b) (-b)
  rw [map_neg_eq_map] at h2
  apply le_antisymm
  · exact h1.trans (max_le le_rfl h.le)
  · rcases le_max_iff.mp h2 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.mpr h)

private theorem abelian_heights_eq_lem_306 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (W : WeierstrassCurve K) (hW : IsAbelianHeightsNeZeroPred68 v W) {x : K} (hx : 1 ≤ v x) :
    v (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) = v x ^ 4 := by
  obtain ⟨-, h4, core_arithmetic_eq_lem_23628, h_dvd_hyp_98, -⟩ := hW
  have hsub : ∀ a b : K, v (a - b) ≤ max (v a) (v b) := fun a b => by
    simpa [sub_eq_add_neg] using core_arithmetic_eq_lem_15176 a (-b)
  have h2 : v 2 ≤ 1 := by
    have := core_arithmetic_eq_lem_15176 1 1
    simp only [map_one, max_self] at this
    simpa [one_add_one_eq_two] using this
  have h_le_hyp_7894 : v x ≤ v x ^ 4 := le_self_pow₀ hx (by norm_num)
  have hx2 : v x ^ 2 ≤ v x ^ 4 := pow_le_pow_right₀ hx (by norm_num)
  have hxpos : 0 < v x := lt_of_lt_of_le one_pos hx
  have t1 : v (W.b₄ * x ^ 2) < v x ^ 4 := by
    rw [map_mul, map_pow]
    calc v W.b₄ * v x ^ 2 < 1 * v x ^ 2 :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 h_dvd_hyp_98) (pow_pos hxpos 2)
      _ ≤ v x ^ 4 := by rw [one_mul]; exact hx2
  have t2 : v (2 * W.b₆ * x) < v x ^ 4 := by
    rw [map_mul, map_mul]
    calc v 2 * v W.b₆ * v x ≤ 1 * v W.b₆ * v x := by gcongr
      _ < 1 * 1 * v x := by
          have := lt_of_le_of_lt core_arithmetic_eq_lem_23628 h_dvd_hyp_98
          gcongr
      _ ≤ v x ^ 4 := by rw [one_mul, one_mul]; exact h_le_hyp_7894
  have matrix_linear_le_lem_2088 : v W.b₈ < v x ^ 4 := lt_of_lt_of_le h_dvd_hyp_98 (one_le_pow₀ hx)
  have h_prod_mem_hyp_4 : v (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) < v (x ^ 4) := by
    rw [map_pow]
    refine lt_of_le_of_lt (hsub _ _) (max_lt ?_ matrix_linear_le_lem_2088)
    refine lt_of_le_of_lt (hsub _ _) (max_lt ?_ t2)
    rwa [map_neg_eq_map]
  rw [show x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ =
      x ^ 4 + (-(W.b₄ * x ^ 2) - 2 * W.b₆ * x - W.b₈) by ring, abelian_heights_eq_lem_2278 v core_arithmetic_eq_lem_15176 h_prod_mem_hyp_4, map_pow]

private theorem prod_zmod_mem_of_prime_lem (p : ℕ) [Fact p.Prime] (φ : ZMod p → ℝ) :
    ∏ k ∈ Finset.Ico 1 p, φ (k : ZMod p) = ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ c := by
  have hp := (Fact.out : p.Prime).pos
  refine Finset.prod_nbij' (fun k => (k : ZMod p)) (fun c => c.val) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc
    simp only [Finset.mem_Ico]
    exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero c).mpr hc), ZMod.val_lt c⟩
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk.2]
  · intro c _
    simp
  · intro k _
    rfl

private theorem prod_zmod_mem_of_prime_lem_6 (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (φ : ZMod p → ℝ) :
    ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ (2 * c) = ∏ c ∈ Finset.univ.erase (0 : ZMod p), φ c := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  refine Finset.prod_nbij' (fun c => 2 * c) (fun c => 2⁻¹ * c) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
    exact mul_ne_zero h2 hc
  · intro c hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hc ⊢
    exact mul_ne_zero (inv_ne_zero h2) hc
  · intro c _
    simp [← mul_assoc, inv_mul_cancel₀ h2]
  · intro c _
    simp [← mul_assoc, mul_inv_cancel₀ h2]
  · intro c _
    rfl

variable {F : Type} [Field F] [NumberField F]

theorem abelian_heights_le_of_prime_lem_12 (h_step_hyp_44922 : PrimeProdZmodStruct) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (CoreArithmeticNs2152 : WeierstrassCurve F) (hΔ : CoreArithmeticNs2152.Δ ≠ 0)
    (coreArithmeticDef_2740 : IsAbelianHeightsNeZeroPred68 v (CoreArithmeticNs2152.baseChange (AlgebraicClosure F))) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (core_arithmetic_eq_lem_7230 : ∀ T : SchemesCurvesStruct92 CoreArithmeticNs2152, p • T = 0 → abelianHeightsDef_714 v _ T = 1) :
    v (p : AlgebraicClosure F) ^ (12 * (p - 1)) ≤
      v (algebraMap F (AlgebraicClosure F) CoreArithmeticNs2152.Δ) ^ ((p - 1) * (p ^ 2 - 1)) := by
  set K := AlgebraicClosure F
  set E := CoreArithmeticNs2152.baseChange K with hE
  obtain ⟨e, ⟨he, -⟩, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_44922 F CoreArithmeticNs2152 p hΔ hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
  have h_exists_hyp_262 : ∀ b, p • e b = 0 := fun b => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  have coeff_ne_zero_of_val_lem : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans (map_zero e).symm))
  have h_eq_hyp_6070 : ∀ b, b ≠ 0 → 1 ≤ v ((e b).xRep 0) := by
    intro b _
    have h1 := core_arithmetic_eq_lem_7230 (e b) (h_exists_hyp_262 b)
    unfold abelianHeightsDef_714 at h1
    have hs : √(v E.b₈) < 1 := by
      rw [Real.sqrt_lt' one_pos, one_pow]
      exact coreArithmeticDef_2740.2.2.2.1
    by_contra hlt
    push Not at hlt
    have : max (min (v ((e b).xRep 0)) 1) √(v E.b₈) < 1 :=
      max_lt (min_lt_iff.mpr (Or.inl hlt)) hs
    linarith
  have supp_deg_mem_lem : ∀ (k : ℕ) b, k • e b = e ((k : ZMod p) • b) := fun k b => by
    rw [← map_nsmul, Nat.cast_smul_eq_nsmul]
  have h_tot_deg_le_hyp_76 : E.Δ = algebraMap F K CoreArithmeticNs2152.Δ := by
    show (CoreArithmeticNs2152.map (algebraMap F K)).Δ = _
    simp
  have h_lt_hyp_2000 : 0 < v E.Δ := by
    rw [h_tot_deg_le_hyp_76]
    exact v.pos ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hΔ)
  have h_eq_hyp_4880 : ∀ a, a ≠ 0 → (v E.Δ ^ (p - 1))⁻¹ ≤ v (abelianHeightsDef_502 E p (e a)) := by
    intro a ha
    set X : ZMod p → ℝ := fun c => v ((e (c • a)).xRep 0) with h_step_hyp_53260
    have hX : ∀ c : ZMod p, c ≠ 0 → 1 ≤ X c := fun c hc => h_eq_hyp_6070 _ (smul_ne_zero hc ha)
    have h_step_hyp_34458 : ∀ c : ZMod p, c ≠ 0 →
        v (twoCubic E ((e (c • a)).xRep 0)) * X (2 * c) = X c ^ 4 := by
      intro c hc
      have hP := coeff_ne_zero_of_val_lem _ (smul_ne_zero hc ha)
      have h_ne_zero_hyp_630 : 2 • e (c • a) = e ((2 * c) • a) := by
        rw [← map_nsmul, mul_smul, two_nsmul, two_smul]
      have h_step_hyp_2142 : 2 • e (c • a) ≠ 0 := h_ne_zero_hyp_630 ▸ coeff_ne_zero_of_val_lem _ (smul_ne_zero (mul_ne_zero h2 hc) ha)
      have hd := abelian_heights_eq_lem_2408 E _ hP h_step_hyp_2142
      simp only [h_step_hyp_53260]
      rw [← h_ne_zero_hyp_630, ← map_mul, hd, abelian_heights_eq_lem_306 v core_arithmetic_eq_lem_15176 E coreArithmeticDef_2740 (hX c hc)]
    have htc : 1 ≤ v (∏ k ∈ Finset.Ico 1 p, twoCubic E ((k • e a).xRep 0)) := by
      rw [map_prod]
      simp_rw [supp_deg_mem_lem]
      rw [prod_zmod_mem_of_prime_lem p (fun c => v (twoCubic E ((e (c • a)).xRep 0)))]
      set S := Finset.univ.erase (0 : ZMod p)
      have hQ : ∏ c ∈ S, X (2 * c) = ∏ c ∈ S, X c := prod_zmod_mem_of_prime_lem_6 p hp X
      have hmul : (∏ c ∈ S, v (twoCubic E ((e (c • a)).xRep 0))) * ∏ c ∈ S, X c =
          ∏ c ∈ S, X c ^ 4 := by
        rw [← hQ, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun c hc => h_step_hyp_34458 c (Finset.ne_of_mem_erase hc)
      have h_step_hyp_9322 : 1 ≤ ∏ c ∈ S, X c := by
        calc (1 : ℝ) = ∏ c ∈ S, (1 : ℝ) := by simp
          _ ≤ ∏ c ∈ S, X c := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
              fun c hc => hX c (Finset.ne_of_mem_erase hc)
      have h_le_hyp_14684 : ∏ c ∈ S, X c ≤ ∏ c ∈ S, X c ^ 4 :=
        Finset.prod_le_prod₀ (fun c _ => v.nonneg _)
          fun c hc => le_self_pow₀ (hX c (Finset.ne_of_mem_erase hc)) (by norm_num)
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt (lt_of_lt_of_le one_pos h_step_hyp_9322)
      linarith
    unfold abelianHeightsDef_502
    rw [map_div₀, map_pow, map_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ htc) (pow_nonneg (v.nonneg _) _)
  have h1 := congrArg v mvpoly_poly_tot_deg_le_lem_206
  rw [map_mul, map_pow, map_prod, map_one] at h1
  have hcard : (Finset.univ.erase (0 : Fin 2 → ZMod p)).card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((v E.Δ ^ (p - 1))⁻¹) ^ (p ^ 2 - 1) ≤
      ∏ a ∈ Finset.univ.erase 0, v (abelianHeightsDef_502 E p (e a)) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun a ha => h_eq_hyp_4880 a (Finset.ne_of_mem_erase ha)
  have hfin := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 (pow_nonneg (v.nonneg (p : K)) (12 * (p - 1)))
  rw [h1, inv_pow, ← pow_mul] at hfin
  rw [← h_tot_deg_le_hyp_76]
  have hM : 0 < v E.Δ ^ ((p - 1) * (p ^ 2 - 1)) := pow_pos h_lt_hyp_2000 _
  rwa [mul_inv_le_iff₀ hM, one_mul] at hfin

end AbelianHeightsNs244
end Corollaries
