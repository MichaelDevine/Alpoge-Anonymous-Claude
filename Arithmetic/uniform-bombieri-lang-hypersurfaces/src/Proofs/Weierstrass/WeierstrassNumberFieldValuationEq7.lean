module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma aux_eq_lem_2556 (hW : WeierstrassValuationStruct val W) (x : K) :
    aux_sym_6085 W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [aux_sym_6085, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma aux_eq_lem_15224 (hW : WeierstrassValuationStruct val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.aux_sym_2699, one_mul]

private lemma aux_le_lem_6543 (hW : WeierstrassValuationStruct val W) {x : K} (hx : val x ≤ 1) :
    val (aux_sym_6085 W x) ≤ 1 := by
  rw [aux_eq_lem_2556 hW, map_mul, aux_eq_lem_15224 hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.fld_1050)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.fld_2512 hx

private lemma aux_eq_lem_16232 (hW : WeierstrassValuationStruct val W) {x : K} (hx : 1 < val x) :
    val (aux_sym_6085 W x) = val x ^ 3 := by
  rw [aux_eq_lem_2556 hW, map_mul, aux_eq_lem_15224 hW, one_mul, add_assoc]
  have aux_sym_8976 : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.fld_1050.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.fld_2512
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ aux_sym_8976, map_pow]

open Classical in
private lemma finset_prod_eq_lem_11 (hW : WeierstrassValuationStruct val W) (p : ℕ) (T : W.toAffine.Point) :
    val (weierstrassFinsetProdDef W p T) = (∏ k ∈ Finset.Ico 1 p, val (aux_sym_6085 W ((k • T).xRep 0))) ^ 2 := by
  rw [weierstrassFinsetProdDef, map_div₀, map_pow, map_pow, hW.aux_sym_4008, one_pow, div_one, map_prod]

open Classical in
theorem le_of_finset_lem_107 (hW : WeierstrassValuationStruct val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (weierstrassFinsetProdDef W p T) ≤ 1 := by
  rw [finset_prod_eq_lem_11 hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => aux_le_lem_6543 hW (h k hk)) 2

open Classical in
theorem finset_prod_eq_lem_9 (hW : WeierstrassValuationStruct val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (weierstrassFinsetProdDef W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [finset_prod_eq_lem_11 hW, Finset.prod_congr rfl fun k hk => aux_eq_lem_16232 hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end AuxNs3019
