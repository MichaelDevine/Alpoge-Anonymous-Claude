module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix14

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma aux_eq_lem_2089 (hW : WeierstrassValuationStruct val W) (x y : K) :
    -W.Δ = 4 * (4 * (3 * x ^ 2 + 4 * W.a₄) * weierstrassDef_33 W x y +
      -(3 * x ^ 3 - 5 * W.a₄ * x - 27 * W.a₆) * weierstrassDef_32 W x y +
      (y - x) * -(4 * (3 * x ^ 2 + 4 * W.a₄) * (x ^ 2 * (y + x) - 2 * W.a₄ * x - 4 * W.a₆) +
        -(3 * x ^ 3 - 5 * W.a₄ * x - 27 * W.a₆) * (2 * x * (y + 2 * x) + 2 * W.a₄))) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, weierstrassDef_32, weierstrassDef_33, hW.a₁_eq, hW.a₂_eq, hW.a₃_eq]
  ring

private lemma aux_lem_17167 {z : K} (h : z ∈ val.integer) : val z ≤ 1 := h

private lemma aux_eq_lem_878 {T : W.toAffine.Point} (hT : T ≠ 0) : T.xRep = ![T.xRep 0, 1] := by
  rcases T with _ | ⟨x, y, h⟩
  · exact (hT rfl).elim
  · simp [Affine.Point.xRep]
open Classical in
theorem aux_sym_8399 (hW : WeierstrassValuationStruct val W) {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hxP : val (P.xRep 0) ≤ 1) (hxQ : val (Q.xRep 0) ≤ 1)
    (hPQ : val (P.xRep 0 - Q.xRep 0) < 1) :
    AuxNs3232 val (P + Q) ∨ AuxNs3232 val (P - Q) := by
  by_cases hx : P.xRep 0 = Q.xRep 0
  · rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (P := P) (Q := Q)
        (by rw [aux_eq_lem_878 hP, aux_eq_lem_878 hQ, hx]) with h | h
    · exact Or.inr (Or.inl (by rw [h, sub_self]))
    · exact Or.inl (Or.inl (by rw [h, neg_add_cancel]))
  obtain ⟨hs, ht⟩ := of_weierstrass_lem_14 W hP hQ hx
  by_contra hcon
  simp only [AuxNs3232, not_or, not_lt] at hcon
  obtain ⟨⟨-, hX⟩, -, hX'⟩ := hcon
  have hU : val ((P.xRep 0 - Q.xRep 0) ^ 2) < 1 := by
    rw [pow_two, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ.le) hPQ
  have hs' : val (weierstrassDef_32 W (P.xRep 0) (Q.xRep 0)) < 1 := by
    rw [← hs, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((val.map_add _ _).trans (max_le hX hX'))) hU
  have ht' : val (weierstrassDef_33 W (P.xRep 0) (Q.xRep 0)) < 1 := by
    rw [← ht, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hX hX')) hU
  have hx1 : P.xRep 0 ∈ val.integer := hxP
  have hx2 : Q.xRep 0 ∈ val.integer := hxQ
  have ha4 : W.a₄ ∈ val.integer := hW.fld_2512
  have h_step_33918 : W.a₆ ∈ val.integer := hW.fld_1050
  have hyx : val (Q.xRep 0 - P.xRep 0) < 1 := by rwa [Valuation.map_sub_swap]
  have hint : val (4 * (3 * P.xRep 0 ^ 2 + 4 * W.a₄) * weierstrassDef_33 W (P.xRep 0) (Q.xRep 0) +
      -(3 * P.xRep 0 ^ 3 - 5 * W.a₄ * P.xRep 0 - 27 * W.a₆) * weierstrassDef_32 W (P.xRep 0) (Q.xRep 0) +
      (Q.xRep 0 - P.xRep 0) * -(4 * (3 * P.xRep 0 ^ 2 + 4 * W.a₄) *
        (P.xRep 0 ^ 2 * (Q.xRep 0 + P.xRep 0) - 2 * W.a₄ * P.xRep 0 - 4 * W.a₆) +
        -(3 * P.xRep 0 ^ 3 - 5 * W.a₄ * P.xRep 0 - 27 * W.a₆) *
          (2 * P.xRep 0 * (Q.xRep 0 + 2 * P.xRep 0) + 2 * W.a₄))) < 1 := by
    refine val.map_add_lt (val.map_add_lt ?_ ?_) ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (aux_lem_17167 (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) ht'
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (aux_lem_17167 (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) hs'
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' (aux_lem_17167 (by
      repeat' first | exact ofNat_mem _ _ | assumption | apply add_mem | apply sub_mem |
        apply mul_mem | apply neg_mem | apply pow_mem))) hyx
  have h4 : val (4 : K) = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, hW.aux_sym_2699, one_mul]
  have hΔ := congrArg val (aux_eq_lem_2089 hW (P.xRep 0) (Q.xRep 0))
  rw [Valuation.map_neg, hW.aux_sym_4008, map_mul, h4, one_mul] at hΔ
  exact (lt_irrefl (1 : WithZero (Multiplicative ℤ))) (hΔ ▸ hint)

end AuxNs3019
