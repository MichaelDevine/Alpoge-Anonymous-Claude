import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.CoreArithmetic.NSubmoduleMem6

set_option autoImplicit false

namespace CoreArithmeticNs1418.G
open MatrixLinearNs2372.N Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.CoreArithmeticNs58

theorem combinatorics_graph_eq_lem_1760 {j R a b : ℕ} (h : Le j R a) : Le j R (a / b) := Le.core_arithmetic_le_lem_78 (Nat.div_le_self _ _) h

def CombinatoricsGraphNs618 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ n R, ContainsSpecialLinear R → n ≤ R → f n ≤ absDef_436 c R

theorem CombinatoricsGraphNs618.abs_le_lem_10 {c : ℕ} {f : ℕ → ℕ} (h : CombinatoricsGraphNs618 c f) (k : ℕ) : CombinatoricsGraphNs618 (k * c) f^[k] := fun n R hR hn => by
  induction k with
  | zero => rw [zero_mul]; exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', add_mul, one_mul, add_comm, ← abs_le_lem_1250]
    exact h _ _ (hR.absDef_436 _) ih

theorem CombinatoricsGraphNs618.up {c : ℕ} {f : ℕ → ℕ} (h : CombinatoricsGraphNs618 c f) {n k R : ℕ} (hR : ContainsSpecialLinear R) (hn : n ≤ E k R) (hc : c ≤ E k R) :
    f n ≤ E (k + 1) R := (h n _ (hR.E k) hn).trans (core_arithmetic_le_lem_1846 hc _)

theorem combinatorics_graph_eq_lem_2440 : CombinatoricsGraphNs618 99 MatrixLinearNs1754.ArtinGaloisStruct12 := fun n R hR hn => by
  have e : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  refine (?_ : Le 99 R _) hR
  rw [MatrixLinearNs1754.ArtinGaloisStruct12, e]
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem combinatorics_graph_eq_lem_3160 : CombinatoricsGraphNs618 (99 * (99 * (99 * 99))) MatrixLinearNs1754.size := by
  rw [MatrixLinearNs1754.size]
  exact ((combinatorics_graph_eq_lem_2440.abs_le_lem_10 99).abs_le_lem_10 99).abs_le_lem_10 99

theorem CombinatoricsGraphNs618.matrix_linear_eq_lem_192 {c : ℕ} {f : ℕ → ℕ} (h : CombinatoricsGraphNs618 c f) : CombinatoricsGraphNs618 (99 + c) (WittSubspaceNs1178.matrix_linear_eq_lem_192 f) := fun n R hR hn => by
  have h1 := h n R hR hn
  have h2 := hn.trans (core_arithmetic_le_lem_5336 c R)
  rw [← abs_le_lem_1250]
  refine (?_ : Le 99 (absDef_436 c R) _) (hR.absDef_436 c)
  rw [WittSubspaceNs1178.matrix_linear_eq_lem_192]
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

variable {R g M n : ℕ}

theorem abs_le_lem_1282 (hR : ContainsSpecialLinear R) (hg : g ≤ R) : 8 * zmodZmodDef g ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
  unfold zmodZmodDef
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)

theorem abs_le_lem_1448 (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hr : zmodZmodDef g ≤ R) (hn : n ≤ R) : abelianHeightsDef_42 g n * abelianHeightsDef_840 g ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
  unfold abelianHeightsDef_42 abelianHeightsDef_840 matrix_linear_exists_lem_1164 IsSumLePred16 abelianHeightsDef_404 IsCoreArithmeticLePred268 coreArithmeticDef_406
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)

theorem abs_le_lem_1976 (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hn : n ≤ R) : matrix_linear_exists_lem_22 g n ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
  unfold matrix_linear_exists_lem_22
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)

theorem abs_le_lem_1306 (hR : ContainsSpecialLinear R) (hg : g ≤ R) : polynomialRingsDef_212 g ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
  unfold polynomialRingsDef_212 combinatoricsGraphDef_658 combinatoricsGraphDef_54 combinatoricsGraphDef_428 combinatoricsGraphDef_442 combinatoricsGraphDef_674
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)

theorem combinatorics_graph_le_lem_38 {k H e C δ : ℕ} (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) (hk : k ≤ R) (hH : H ≤ R) (he : e ≤ R)
    (hC : C ≤ R) (hδ : δ ≤ R) : polynomialRingsDef_208 g M k H e C δ ≤ E 2 R := by
  have h0 : finrankDef_26 g ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
    unfold finrankDef_26
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)
  have h1 : polynomialRingsDef_522 g M (finrankDef_26 g + 2) k C ≤ E 1 R := matrix_linear_prop_of_surj_lem_4 hR (by
    unfold polynomialRingsDef_522 polynomialRingsDef_1200 finrankDef_26
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14)
  have h2 := core_arithmetic_le_lem_5026 1 hk
  have h3 := core_arithmetic_le_lem_5026 1 hH
  have h4 := core_arithmetic_le_lem_5026 1 he
  have h5 := core_arithmetic_le_lem_5026 1 hC
  have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_5026 1 hδ
  refine matrix_linear_eq_lem_192 (k := 1) hR ?_
  unfold polynomialRingsDef_208 polynomialRingsDef_920 polynomialRingsDef_1148 polynomialRingsDef_290
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem combinatorics_graph_le_lem_2180 (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) : rel g M ≤ E 4 R := by
  have k : ∀ {g k H e C δ : ℕ}, Le 99 R g → Le 99 R k → Le 99 R H → Le 99 R e → Le 99 R C → Le 99 R δ →
      polynomialRingsDef_208 g M k H e C δ ≤ E 3 R := fun a b c d e f => abs_le_lem_1444 2 1 R ▸ combinatorics_graph_le_lem_38 (hR.E 1) (matrix_linear_prop_of_surj_lem_4 hR a) (core_arithmetic_le_lem_5026 1 hM)
        (matrix_linear_prop_of_surj_lem_4 hR b) (matrix_linear_prop_of_surj_lem_4 hR c) (matrix_linear_prop_of_surj_lem_4 hR d) (matrix_linear_prop_of_surj_lem_4 hR e) (matrix_linear_prop_of_surj_lem_4 hR f)
  have h1 : polynomialRingsDef_208 g M 1 (2 ^ g) 0 (max 1 (IsLogAbsLePred g M)) 1 ≤ E 3 R := by
    unfold IsLogAbsLePred combinatoricsGraphDef_442
    apply k
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  have h2 : polynomialRingsDef_208 g M (polynomialRingsDef_180 g) (polynomialRingsDef_590 g) (polynomialRingsDef_444 g) (max 1 (IsLogAbsLePred g M)) (M ^ (2 * finrankDef_26 g)) ≤
      E 3 R := by
    unfold IsLogAbsLePred combinatoricsGraphDef_442 polynomialRingsDef_590 polynomialRingsDef_444 polynomialRingsDef_180 finrankDef_26
    apply k
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  have h3 : polynomialRingsDef_208 g M (g + 2) (polynomialRingsDef_658 g) (polynomialRingsDef_820 g) (max 1 (IsLogAbsLePred g M)) (M ^ g) ≤ E 3 R := by
    unfold IsLogAbsLePred combinatoricsGraphDef_442 polynomialRingsDef_658 polynomialRingsDef_820 finrankDef_26
    apply k
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  have h4 : polynomialRingsDef_208 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (IsLogAbsLePred (g + 1) M)) 1 ≤ E 3 R := by
    unfold IsLogAbsLePred combinatoricsGraphDef_442
    apply k
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  have h5 := core_arithmetic_le_lem_5026 3 hM
  refine matrix_linear_eq_lem_192 (k := 3) hR ?_
  unfold rel absDef_278
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

section
open CoreArithmeticNs2522
variable {c : ℕ} {G : ℕ → ℕ}

theorem abs_le_lem_138 (hR : ContainsSpecialLinear R) (hg : g ≤ R) : coreArithmeticDef_1530 g ≤ E 1 R ∧ computableDef_38 g (coreArithmeticDef_1530 g) ≤ E 1 R := by
  refine ⟨matrix_linear_prop_of_surj_lem_4 hR ?_, matrix_linear_prop_of_surj_lem_4 hR ?_⟩
  · unfold coreArithmeticDef_1530
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  · unfold computableDef_38 wittSubspaceDef_174 coreArithmeticDef_1530
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem combinatorics_graph_le_lem_1892 (h : CombinatoricsGraphNs618 c G) (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hc : c ≤ E 1 R) : IsAbsExistsPred4 G g ≤ E 3 R := by
  obtain ⟨h1, h2⟩ := abs_le_lem_138 hR hg
  have h3 := core_arithmetic_le_lem_5026 1 hg
  refine (h.matrix_linear_eq_lem_192.abs_le_lem_10 _).up (k := 2) hR (matrix_linear_eq_lem_192 (k := 1) hR ?_) (matrix_linear_eq_lem_192 (k := 1) hR ?_) <;>
    unfold CoreArithmeticNs2522.size card_eq_lem_300 core_arithmetic_eq_lem_288
  all_goals repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem combinatorics_graph_le_lem_2740 (h : CombinatoricsGraphNs618 c G) (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hc : c ≤ E 1 R) : abelianHeightsDef_408 G g ≤ E 4 R := by
  have h1 := up (k := 3) (abs_le_lem_138 hR hg).1
  have h2 := up (k := 3) (abs_le_lem_138 hR hg).2
  have h3 := core_arithmetic_le_lem_5026 3 hg
  have h4 := combinatorics_graph_le_lem_1892 h hR hg hc
  refine matrix_linear_eq_lem_192 (k := 3) hR ?_
  unfold abelianHeightsDef_408 degree_2
  rw [← IsAbsExistsPred4]
  unfold card_eq_lem_300 core_arithmetic_eq_lem_288
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

theorem combinatorics_graph_le_lem_2542 (h : CombinatoricsGraphNs618 c G) (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    IsSumLtPred16 G g M ≤ E 6 R ∧ sumDef_424 G g ≤ E 6 R := by
  have h0 := combinatorics_graph_le_lem_1892 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (IsAbsExistsPred4 G g), G n ≤ E 5 R := matrix_linear_eq_lem_192 (k := 4) hR (Le.core_arithmetic_prop_lem_8
    (Le.coreArithmeticDef_56 (by rw [Finset.card_range]; exact up h0))
    fun n hn => Le.coreArithmeticDef_56 (h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)))
  have h2 : coreArithmeticDef_714 g M (4 * (g + 1).factorial) ≤ E 5 R := up (j := 1) (matrix_linear_prop_of_surj_lem_4 hR (by
    unfold coreArithmeticDef_714 coreArithmeticDef_998 coreArithmeticDef_2902 coreArithmeticDef_1096 coreArithmeticDef_1726 coreArithmeticDef_640
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14))
  have h3 := up (k := 5) h0
  refine ⟨matrix_linear_eq_lem_192 (k := 5) hR ?_, matrix_linear_eq_lem_192 (k := 5) hR ?_⟩
  · unfold IsSumLtPred16 CombinatoricsGraphNs334.abelianHeightsDef_44 CombinatoricsGraphNs334.abelianHeightsDef_400 CombinatoricsGraphNs334.abelianHeightsDef_52 CombinatoricsGraphNs334.abelianHeightsDef_650
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14
  · unfold sumDef_424
    repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

end

theorem combinatorics_graph_le_lem_30 (hR : ContainsSpecialLinear R) : 99 * (99 * (99 * 99)) ≤ E 1 R :=
  matrix_linear_prop_of_surj_lem_4 hR (Le.mul Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 Le.abelian_heights_le_lem_14)))

theorem abs_le_lem_1646 (hR : ContainsSpecialLinear R) (hg : g ≤ R) (hM : M ≤ R) : absDef_436 3 (g + 8) ≤ E 1 R ∧ M ^ (2 * g) ≤ E 1 R := by
  rw [show absDef_436 3 (g + 8) = 2 ^ 2 ^ 2 ^ (g + 8) from rfl]
  refine ⟨matrix_linear_prop_of_surj_lem_4 hR ?_, matrix_linear_prop_of_surj_lem_4 hR ?_⟩
  all_goals repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178 | apply Le.max | apply Le.core_arithmetic_prop_lem_12 | apply combinatorics_graph_eq_lem_1760) | exact Le.abelian_heights_le_lem_14

end CoreArithmeticNs1418.G
