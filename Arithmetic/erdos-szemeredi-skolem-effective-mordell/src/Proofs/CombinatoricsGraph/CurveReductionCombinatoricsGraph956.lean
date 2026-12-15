module
public import Proofs.CoreArithmetic.CurveReductionTensorLiouville2
public import Proofs.CoreArithmetic.CurveReductionSumProdEq
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic3982
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart6
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart12

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type}
include hG

theorem WittSubspaceNs516.combinatorics_graph_prop_lem_956 (h : WittSubspaceNs516 ν (G^[i + 80] b) π ρ) (hs : s.CoreArithmeticNs3446 (G^[i] b)) {c : CoreArithmeticNs3926 s φ}
    (hc : c.CoreArithmeticNs3446 (G^[i] b)) {t : CoreArithmeticNs970 s φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (H : (t.schemesCurvesDef_528 ρ).ArtinGaloisNs2492 c) : (t.schemesCurvesDef_528 π).ArtinGaloisNs2492 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.combinatorics_graph_le_lem_30 (by have := c.card_le_lem_534 f; omega)
  have hq : ∀ f, ν.size (t.base.abs_eq_lem_636 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.artin_galois_le_of_nat_deg_lem hG (hG.up ht.base.abs_eq_lem_636 (by omega)) (hε f)
  refine ⟨(h.ideal_prime_eq_zero_lem hG (i := i + 60) (by omega)).core_arithmetic_prop_lem_2292 hG hs ht.base H.base,
    h.core_arithmetic_prop_lem_2064 hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.matrix_linear_le_lem_14 hG) (by rw [map_one]; exact H.prop_fld_1154 f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.tensor_liouville_le_lem_8 hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.prop_fld_794 f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.card_le_lem_534 f)).trans (by rw [mul_one]; exact hc.matrixLinearDef_136)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.artin_galois_le_of_nat_deg_lem hG ht.base.abs_eq_lem_636 hA) (by omega)) ?_
    rw [map_pow]
    exact H.prop_fld_1216 f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (coreArithmeticDef_1262 s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact core_arithmetic_le_lem_6530 hG (i := i + 2) (hG.up hs.model.genus (by omega)) (hG.combinatorics_graph_le_lem_30 (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.deriv_supp_norm_eq_zero_lem f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.log_card_sum_le_lem_2 hG hcard fun l _ => hG.up (ν.tensor_liouville_le_lem_8 hG (hG.up (ht.matrix f l) (by omega))
        (ν.coeff_abs_le_of_finrank_lem hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.coreArithmeticDef_560 a)
        else 0) ≤ G^[i + 5] b :=
      ν.combinatorics_graph_le_lem_2024 hG (ν.tensor_liouville_le_lem_8 hG (ν.tensor_liouville_le_lem_8 hG (hG.up ht.base.U (by omega))
        (ν.artin_galois_le_of_nat_deg_lem hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.convex_measure_le_lem_52 hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [CoreArithmeticNs970.schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, CoreArithmeticNs704.schemesCurvesDef_528, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [CoreArithmeticNs970.schemesCurvesDef_528, CoreArithmeticNs3828.schemesCurvesDef_528, CoreArithmeticNs1012.schemesCurvesDef_528, CoreArithmeticNs704.schemesCurvesDef_528, coeff_map]
    exact hxy

theorem WittSubspaceNs516.combinatorics_graph_prop_lem_370 (h : WittSubspaceNs516 ν (G^[i + 80] b) π ρ) (hs : s.CoreArithmeticNs3446 (G^[i] b)) {c : CoreArithmeticNs2900 s ψ φ}
    (hc : c.CoreArithmeticNs3446 (G^[i] b)) {t : CoreArithmeticNs2456 s ψ φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (H : (t.schemesCurvesDef_528 ρ).ArtinGaloisNs2492 c) : (t.schemesCurvesDef_528 π).ArtinGaloisNs2492 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.tensor_liouville_le_lem_172 hG c f
  have zmodDef_48 : ∀ k, ν.size (t.base.value_2 k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.ideal_prime_eq_zero_lem hG (i := i + 60) (by omega)).core_arithmetic_prop_lem_2292 hG hs ht.base H.base,
    h.core_arithmetic_prop_lem_2064 hG hs ht.base ht.classes H.classes,
    fun f => (h.ideal_prime_eq_zero_lem hG (i := i + 60) (by omega)).core_arithmetic_prop_lem_2294 hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.card_le_lem_534 f)).trans (by
        rw [mul_one]
        exact hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 1) (by norm_num)) (core_arithmetic_le_lem_3288 hG hs.model.genus))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.artin_galois_le_of_nat_deg_lem hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.matrix_linear_prop_of_matrix_det_lem_18 f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.card_le_lem_534 f)).trans (by rw [mul_one]; exact hc.matrixLinearDef_136)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.artin_galois_le_of_nat_deg_lem hG ht.base.abs_eq_lem_636 hA) (by omega)) ?_
    rw [map_pow]
    exact H.prop_fld_1216 f k hk
  · have := H.part f j k hjk
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538, show (t.schemesCurvesDef_528 ρ).base = t.base.schemesCurvesDef_528 ρ from rfl, CoreArithmeticNs1012.core_arithmetic_eq_lem_25474,
      CoreArithmeticNs1012.core_arithmetic_eq_lem_25474] at this
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538, show (t.schemesCurvesDef_528 π).base = t.base.schemesCurvesDef_528 π from rfl, CoreArithmeticNs1012.core_arithmetic_eq_lem_25474,
      CoreArithmeticNs1012.core_arithmetic_eq_lem_25474]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.tensor_liouville_le_lem_8 hG (ν.combinatorics_graph_le_lem_32 hG (zmodDef_48 k) (zmodDef_48 j)) (ν.artin_galois_le_of_nat_deg_lem hG (hG.up (polynomial_rings_eq_of_mvpoly_poly_lem_560 f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.tensor_liouville_le_lem_8 hG (ν.artin_galois_le_of_nat_deg_lem hG (polynomial_rings_eq_of_mvpoly_poly_lem_560 f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.prop_fld_1516 f j k hjk
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538] at this
    rw [CoreArithmeticNs2456.core_arithmetic_lt_lem_538]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.tensor_liouville_le_lem_8 hG (ht.part f j k) (ht.prop_fld_1516 f j k)) (by omega)) (hG.up (polynomial_rings_eq_of_mvpoly_poly_lem_560 f) (by omega)) this

end Arithmetic2.CurveReduction
