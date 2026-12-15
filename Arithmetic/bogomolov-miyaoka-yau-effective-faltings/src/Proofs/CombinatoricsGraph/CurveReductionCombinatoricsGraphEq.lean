module
public import Proofs.CombinatoricsGraph.CurveReductionPointCoreArithmeticLe
public import Proofs.PolynomialRings.CurveReductionRelationsWittSubspaceNs516
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsLePart2

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {σ : WittSubspaceNs8}

private theorem combinatorics_graph_eq_lem_1664 {S : Type} [CommRing S] (f : R →+* S) (x : σ.AbsVariant6 → R) (t : σ.CoreArithmeticStepNs2) :
    WittSubspaceNs8.coreArithmeticDef_2572 (fun l => f (x l)) t %ₘ WittSubspaceNs8.mvpolyPolyDef_326 (fun l => f (x l)) =
      (WittSubspaceNs8.coreArithmeticDef_2572 x t %ₘ WittSubspaceNs8.mvpolyPolyDef_326 x).map (mapRingHom f) := by
  simp only [WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.mvpolyPolyDef_326]
  rw [WittSubspaceNs8.polynomial_rings_eq_lem_3174, WittSubspaceNs8.polynomial_rings_eq_lem_166, map_modByMonic _ (WittSubspaceNs8.nat_deg_eq_lem_10 x _)]

include hG

theorem WittSubspaceNs516.artin_galois_prop_lem_8 (h : WittSubspaceNs516 ν (G^[i + 30] b) π ρ) (hσ : σ.CoreArithmeticNs3446 (G^[i] b)) {x : σ.AbsVariant6 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.CoreArithmeticStepNs2}
    {L : α → CoreArithmeticStruct2 d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : WittSubspaceNs8.PolynomialRingsNs88 (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    WittSubspaceNs8.PolynomialRingsNs88 (fun l => π (x l)) e fun a q => π (L a q) := by
  have core_arithmetic_eq_lem_15176 : ∀ a, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x (e a) %ₘ WittSubspaceNs8.mvpolyPolyDef_326 x) ≤ G^[i + 18] b := fun a =>
    ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (hσ.core_arithmetic_le_lem_1674 hG hx _ _) (hσ.core_arithmetic_le_lem_858 hG hx _)
  have H' := (h.ideal_prime_eq_zero_lem hG (i := i + 18 + 6) (by omega)).polynomial_rings_eq_lem_80 hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) core_arithmetic_eq_lem_15176 (by simpa only [WittSubspaceNs8.PolynomialRingsNs88, combinatorics_graph_eq_lem_1664] using H)
  simpa only [WittSubspaceNs8.PolynomialRingsNs88, combinatorics_graph_eq_lem_1664] using H'

theorem WittSubspaceNs516.artin_galois_eq_lem_34 (h : WittSubspaceNs516 ν (G^[i + 40] b) π ρ) (hσ : σ.CoreArithmeticNs3446 (G^[i] b)) {β : CoreArithmeticNs2576 σ}
    (hβ : β.CoreArithmeticNs3446 (G^[i] b)) {x : σ.AbsVariant6 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.CoeffAbsVariant → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : CoreArithmeticNs2576.MatrixLinearNs118 (fun l => ρ (y l)) fun l => ρ (x l)) :
    CoreArithmeticNs2576.MatrixLinearNs118 (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := WittSubspaceNs8.nat_deg_eq_lem_10 x σ.polynomial_rings_eq_lem_6236
  have hP : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.mvpolyPolyDef_326 x) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_858 hG hx _
  have hN : ∀ t, ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x t) ≤ G^[i + 10] b := hσ.core_arithmetic_le_lem_1674 hG hx _
  have hp := hβ.combinatorics_graph_le_lem_2860 hG hy
  have hF : ∀ k, ν.CombinatoricsGraphNs350.size (C (CoreArithmeticNs2576.coeffSumDef_10 y - C (CoreArithmeticNs2576.coreArithmeticDef_1636 y k))) ≤ G^[i + 6] b :=
    fun k => ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_32 hG hp (ν.core_arithmetic_le_lem_4586 hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.coreArithmeticDef_362 * β.d ≤ G^[i + 4] b := hG.tensor_liouville_le_lem_8 (hσ.core_arithmetic_le_lem_2126 hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l artin_galois_exists_lem_838 => ?_⟩
  · have hE : ν.CombinatoricsGraphNs350.size ((∏ k, C (CoreArithmeticNs2576.coeffSumDef_10 y - C (CoreArithmeticNs2576.coreArithmeticDef_1636 y k))) *
        WittSubspaceNs8.coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.m - WittSubspaceNs8.coreArithmeticDef_2572 x β.eta *
        (C (derivative (CoreArithmeticNs2576.coeffSumDef_10 y)) * derivative (WittSubspaceNs8.mvpolyPolyDef_326 x) ^ σ.coreArithmeticDef_362)) ≤
        G^[i + 18] b := by
      refine ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (ν.CombinatoricsGraphNs350.prod_le_lem hG hr fun k _ => hF k) (by omega))
        (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG
        (hG.up (hN _) (by omega)) (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.deriv_coeff_eq_lem_20 hG hp)) (by omega))
        (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG hP) (hG.up (hσ.core_arithmetic_le_lem_2126 hG) (by omega)))))
    have hd := (h.ideal_prime_eq_zero_lem hG (i := i + 18 + 10) (by omega)).polynomial_rings_dvd_lem_2 hG hm (hG.up hP (by omega)) hE
      (by simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.CombinatoricsGraphNs350.size (C (CoreArithmeticNs2576.coeffSumDef_10 y - C (CoreArithmeticNs2576.coreArithmeticDef_1636 y k)) *
        WittSubspaceNs8.coreArithmeticDef_2572 x (β.bot k e) - WittSubspaceNs8.coreArithmeticDef_2572 x (β.top k e) * WittSubspaceNs8.coreArithmeticDef_2572 x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega)) (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hG.up he (by omega))))
    have hd := (h.ideal_prime_eq_zero_lem hG (i := i + 13 + 10) (by omega)).polynomial_rings_dvd_lem_2 hG hm (hG.up hP (by omega)) hE
      (by simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.coreArithmeticDef_362 * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.CombinatoricsGraphNs350.size (WittSubspaceNs8.coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0) ^ β.M -
        (C (CoreArithmeticNs2576.coeffSumDef_10 y - C (CoreArithmeticNs2576.coreArithmeticDef_1636 y k)) * WittSubspaceNs8.coreArithmeticDef_2572 x (β.val_fld_4172 k) +
          ∑ e, WittSubspaceNs8.coreArithmeticDef_2572 x (β.val_fld_888 k e) * (WittSubspaceNs8.coreArithmeticDef_2572 x (β.top k e) * WittSubspaceNs8.coreArithmeticDef_2572 x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.CombinatoricsGraphNs350.combinatorics_graph_le_lem_32 hG (hG.up (ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hN _) (hG.up hβ.artin_galois_eq_lem_1140 (by omega))) (by omega))
        (ν.CombinatoricsGraphNs350.log_le_lem_14 hG (hG.up (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.CombinatoricsGraphNs350.log_card_sum_le_lem_2 hG hc fun e _ => ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hG.up (hN _) (by omega))
          (ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (hN _) (hN _))))
    have hd := (h.ideal_prime_eq_zero_lem hG (i := i + 15 + 10) (by omega)).polynomial_rings_dvd_lem_2 hG hm (hG.up hP (by omega)) hE
      (by simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [WittSubspaceNs8.mvpolyPolyDef_326, WittSubspaceNs8.coreArithmeticDef_2572, WittSubspaceNs8.polynomial_rings_eq_lem_166, WittSubspaceNs8.polynomial_rings_eq_lem_3174,
        CoreArithmeticNs2576.polynomial_rings_eq_lem_6918, CoreArithmeticNs2576.coreArithmeticDef_1636, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.tensor_liouville_le_lem_8 hG (ν.combinatorics_graph_le_lem_32 hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.ideal_prime_eq_zero_lem hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.matrix_linear_le_lem_14 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l artin_galois_exists_lem_838)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end Arithmetic2.CurveReduction
