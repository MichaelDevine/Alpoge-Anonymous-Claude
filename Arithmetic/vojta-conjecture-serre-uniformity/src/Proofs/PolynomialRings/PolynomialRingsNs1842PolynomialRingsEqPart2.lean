module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
import Proofs.MatrixLinear.DivisorialModelsAbelianHeightsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs686

theorem polynomial_rings_eq_lem_2566 (hPL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem polynomial_rings_eq_lem_2740 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [artin_galois_mem_lem_24 z hb (z.A.pow_mem ha e), polynomial_rings_eq_lem_4206 z (z.A.pow_mem ha e), polynomial_rings_eq_lem_4206 z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end PolynomialRingsNs686

open PolynomialRingsNs686 Arithmetic2.DivisorialModels.PolynomialRingsNs1686 in
theorem polynomial_rings_eq_lem_528 : PolynomialRingsNs1842.PolynomialRingsNs686 := by
  intro hPL a G G' hG h_step_hyp_57816 g s N E P T e r n t b h_step_hyp_51402 h_step_hyp_52242 hs F _ _ z w hz ht
  obtain ⟨-, h_step_hyp_15350, he, h_step_hyp_32408, h_step_hyp_46656, -, -⟩ := id h_step_hyp_52242
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) h_step_hyp_51402.1 h_step_hyp_51402.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, IsFrame (G g) P T u → AlgOfSize (G^[5] g) (P.x ∘ T) (P.matrixDetDef_90 u) :=
    fun u hu => hT.artin_galois_prop_of_card_lem_76 h_step_hyp_51402 h_step_hyp_15350 hu.1
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ u i, IsFrame (G g) P T u → AlgOfSize (G^[6] g) (P.x ∘ T) (b i * P.matrixDetDef_90 u ^ e) := by
    intro u i hu
    have hw : ∀ l, AlgOfSize (G^[5] g) (P.x ∘ T) (![b i, P.matrixDetDef_90 u] l) := by
      intro l
      fin_cases l
      · exact artin_galois_prop_lem_3028 (hT.core_arithmetic_le_lem_262 5 g) (h_step_hyp_46656 i)
      · exact hL u hu
    have h_step_hyp_18768 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.matrixDetDef_90 u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.matrixDetDef_90 u ^ e) =
        aeval ![b i, P.matrixDetDef_90 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, witt_subspace_prop_of_mvpoly_poly_lem_108 _ h_step_hyp_18768 ?_,
      witt_subspace_prop_of_mvpoly_poly_lem_108 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.artin_galois_le_lem_3310 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, IsFrame (G g) P T u ∧ c = b i * P.matrixDetDef_90 u ^ e}
  have hAB : ∀ x ∈ A ∪ B, AlgOfSize s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact artin_galois_prop_lem_3028 (hgs 0 (by norm_num)) (h_step_hyp_32408 j)
    · exact artin_galois_prop_lem_3028 (hgs 6 (by norm_num)) (mvpoly_poly_tot_deg_le_lem_206 u i hu)
  have zmodDef_48 : ∀ O : ValuationSubring P.K, SchemesCurvesSchemeNs O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := h_step_hyp_57816 g P T e r n t b h_step_hyp_51402 h_step_hyp_52242 O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB zmodDef_48 w (by rintro x ⟨j, rfl⟩; exact ht j)
  have h_mvpoly_poly_mem_hyp_4 : b i ∈ z.A := hz.generic _ (artin_galois_prop_lem_3028 (hgs 0 (by norm_num)) (h_step_hyp_46656 i))
  have h_step_hyp_36432 : P.matrixDetDef_90 u ∈ z.A := hz.generic _ (artin_galois_prop_lem_3028 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [polynomial_rings_eq_lem_2740 z h_step_hyp_36432 h_mvpoly_poly_mem_hyp_4, (hnorm _ _).1, polynomial_rings_eq_lem_2566 hPL w] at hc
  have h_step_hyp_28892 : z.val (P.matrixDetDef_90 u) ≠ 0 := by
    intro h0
    have h_lt_hyp_2168 : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.polynomial_rings_ne_zero_lem_4 h_step_hyp_51402.1.1 h_lt_hyp_2168 hz.generic (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_hyp_9938 : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => artin_galois_prop_lem_3028 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, h_step_hyp_9938, h_step_hyp_28892, hc⟩

end Arithmetic2.PolynomialRingsNs1842
