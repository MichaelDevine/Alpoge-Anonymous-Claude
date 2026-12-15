module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7
public import Proofs.PolynomialRings.CurveReductionRelationsWittSubspaceNs516
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart5
import all Proofs.CoreArithmetic.CurveReductionPolyEq250

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

private theorem sum_prod_eq_lem_24 {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : ArtinGaloisNs1328 κ R} (hm : 0 < m) (h_eq_hyp_4060 : L.G.Monic) (h_step_hyp_25770 : CoreArithmeticNs3424 m L.π) (t : CoreArithmeticNs704 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.schemesCurvesDef_528 f).τ γ * (L.schemesCurvesDef_528 f).D ^ (∑ c, (L.schemesCurvesDef_528 f).wt c * γ c) ∧
    ((IsArtinGaloisLtPred10 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (IsArtinGaloisLtPred10 n m (L.schemesCurvesDef_528 f).G (L.schemesCurvesDef_528 f).π (∏ c, (L.schemesCurvesDef_528 f).num c ^ (γ c : ℕ))).comp
        (C (L.schemesCurvesDef_528 f).ρ * X + C (L.schemesCurvesDef_528 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, CoreArithmeticNs704.schemesCurvesDef_528, ArtinGaloisNs1328.schemesCurvesDef_528], ?_⟩
  have hP : (∏ c, (L.schemesCurvesDef_528 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, ArtinGaloisNs1328.schemesCurvesDef_528]
  rw [hP, show (L.schemesCurvesDef_528 f).G = L.G.map (mapRingHom f) from rfl, show (L.schemesCurvesDef_528 f).π = L.π.map f from rfl,
    artin_galois_eq_lem_7910 f hm h_eq_hyp_4060 h_step_hyp_25770, Polynomial.map_comp]
  simp [ArtinGaloisNs1328.schemesCurvesDef_528]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
include hG

theorem WittSubspaceNs516.core_arithmetic_prop_of_card_lem_18 (h : WittSubspaceNs516 ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : ArtinGaloisNs1328 κ R} (hL : L.CoreArithmeticNs3446 ν (G^[i] b)) (h_eq_hyp_4060 : L.G.Monic) (h_step_hyp_25770 : CoreArithmeticNs3424 m L.π)
    {t : CoreArithmeticNs704 κ N R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (H : (t.schemesCurvesDef_528 ρ).CoreArithmeticNs294 (L.schemesCurvesDef_528 ρ) n m) :
    (t.schemesCurvesDef_528 π).CoreArithmeticNs294 (L.schemesCurvesDef_528 π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.tensor_liouville_le_lem_8 hn hm
  have hcp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size L.mvpolyPolyDef_630 ≤ G^[i + 2] b := hL.core_arithmetic_le_lem_1396 hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.card_le_lem_1088 hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.ideal_prime_eq_zero_lem hG (i := i + 3) (by omega)).witt_subspace_eq_of_mvpoly_poly_lem hG (i := i + 2)).polynomial_rings_prop_lem_1958 hG (ht.eqn c) (H.monic c)
  · have hE : ν.CombinatoricsGraphNs350.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.mvpolyPolyDef_630) *
        L.num c ^ j * C (L.D.comp L.mvpolyPolyDef_630) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.CombinatoricsGraphNs350.log_card_sum_le_lem_2 hG (i := i + 9) (hG.card_le_lem_16 (hG.up (hG.combinatorics_graph_le_lem_26 hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.CombinatoricsGraphNs350.size (C (((t.χ c).coeff j).comp L.mvpolyPolyDef_630)) ≤ G^[i + 6] b :=
        ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.sum_eq_lem_1878 hG (hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.CombinatoricsGraphNs350.size (L.num c ^ j) ≤ G^[i + 2] b := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.CombinatoricsGraphNs350.size (C (L.D.comp L.mvpolyPolyDef_630)) ≤ G^[i + 6] b :=
        ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_lem_4586 hG (ν.sum_eq_lem_1878 hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.tensor_liouville_le_lem_8 (hG.up (hL.weight c) (by omega)) (hG.combinatorics_graph_le_lem_32 hnm)) (by omega)
      have h4 := ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG h3 hw
      have h5 := ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.CombinatoricsGraphNs350.tensor_liouville_le_lem_8 hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← coeff_sum_mem_lem_94] at hd
    rw [← coeff_sum_mem_lem_94]
    exact (h.ideal_prime_eq_zero_lem hG (i := i + 20) (by omega)).polynomial_rings_dvd_lem_2 hG (i := i + 10) h_eq_hyp_4060 (hG.up hL.mvpolyPolyDef_636 (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := sum_prod_eq_lem_24 (n := n) hm₀ h_eq_hyp_4060 h_step_hyp_25770 t ρ γ
    obtain ⟨h3, h4⟩ := sum_prod_eq_lem_24 (n := n) hm₀ h_eq_hyp_4060 h_step_hyp_25770 t π γ
    rw [← h3, ← h4]
    refine (h.ideal_prime_eq_zero_lem hG (i := i + 34) (by omega)).polynomial_rings_eq_lem_2114 hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.log_card_sum_le_lem_2 (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.tensor_liouville_le_lem_8 (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.CombinatoricsGraphNs350.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.CombinatoricsGraphNs350.prod_le_lem hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.CombinatoricsGraphNs350.artin_galois_le_of_nat_deg_lem hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.combinatorics_graph_le_lem_1268 hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.mvpolyPolyDef_636 (by omega)) (hG.up hL.poly (by omega)) hP
      have matrixLinearDef_1242 : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.witt_subspace_eq_of_mvpoly_poly_lem.log_le_lem_14 hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG (ν.core_arithmetic_le_lem_4586 hG (hG.up hL.radius (by omega))) (ν.core_arithmetic_le_lem_4300 hG (i := i)))
          (ν.core_arithmetic_le_lem_4586 hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.sum_eq_lem_1878 hG hT matrixLinearDef_1242

theorem WittSubspaceNs516.core_arithmetic_prop_lem_2064 (h : WittSubspaceNs516 ν (G^[i + 80] b) π ρ) {s : ArtinGaloisNs502} (hs : s.CoreArithmeticNs3446 (G^[i] b)) {φ : Type}
    {c : CoreArithmeticStruct222 s φ} {u : CoreArithmeticNs1012 s R} (hu : u.CoreArithmeticNs3446 ν (G^[i] b)) {t : CoreArithmeticNs3828 s φ R}
    (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (H : (t.schemesCurvesDef_528 ρ).ArtinGaloisNs2492 c (u.schemesCurvesDef_528 ρ)) :
    (t.schemesCurvesDef_528 π).ArtinGaloisNs2492 c (u.schemesCurvesDef_528 π) := by
  intro f η hη
  have hH := H f η hη
  have mvpoly_poly_supp_mem_lem_114 : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).schemesCurvesDef_528 ρ).CoreArithmeticNs294 ((u.schemesCurvesDef_528 ρ).matrixDef_10 (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).schemesCurvesDef_528 π).CoreArithmeticNs294 ((u.schemesCurvesDef_528 π).matrixDef_10 (fun c => π (t.scale f c)) η) _ _
  rw [CoreArithmeticNs1012.core_arithmetic_eq_lem_20816] at hH ⊢
  exact (h.ideal_prime_eq_zero_lem hG (i := i + 80) le_rfl).core_arithmetic_prop_of_card_lem_18 hG (i := i + 30)
    (hG.up (card_le_lem_760 hG hs.model.genus) (by omega)) (hG.up (hs.deg_le_lem_70 hG) (by omega))
    (hG.up (hs.model.core_arithmetic_le_lem_2126 hG) (by omega)) (hG.up (hs.deg_abs_le_lem_2 hG η) (by omega)) (s.abs_lt_lem_340 η)
    ((hu.matrixDef_10 hG hs mvpoly_poly_supp_mem_lem_114 η).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)) (u.abs_eq_lem_1458 _).coeff_le_lem_2
    (u.abs_exists_lem_352 η) ((ht.table f η).mono (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)) hH

end Arithmetic2.CurveReduction
