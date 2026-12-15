import Mathlib
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
import Proofs.ArtinGalois.MatrixLinearNs184FinPlaceLe
import Proofs.ArtinGalois.MatrixLinearNs184ArtinGaloisEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open NumberField

theorem P.core_arithmetic_eq_lem_10318 : AbelianHeightsNs16.PolynomialRingsNs244 := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.linear_recurrence_eq_of_prime_lem w hp hwp h1 hn,
    fun _ _ IsPolyCoeffNatDegLePred6 hwu => P.artin_galois_le_of_fin_place_prime_lem_2 w hp hwp IsPolyCoeffNatDegLePred6 hwu⟩

theorem P.combinatorics_graph_eq_lem_4604 : AbelianHeightsNs16.BinaryPolynomial := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := BinaryPolynomial w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.complex_analytic_eq_lem_520 : AbelianHeightsNs16.MatrixLinearNs1854 := fun _ _ _ w a b c =>
  ⟨by rw [P.artin_galois_eq_of_fin_place_lem_26, max_comm 1 (w a), max_comm 1 (w b)], P.fin_place_le_lem_4 w _ _, P.artin_galois_eq_of_fin_place_lem_16 w _ _,
    P.artin_galois_le_of_fin_place_lem_8 w _ _ _ (P.convex_measure_ne_zero_lem_80 b), fun ha => P.artin_galois_iff_of_fin_place_lem_8 w ha⟩

theorem P.core_arithmetic_eq_lem_5780 : AbelianHeightsNs16.FinPlaceSumStruct4 := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert FinPlaceSumStruct4 D Λ a b c using 0

theorem P.core_arithmetic_eq_lem_1848 : AbelianHeightsNs16.WittSubspaceStruct134 := fun _ _ _ _ _ _ _ _ Λ => WittSubspaceStruct134 Λ

theorem P.core_arithmetic_eq_lem_16940 : AbelianHeightsNs16.WittSubspaceStruct214 := fun _ _ _ _ _ _ S τ x => WittSubspaceStruct214 S τ x

end MatrixLinearNs184
