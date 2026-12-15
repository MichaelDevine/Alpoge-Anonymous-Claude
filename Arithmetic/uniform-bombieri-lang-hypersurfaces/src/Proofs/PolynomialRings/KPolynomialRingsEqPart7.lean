import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.PolynomialRings.PolynomialRingsNs2020PolynomialRingsEq
set_option autoImplicit false
open MvPolynomial PolynomialRingsNs ArtinGaloisNs2964
noncomputable section

namespace MatrixLinearNs2212.K
namespace PolynomialRingsNs2020
variable {g : ℕ} {c : ArtinGaloisStruct462}
theorem polynomial_rings_eq_lem_4800 (h : PureShimuraBounds.PolynomialRingsNs410 g c) : MatrixLinearNs1586 (g + 2) c :=
  CombinatoricsGraphNs568.card_abs_exists_lem_6 (h.imp fun _ a => ⟨a.1, a.2.1, fun i => by have := a.2.2.1 i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, a.2.2.2⟩)
theorem polynomial_rings_eq_of_coeff_lem_18 (h : MatrixLinearNs1586 g c) : PureShimuraBounds.PolynomialRingsNs410 (U 1 g) c := by
  obtain ⟨p, a, b, l, e⟩ := CombinatoricsGraphNs568.nat_deg_ne_zero_lem_6.1 h
  have u : 2 ^ g ≤ U 1 g := ((PureShimuraBounds.PolynomialRingsNs1080.polynomial_rings_le_lem_2 le_rfl).trans (ack_le_ack (by omega) le_rfl : ack 4 g ≤ ack 6 g)).trans (core_arithmetic_le_lem_3202 (k := 1) (core_arithmetic_le_lem_32 g).ge)
  refine ⟨p, a, b.trans (core_arithmetic_le_lem_1462 1 g), fun i => ?_, e⟩
  have : (p.coeff i).natAbs ≤ CombinatoricsGraphNs568.sum_le_lem_8 p := by
    by_cases m : i ∈ p.support
    · exact Finset.single_le_sum (f := fun i => (p.coeff i).natAbs) (fun _ _ => Nat.zero_le _) m
    · simp [Polynomial.notMem_support_iff.1 m]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans (l.trans u)
theorem IsMvpolyPolyCardExistsPred10 (g : ℕ) : ack 4 (g + 18) + 2 ≤ U 2 g := by
  have := ack_strictMono_right 4 (show g + 18 < g + 19 by omega)
  have := ack_strictMono_right 4 (show g + 19 < g + 20 by omega)
  have : ack 4 (g + 20) ≤ U 2 g := (ack_le_ack (by omega) (le_trans (by omega) (core_arithmetic_le_lem_4548 0 g)) : ack 4 (g + 20) ≤ ack 6 (U 1 g)).trans
    (core_arithmetic_le_lem_3202 (k := 1) (c := 1) le_rfl)
  omega
end PolynomialRingsNs2020
open PolynomialRingsNs2020
theorem polynomial_rings_eq_lem_2952 : PolynomialRingsNs2020 := fun K σ _ _ _ _ _ g _ _ => by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  have b := core_arithmetic_le_lem_4548 0 g
  have u : U 1 (g + 1) ≤ U 2 g := MatrixLinearNs192 (b := 0 + 1) (by omega)
  refine ⟨PureShimuraBounds.PolynomialRingsNs1080.artin_galois_le_lem_1664 (T := artinGaloisDef_1038 K) (fun _ => PureShimuraBounds.PolynomialRingsNs1080.core_arithmetic_eq_lem_17026) fun _ _ => PureShimuraBounds.PolynomialRingsNs1080.core_arithmetic_le_lem_2446,
    PureShimuraBounds.PolynomialRingsNs1080.artin_galois_le_lem_1664 (T := IsValNePred4 K) (fun w : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds.MatrixLinearNs1510.matrix_linear_iff_lem_120 (v := w.1.valuation))
      fun w w' : {O : ValuationSubring K // O ≠ ⊤} => PureShimuraBounds.MatrixLinearNs1510.matrix_linear_prop_of_matrix_lem (PureShimuraBounds.MatrixLinearNs1510.mvpoly_poly_eq_lem_1152 w.2) (PureShimuraBounds.MatrixLinearNs1510.mvpoly_poly_eq_lem_1152 w'.2),
    fun _ => PureShimuraBounds.PolynomialRingsNs1080.polynomial_rings_le_lem_1462 (T := artinGaloisDef_1038 K) (fun _ => PureShimuraBounds.PolynomialRingsNs1080.core_arithmetic_eq_lem_17026) (fun _ _ => PureShimuraBounds.PolynomialRingsNs1080.core_arithmetic_le_lem_2446) fun _ => polynomial_rings_eq_lem_5234, fun c h => ?_,
    fun c h => coeff_ne_zero_lem_18.2 (polynomial_rings_eq_of_coeff_lem_18 h), fun S => ⟨fun h _ z _ z' e => h z z' fun P p => ?_, fun h z z' e => h () z () z' fun P Q p q => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := matrix_linear_exists_of_poly_lem (k := ArtinGaloisStruct462) h
    exact ⟨c, polynomial_rings_eq_lem_4800 (coeff_ne_zero_lem_18.1 h), rfl⟩
  · have t : ∀ P : MvPolynomial σ ArtinGaloisStruct462, PolynomialRingsNs8 (g + 1) P → PureShimuraBounds.PolynomialRingsNs8 (U 2 g) (map (algebraMap ArtinGaloisStruct462 K) (rename (co K σ).symm P)) := fun P p =>
      have p := p.core_arithmetic_eq_lem_22754 (by omega) (co K σ).symm.injective
      supp_coeff_iff_of_mvpoly_poly_lem_6.2 ⟨p.1.trans ((core_arithmetic_le_lem_1462 1 _).trans u), fun m => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 (polynomial_rings_eq_of_coeff_lem_18 (p.2 m)) u⟩
    have : PureShimuraBounds.ev z _ = PureShimuraBounds.ev z _ ↔ PureShimuraBounds.ev z' _ = PureShimuraBounds.ev z' _ := e _ _ (t P (p.mono g.le_succ)) (t 0 (mvpoly_poly_le_lem_204 (by omega)))
    rw [witt_subspace_eq_lem_746, witt_subspace_eq_lem_746, witt_subspace_eq_lem_746, witt_subspace_eq_lem_746] at this
    simpa [rename_rename] using this
  · have s := mvpoly_poly_le_lem_288 p q
    obtain ⟨D, d⟩ := finrank_exists_of_card_abs_lem (k := ArtinGaloisStruct462) s
    rw [← d, supp_coeff_iff_of_mvpoly_poly_lem_6] at s
    have := IsMvpolyPolyCardExistsPred10 g
    have := e _ (PolynomialRingsNs8.core_arithmetic_eq_lem_22754 (P := D) ⟨s.1.trans (by omega), fun m => (polynomial_rings_eq_lem_4800 (s.2 m)).mono this⟩ (by omega) (co K σ).injective)
    rw [← witt_subspace_eq_lem_746, ← witt_subspace_eq_lem_746, d, PureShimuraBounds.ev, PureShimuraBounds.ev, map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
    exact this
end MatrixLinearNs2212.K
