import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.ArtinGaloisNs3056FinrankExistsPrime
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.MatrixLinearNs1124ConvexMeasureIff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
open PureShimura PureShimura.L Matrix PolynomialRingsNs274 IntermediateField Module
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F G : Sc} {R n m : ℕ} {D H : PolynomialRingsNs280}

theorem artin_galois_eq_lem_978 : IsPrimeExistsPred156 := fun _ _ U ⟨_, f, _, ⟨_, _, p, _⟩, r, l, hr, matrix_linear_le_lem_238, prod_mem_of_submodule_lem_12⟩ =>
  have := Fact.mk hr
  ⟨r, l, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, MatrixLinearNs1124.matrix_linear_mem_of_mvpoly_poly_lem_134 (MatrixLinearNs1124.core_arithmetic_eq_lem_5738 hy) f p r prod_mem_of_submodule_lem_12⟩⟩
open MvPolynomial in
theorem coreArithmeticDef_32 (g : PolynomialRingsNs712 F) (un : IsTendstoEventuallyPred2 F) (b : ContainsSpecialLinear R) {T : ℕ} (l : m + 1 ≤ R) (t : T ≤ R) {z : ℂ} (h : z ∈ Top.ArtinGaloisNs3056.CoreArithmeticNs38 m T) : PolynomialRingsNs410 (F (F R)) z := by
  obtain ⟨c, h⟩ := Set.mem_iUnion.1 h
  have u : ∀ k, Fintype.card Unit ≤ tensorPower^[k] R := fun k => (polynomial_rings_eq_lem_4406 (k := 1) b).trans (polynomial_rings_le_lem_384 k R)
  have v : ∀ k, 2 ≤ tensorPower^[k] R := fun k => (polynomial_rings_eq_lem_4406 b).trans (polynomial_rings_le_lem_384 k R)
  have i : ∀ {a : ℤ}, a.natAbs ≤ R → PolynomialRingsNs8 R (C (a : ℂ) : MvPolynomial Unit ℂ) := fun p =>
    mvpoly_poly_le_lem_318 (polynomial_rings_le_of_abs_lem_8 (by rw [Int.abs_eq_natAbs]; exact_mod_cast p) (polynomial_rings_eq_lem_4406 b))
  have p := mvpoly_poly_card_le_lem_42 (s := Finset.univ) (((Finset.card_fin _).trans_le l).trans (polynomial_rings_le_lem_384 20 R)) fun (x : Fin (m + 1)) _ =>
    polynomial_rings_eq_lem_1784 (u 12) (polynomial_rings_eq_lem_1320 (i (a := (c x : ℕ)) ((c x).2.le.trans t)) (polynomial_rings_le_lem_384 12 R)) (card_prod_mem_lem_46 (s := Finset.univ.erase x) (u 4)
      (Finset.card_erase_le.trans (((Finset.card_fin _).trans_le l).trans (polynomial_rings_le_lem_384 4 R))) fun j _ =>
        mvpoly_poly_card_le_lem_42 (s := Finset.univ) (f := ![X (), C ((-(j : ℕ) : ℤ) : ℂ)]) (v 0) fun a _ => by
          fin_cases a
          exacts [mvpoly_poly_eq_lem_2430 (polynomial_rings_eq_lem_4406 b) (), i (by have := j.2; omega)]) (v 12)
  generalize e : (∑ x : Fin (m + 1), _ : MvPolynomial Unit ℂ) = P at p
  replace e : ∀ y, eval y P = Polynomial.aeval (y ()) (Top.ArtinGaloisNs3056.G fun i => c i) := fun y => by simp [← e, Top.ArtinGaloisNs3056.nat_deg_sum_prod_le_lem, sub_eq_add_neg]
  exact (un _ Unit (abs_lt_lem_418 g b) (polynomial_rings_eq_lem_4406 (k := 1) (abs_lt_lem_418 g b))).1 {P} (fun _ => z) (fun _ q => q ▸ polynomial_rings_eq_lem_1320 p (artin_galois_le_lem_2222 g b (k := 24)))
    ((((Top.ArtinGaloisNs3056.G fun i => c i).rootSet_finite ℂ).countable.preimage_of_injOn (f := fun y : Unit → ℂ => y ())
      fun _ _ _ _ t => _root_.funext fun _ => t).mono
      fun y q => show y () ∈ _ from (Polynomial.mem_rootSet_of_ne (Polynomial.mem_rootSet.1 h).1).2 ((e y).symm.trans (q P rfl))) (fun _ q => q ▸ (e _).trans (Polynomial.mem_rootSet.1 h).2) ()
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (h : ArtinGaloisNs3068 F G) (un : IsTendstoEventuallyPred2 F) : IsFinrankExistsPred134 G := fun R s n b l c => by
  have k : s.sup (fun E => finrank ℚ E) ≤ A 1 R := Finset.sup_le fun E m => by
    have e : adjoin ℚ {z ∈ E | PolynomialRingsNs410 R z} = E := le_antisymm (adjoin_le_iff.2 fun _ a => a.1) (c E m).2
    obtain ⟨-, -, _, -, -, -, -, q⟩ := K.CoreArithmeticNs186.polynomialRingsDef_528 R {z ∈ E | PolynomialRingsNs410 R z} b fun _ a => a.2
    rw [e] at q
    have := (c E m).1.1
    exact (@q {}).1
  obtain ⟨r, p, r1, r2⟩ := Nat.exists_prime_lt_and_le_two_mul (n * n + n * s.sup (fun E => finrank ℚ E) + 4) (by omega)
  have polynomial_rings_not_lem_24 : n * n ≤ A 2 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsIdealAbsExistsPred l) (ArtinGaloisNs2270.IsIdealAbsExistsPred l)
  replace r2 : r ≤ A 5 R := r2.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) (ArtinGaloisNs2270.ad b (ArtinGaloisNs2270.ad b polynomial_rings_not_lem_24 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsIdealAbsExistsPred l) k)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide))))
  replace polynomial_rings_not_lem_24 := ArtinGaloisNs2270.ad b polynomial_rings_not_lem_24 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide : 1 ≤ _))
  obtain ⟨E, e, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := Top.ArtinGaloisNs3056.finrank_exists_of_prime_lem s n (fun E m => (c E m).1) r1.le p
  refine ⟨r, (ArtinGaloisNs2270.up r2).trans (h.artin_galois_le_lem_2288 R), E, p, a1, a2, e.le.trans (adjoin_le_iff.2 fun z q => ?_), a3, polynomial_rings_le_lem_1128⟩
  have matrix_linear_mem_lem_1776 : z ∈ E := e.ge (subset_adjoin _ _ q)
  rcases q with (q | q) | q
  · exact subset_adjoin _ _ ⟨matrix_linear_mem_lem_1776, polynomial_rings_le_lem_1476 (coreArithmeticDef_32 h.1 un (abs_lt_lem_418 h.1 b) (polynomial_rings_not_lem_24.trans (artin_galois_le_lem_1810 h.1 R)) ((ArtinGaloisNs2270.tensorPower b r2 (ArtinGaloisNs2270.up polynomial_rings_not_lem_24)).trans (artin_galois_le_lem_1810 h.1 R)) q) (h.mvpoly_poly_tot_deg_ne_zero_lem R 3)⟩
  · refine subset_adjoin _ _ ⟨matrix_linear_mem_lem_1776, polynomial_rings_le_lem_1476 (R := 4 * r) ⟨Polynomial.X ^ (4 * r) - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1,
      Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, by simpa using (Polynomial.mem_rootSet.1 q).2⟩
      ((ArtinGaloisNs2270.up (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) r2)).trans (h.artin_galois_le_lem_2288 R))⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]
    split_ifs <;> omega
  · obtain ⟨E', q⟩ := Set.mem_iUnion.1 q
    exact adjoin.mono ℚ {z ∈ E'.1 | PolynomialRingsNs410 R z} {z ∈ E | PolynomialRingsNs410 (G R) z} (fun _ a => ⟨(polynomial_rings_le_lem_1128 _ E'.2).1 a.1, polynomial_rings_le_lem_1476 a.2 (h.mvpoly_poly_tot_deg_ne_zero_lem R 0)⟩) ((c _ E'.2).2 q)

end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
