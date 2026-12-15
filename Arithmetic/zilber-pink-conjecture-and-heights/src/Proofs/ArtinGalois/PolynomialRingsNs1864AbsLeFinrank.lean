import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.SchemesCurves.PolynomialRingsNs1864MvpolyPolyTot
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ArtinGalois.PureShimuraBoundsAbs436

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1864
open MvPolynomial ArtinGaloisNs2270 K K.MatrixLinearNs2644
open PolynomialRingsNs274 (polynomial_rings_le_lem_1476 card_sum_prod_le_lem_10 prod_le_of_card_lem_2 card_sum_le_lem_134)
open scoped Classical
variable {R : ℕ} (b : ContainsSpecialLinear R)
include b
theorem abs_le_of_finrank_lem_2 {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : PolynomialRingsNs410 R p.gen) {a : E} (h : PolynomialRingsNs410 R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have polynomial_rings_eq_lem_1446 : ∀ j, PolynomialRingsNs274.tensorPower^[4] (A j R) ≤ A (j + 1) R := fun j => (PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)).trans_eq core_arithmetic_eq_lem_4466.symm
  have a1 := prod_le_of_card_lem_2 (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : PolynomialRingsNs410 (A 2 R) (a * p.basis i) := polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (polynomial_rings_le_lem_1476 h (IsIdealAbsExistsPred le_rfl)) (polynomial_rings_le_lem_1476 a1 (polynomial_rings_eq_lem_1446 0)) (IsAbelianHeightsLePred24 b (by norm_num))) (polynomial_rings_eq_lem_1446 1)
  have a3 : PolynomialRingsNs410 (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    polynomial_rings_le_lem_1476 (card_sum_prod_le_lem_10 (IsIdealAbsExistsPred ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => coeff_ne_zero_lem_18 ι.toRingHom a2) (polynomial_rings_eq_lem_1446 2)
  obtain ⟨u, v⟩ := (norm_le_lem_130 _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (core_arithmetic_le_lem_90 b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b le_rfl)) (up le_rfl))))
theorem gen (id : CardStruct106) (fl : IsPolyDiscrFinrankExistsPred2) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : IsArtinGaloisEqPred1512 R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | MatrixLinearNs466 (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (PolynomialRingsNs274.matrix_linear_prop_lem_2128 q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (IsConvexMeasureExistsPred2 s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, IsIntegralExistsPred, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -, polynomialRingsDef_754⟩ := fl _ {z | PolynomialRingsNs410 (A 9 R) z} (matrix_linear_mem_of_mvpoly_poly_lem_134 b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => matrix_linear_mem_lem_616.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← matrix_linear_mem_lem_616] at polynomialRingsDef_754
  let p := IntermediateField.adjoin.powerBasis (matrix_linear_ne_zero_lem_38.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y core_arithmetic_le_lem_1694 y2 using fun i a => abs_le_of_finrank_lem_2 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 b)) p polynomialRingsDef_754.1 (polynomial_rings_eq_of_coeff_lem_18 (algebraMap _ ℂ) matrix_linear_mem_lem_1776) (a := ⟨_, m a⟩)
    (polynomial_rings_eq_of_coeff_lem_18 (algebraMap _ ℂ) (polynomial_rings_le_lem_1476 (g2.2 a) (IsIdealAbsExistsPred le_rfl))) i
  have sumDef_200 : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := mvpoly_poly_tot_deg_le_lem_20 s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (sumDef_200 i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [sumDef_200, show A 15 R = A 5 (A 1 (A 9 R)) by rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860]]
  exact core_arithmetic_le_lem_1694 i a

end PureShimuraBounds.PolynomialRingsNs1864
