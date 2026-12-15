import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.CoreArithmetic.MatrixLinearNs1124DetProdExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
open PureShimura PureShimura.L Matrix PolynomialRingsNs274 IntermediateField Module
open PureShimura.Top.U hiding CoreArithmeticNs3798
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {F G : Sc} {R n m : ℕ} {D H : PolynomialRingsNs280}

theorem matrix_linear_eq_lem_120 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem cont_eq_zero_lem (li : SumStruct4 F) (b : ContainsSpecialLinear R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : CoreArithmeticNs3798 R M) {x}
    (t : LinearRecurrenceNs128 R (M *ᵥ x)) : LinearRecurrenceNs128 (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => coeff_ne_zero_lem_18 (Rat.castHom ℂ) (t j)).2 x (matrix_linear_eq_lem_120 (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((matrix_linear_eq_lem_120 (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem artin_galois_eq_lem_10506 (g : PolynomialRingsNs712 F) {L : MatrixMatrixSumStruct n} (s : PolynomialRingsNs1906 R L) : CoreArithmeticNs3798 (F (F R)) (matrix_linear_mem_lem_2370 L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := sum_prod_le_lem_16 g (abs_lt_lem_418 g s.1) (c.trans (witt_subspace_le_of_fin_place_ideal_lem_2 g R)) fun x _ => sum_mem_lem_512 (K := ℚ) g s.1 c (fun y => polynomial_rings_le_of_abs_lem_8 (s.2.2 i x y) (polynomial_rings_eq_lem_4406 s.1))
    fun y => polynomial_rings_le_of_abs_lem_8 (s.2.2 j y x) (polynomial_rings_eq_lem_4406 s.1)
  simpa [matrix_linear_mem_lem_2370, trace, mul_apply] using this
theorem artinGaloisDef_56 {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs1354
