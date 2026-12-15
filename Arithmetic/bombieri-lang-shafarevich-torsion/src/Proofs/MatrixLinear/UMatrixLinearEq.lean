import Proofs.PolynomialRings.UMatrixLinearEq
import Proofs.MatrixLinear.UStar
import Proofs.PolynomialRings.UExpStruct28
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open PolynomialRingsNs (deg_ne_lem Place)
variable {δ : ℕ} (S : ArtinGaloisNs56 δ)
def ev (j : ℤ) (A : MatrixLinearNs2040 S.PolynomialRingsStruct14 2) (n : ℕ) : Φ := aeval coeff_abs_eq_zero_lem (bind₁ (S.ι n j) (S.sum_iff_lem n A))
theorem matrix_linear_eq_lem_2896 (j : ℤ) (c : S.PolynomialRingsStruct14) : artinGaloisDef_1108 Φ (ev S j (C c)) = artinGaloisDef_1108 Φ fun n => algebraMap ArtinGaloisStruct462 Φ (IsMvpolyPolyCoeffEventuallyPred (c : Q) n) :=
  Germ.coe_eq.2 ((S.mvpoly_poly_eventually_lem_38 (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def convexMeasureDef_18 (j : ℤ) : MatrixLinearNs2040 S.PolynomialRingsStruct14 2 →+* Germ convexMeasureDef_686 Φ := RingHom.mk' ⟨⟨fun A => artinGaloisDef_1108 Φ (ev S j A), (matrix_linear_eq_lem_2896 S j 1).trans (Germ.coe_eq.2
    ((polynomial_rings_eventually_lem_12 (K := ArtinGaloisStruct462)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.matrix_linear_eq_of_matrix_lem_680 A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.mvpoly_poly_eventually_lem_48 A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem finrank_inj_card_eq_lem (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) {f} (hf : S.PolynomialRingsNs202 f) (u : S.ArtinGaloisNs1860) (j : ℤ) (d : ℕ) : ∀ᶠ n in convexMeasureDef_686, ∀ G : MatrixLinearNs2040 ArtinGaloisStruct462 2, G.IsHomogeneous d →
    aeval coeff_abs_eq_zero_lem (bind₁ (S.ι n j) G) = 0 → G = 0 := (matrix_linear_mem_of_mvpoly_poly_lem_134 S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((artin_galois_prop_of_mvpoly_poly_lem_186 ArtinGaloisStruct462 _ _ _ (S.card_abs_prod_le_lem n j)).1 G (PolynomialRingsNs232.tot_deg_eq_lem_24 h n0).1).1
    (poly_eq_zero_lem_34 (h.aeval _ (S.card_abs_prod_le_lem n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.card_abs_prod_le_lem n j).hom.2.totalDegree (S.card_abs_prod_le_lem n j).prime.ne_zero] at this
  omega
theorem sum_eq_zero_of_lin_indep_lem_4 {r : ℕ} {A : Fin r → MatrixLinearNs2040 S.PolynomialRingsStruct14 2} (h : LinearIndependent S.PolynomialRingsStruct14 A) :
    ∀ᶠ n in convexMeasureDef_686, ∀ c : Fin r → ArtinGaloisStruct462, ∑ i, C (c i) * S.sum_iff_lem n (A i) = 0 → c = 0 := artin_galois_eventually_lem_82 fun c => by
  by_cases z : ∀ᶠ n in convexMeasureDef_686, ∑ i, C (c n i) * S.sum_iff_lem n (A i) = 0
  swap
  · exact (polynomial_rings_eventually_lem_54 z).mono fun _ a b => (a b).elim
  suffices ∀ i, artinGaloisDef_1108 ArtinGaloisStruct462 (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := mvpoly_poly_coeff_exists_lem_48 (σ := Fin 3) (algebraMap S.PolynomialRingsStruct14 Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (artinGaloisDef_1108 ArtinGaloisStruct462 fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : artinGaloisDef_1108 ArtinGaloisStruct462 (∑ i, (fun n => c n i) * IsMvpolyPolyCoeffEventuallyPred (algebraMap S.PolynomialRingsStruct14 Q ((A i).coeff α))) = artinGaloisDef_1108 ArtinGaloisStruct462 0 :=
    Germ.coe_eq.2 ((z.and (mvpoly_poly_coeff_eventually_lem_4 (τ := Fin 3) (K := ArtinGaloisStruct462))).mono fun n a => by
      simpa [coeff_sum, ArtinGaloisNs56.sum_iff_lem, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, artinGaloisDef_1108 ArtinGaloisStruct462 (IsMvpolyPolyCoeffEventuallyPred a) = a from polynomial_rings_eventually_lem_26] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
