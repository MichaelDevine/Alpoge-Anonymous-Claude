import Proofs.AbelianHeights.PolynomialRingsNs348AbsNe
import Proofs.MatrixLinear.PolynomialRingsNs348MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs1370ArtinGaloisNs2300
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs348
open MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
noncomputable section

theorem matrix_linear_mem_lem_1488 {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ convexMeasureDef_686 K)) :
    ∀ᶠ n in convexMeasureDef_686, ∃ z : Arithmetic2.V.CoreArithmeticNs62 (Germ convexMeasureDef_686 K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (IsMvpolyPolyCoeffEventuallyPred g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => IsMvpolyPolyCoeffEventuallyPred g.1
  have x : ∀ g : G, ψ (X g) = IsMvpolyPolyCoeffEventuallyPred g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((artinGaloisDef_1108 K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ convexMeasureDef_686 K) = ((0 : ℕ → K) : Germ convexMeasureDef_686 K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((artinGaloisDef_1108 K).comp ψ)))] with n h
  have le : RingHom.ker ((artinGaloisDef_1108 K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := WittSubspaceNs958.mvpoly_poly_ne_zero_lem_8 _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (artinGaloisDef_1108 K) (x ⟨g, hg⟩)).trans (polynomial_rings_eventually_lem_26 g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem matrix_linear_eventually_lem_58 {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ convexMeasureDef_686 K →+* Germ convexMeasureDef_686 L, ∀ a, ∀ᶠ n in convexMeasureDef_686, IsMvpolyPolyCoeffEventuallyPred (φ a) n = f (IsMvpolyPolyCoeffEventuallyPred a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (artinGaloisDef_1108 L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (artinGaloisDef_1108 L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (artinGaloisDef_1108 L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (artinGaloisDef_1108 L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => polynomial_rings_eventually_lem_76 (f := fun n => f (IsMvpolyPolyCoeffEventuallyPred a n)) (congrArg (Germ.map f) (polynomial_rings_eventually_lem_26 a).symm)⟩

def polynomialRingsDef_188 : MatrixLinearNs2040 ArtinGaloisStruct462 1 →ₐ[ArtinGaloisStruct462] Polynomial ArtinGaloisStruct462 := aeval ![1, Polynomial.X]

theorem deriv_lt_lem_4 (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) (P : ArtinGaloisStruct462) : (polynomialRingsDef_188 G).eval P = eval ![1, P] G :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_650 _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem mvpoly_poly_deriv_ne_zero_lem (G : MatrixLinearNs2040 ArtinGaloisStruct462 1) : (polynomialRingsDef_188 G).derivative = polynomialRingsDef_188 (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialRingsDef_188]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [polynomialRingsDef_188] <;> ring

theorem artin_galois_eq_lem_7100 {t : Fin 2 → ArtinGaloisStruct462} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem matrix_linear_eq_lem_6660 {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → ArtinGaloisStruct462} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (polynomialRingsDef_188 G).eval (t 1 / t 0) := by rw [deriv_lt_lem_4, ← matrix_linear_eq_lem_136 h, ← artin_galois_eq_lem_7100 h0]

theorem mvpoly_poly_tot_deg_ne_zero_lem_18 {G : MatrixLinearNs2040 ArtinGaloisStruct462 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : polynomialRingsDef_188 G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [matrix_linear_eq_lem_6660 h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem tot_deg_prop_lem {k : Type} [Field k] {f : Fin 2 → MatrixLinearNs2040 k 2} (h : ∀ i, PolynomialRingsNs232 (f i)) :
    (IsDerivExistsPred14 f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → MatrixLinearNs2040 ArtinGaloisStruct462 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → MatrixLinearNs2040 Q 2), (∀ β i, PolynomialRingsNs232 (f β i)) →
    ∀ᶠ n in convexMeasureDef_686, ∃ S : Finset ArtinGaloisStruct462, S.card ≤ 7 * m n ∧ ∀ P, ((polynomialRingsDef_188 (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (polynomialRingsDef_188 (ι n i)).eval P) (val_mem_lem n (IsDerivExistsPred14 (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => polynomialRingsDef_188 (ι n i)) (val_mem_lem n (f β 0 * f β 1))) → P ∈ S

variable (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → MatrixLinearNs2040 ArtinGaloisStruct462 1} {q : ℕ → MatrixLinearNs2040 ArtinGaloisStruct462 2}
  (hp : ∀ n, CoreArithmeticInjNs2 (m n) (ι n) (q n)) (hm : Tendsto m convexMeasureDef_686 atTop)
include artin_galois_prop_of_mvpoly_poly_lem_186 hp hm

theorem nz {F : MatrixLinearNs2040 Q 2} (h : PolynomialRingsNs232 F) : ∀ᶠ n in convexMeasureDef_686, aeval (fun i => polynomialRingsDef_188 (ι n i)) (val_mem_lem n F) ≠ 0 := by
  filter_upwards [mvpoly_poly_eventually_lem_28 h, tot_deg_eventually_of_mvpoly_poly_lem F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine mvpoly_poly_tot_deg_ne_zero_lem_18 (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((artin_galois_prop_of_mvpoly_poly_lem_186 ArtinGaloisStruct462 _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end ArtinGaloisNs2890.PolynomialRingsNs348
