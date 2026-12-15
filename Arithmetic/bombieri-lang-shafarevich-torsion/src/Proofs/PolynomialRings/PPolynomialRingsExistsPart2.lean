import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.ArtinGalois.PAbelianHeights16Part2
import Proofs.MatrixLinear.MatrixLinearNs2398MatrixLinearExists
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm Sum
open Fintype (card)
noncomputable section
namespace PolynomialRingsNs388
variable {σ K Λ A B : Type} {g : ℕ}
theorem polynomial_rings_exists_lem_12 [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem polynomial_rings_eq_lem_7108 [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : valDef_34 O (fun k => y (e k)) = valDef_34 O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def mvpolyPolyDef_182 (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def mvpolyPolySumDef (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem polynomial_rings_eq_lem_4786 [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (mvpolyPolySumDef e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [mvpolyPolySumDef]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (mvpolyPolyDef_182 μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (mvpolyPolyDef_182 (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem diff_deriv_eq_lem (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)).add .abelian_heights_le_lem_14).pow (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 h))
theorem mvpoly_poly_eq_lem_204 (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : Bounded2 (T 4 g) (mvpolyPolySumDef e i) :=
  have x : ∀ o, Bounded2 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (matrixLinearDef_486 _ σ 0 0 0 0).2.2.1
  (matrixLinearDef_486 _ σ _ _ _ 0).1 (tensorLiouvilleDef_134 4 0 ((Le.add .abelian_heights_le_lem_14 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 h)).mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)))).add (diff_deriv_eq_lem h)))
    ((matrixLinearDef_486 _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (matrixLinearDef_486 _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((matrixLinearDef_486 _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (matrixLinearDef_486 _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((matrixLinearDef_486 _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end PolynomialRingsNs388
open PolynomialRingsNs388
attribute [local irreducible] T W in
theorem polynomial_rings_le_lem_1402 (ht : ComplexAnalyticNs108) : IsMvpolyPolySumEqPred2 := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr lin_indep_exists_lem c e0 d₁ d₂ polynomial_rings_eq_lem_4016 bs hF hq polynomial_rings_eq_lem_3886 => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right lin_indep_exists_lem.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have mvpoly_poly_le_lem_86 : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, Bounded2 a P → a ≤ T 9 g → Bounded2 (T 9 g) P := fun h l => (matrixLinearDef_486 _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => mvpolyPolySumDef inl fun μ => inl (a, μ)) fun a => mvpolyPolySumDef id fun μ => inr (a, μ))
  have h_step_hyp_1236 : ∀ o, Bounded2 (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(matrixLinearDef_486 _ κ _ _ _ 0).1 (le_trans (by decide) (core_arithmetic_le_lem_6122 4 g)) ((matrixLinearDef_486 _ κ 0 0 0 0).2.2.1 _), mvpoly_poly_eq_lem_204 c₁ _ _, mvpoly_poly_eq_lem_204 c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (mvpolyPolyDef_182 a.2)) fun a => (π₂ a.1).coeff (mvpolyPolyDef_182 a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (polynomial_rings_eq_lem_4786 _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (polynomial_rings_eq_lem_4786 _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨lin_indep_exists_lem.1, core_arithmetic_le_lem_5026 9 lin_indep_exists_lem.2.1, fun l => (lin_indep_exists_lem.2.2 l).imp fun _ h => ⟨h.1, mvpoly_poly_le_lem_86 h.2.1 (core_arithmetic_le_lem_3080 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact tensorLiouvilleDef_134 6 0 ((((G 3 (by omega)).mul (diff_deriv_eq_lem c₁)).add ((G 3 (by omega)).mul (diff_deriv_eq_lem c₂))).add (G 5 (by omega)))) e0
    (fun a => mvpoly_poly_le_lem_86 ((matrixLinearDef_486 _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (polynomial_rings_eq_lem_4016 a) θ h_step_hyp_1236)
      (tensorLiouvilleDef_134 2 4 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 4 g)).add ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 4 g)).mul (.coreArithmeticDef_56 le_rfl)))))
    (mvpoly_poly_le_lem_86 (h_step_hyp_1236 _) (core_arithmetic_le_lem_3260 (by omega) le_rfl)) (fun a => ⟨fun _ => mvpoly_poly_le_lem_86 (h_step_hyp_1236 _) (core_arithmetic_le_lem_3260 (by omega) le_rfl), fun _ => mvpoly_poly_le_lem_86 (bs _ _) (core_arithmetic_le_lem_3080 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => polynomial_rings_eq_lem_7108 O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact polynomial_rings_eq_lem_3886 a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : ArtinGaloisStruct462) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, polynomial_rings_eq_lem_4786 _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 MatrixLinearNs16.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).1 ((polynomial_rings_exists_lem_12 _ _ f).trans (sp f z))) ne fun l =>
    (PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724 (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) _).ge.trans (le_of_eq_of_le (b := affineHeight ![1, ((Sum.elim b x l : PolynomialRingsStruct12) : ArtinGaloisStruct462)])
      (congrArg affineHeight (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a core_arithmetic_eq_lem_15176 => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (core_arithmetic_eq_lem_15176 O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (polynomial_rings_eq_lem_7108 O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg affineHeight (_root_.funext fun i => ?_))
    (MatrixLinearNs2160.MatrixLinearNs70.log_height_abs_exists_lem_2 _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((PolynomialRingsNs1172.C.MatrixLinearNs2398.matrix_linear_exists_lem_724 (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) _).ge.trans
      (le_of_eq_of_le (congrArg affineHeight (_root_.funext fun i => polynomial_rings_exists_lem_12 _ _ _)) (MatrixLinearNs2160.MatrixLinearNs70.log_height_abs_exists_lem_2 (fun k => aeval (fun l => ((Sum.elim b x l : PolynomialRingsStruct12) : ArtinGaloisStruct462)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end CoreArithmeticNs1970.P
