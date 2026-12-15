module
public import Proofs.PolynomialRings.PolynomialRingsNs86AbsPred26
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

namespace PolynomialRingsNs1466

def mvpolyPolyMvpolyDef_372 {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_656 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((mvpolyPolyMvpolyDef_372 p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem polynomial_rings_eq_zero_of_poly_lem_2 {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end PolynomialRingsNs1466

open PolynomialRingsNs1466 in
theorem polynomial_rings_le_lem_180 : PolynomialRingsNs1466 := by
  intro h_step_hyp_62882 γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have h_card_le_hyp_66 : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, Bounded2 g (rename IsAbsPropPred26 (Y i)) := fun i => CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hY i) _
  obtain ⟨μ, R, hμ, h_step_hyp_6602, hR, h_exists_hyp_20⟩ := h_step_hyp_62882 (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename IsAbsPropPred26 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) h_card_le_hyp_66 hbounded
  have h_ne_zero_hyp_732 : (mvpolyPolyMvpolyDef_372 μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply h_step_hyp_6602
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_656, h0]
    simp
  have h_mem_hyp_424 : ∀ r ∈ R, (mvpolyPolyMvpolyDef_372 r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_656] at hr0
    exact polynomial_rings_eq_zero_of_poly_lem_2 _ hr0
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : PolynomialRingsNs1488 (Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g - 1) (mvpolyPolyMvpolyDef_372 μ) :=
    CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hμ _)
  by_cases hS : Arithmetic2.PolynomialRingsNs86.IsMvpolyPolyExistsPred234 (fun i => rename IsAbsPropPred26 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g + 1),
        ((mvpolyPolyMvpolyDef_372 μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine h_ne_zero_hyp_732 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := mvpolyPolyMvpolyDef_372 μ)).trans matrix_linear_eq_of_mvpoly_poly_lem_444.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have h_eq_hyp_9734 : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [h_eq_hyp_9734]
    refine (h_exists_hyp_20 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_656, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_656, h_mem_hyp_424 r hr]
      simp
  · right
    refine ⟨mvpolyPolyMvpolyDef_372 μ, matrix_linear_eq_of_mvpoly_poly_lem_444.1.trans (Nat.sub_le _ _),
      fun k => CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.sub_le _ _) (matrix_linear_eq_of_mvpoly_poly_lem_444.2 k), h_ne_zero_hyp_732, ?_⟩
    intro y hy
    by_contra coeff_ne_zero_of_val_lem
    apply hS
    refine (h_exists_hyp_20 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [polynomial_rings_eq_of_mvpoly_poly_lem_656, Polynomial.eval_map_algebraMap]
      exact coeff_ne_zero_of_val_lem
    · intro r hr
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_656, h_mem_hyp_424 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          IsAbsPropPred26) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
