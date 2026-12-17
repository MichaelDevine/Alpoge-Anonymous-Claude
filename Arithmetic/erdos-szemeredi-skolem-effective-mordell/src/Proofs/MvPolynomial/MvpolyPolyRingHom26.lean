module
public import Proofs.NumberField.NumberFieldMvpolyPoly5
public import Proofs.MvPolynomial.MvpolyPolyMatrix9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs4249

def mvpolyPolyDef_30 {γ : Type} (p : MvPolynomial (γ ⊕ Unit) ℤ) : Polynomial (MvPolynomial γ ℤ) :=
  optionEquivLeft ℤ γ (rename (Sum.elim some fun _ => none) p)

theorem aeval_eval_eq_of_mvpoly_lem_38 {γ A B : Type} [CommRing A] {_ : Algebra ℤ A} [CommRing B] {_ : Algebra ℤ B} (ψ : A →+* B) (c : γ → A) (t : B)
    (p : MvPolynomial (γ ⊕ Unit) ℤ) :
    aeval (Sum.elim (ψ ∘ c) fun _ => t) p = (((mvpolyPolyDef_30 p).map (aeval c).toRingHom).map ψ).eval t := by
  suffices h : (aeval (R := ℤ) (Sum.elim (ψ ∘ c) fun _ => t)).toRingHom =
      ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom ψ)).comp
        ((Polynomial.mapRingHom (aeval c).toRingHom).comp
          ((optionEquivLeft ℤ γ : MvPolynomial (Option γ) ℤ →+* Polynomial (MvPolynomial γ ℤ)).comp
            (rename (R := ℤ) (Sum.elim some fun _ => none)).toRingHom)) from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · rintro (j | u) <;> simp

theorem eq_zero_of_poly_alg_hom_lem {F : Type} [Field F] (q : Polynomial F)
    (h : (q.map (algebraMap F (AlgebraicClosure (RatFunc F)))).eval
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) = 0) : q = 0 := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    map_eq_zero_iff _ (algebraMap (RatFunc F) _).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))] at h
  exact h

end AuxNs4249

open AuxNs4249 in
theorem aux_lem_2814 : AuxNs4249 := by
  intro h_step_55664 γ ι κ F _ _ _ _ _ M g Y c hcard hY
  classical
  have h_step_10088 : card ι ≤ M := by
    rw [Fintype.card_option] at hcard
    omega
  have hbounded : ∀ i, aux_sym_388 g (rename aux_sym_3855 (Y i)) := fun i => AuxNs3435.aux_sym_10023 (hY i) _
  obtain ⟨μ, R, hμ, h_step_5761, hR, h_step_2799⟩ := h_step_55664 (γ ⊕ Unit) ι κ (AlgebraicClosure (RatFunc F)) M g
    (fun i => rename aux_sym_3855 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X) h_step_10088 hbounded
  have h_step_21124 : (mvpolyPolyDef_30 μ).map (aeval c).toRingHom ≠ 0 := by
    intro h0
    apply h_step_5761
    rw [aeval_eval_eq_of_mvpoly_lem_38, h0]
    simp
  have h_step_5005 : ∀ r ∈ R, (mvpolyPolyDef_30 r).map (aeval c).toRingHom = 0 := by
    intro r hr
    have hr0 := (hR r hr).2
    rw [aeval_eval_eq_of_mvpoly_lem_38] at hr0
    exact eq_zero_of_poly_alg_hom_lem _ hr0
  have aux_sym_8159 : AuxNs4315 (aux_sym_5167.AuxNs333.auxDef_6344 M g - 1) (mvpolyPolyDef_30 μ) :=
    AuxNs3435.of_mvpoly_option_lem_19 (AuxNs3435.aux_sym_10023 hμ _)
  by_cases hS : aux_sym_5167.AuxNs333.mvpolyAevalDef_79 (fun i => rename aux_sym_3855 (Y i))
    (Sum.elim (algebraMap F (AlgebraicClosure (RatFunc F)) ∘ c)
      fun _ => algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) RatFunc.X)
  · left
    obtain ⟨t, ht⟩ : ∃ t : Fin (aux_sym_5167.AuxNs333.auxDef_6344 M g + 1),
        ((mvpolyPolyDef_30 μ).map (aeval c).toRingHom).eval ((t : ℕ) : F) ≠ 0 := by
      by_contra hno
      simp only [not_exists, not_not] at hno
      refine h_step_21124 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun t : Fin (aux_sym_5167.AuxNs333.auxDef_6344 M g + 1) => ((t : ℕ) : F))
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hno ?_)
      rw [Fintype.card_fin]
      have := (Polynomial.natDegree_map_le (f := (aeval c).toRingHom) (p := mvpolyPolyDef_30 μ)).trans aux_sym_8159.1
      omega
    refine ⟨t, Nat.lt_succ_iff.mp t.2, ?_⟩
    have h_step_55675 : (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ : Unit => ((t : ℕ) : F)) =
        Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ : Unit => ((t : ℕ) : AlgebraicClosure F) := by
      funext x
      rcases x with j | u <;> simp
    rw [h_step_55675]
    refine (h_step_2799 (AlgebraicClosure F) _ ?_ ?_).2 hS
    · rw [aeval_eval_eq_of_mvpoly_lem_38, Polynomial.eval_map_algebraMap,
        ← map_natCast (algebraMap F (AlgebraicClosure F)), Polynomial.aeval_algebraMap_apply,
        Polynomial.coe_aeval_eq_eval]
      exact (map_ne_zero _).2 ht
    · intro r hr
      rw [aeval_eval_eq_of_mvpoly_lem_38, h_step_5005 r hr]
      simp
  · right
    refine ⟨mvpolyPolyDef_30 μ, aux_sym_8159.1.trans (Nat.sub_le _ _),
      fun k => AuxNs3435.aux_sym_6714 (Nat.sub_le _ _) (aux_sym_8159.2 k), h_step_21124, ?_⟩
    intro y hy
    by_contra aux_sym_8036
    apply hS
    refine (h_step_2799 (AlgebraicClosure F) (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none)
      ?_ ?_).1 ⟨y ∘ some, fun i => ?_⟩
    · rw [aeval_eval_eq_of_mvpoly_lem_38, Polynomial.eval_map_algebraMap]
      exact aux_sym_8036
    · intro r hr
      rw [aeval_eval_eq_of_mvpoly_lem_38, h_step_5005 r hr]
      simp
    · have hcomp : (Sum.elim (Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) fun _ => y none) (y ∘ some) ∘
          aux_sym_3855) = Sum.elim (algebraMap F (AlgebraicClosure F) ∘ c) y := by
        funext x
        rcases x with j | _ | l <;> rfl
      have hyi := hy i
      rw [aeval_rename, hcomp]
      simp only [aeval_def, algebraMap_int_eq] at hyi ⊢
      exact hyi

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs333
