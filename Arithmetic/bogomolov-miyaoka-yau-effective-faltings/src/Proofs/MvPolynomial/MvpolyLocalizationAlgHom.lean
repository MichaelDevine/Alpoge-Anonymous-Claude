module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3
public import Proofs.MvPolynomial.MvpolyLinIndepAlgHom2
public import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal25

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5765

def AuxNs6525 (E : Type) [Field E] {σ K : Type} [Field K] [Algebra E K] (W : σ → K) (w : σ → E) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra E B) (ι : B →ₐ[E] K) (φ : B →ₐ[E] E) (u : σ → B),
    Function.Injective ι ∧ (∀ l, ι (u l) = W l) ∧ ∀ l, φ (u l) = w l

variable {E : Type} [Field E] {σ τ K L M : Type} [Field K] [Field L] [Field M] [Algebra E K] [Algebra E L]
  [Algebra E M]

theorem aeval_eq_of_mvpoly_lem_4 {B C : Type} [CommRing B] [CommRing C] [Algebra E B] [Algebra E C] (f : B →ₐ[E] C)
    (u : σ → B) (q : MvPolynomial σ E) : aeval (fun l => f (u l)) q = f (aeval u q) := by
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval u f) q).symm

theorem AuxNs6525.aux_lem_12718 {W : σ → K} {w : σ → E} (h : AuxNs6525 E W w) : AuxNs2546 E W w := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  intro q hq
  have e1 : W = fun l => ι (u l) := funext fun l => (hW l).symm
  have e2 : w = fun l => φ (u l) := funext fun l => (hw l).symm
  rw [e1, aeval_eq_of_mvpoly_lem_4] at hq
  rw [e2, aeval_eq_of_mvpoly_lem_4, hι (hq.trans (map_zero ι).symm), map_zero]

theorem AuxNs6525.aeval {W : σ → K} {w : σ → E} (h : AuxNs6525 E W w) (f : τ → MvPolynomial σ E) :
    AuxNs6525 E (fun t => MvPolynomial.aeval W (f t)) (fun t => MvPolynomial.aeval w (f t)) := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  refine ⟨B, inferInstance, inferInstance, ι, φ, fun t => MvPolynomial.aeval u (f t), hι, fun t => ?_, fun t => ?_⟩
  · rw [← aeval_eq_of_mvpoly_lem_4]; simp only [hW]
  · rw [← aeval_eq_of_mvpoly_lem_4]; simp only [hw]

theorem aux_lem_33019 {W : σ → K} {w : σ → E} (h : AuxNs2546 E W w) : AuxNs6525 E W w := by
  obtain ⟨φ, hφ⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := E) W w h
  let A := (MvPolynomial.aeval W : MvPolynomial σ E →ₐ[E] K).range
  exact ⟨A, inferInstance, inferInstance, A.val, φ, fun l => ⟨W l, X l, aeval_X W l⟩, Subtype.val_injective,
    fun l => rfl, hφ⟩

theorem mvpoly_localization_lem_12 (c : E) :
    AuxNs6525 E (fun _ : Unit => algebraMap (MvPolynomial Unit E) (FractionRing (MvPolynomial Unit E)) (X ()))
      fun _ => c :=
  ⟨MvPolynomial Unit E, inferInstance, inferInstance,
    IsScalarTower.toAlgHom E (MvPolynomial Unit E) (FractionRing (MvPolynomial Unit E)),
    MvPolynomial.aeval fun _ => c, fun _ => X (), IsFractionRing.injective _ _, fun _ => rfl, fun _ => by simp⟩

theorem AuxNs6525.aux_sym_352 (i : K →ₐ[E] M) (j : L →ₐ[E] M) (hi : Function.Injective (Algebra.TensorProduct.productMap i j))
    {W : σ → K} {w : σ → E} {W' : τ → L} {w' : τ → E} (h : AuxNs6525 E W w) (h' : AuxNs6525 E W' w') :
    AuxNs6525 E (Sum.elim (fun l => i (W l)) fun l => j (W' l)) (Sum.elim w w') := by
  obtain ⟨B, _, _, ι, φ, u, hι, hW, hw⟩ := h
  obtain ⟨B', _, _, ι', φ', u', hι', hW', hw'⟩ := h'
  let iR : TensorProduct E B B' →ₐ[E] M := Algebra.TensorProduct.productMap (i.comp ι) (j.comp ι')
  have h_step_51390 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i j).comp (Algebra.TensorProduct.map ι ι') :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat ι.toLinearMap ι'.toLinearMap hι hι')
  refine ⟨TensorProduct E B B', inferInstance, inferInstance, iR, Algebra.TensorProduct.productMap φ φ',
    Sum.elim (fun l => u l ⊗ₜ 1) fun l => 1 ⊗ₜ u' l, h_step_51390, ?_, ?_⟩
  · rintro (l | l) <;> simp [iR, hW, hW']
  · rintro (l | l) <;> simp [hw, hw']

end AuxNs5765
end AuxNs3019.AuxNs3294
