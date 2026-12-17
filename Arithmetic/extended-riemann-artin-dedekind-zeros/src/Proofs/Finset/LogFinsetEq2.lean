module

public import Proofs.Matrix.MatrixTendstoEventually14
import Proofs.Measure.MeasureEuclideanTendsto2
import Proofs.Finset.FinsetIff3

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1314

variable {I : Finset auxDef_9505} {j : ℕ} {g : Equiv.Perm (auxDef_77 auxDef_9505)}

theorem aux_eq_lem_5463 (x : aux_sym_1917 auxDef_9505) : aux_sym_2134 (x.move g) = aux_sym_2134 x := by
  have hi : Function.Injective (aux_sym_384.move g) := (AuxNs2836.auxDef_9082 g).injective
  have h : AuxNs6574 (x.move g) = AuxNs6574 x := funext fun E => by
    simp only [AuxNs6574, aux_sym_1917.move, hi.eq_iff]
  unfold aux_sym_2134; rw [h]

private theorem aux_eq_lem_13972 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : aux_sym_8238 I j ≃ aux_sym_8238 I j}
  (he : ∀ (Y : aux_sym_384 auxDef_9505) ω ω', (e ω).aux_sym_5829 (Y.move g) = (e ω').aux_sym_5829 (Y.move g) ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y)
include he

theorem aux_eq_lem_15489 (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 (Y.move g) I j = aux_sym_9555 Y I j := by
  have h : univ.image (aux_sym_8238.aux_sym_5829 (Y.move g) ∘ e) = univ.image (aux_sym_8238.aux_sym_5829 (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [aux_sym_9555, aux_sym_9555, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (aux_eq_lem_13972 (he Y))

theorem aux_lem_21655 (x : aux_sym_1917 auxDef_9505) : ((aux_sym_10296 I j (x.move g)).aux_sym_254 e).Eqv (aux_sym_10296 I j x) := by
  have hw : integralFinsetDef_2 (x.move g) I j = integralFinsetDef_2 x I j := by simp only [integralFinsetDef_2, aux_sym_1917.move, aux_eq_lem_15489 he]
  have hb := aux_eq_lem_5463 (g := g) x
  have d₁ := (AuxNs5422.option_of_finset_lem I j (x.move g) (aux_sym_2134 (x.move g))).aux_sym_254 e
  have d₂ := AuxNs5422.option_of_finset_lem I j x (aux_sym_2134 x)
  refine ⟨AuxNs5422.aux_lem_20382 d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    AuxNs5422.aux_lem_20382 d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end aux_sym_4249.AuxNs65.AuxNs1314
