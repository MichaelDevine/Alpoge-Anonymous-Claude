module

public import Proofs.Matrix.MatrixTendstoEventually6
import Proofs.Measure.MeasureEuclideanTendsto
import Proofs.Finset.FinsetIff

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1314

variable {I : Finset auxDef_9505} {j : ℕ} {g : Equiv.Perm (auxDef_77 auxDef_9505)}

theorem aux_eq_lem_5463 (x : aux_sym_1917 auxDef_9505) : aux_sym_2134 (x.move g) = aux_sym_2134 x := by
  have h : AuxNs6574 (x.move g) = AuxNs6574 x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (AuxNs2836.auxDef_9082 g).injective.eq_iff)
  rw [aux_sym_2134, aux_sym_2134, h]

private theorem aux_eq_lem_13972 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : aux_sym_8238 I j ≃ aux_sym_8238 I j}
  (he : ∀ (Y : aux_sym_384 auxDef_9505) ω ω', (e ω).aux_sym_5829 (Y.move g) = (e ω').aux_sym_5829 (Y.move g) ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y)
include he

theorem aux_eq_lem_15489 (Y : aux_sym_384 auxDef_9505) : aux_sym_9555 (Y.move g) I j = aux_sym_9555 Y I j := by
  rw [aux_sym_9555, aux_sym_9555, ← aux_eq_lem_13972 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem aux_eq_lem_12004 (x : aux_sym_1917 auxDef_9505) : integralFinsetDef_2 (x.move g) I j = integralFinsetDef_2 x I j := by
  simp only [integralFinsetDef_2, aux_sym_1917.move, aux_eq_lem_15489 he]

theorem aux_lem_21655 (x : aux_sym_1917 auxDef_9505) : ((aux_sym_10296 I j (x.move g)).aux_sym_254 e).Eqv (aux_sym_10296 I j x) := by
  have hw : ((aux_sym_10393 I j (x.move g) (aux_sym_2134 x)).aux_sym_254 e).aux_sym_6643 = (aux_sym_10393 I j x (aux_sym_2134 x)).aux_sym_6643 :=
    congrArg Neg.neg (aux_eq_lem_12004 he x)
  rw [aux_sym_10296, aux_sym_10296, aux_eq_lem_5463]
  refine ⟨AuxNs5422.aux_lem_20382 ((AuxNs5422.option_of_finset_lem ..).aux_sym_254 e) (AuxNs5422.option_of_finset_lem ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    AuxNs5422.aux_lem_20382 (AuxNs5422.option_of_finset_lem ..) ((AuxNs5422.option_of_finset_lem ..).aux_sym_254 e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end aux_sym_4249.AuxNs65.AuxNs1314
