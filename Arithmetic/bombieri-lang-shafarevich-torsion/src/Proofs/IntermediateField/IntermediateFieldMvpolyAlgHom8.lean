import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly75
import Proofs.MvPolynomial.MvpolyRingHomSubring
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMap3
set_option autoImplicit false

namespace AuxNs6005.M.P
end AuxNs6005.M.P
namespace AuxNs3345.M.P
open AuxNs6005 AuxNs6005.M.P
variable [AuxNs51]
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 AuxNs3482.B.Z AuxNs3345.M.K
open AuxNs3482.C (aux_sym_7649)
attribute [local irreducible] AuxNs3482.aux_sym_8248

theorem aux_sym_8060 : auxDef_2992 := fun M κ δ σ Ω _ _ β aux_sym_1303 I hI q S j m l aux_sym_425 => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := aux_decl_19 Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((aux_sym_1303 L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := aux_sym_425.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := aux_decl_769 2 0 (.add (.mul (j := 0) .aux_sym_373 (.aux_decl_256 (aux_le_lem_4708 0 j))) .aux_sym_373)
  have t2 : T 5 j ≤ T 11 j := aux_le_lem_5015 (by omega) le_rfl
  have aux_sym_9222 : T 8 (T 11 j) ≤ T 25 j := aux_decl_769 9 11 (Le.T 8 (j := 0) (.aux_decl_256 le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, aux_sym_6643, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (aux_decl_220 (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => aux_sym_196 (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (alg_hom_aeval_eq_lem_6 _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (aux_sym_425.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, aux_sym_6643 i p]
  have aux_sym_7538 : ∀ i, B.AuxStruct302 (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := of_ring_hom_lem_48 (algebraMap Ω L) (aux_sym_425.2.2 t)
      exact aux_sym_3986 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (aux_decl_53 (β := β') (S := S) ⟨of_ring_hom_lem_136 _ aux_sym_425.1, aux_sym_425.2.1, fun l => of_ring_hom_lem_48 _ (aux_sym_425.2.2 l)⟩ σ.h σ.deg (aux_sym_1303 L).one (hw i) (by omega) (by omega))
        fun p => aux_sym_10828 (aux_lem_3994 (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → aux_sym_9536 g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    aux_sym_971 (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (aux_sym_6643 i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : AuxStruct153 κ (E i)), aeval (w i) P = 0 → aux_decl_220 ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (aux_eq_lem_12980 (K := E i) _ ▸ (aux_sym_1303 (E i)).aux_sym_4779) (funext (aux_sym_6643 i) ▸ aux_lem_10074 tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((alg_hom_aeval_eq_lem_6 _ _).trans (hw i))
  let a := fun i l => eval (w i) (aux_decl_220 (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (aux_sym_1303 (E i)).del (by
    rw [AuxStruct242.auxDef_76, bind₁_X_right, aux_eq_lem_12980, aux_eq_lem_12980]
    exact G i _ ((alg_hom_aeval_eq_lem_6 _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have aux_sym_4502 : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (aux_sym_1303 L).aux_sym_1184 p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, aux_eq_lem_12980, aux_eq_lem_12980, aux_eq_lem_12980, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have aux_sym_10903 : ∀ i l, aux_sym_9536 (T 25 j) (Y i) (x i l) := fun i l => aux_sym_10828 (B.aux_sym_299 L _ _ _ _ _ _ (aux_sym_7538 i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    aux_lem_8377 (aux_lem_19769 _ _ (by omega) (by omega)) t2, aux_lem_8377 (aux_lem_19769 _ _ (by omega) (by omega)) t2, (aeval_eval_eq_lem_5 _ _ _).trans_ne (a0 i), by
      rw [aeval_eval_eq_lem_5, aeval_eval_eq_lem_5]; exact mul_div_cancel₀ _ (a0 i)⟩) aux_sym_9222
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [aux_sym_4502, aux_sym_6643] using tb,
    by simp only [aux_sym_4502]; exact aux_sym_10903, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine aux_sym_340.aux_sym_7508.smul hI.1 (fun P p => aux_sym_340.aux_mem_lem_283 fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, aux_eq_lem_12980, alg_hom_aeval_eq_lem_6] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := aux_sym_8426.aux_eq_lem_14306 (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (aux_sym_8426.aux_lem_12023 ?_) (aux_sym_8426.aux_lem_12023 ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (aux_sym_10903 i l)
    · rintro _ ⟨p, rfl⟩
      exact aux_sym_8426.aux_lem_29707 (subset_adjoin _ _ ⟨_, p.1.2, _, ((aux_sym_4502 _ _).trans (aux_sym_6643 _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [aux_eq_lem_12980] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), AuxNs3351 (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine aux_sym_10745 (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((aux_sym_5461 _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((aux_sym_7538 p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := aux_sym_4865 (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← aux_sym_5461, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (aux_sym_1303 (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine aux_sym_10745 this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine aux_sym_10745 k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [aeval_eval_eq_lem_5]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end AuxNs3345.M.P
