import Proofs.NumberField.NumberFieldMvpolyFinrank15
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly8
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
noncomputable section

theorem eventually_lem_4 {p q : ℕ → Prop} (h : (∀ᶠ n in auxDef_11078, p n) → ∀ᶠ n in auxDef_11078, q n) : ∀ᶠ n in auxDef_11078, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace AuxNs274
variable {δ : ℕ} (S : AuxNs274 δ) {τ τ' : Type}
theorem eventually_iff_of_mvpoly_finset_lem {R : Finset (MvPolynomial aux_sym_3077 S.auxDef_206)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    aux_sym_5085 R y s ↔ ∀ᶠ n in auxDef_11078, aux_sym_10136 R (S.aux_decl_411 n) (aux_sym_317 n y) (aux_sym_317 n s) := by
  unfold aux_sym_10136
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.aeval_lem_2.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show aux_sym_317 n (Sum.elim y s) = Sum.elim (aux_sym_317 n y) (aux_sym_317 n s) from funext fun i => by cases i <;> rfl]
theorem eventually_aeval_eq_of_mvpoly_lem_4 [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.auxDef_206) :
    ∀ᶠ n in auxDef_11078, aux_sym_317 n (fun i => aeval y (A i)) = fun i => eval (aux_sym_317 n y) (S.aux_decl_411 n (A i)) :=
  (eventually_all.2 fun i => S.eventually_aeval_eq_of_mvpoly_lem_6 y (A i)).mono fun _ => funext
theorem aux_mem_lem_1021 {G : MvPolynomial τ S.auxDef_206} {n : ℕ} {F : IntermediateField ℚ aux_sym_7787}
    (h : ∀ a ∈ G.coeffs, aux_sym_5381 (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.aux_decl_411 n G).coeff α ∈ F := by
  rw [aux_decl_411, coeff_eq_lem_59]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem of_mvpoly_lem_229 {P : MvPolynomial aux_sym_3077 S.auxDef_206} {e : ℕ × ℕ} (h : AuxNs6196 P e) (n : ℕ) : AuxNs6196 (S.aux_decl_411 n P) e :=
  fun _ a => h.map (algebraMap S.auxDef_206 Q) (aux_ne_zero_lem_212 a)
theorem aux_lem_10371 (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : aux_sym_3077) :
    Sum.elim (aux_sym_283 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (eval_eq_of_mvpoly_lem_5 _ _ _).symm⟩, ⟨_, rfl⟩]
end AuxNs274

theorem aux_lem_27024 : auxDef_13396 := fun pp δ S f hf j l ψ R A e aux_sym_3150 hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := number_field_mvpoly_ne_zero_lem_3 pp aux_sym_3150.pos.2
  choose! aux_sym_2418 hP using aux_sym_3150.fld_2771
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := aux_le_lem_10548 (R.sup fun P => (aux_sym_2418 P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in auxDef_11078, aux_sym_317 n ((f.pow l).aux_sym_387 y) = ((S.d n).f.up (S.d n).σ)^[l] (aux_sym_317 n y) := fun y =>
    ((S.eventually_aeval_eq_of_mvpoly_lem_4 y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in auxDef_11078, ∀ z : aux_sym_3077 → aux_sym_7787, aux_sym_10136 R (S.aux_decl_411 n) (z ∘ .inl) (z ∘ .inr) →
      aux_sym_10136 R (S.aux_decl_411 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.aux_decl_411 n (ψ.F i)) :=
    eventually_lem_14 fun z : aux_sym_3077 → Q => eventually_lem_4 fun q => by
      filter_upwards [S.eventually_iff_of_mvpoly_finset_lem.1 (aux_sym_3150.aux_sym_10831 (z ∘ .inl) (z ∘ .inr) (S.eventually_iff_of_mvpoly_finset_lem.2 q)), h0 (z ∘ .inl),
        S.eventually_aeval_eq_of_mvpoly_lem_4 (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (aux_sym_10136 R (S.aux_decl_411 n)) b c).mp a
  have h2 : ∀ᶠ n in auxDef_11078, ∀ z : aux_sym_3077 → aux_sym_7787, (∀ s, aux_sym_10136 R (S.aux_decl_411 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      aux_sym_10136 R (S.aux_decl_411 n) (z ∘ .inl) (z ∘ .inr) := eventually_lem_14 fun z : aux_sym_3077 → Q => eventually_lem_4 fun q =>
    S.eventually_iff_of_mvpoly_finset_lem.1 (aux_sym_3150.base' (z ∘ .inl) (z ∘ .inr) fun s => S.eventually_iff_of_mvpoly_finset_lem.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (aux_sym_10136 R (S.aux_decl_411 n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in auxDef_11078, ∀ s : Fin 2 → aux_sym_7787, (∀ i, eval s (S.aux_decl_411 n (ψ.F i)) = 0) → s = 0 :=
    eventually_lem_14 fun s : Fin 2 → Q => eventually_lem_4 fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.aux_ne_zero_lem_715 s0 (funext fun i =>
        S.aeval_lem_2.2 (q.mono fun _ a => a i))
      exact aux_eq_zero_lem_498.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in auxDef_11078, ∀ z : aux_sym_3077 → aux_sym_7787, (∃ t ∈ (S.d n).C.X (S.aux_sym_5807 n j),
      z = Sum.elim (aux_sym_283 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      aux_sym_10136 R (S.aux_decl_411 n) (z ∘ .inl) fun i => eval z (S.aux_decl_411 n (A i)) := eventually_lem_14 fun z : aux_sym_3077 → Q => eventually_lem_4 fun q => by
    let z' : aux_sym_3077 → S.auxDef_206 := fun i => ⟨z i, S.mem_of_eventually_lem (q.mono fun n ⟨t, _, a⟩ => by
      have := S.aux_lem_10371 n j t i
      rwa [← a] at this)⟩
    have w := (aux_iff_lem_560 (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.auxDef_206 Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.eval_eq_lem z' (A i)] at w
    exact ((S.eventually_iff_of_mvpoly_finset_lem.1 w).and (S.eventually_aeval_eq_of_mvpoly_lem_4 z A)).mono fun n a => (congrArg (aux_sym_10136 R (S.aux_decl_411 n) _) a.2).mp a.1
  have key : ∀ᶠ n in auxDef_11078, (∀ t s, aux_sym_10136 R (S.aux_decl_411 n) (aux_sym_283 (S.ι n j) t) s) ∨ ∃ c : Fin 2 → aux_sym_7787, c ≠ 0 ∧
      ∀ t : Fin 2 → aux_sym_7787, ∑ i, c i * eval (Sum.elim (aux_sym_283 (S.ι n j) t) t) (S.aux_decl_411 n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.eventually_le_lem_29 j 0, aux_lem_13779 n₀] with n h1 h2 h3 h4 ext mem aux_sym_5807 ge
    obtain ⟨T, card, aux_sym_8380, hT⟩ := pre (E n).F (algebraMap _ aux_sym_7787) (fun i => S.aux_decl_411 n (ψ.F i))
      (fun i => S.aux_lem_27388 (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.aux_mem_lem_1021 (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.aux_sym_5807 n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.aux_decl_92.map (S.d n).σ).aux_sym_47 from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine aux_sym_3421 ((S.d n).f.aux_decl_92.map (S.d n).σ) (S.aux_sym_297 n j).hom.1 ((aux_lem_20866 (S.d n).σ).2 ((S.d n).C.gen _ le).1) aux_sym_3150.pos.1 ?_
      (fun P r => ⟨aux_sym_2418 P, Finset.le_sup (f := fun P => (aux_sym_2418 P).1) r, S.of_mvpoly_lem_229 (hP P r) n⟩)
      (ψ := fun s i => eval s (S.aux_decl_411 n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.of_mvpoly_lem_229 (hA i) n) aux_sym_8380 ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).aux_sym_95 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.aux_sym_297 n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have aux_sym_9551 : aux_sym_283 (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.aux_sym_5807 n j)).ι i) :=
        funext fun i => eval_eq_of_mvpoly_lem_5 _ _ _
      have it := fun a => (congrArg _ aux_sym_9551).trans (eq_of_ring_hom_lem_340 (S.d n).f.aux_decl_92 (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((eq_of_ring_hom_lem_349 _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (aux_sym_283 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.aux_decl_411 n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.aux_mem_lem_1021 (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.aux_lem_10371 n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (aux_iff_lem_560 (L := Q)).1 (S.eventually_iff_of_mvpoly_finset_lem.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (aux_sym_10136 R (S.aux_decl_411 n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := eventually_eq_lem_3 c
  refine .inr (sum_ne_zero_of_ring_hom_lem (algebraMap S.auxDef_206 Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (aux_eq_zero_lem_498 (K := aux_sym_7787))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.auxDef_206 Q (eval z (A 0)) = _ from S.eval_eq_lem z _,
    show algebraMap S.auxDef_206 Q (eval z (A 1)) = _ from S.eval_eq_lem z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine eventually_iff_lem_7.2 ?_
  filter_upwards [hc, e', hz, eventually_eq_lem_37 (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), eventually_eq_lem_26 (c' 0) (aeval w (A 0)),
    eventually_eq_lem_26 (c' 1) (aeval w (A 1)), S.eventually_aeval_eq_of_mvpoly_lem_6 w (A 0), S.eventually_aeval_eq_of_mvpoly_lem_6 w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ aux_sym_8663)) (aux_sym_1252.trans (congrArg _ aux_sym_1726))).trans this)

end
end aux_sym_10004.AuxNs3998
