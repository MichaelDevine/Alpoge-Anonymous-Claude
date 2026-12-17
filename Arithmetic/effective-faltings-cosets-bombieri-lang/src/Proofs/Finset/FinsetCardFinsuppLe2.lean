module

public import Proofs.ZMod.ZmodFinsetCard8
public import Proofs.ZMod.ZmodFinsetCardLt
public import Proofs.Finset.FinsetCardFinsupp

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5826
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma card_le_lem_434 (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (hd : ∀ i, aux_sym_9419 (ad · i)) :
    ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, aux_sym_8261 (y (x g) c) ≤ m) →
        Θ x = aux_sym_257 H D vr fun g c => aux_sym_8261 (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : zmodDef T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, aux_decl_383 vr n j < 2 ^ w := fun n hn j =>
    (card_le_lem_74 vr hn j).trans_lt (by simpa using hm)
  let off := aux_decl_383 vr fun (_ : zmodDef T) _ => D
  have aux_sym_10018 := card_sum_le_lem_41 (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).aux_sym_9758 Sum.inl) fun _ _ => aux_sym_9419.aux_sym_353 _
  have aux_sym_7302 := aux_lem_30929 (T := T) (card_lem_107 fun j : Fin (r + 1) =>
    aux_le_lem_9875 (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => aux_sym_9419.aux_sym_353 _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := aux_le_lem_1504 (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => aux_sym_9419.aux_sym_353 _)
    (fun i => (hd i).aux_sym_9758 Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, aux_sym_267.mono (sum_lem_71 (aux_lem_7235 aux_sym_10018 (aux_lem_7235 aux_sym_7302 hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => aux_sym_8261 (y (x g) c)
  let b₀ : zmodDef T → B → F := fun _ p => aux_sym_7789 w (aux_decl_383 vr n p.1) p.2
  have hb : ∀ g j, aux_sym_8261 (fun i => b₀ g (j, i)) = aux_decl_383 vr n j := fun g j => aux_sym_845 (small n hy j)
  have h_step_34689 : ∀ b : zmodDef T → B → F, (∀ j g, aux_sym_8261 (fun i => b g (j, i)) = aux_decl_383 vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (aux_sym_4108 (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (aux_eq_lem_4920 (h_step_34689 b))).trans ((sum_eq_lem_921 _ _).trans ?_)
  simp only [hb, forall_const]
  change aux_sym_294 (AuxNs6111 H D vr n) * _ = ((aux_sym_257 H D vr n : ℤ) : aux_sym_7418)
  rw [aux_sym_257]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [aux_eq_lem_2840 hw, one_mul, e _ (aux_decl_383 vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [aux_sym_7818 hw]

structure AuxNs2673 (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  fld_2677 : ∀ c, auxDef_9346 1 fun x => (sg c x : aux_sym_7418)
  fld_1196 : ∀ c k, auxDef_9346 1 fun x : R ⊕ Unit → F => aux_sym_294 (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  aux_sym_3424 : ∀ c x, aux_sym_8261 (nb c x) ≤ m

lemma card_prod_eq_lem (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : AuxNs2673 C R (r + 1) v m) (arg : C → R → zmodDef T × ι) (ad : Fin T → ι) :
    ∃ Θ : (zmodDef T → ι → F) → aux_sym_7418, AuxNs5964 (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          aux_sym_257 H D K.var fun g c => aux_sym_8261 (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : aux_sym_7418) := by
  have aux_sym_10701 := aux_lem_20457 (card_prod_lem_3 fun c => aux_lem_20789 (K.fld_2677 c).lift (arg c))
  have aux_sym_5050 := aux_lem_13951 (card_lem_107 fun p : C × Fin v => aux_lem_20789 (κ := zmodDef T × (ι ⊕ C × Fin v))
    (K.fld_1196 p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := card_le_lem_434 (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _
  refine ⟨_, aux_sym_267.mono (aux_lem_7235 aux_sym_10701 (sum_lem_71 (aux_lem_7235 aux_sym_5050 hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : zmodDef T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have h_step_34689 : ∀ b : zmodDef T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (aux_eq_lem_4920 (h_step_34689 b))).trans ((sum_eq_lem_921 _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.aux_sym_3424 c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def AuxNs2673.aux_sym_254 {C' : Type} (K : AuxNs2673 C R r v m) (f : C' → C) : AuxNs2673 C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.fld_2677 _, fun _ => K.fld_1196 _,
    fun _ => K.aux_sym_3424 _⟩

omit [Val] in
theorem finsupp_eq_lem_167 {V : Val} {s α : ℕ} {I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : AuxNs2673 (@aux_sym_1505 V) (@aux_sym_6599 V) (r + 1) v m) (hK : ∀ f x, @aux_sym_1505.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((aux_sym_8261 (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @aux_sym_4497 V _ _ _ s α Φ) : ∃ Ψ : I → (zmodDef T → ι → F) → ℤ,
      @aux_sym_4497 Val.aux_sym_209 _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : aux_sym_7418)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * aux_sym_4773 H (r + 1) (aux_sym_6377 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.aux_sym_209
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨aux_sym_2771, h_step_42604, e⟩ := card_prod_eq_lem hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.aux_sym_254 rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (zmodDef T → ι → F) → (zmodDef T → A → F) → zmodDef T → C → @aux_sym_6599 V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    aux_sym_257 H D (fun c => K.var (rel c)) fun g c => aux_sym_8261 (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      aux_sym_267.mono (sum_lem_71 h_step_42604) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have aux_sym_1626 : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [aux_sym_1626, AuxNs2673.aux_sym_254]
  · rw [← hΦ, hΘ, mul_sum, aux_sym_4773, sum_eq_of_finset_lem_5, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (finsupp_prod_lem hH _ _ _).symm

end
end aux_sym_4249.AuxNs385.AuxNs5826
