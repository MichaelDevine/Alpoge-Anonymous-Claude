module
public import Proofs.ZMod.ZmodFinsetCard33
public import Proofs.ZMod.ZmodFinsetCardLt2
public import Proofs.Finset.FinsetCardFinsupp6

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
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, aux_sym_9419 fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).aux_sym_9758 _
  have ho : ∀ j k, aux_sym_9419 fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.aux_sym_9419.aux_sym_353 _
  have hd' : ∀ i, aux_sym_9419 fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).aux_sym_9758 _
  have hB : card (zmodDef T) = 2 ^ T := by simp [zmodDef]
  have hoff : ∀ j, aux_decl_383 vr (fun (_ : zmodDef T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using card_le_lem_74 vr (n := fun (_ : zmodDef T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨h_step_11655, h3, aux_sym_7858⟩ := aux_le_lem_1504 (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := aux_decl_383 vr (fun (_ : zmodDef T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := card_sum_le_lem_41 (T := T) vr hy' ho
  have h2 := aux_lem_30929 (T := T) (card_lem_107 fun j => aux_le_lem_9875 (fun k => ho j k) (H 0)
    (aux_decl_383 vr (fun (_ : zmodDef T) _ => D) j) (H j))
  refine ⟨_, aux_lem_11290 (sum_lem_71 (aux_lem_7235 (aux_lem_7235 h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : zmodDef T → C → ℕ := fun g c => aux_sym_8261 (y (x g) c) with hn
    have hN : ∀ j, aux_decl_383 vr n j < 2 ^ w := fun j => by
      have := card_le_lem_74 vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let aux_sym_3389 : zmodDef T → Fin (r + 1) × Fin w → F := fun _ q => aux_sym_7789 w (aux_decl_383 vr n q.1) q.2
    have aux_sym_989 : ∀ g j, aux_sym_8261 (fun k => aux_sym_3389 g (j, k)) = aux_decl_383 vr n j := fun g j => aux_sym_845 (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single aux_sym_3389 (fun b _ hb => ?_) (by simp)]
    · rw [aux_eq_lem_2840 (fun j g => by rw [aux_sym_989 g]; rfl), one_mul]
      by_cases hW : AuxNs6111 H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [aux_eq_lem_2840 (fun g j => by rw [aux_sym_989 g]; exact hW j), one_mul,
          aux_sym_7858 _ (aux_decl_383 vr n (Fin.last r)) (fun g => hx g) (fun g => aux_sym_989 g _) (by omega) (by rw [h0] at hl; omega)]
        simp [aux_sym_257, hW]
      · rw [aux_sym_7818 (fun h => hW fun j => by simpa [aux_sym_989] using h 0 j), zero_mul]
        simp [aux_sym_257, hW]
    · rw [aux_sym_7818, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (aux_injective_lem_145 ((hP q.1 g).trans (aux_sym_989 g q.1).symm)) q.2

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
  classical
  have hy : ∀ c i, aux_sym_9419 fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.aux_sym_9419.aux_sym_353 _
  have hd : ∀ i, aux_sym_9419 fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.aux_sym_9419.aux_sym_353 _
  obtain ⟨h_step_11241, h_step_21315, em⟩ := card_le_lem_434 (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : aux_sym_5976 (card C * (card (Fin v) * 1)) fun q : zmodDef T × (ι ⊕ C × Fin v) → F =>
      aux_sym_294 (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    card_lem_107 fun c => card_lem_107 fun k => aux_lem_33111 (aux_lem_20789 (aux_sym_5976.lift (K.fld_1196 c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : aux_sym_5976 (card C * 1) fun q : zmodDef T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : aux_sym_7418) :=
    card_prod_lem_3 fun c => aux_lem_20789 (aux_sym_5976.lift (K.fld_2677 c)) (arg c)
  refine ⟨_, aux_lem_11290 (aux_lem_7235 (aux_lem_20457 hs) (sum_lem_71 (aux_lem_7235 (aux_lem_13951 hc) h_step_21315))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let aux_sym_3389 : zmodDef T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single aux_sym_3389 (fun b _ hb => ?_) (by simp)]
    · rw [aux_eq_lem_2840 (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.aux_sym_3424 c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [aux_sym_7818, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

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
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, aux_sym_10149, _, _, arg, rel, hA, h_step_9951, hΘ⟩, hd⟩ := h
  have h_step_34844 : 2 ^ T * (card aux_sym_10149 * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h_step_9951)) hm
  obtain ⟨h_step_27464, h_step_52051, aux_sym_4369⟩ := @card_prod_eq_lem Val.aux_sym_209 (((E ⊕ Fin T) ⊕ ι) ⊕ A) aux_sym_10149 (@aux_sym_6599 V) _ T r v w m D h₀ H hH h0 hw h_step_34844 hD
    (K.aux_sym_254 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : zmodDef T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      aux_sym_257 H D (fun c => K.var (rel c)) fun g c => aux_sym_8261 (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : zmodDef T → A → F, h_step_27464 fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @aux_lem_11290 Val.aux_sym_209 _ _ _ _ _ _ (@sum_lem_71 Val.aux_sym_209 _ _ _ A _ _ h_step_52051) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) h_step_9951
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [aux_sym_4369 _ fun g j => rfl]
    simp only [key, AuxNs2673.aux_sym_254]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, aux_sym_4773, sum_eq_of_finset_lem_5, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← aux_sym_4773, finsupp_prod_lem hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end aux_sym_4249.AuxNs385.AuxNs5826
