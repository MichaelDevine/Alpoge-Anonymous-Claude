module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Topology.TendstoEventuallyNhdsEqZero

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051.aux_sym_9507
variable {g k : ℕ} {Q : Type}

def auxDef_4510 (i : Fin 2) (a n : Fin g) : AuxNs2966 g := fun t => if t = i then a else n

theorem aux_eq_lem_13769 (i : Fin 2) (a n : Fin g) (b : Bool) :
    auxDef_7949 (auxDef_4510 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [auxDef_7949, auxDef_4510, hi]

theorem aux_eq_lem_1425 (v : AuxNs4045 g) : ∃ s l, auxDef_7949 s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨auxDef_4510 i a n, (i, false), by simp [aux_eq_lem_13769]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨auxDef_4510 i (Fin.last g) n, (i, true), by simp [aux_eq_lem_13769]⟩

theorem aux_iff_lem_539 (e : AuxNs4045 g → Q) :
    (∀ s i, e (auxDef_7949 s (i, true)) = e (auxDef_7949 s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (auxDef_4510 i a n) i
      simp only [aux_eq_lem_13769, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem aux_eq_lem_11145 : aux_decl_423 (fun _ : AuxNs2966 g => aux_sym_4875 Q) = aux_sym_51 g Q := by
  funext x
  have h_step_12338 : ∀ e : AuxNs4045 g → Q,
      (if ∀ p, e (auxDef_172 p) = x p then ∏ s : AuxNs2966 g, aux_sym_4875 Q (fun l => e (auxDef_7949 s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then aux_sym_51 g Q x else 0 := by
    intro e
    simp only [aux_sym_4875, Fintype.prod_boole, aux_iff_lem_539, aux_sym_51, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [aux_decl_423, h_step_12338, sum_ite_eq', mem_univ, ite_true]

theorem sum_eq_lem_510 {ι : Type} [Fintype ι] [DecidableEq ι] (B : AuxNs2966 g → ι → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => ∑ i, B s i) = ∑ i : AuxNs2966 g → ι, aux_decl_423 fun s => B s (i s) := by
  funext x
  simp only [aux_decl_423, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem aux_eq_zero_lem_1861 {B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ} {s : AuxNs2966 g} (h : B s = 0) : aux_decl_423 B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem aux_eq_lem_1218 (c : AuxNs2966 g → Prop) [DecidablePred c] (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => if c s then B s else 0) = if ∀ s, c s then aux_decl_423 B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact aux_eq_zero_lem_1861 (s := s) (by simp [hs])

theorem sum_prod_le_lem_9 (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (x) : |(aux_decl_423 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : AuxNs4045 g → Q) (s : AuxNs2966 g) (l : aux_sym_7379) => e (auxDef_7949 s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := aux_eq_lem_1425 v
    exact congrFun (congrFun h s) l
  calc |(aux_decl_423 B x : ℝ)| ≤ ∑ e : AuxNs4045 g → Q, ∏ s, |(B s (fun l => e (auxDef_7949 s l)) : ℝ)| := by
        rw [aux_decl_423, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : AuxNs2966 g → aux_sym_7379 → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : AuxNs2966 g → aux_sym_7379 → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem aux_lem_22171 (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) :
    AuxNs2818 (push auxDef_172 (aux_decl_423 B)) (aux_decl_529 fun s => push (auxDef_7949 s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, auxDef_172 p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [sum_eq_lem_854 fun (v : AuxNs4045 g) (q : Q) (x : aux_sym_340 g → Q) (y : AuxNs2966 g → aux_sym_7379 → Q) =>
    if y = fun _ _ => q then (if ∀ p, auxDef_172 p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, aux_decl_423, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (prod_eq_lem_119 (Y := fun _ => AuxNs2966 g → aux_sym_7379 → Q)
    (fun (v : AuxNs4045 g) (x : aux_sym_340 g → Q) => if ∀ p, auxDef_172 p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem sum_le_lem_450 {P : Type} (F : AuxStruct18 P) (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (Φ : AuxNs4045 g → P) :
    F.val (aux_sym_2072 (aux_decl_423 B) (Φ ∘ auxDef_172)) ≤ ∑ s, F.val (aux_sym_2072 (B s) (Φ ∘ auxDef_7949 s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.aux_sym_81 (aux_lem_22171 B).aux_sym_81 Φ).trans_eq ?_
    rw [F.aux_decl_529 _ fun s => aux_ne_zero_lem_129 (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [aux_eq_zero_lem_1861 (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.aux_sym_189 _

omit [Fintype Q] in
theorem aux_eq_lem_4778 (n : ℕ) (x : aux_sym_340 g → Fin n → Q) :
    aux_sym_9569 n (aux_sym_51 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [aux_sym_9569, aux_sym_51, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem aux_eq_lem_7179 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : aux_sym_340 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : aux_sym_340 a → Fin n → Q,
      aux_sym_9569 n (aux_sym_51 a Q) x = aux_sym_9569 j (aux_sym_51 (a * h) (Fin k → Q)) fun e => r e (x (aux_decl_670 e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [aux_eq_lem_4778, aux_eq_lem_4778]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [aux_decl_670]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [aux_decl_670, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end AuxNs1051.aux_sym_9507

end aux_sym_4249
