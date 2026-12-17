module

public import Proofs.Topology.FilterDistFinset2
public import Proofs.Topology.TendstoEventuallyNhdsEqZero3

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051.aux_sym_9507
variable {g k : ℕ} {Q : Type}

def auxDef_4510 (i : Fin 2) (a n : Fin g) : AuxNs2966 g := fun t => if t = i then a else n

theorem aux_eq_lem_13769 (i : Fin 2) (a n : Fin g) (b : Bool) :
    auxDef_7949 (auxDef_4510 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [auxDef_7949, auxDef_4510, this]

theorem aux_eq_lem_1425 (v : AuxNs4045 g) : ∃ s l, auxDef_7949 s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨auxDef_4510 i (Fin.last g) n, (i, true), by simp [aux_eq_lem_13769]⟩
  | cast a => exact ⟨auxDef_4510 i a n, (i, false), by simp [aux_eq_lem_13769]⟩

theorem aux_iff_lem_539 (e : AuxNs4045 g → Q) :
    (∀ s i, e (auxDef_7949 s (i, true)) = e (auxDef_7949 s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [aux_eq_lem_13769] using h (auxDef_4510 i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem aux_eq_lem_11145 : aux_decl_423 (fun _ : AuxNs2966 g => aux_sym_4875 Q) = aux_sym_51 g Q := by
  funext x
  have key : ∀ e : AuxNs4045 g → Q, ((∀ p, e (auxDef_172 p) = x p) ∧
      ∀ s i, e (auxDef_7949 s (i, true)) = e (auxDef_7949 s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [aux_iff_lem_539]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [aux_decl_423, aux_sym_4875, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, aux_sym_51]

theorem sum_eq_lem_510 {ι : Type} [Fintype ι] [DecidableEq ι] (B : AuxNs2966 g → ι → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => ∑ i, B s i) = ∑ i : AuxNs2966 g → ι, aux_decl_423 fun s => B s (i s) := by
  funext x
  simp only [aux_decl_423, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem aux_eq_zero_lem_1861 {B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ} {s : AuxNs2966 g} (h : B s = 0) : aux_decl_423 B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem aux_eq_lem_1218 (c : AuxNs2966 g → Prop) [DecidablePred c] (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) :
    aux_decl_423 (fun s => if c s then B s else 0) = if ∀ s, c s then aux_decl_423 B else 0 := by
  split_ifs with h
  · exact congrArg aux_decl_423 (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact aux_eq_zero_lem_1861 (s := s) (if_neg hs)

theorem sum_prod_le_lem_9 (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (x) :
    |(aux_decl_423 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (AuxNs4045 g → Q) → AuxNs2966 g → aux_sym_7379 → Q := fun e s l => e (auxDef_7949 s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := aux_eq_lem_1425 v
    exact congrFun (congrFun h s) l
  have h1 : |(aux_decl_423 B x : ℝ)| ≤ ∑ e : AuxNs4045 g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [aux_decl_423, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : AuxNs2966 g → aux_sym_7379 → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : AuxNs2966 g → aux_sym_7379 → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem aux_lem_22171 (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) :
    AuxNs2818 (push auxDef_172 (aux_decl_423 B)) (aux_decl_529 fun s => push (auxDef_7949 s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, auxDef_172 p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [sum_eq_lem_854]
  simp only [Finset.sum_apply, prod_eq_lem_119, push, aux_decl_529, aux_decl_423]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem sum_le_lem_450 {P : Type} (F : AuxStruct18 P) (B : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (Φ : AuxNs4045 g → P) :
    F.val (aux_sym_2072 (aux_decl_423 B) (Φ ∘ auxDef_172)) ≤ ∑ s, F.val (aux_sym_2072 (B s) (Φ ∘ auxDef_7949 s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' auxDef_172 (aux_decl_423 B) Φ]
    refine (F.aux_sym_81 (aux_lem_22171 B).aux_sym_81 Φ).trans_eq ?_
    rw [F.aux_decl_529 _ (fun s => aux_ne_zero_lem_129 (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [aux_eq_zero_lem_1861 hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.aux_sym_189 _

omit [Fintype Q] in
theorem aux_eq_lem_4778 (n : ℕ) (x : aux_sym_340 g → Fin n → Q) :
    aux_sym_9569 n (aux_sym_51 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [aux_sym_9569, aux_sym_51, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem aux_eq_lem_7179 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : aux_sym_340 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : aux_sym_340 a → Fin n → Q,
      aux_sym_9569 n (aux_sym_51 a Q) x = aux_sym_9569 j (aux_sym_51 (a * h) (Fin k → Q)) fun e => r e (x (aux_decl_670 e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [aux_eq_lem_4778, aux_eq_lem_4778]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [aux_decl_670]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [aux_decl_670, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end AuxNs1051.aux_sym_9507

end aux_sym_4249
