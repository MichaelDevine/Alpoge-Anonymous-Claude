module

public import Proofs.Matrix.MatrixTendstoNhds

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace aux_sym_4249

variable {N : Type} [AuxClass N] {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N} {ρ κ ρ' κ' : Type}

structure aux_sym_8500 (Q : aux_sym_1917 N → Prop) where
  x : aux_sym_1917 N
  mem : Q x
  β : ℝ

namespace aux_sym_8500
instance : Preorder (aux_sym_8500 Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def aux_sym_76 (ϑ : ℝ) (l : aux_sym_8500 Q) : aux_sym_8500 Q := ⟨l.x, l.mem, l.β + ϑ⟩
def aux_sym_376 (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : aux_sym_10109 N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def aux_decl_128 (f : auxDef_6965 N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : ℝ :=
  f ((aux_sym_376 v l).aux_sym_3054 φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem aux_eq_lem_58 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f φ v l = f ((aux_sym_376 v l).aux_sym_3054 φ) + Fintype.card ρ * φ := by
  unfold aux_decl_128
  congr!

variable (hz : Q aux_sym_1917.aux_sym_256) (h : AuxNs263 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_26596 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : ((aux_sym_376 v l).aux_sym_3054 φ).AuxNs91 Q :=
  aux_sym_10109.aux_lem_26596 hz (fun i => (l i).mem) φ
include h

theorem card_eq_lem [DecidableEq ρ] (φ : ℝ) :
    f (aux_sym_10109.aux_decl_431 (fun _ : ρ => aux_sym_1917.aux_sym_256) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem aux_sym_5478 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : aux_decl_128 f φ v l = 0 := by
  classical
  have hd : (aux_sym_10109.aux_decl_431 (fun _ : ρ => aux_sym_1917.aux_sym_256) fun _ => -φ).AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hz) _
  rw [aux_eq_lem_58, ← h.aux_eq_lem_16501 (aux_lem_26596 hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, card_eq_lem hz h, neg_add_cancel]

theorem aux_sym_9589 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => aux_sym_76 (-φ) ⟨aux_sym_1917.aux_sym_256, hz, 0⟩) =
      aux_decl_128 f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [aux_eq_lem_58, aux_eq_lem_58, le_antisymm
    (h.aux_le_lem_4188 (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.aux_le_lem_4188 (aux_lem_26596 hz φ' _ _) (aux_lem_26596 hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_376, aux_sym_76, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_376, aux_sym_76]

theorem aux_sym_3003 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f (φ - ϑ) v (fun i => aux_sym_76 ϑ (l i)) = aux_decl_128 f φ v l := by
  classical
  have e : (aux_sym_376 v fun i => aux_sym_76 ϑ (l i)).aux_sym_3054 (φ - ϑ) =
      ((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_2890 fun i => ((aux_sym_376 v l).aux_sym_3054 φ).β i + ϑ := by
    simp only [aux_sym_10109.aux_sym_3054, aux_sym_10109.aux_sym_2890, aux_sym_376, aux_sym_76]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [aux_eq_lem_58, aux_eq_lem_58, e, h.raise _ _ (aux_lem_26596 hz φ v l)]
  ring

theorem of_matrix_lem_120 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → aux_sym_8500 Q) :
    (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)).AuxNs91 Q ∧
    f ((aux_sym_376 (fromBlocks v w 0 v') (Sum.elim l l')).aux_sym_3054 φ) =
      f (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)) := by
  have hb : (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)).AuxNs91 Q :=
    (aux_lem_26596 hz φ v l).aux_sym_55 (aux_lem_26596 hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [aux_sym_10109.aux_sym_3054, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.aux_eq_lem_16501 hb (aux_lem_26596 hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_10109.aux_sym_55, aux_sym_376, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem aux_sym_7079 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → aux_sym_8500 Q) :
    aux_decl_128 f φ (fromBlocks v 0 0 v') (Sum.elim l l') = aux_decl_128 f φ v l + aux_decl_128 f φ v' l' := by
  classical
  have e := h.add _ _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l')
  rw [aux_eq_lem_58, aux_eq_lem_58, aux_eq_lem_58, (of_matrix_lem_120 hz h φ v l 0 v' l').2, fromCols_zero, ← aux_sym_10109.aux_sym_39, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem aux_sym_6062 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → aux_sym_8500 Q) : aux_decl_128 f φ v l + aux_decl_128 f φ v' l' ≤ aux_decl_128 f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := of_matrix_lem_120 hz h φ v l w v' l'
  have := h.aux_sym_9805 _ _ _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l') hb
  rw [h.add _ _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l')] at this
  rw [aux_eq_lem_58, aux_eq_lem_58, aux_eq_lem_58, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem aux_sym_4459 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (q : Matrix κ κ' ℤ) (l' : κ' → aux_sym_8500 Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : aux_decl_128 f φ (v * q) l' ≤ aux_decl_128 f φ v l := by
  classical
  rw [aux_eq_lem_58, aux_eq_lem_58, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [aux_sym_10109.aux_sym_3054, aux_sym_376, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem aux_sym_4239 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f φ (p * v) l ≤ aux_decl_128 f φ v l := by
  classical
  have hd : (aux_sym_10109.aux_decl_431 (fun _ : ρ => aux_sym_1917.aux_sym_256) fun _ => -φ).AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hz) _
  have hd' : (aux_sym_10109.aux_decl_431 (fun _ : ρ' => aux_sym_1917.aux_sym_256) fun _ => -φ).AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hz) _
  have hb := hd.aux_sym_55 (u := fromCols v 0) (aux_lem_26596 hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [aux_sym_10109.aux_sym_3054, one_apply], fun _ => rfl⟩
  have h₁ := h.aux_sym_9805 _ _ _ hd (aux_lem_26596 hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((aux_lem_26596 hz φ v l).aux_sym_39 hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [aux_sym_10109.aux_sym_55, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_decl_431, aux_sym_10109.aux_sym_3054, aux_sym_376, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [aux_sym_10109.aux_sym_55, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_decl_431, aux_sym_10109.aux_sym_3054, aux_sym_376, one_apply])
  rw [h.add _ _ hd (aux_lem_26596 hz φ _ l), card_eq_lem hz h] at h₁
  rw [h.add _ _ (aux_lem_26596 hz φ v l) hd', card_eq_lem hz h] at h₂
  rw [aux_eq_lem_58, aux_eq_lem_58]
  linarith

theorem aux_lem_197 (φ : ℝ) (l : aux_sym_8500 Q) :
    aux_decl_128 f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (aux_sym_10109.aux_sym_352 l.x aux_sym_1917.aux_sym_256 (-φ - l.β)) - (-φ - l.β) := by
  rw [aux_eq_lem_58, ← h.aux_eq_lem_16501 (aux_lem_26596 hz φ _ fun _ => l) (aux_sym_10109.aux_lem_12895 l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.aux_eq_lem_14935 l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end aux_sym_8500

theorem AuxNs263.aux_le_lem_9179 (h : AuxNs263 Q f) {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (aux_sym_10109.aux_sym_352 x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.aux_le_lem_4188 (aux_sym_10109.aux_lem_12895 hx hx' 0 ϑ) (aux_sym_10109.aux_lem_4578 (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem AuxNs144.aux_sym_7486 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) (l : aux_sym_8500 Q) :
    Tendsto (fun φ => aux_sym_8500.aux_decl_128 f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (aux_sym_8500.aux_lem_197 hQ.zero hf.aux_sym_8186 φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.aux_sym_8186.aux_le_lem_9179 l.mem hQ.zero _))
    (fun φ => (hf.aux_le_lem_8278 hQ h l.mem _).1) ((tendsto_nhds_lem_140 _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def AuxNs144.auxDef_6115 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) : AuxNs5589 (aux_sym_8500 Q) where
  o := ⟨aux_sym_1917.aux_sym_256, hQ.zero, 0⟩
  sh := aux_sym_8500.aux_sym_76
  aux_sym_449 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  aux_sym_9039 _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  aux_sym_9410 _ := ⟨rfl, (add_zero _).le⟩
  aux_sym_9354 _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := aux_sym_8500.aux_decl_128 f
  aux_sym_5478 φ := aux_sym_8500.aux_sym_5478 hQ.zero hf.aux_sym_8186 φ
  aux_sym_9589 _ _ hφ := aux_sym_8500.aux_sym_9589 hQ.zero hf.aux_sym_8186 hφ
  aux_sym_3003 φ ϑ := aux_sym_8500.aux_sym_3003 hQ.zero hf.aux_sym_8186 φ ϑ
  aux_sym_7079 φ := aux_sym_8500.aux_sym_7079 hQ.zero hf.aux_sym_8186 φ
  aux_sym_4459 φ := aux_sym_8500.aux_sym_4459 hQ.zero hf.aux_sym_8186 φ
  aux_sym_4239 φ := aux_sym_8500.aux_sym_4239 hQ.zero hf.aux_sym_8186 φ
  aux_sym_6062 φ := aux_sym_8500.aux_sym_6062 hQ.zero hf.aux_sym_8186 φ
  aux_sym_7486 := hf.aux_sym_7486 hQ h

end aux_sym_4249
