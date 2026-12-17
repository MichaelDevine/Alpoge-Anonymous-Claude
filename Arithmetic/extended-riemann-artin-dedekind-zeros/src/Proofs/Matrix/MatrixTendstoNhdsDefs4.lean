module
public import Proofs.Integration.IntegralMatrixTendsto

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
  unfold aux_decl_128; congr!

variable (hz : Q aux_sym_1917.aux_sym_256) (h : AuxNs263 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_26596 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : ((aux_sym_376 v l).aux_sym_3054 φ).AuxNs91 Q :=
  aux_sym_10109.aux_lem_26596 hz (fun i => (l i).mem) φ
include h

theorem card_eq_lem [DecidableEq ρ] (φ : ℝ) :
    f (aux_sym_10109.aux_decl_431 (fun _ : ρ => aux_sym_1917.aux_sym_256) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem aux_sym_5478 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) : aux_decl_128 f φ v l = 0 := by
  classical
  rw [aux_eq_lem_58, ← h.aux_eq_lem_16501 (aux_lem_26596 hz φ v l) (aux_sym_10109.aux_lem_4578 (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    card_eq_lem hz h]
  ring

theorem aux_sym_9589 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => aux_sym_76 (-φ) ⟨aux_sym_1917.aux_sym_256, hz, 0⟩) =
      aux_decl_128 f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := aux_lem_26596 hz φ v l
  have hs' := aux_lem_26596 hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => aux_sym_76 (-φ) ⟨aux_sym_1917.aux_sym_256, hz, 0⟩)
  have h₁ := h.aux_le_lem_4188 hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_376, aux_sym_76])
  have h₂ := h.aux_le_lem_4188 hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_376, aux_sym_76, hφ])
  rw [aux_eq_lem_58, aux_eq_lem_58, le_antisymm h₂ h₁]; ring

theorem aux_sym_3003 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f (φ - ϑ) v (fun i => aux_sym_76 ϑ (l i)) = aux_decl_128 f φ v l := by
  classical
  have e : (aux_sym_376 v fun i => aux_sym_76 ϑ (l i)).aux_sym_3054 (φ - ϑ) =
      ((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_2890 fun i => ((aux_sym_376 v l).aux_sym_3054 φ).β i + ϑ := by
    simp only [aux_sym_10109.aux_sym_3054, aux_sym_376, aux_sym_76, aux_sym_10109.aux_sym_2890, aux_sym_10109.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [aux_eq_lem_58, aux_eq_lem_58, e, h.raise _ ϑ (aux_lem_26596 hz φ v l)]; ring

theorem of_matrix_lem_120 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → aux_sym_8500 Q) :
    (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)).AuxNs91 Q ∧
    f ((aux_sym_376 (fromBlocks v w 0 v') (Sum.elim l l')).aux_sym_3054 φ) =
      f (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)) := by
  have hb : (((aux_sym_376 v l).aux_sym_3054 φ).aux_sym_55 (fromCols w 0) ((aux_sym_376 v' l').aux_sym_3054 φ)).AuxNs91 Q :=
    (aux_lem_26596 hz φ v l).aux_sym_55 (aux_lem_26596 hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [aux_sym_10109.aux_sym_3054, one_apply], fun k => by simp⟩
  refine ⟨hb, h.aux_eq_lem_16501 hb (aux_lem_26596 hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [aux_sym_10109.aux_sym_3054, aux_sym_10109.aux_sym_55, aux_sym_376, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem aux_sym_7079 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → aux_sym_8500 Q) :
    aux_decl_128 f φ (fromBlocks v 0 0 v') (Sum.elim l l') = aux_decl_128 f φ v l + aux_decl_128 f φ v' l' := by
  classical
  have ha := h.add _ _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l')
  rw [aux_sym_10109.aux_sym_39, ← fromCols_zero] at ha
  rw [aux_eq_lem_58, aux_eq_lem_58, aux_eq_lem_58, (of_matrix_lem_120 hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem aux_sym_6062 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → aux_sym_8500 Q) : aux_decl_128 f φ v l + aux_decl_128 f φ v' l' ≤ aux_decl_128 f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := of_matrix_lem_120 hz h φ v l w v' l'
  have ht := (h.add _ _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l')).symm.trans_le
    (h.aux_sym_9805 _ (fromCols w 0) _ (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ v' l') hb)
  rw [aux_eq_lem_58, aux_eq_lem_58, aux_eq_lem_58, hw, Fintype.card_sum]
  push_cast
  linarith

theorem aux_sym_4459 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) (q : Matrix κ κ' ℤ) (l' : κ' → aux_sym_8500 Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : aux_decl_128 f φ (v * q) l' ≤ aux_decl_128 f φ v l := by
  classical
  have := h.mono ((aux_sym_376 v l).aux_sym_3054 φ) ((aux_sym_376 (v * q) l').aux_sym_3054 φ) 1 1 (fromBlocks q 0 0 1)
    (aux_lem_26596 hz φ v l) (aux_lem_26596 hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [aux_sym_10109.aux_sym_3054, aux_sym_376, fromCols_mul_fromBlocks]) ?_
  · rw [aux_eq_lem_58, aux_eq_lem_58]; linarith
  rintro (i | i) (i' | i') aux_sym_8036
  · obtain ⟨hx, hβ⟩ := hq i i' aux_sym_8036; exact ⟨hx.symm, hβ⟩
  · exact (aux_sym_8036 rfl).elim
  · exact (aux_sym_8036 rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem aux_sym_4239 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → aux_sym_8500 Q) :
    aux_decl_128 f φ (p * v) l ≤ aux_decl_128 f φ v l := by
  classical
  have hd := aux_sym_10109.aux_lem_4578 (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := aux_sym_10109.aux_lem_4578 (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := aux_lem_26596 hz φ v l
  have hs' := aux_lem_26596 hz φ (p * v) l
  have hb : ((aux_sym_10109.aux_decl_431 (fun _ : ρ => aux_sym_1917.aux_sym_256) fun _ => -φ).aux_sym_55 (fromCols v 0)
      ((aux_sym_376 (p * v) l).aux_sym_3054 φ)).AuxNs91 Q :=
    hd₀.aux_sym_55 hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [aux_sym_10109.aux_sym_3054, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.aux_sym_39 hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.aux_sym_9805 _ (fromCols v 0) _ hd₀ hs' hb
    rw [aux_sym_10109.aux_sym_39] at h₁ h₂
    rw [← aux_sym_10109.aux_sym_39, h.add _ _ hs hd, card_eq_lem hz h] at h₁
    rw [← aux_sym_10109.aux_sym_39, h.add _ _ hd₀ hs', card_eq_lem hz h] at h₂
    rw [aux_eq_lem_58, aux_eq_lem_58]; linarith
  · simp only [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_10109.aux_sym_3054, aux_sym_10109.aux_decl_431, aux_sym_376, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') aux_sym_8036
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (aux_sym_8036 rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at aux_sym_8036

theorem aux_lem_197 (φ : ℝ) (l : aux_sym_8500 Q) :
    aux_decl_128 f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (aux_sym_10109.aux_sym_352 l.x aux_sym_1917.aux_sym_256 (-φ - l.β)) - (-φ - l.β) := by
  have e := h.aux_eq_lem_16501 (aux_sym_10109.aux_lem_12895 l.mem hz l.β (-φ))
    (aux_lem_26596 hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [aux_eq_lem_58, e, h.aux_eq_lem_14935 l.mem hz]
  simp
  ring
end aux_sym_8500

theorem AuxNs263.aux_le_lem_9179 (h : AuxNs263 Q f) {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (aux_sym_10109.aux_sym_352 x x' ϑ) := by
  have hp : (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 Q :=
    ⟨fun b => by cases b <;> simpa [aux_sym_10109.aux_sym_352], fun _ => ⟨true, fun _ => by simp [aux_sym_10109.aux_sym_352]⟩⟩
  have := h.aux_le_lem_4188 hp (aux_sym_10109.aux_lem_4578 (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_decl_431]) (fun _ => by simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_decl_431])
    (fun _ => by simp [aux_sym_10109.aux_sym_352, aux_sym_10109.aux_decl_431])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem AuxNs144.aux_sym_7486 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) (l : aux_sym_8500 Q) :
    Tendsto (fun φ => aux_sym_8500.aux_decl_128 f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_nhds_lem_140 l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.aux_sym_8186.aux_le_lem_9179 l.mem hQ.zero _)).trans_eq
      (aux_sym_8500.aux_lem_197 hQ.zero hf.aux_sym_8186 φ l).symm
  · exact (aux_sym_8500.aux_lem_197 hQ.zero hf.aux_sym_8186 φ l).trans_le (AuxNs144.aux_le_lem_8278 hQ h hf l.mem _).1

def AuxNs144.auxDef_6115 (hQ : AuxNs3830 Q) (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f) : AuxNs5589 (aux_sym_8500 Q) where
  o := ⟨aux_sym_1917.aux_sym_256, hQ.zero, 0⟩
  sh := aux_sym_8500.aux_sym_76
  aux_sym_449 _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [aux_sym_8500.aux_sym_76]; linarith)
  aux_sym_9039 _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  aux_sym_9410 _ := And.intro rfl (add_zero _).le
  aux_sym_9354 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := aux_sym_8500.aux_decl_128 f
  aux_sym_5478 φ := aux_sym_8500.aux_sym_5478 hQ.zero hf.aux_sym_8186 φ
  aux_sym_9589 _ _ hφ := aux_sym_8500.aux_sym_9589 hQ.zero hf.aux_sym_8186 hφ
  aux_sym_3003 φ ϑ := aux_sym_8500.aux_sym_3003 hQ.zero hf.aux_sym_8186 φ ϑ
  aux_sym_7079 φ := aux_sym_8500.aux_sym_7079 hQ.zero hf.aux_sym_8186 φ
  aux_sym_4459 φ := aux_sym_8500.aux_sym_4459 hQ.zero hf.aux_sym_8186 φ
  aux_sym_4239 φ := aux_sym_8500.aux_sym_4239 hQ.zero hf.aux_sym_8186 φ
  aux_sym_6062 φ := aux_sym_8500.aux_sym_6062 hQ.zero hf.aux_sym_8186 φ
  aux_sym_7486 := AuxNs144.aux_sym_7486 hQ h hf

end aux_sym_4249
