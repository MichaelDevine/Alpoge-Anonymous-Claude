module

public import Proofs.Measure.MeasurePrimeFilterDefs
public import Proofs.Measure.MeasureIntegrableIntegralLe12

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace aux_sym_4249

variable {N : Type} [AuxClass N] {Q : aux_sym_1917 N → Prop} {J f : auxDef_6965 N} {Δ : ℕ → auxDef_6965 N}
  {ρ κ ρ' κ' : Type}

namespace aux_sym_10109
def aux_sym_3054 [DecidableEq ρ] (s : aux_sym_10109 N ρ κ) (φ : ℝ) : aux_sym_10109 N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => aux_sym_1917.aux_sym_256, Sum.elim s.β fun _ => -φ⟩
def aux_sym_105 (x : aux_sym_1917 N) (β : ℝ) (x' : aux_sym_1917 N) (β' : ℝ) : aux_sym_10109 N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem aux_lem_26596 [DecidableEq ρ] {s : aux_sym_10109 N ρ κ} (hz : Q aux_sym_1917.aux_sym_256) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.aux_sym_3054 φ).AuxNs91 Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [aux_sym_3054, one_apply]⟩⟩
theorem aux_lem_12895 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (aux_sym_105 x β x' β').AuxNs91 Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem aux_lem_4578 [DecidableEq ρ] {x : ρ → aux_sym_1917 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (aux_decl_431 x β).AuxNs91 Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [aux_decl_431, one_apply]⟩⟩
theorem AuxNs91.aux_sym_39 [DecidableEq ρ] [DecidableEq ρ'] {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.AuxNs91 Q)
    (h' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_39, aux_sym_55, hi]⟩
theorem AuxNs91.aux_sym_55 [DecidableEq ρ] [DecidableEq ρ'] {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.AuxNs91 Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.aux_sym_55 u s').AuxNs91 Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [aux_sym_10109.aux_sym_55, hi, hi']⟩
end aux_sym_10109

namespace AuxNs263
variable (h : AuxNs263 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem aux_le_lem_4188 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (aux_sym_6589 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (aux_sym_10991 ℤ e) (aux_sym_10991 ℤ e.symm) (aux_sym_10991 ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [aux_eq_lem_16193, e.symm_comp_self, aux_eq_lem_6557]
  · rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
  · classical
    ext j i
    simp [mul_apply, aux_sym_10991, aux_sym_6589]
  · obtain rfl : i = c i' := by simpa [aux_sym_10991] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem aux_eq_lem_16501 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (aux_sym_6589 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.aux_le_lem_4188 hs hs' e c aux_sym_6589 hx fun i => (hβ i).le)
    (h.aux_le_lem_4188 hs' hs e.symm c.symm (by simp [aux_sym_6589]) (by simp [hx]) (by simp [hβ]))

theorem aux_eq_lem_14935 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (aux_sym_10109.aux_sym_105 x β x' β') = f (aux_sym_10109.aux_sym_352 x x' (β' - β)) + β := by
  have e := h.raise (aux_sym_10109.aux_sym_105 x 0 x' (β' - β)) β (aux_sym_10109.aux_lem_12895 hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_sym_2890]
  congr 2
  funext b
  cases b <;> simp

theorem aux_lem_10216 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (aux_sym_10109.aux_sym_105 x β x' β') = f (aux_sym_10109.aux_sym_105 x' β' x β) :=
  h.aux_eq_lem_16501 (aux_sym_10109.aux_lem_12895 hx' hx _ _) (aux_sym_10109.aux_lem_12895 hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem aux_eq_lem_13079 {x : aux_sym_1917 N} (hx : Q x) (β : ℝ) : f (aux_sym_10109.aux_sym_105 x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := aux_sym_10109.aux_lem_4578 (fun _ : Unit => hx) fun _ => β
  have ht := aux_sym_10109.aux_lem_12895 hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.aux_le_lem_4188 hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.aux_le_lem_4188 ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem aux_le_lem_4996 {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) [DecidableEq κ] (i : κ) {x' : aux_sym_1917 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) x' β') := by
  let a : aux_sym_10109 N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.AuxNs91 Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : aux_sym_10109 N Unit Unit := aux_sym_10109.aux_decl_431 (fun _ => s.x i) fun _ => s.β i
  have hd : d.AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hs.1 i) _
  have ht := aux_sym_10109.aux_lem_12895 (hs.1 i) hx' (s.β i) β'
  have hb : (d.aux_sym_55 (fromCols 0 1) a).AuxNs91 Q :=
    hd.aux_sym_55 hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.aux_le_lem_4188 ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.aux_sym_9805 d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.aux_sym_55 (fromCols 0 1) a) ≤ f ((aux_sym_10109.aux_sym_105 (s.x i) (s.β i) x' β').aux_sym_39 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.aux_sym_39 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [aux_sym_10109.aux_sym_55, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_105, d, a, aux_sym_10109.aux_decl_431, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [aux_sym_10109.aux_sym_55, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_105, d, a, aux_sym_10109.aux_decl_431, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem sum_le_lem_314 {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) {x' : κ → aux_sym_1917 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : aux_sym_10109 N ρ κ).AuxNs91 Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.aux_le_lem_4996 hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem aux_le_lem_5036 {s : aux_sym_10109 N ρ κ} (hz : Q aux_sym_1917.aux_sym_256) (hs : s.AuxNs91 Q) (φ : ℝ) : f s ≤ f (s.aux_sym_3054 φ) :=
  h.aux_le_lem_4188 (aux_sym_10109.aux_lem_26596 hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end AuxNs263

section Model
variable [DecidableEq N] (hQ : AuxNs3830 Q)
include hQ

theorem AuxNs3830.aux_le_lem_8278 (hp : ∀ I x x' ϑ, Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
      f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ) {x : aux_sym_1917 N} (hx : Q x) (ϑ : ℝ) :
    f (aux_sym_10109.aux_sym_352 x aux_sym_1917.aux_sym_256 ϑ) - ϑ ≤ integralDef_4 x.norm ϑ ∧
      f (aux_sym_10109.aux_sym_352 aux_sym_1917.aux_sym_256 x ϑ) - ϑ ≤ integralDef_4 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : aux_sym_1917.integralFinsetDef I aux_sym_1917.aux_sym_256 x = aux_sym_1917.integralFinsetDef I x aux_sym_1917.aux_sym_256 := by simp only [aux_sym_1917.integralFinsetDef, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.aux_lem_25131
  have h₂ := hp I _ x ϑ hQ.zero hx hI.aux_lem_25131.symm
  rw [e] at h₂
  rw [hI.norm_eq_lem_45] at h₁ h₂
  constructor <;> linarith

variable (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f)
include h hf
omit hQ in
theorem AuxNs144.aux_le_lem_1871 (I : Finset N) (x x' : aux_sym_1917 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ :=
  (hf.le _ (aux_sym_10109.aux_lem_12895 hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem AuxNs144.aux_le_lem_8278 {x : aux_sym_1917 N} (hx : Q x) (ϑ : ℝ) :
    f (aux_sym_10109.aux_sym_352 x aux_sym_1917.aux_sym_256 ϑ) - ϑ ≤ integralDef_4 x.norm ϑ ∧
      f (aux_sym_10109.aux_sym_352 aux_sym_1917.aux_sym_256 x ϑ) - ϑ ≤ integralDef_4 x.norm ϑ := hQ.aux_le_lem_8278 (hf.aux_le_lem_1871 h) hx ϑ

theorem AuxNs144.tendsto_nhds_lem_79 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) :
    Tendsto (fun φ => f (s.aux_sym_3054 φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.AuxNs91 Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : aux_sym_10109 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.AuxNs91 Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.aux_sym_8186.aux_le_lem_4188 hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.aux_sym_3054 φ) ≤ f s + ∑ j, integralDef_4 (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.aux_sym_8186.sum_le_lem_314 hd (aux_sym_10109.aux_lem_26596 hQ.zero hs.1 φ).1 (s.aux_sym_3054 φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, aux_sym_10109.aux_sym_3054, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.aux_sym_8186.aux_eq_lem_13079 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.aux_le_lem_8278 hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.aux_sym_8186.aux_lem_10216 (hs.1 _) hQ.zero, hf.aux_sym_8186.aux_eq_lem_14935 hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.aux_sym_8186.aux_le_lem_5036 hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_nhds_lem_140 (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end aux_sym_4249
