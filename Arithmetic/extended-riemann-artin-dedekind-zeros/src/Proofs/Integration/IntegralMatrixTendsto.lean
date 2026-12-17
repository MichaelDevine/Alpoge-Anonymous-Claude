module
public import Proofs.Measure.MeasurePrimeFilterDefs5
public import Proofs.Measure.MeasureIntegrableIntegralLe57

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

private def auxDef_3340 (s : aux_sym_10109 N ρ κ) (i : κ) (x' : aux_sym_1917 N) (β' : ℝ) : aux_sym_10109 N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem aux_lem_26596 [DecidableEq ρ] {s : aux_sym_10109 N ρ κ} (hz : Q aux_sym_1917.aux_sym_256) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.aux_sym_3054 φ).AuxNs91 Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [aux_sym_3054, Matrix.one_apply]⟩⟩
theorem aux_lem_12895 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (aux_sym_105 x β x' β').AuxNs91 Q :=
  ⟨fun b => by cases b <;> simp [aux_sym_105, hx, hx'], fun _ => ⟨false, fun _ => by simp [aux_sym_105]⟩⟩
private theorem aux_sym_10654 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (aux_sym_352 x x' ϑ).AuxNs91 Q :=
  ⟨fun b => by cases b <;> simp [aux_sym_352, hx, hx'], fun _ => ⟨false, fun _ => by simp [aux_sym_352]⟩⟩
theorem aux_lem_4578 [DecidableEq ρ] {x : ρ → aux_sym_1917 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (aux_decl_431 x β).AuxNs91 Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [aux_decl_431, Matrix.one_apply]⟩⟩
theorem AuxNs91.aux_sym_55 [DecidableEq ρ] [DecidableEq ρ'] {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.AuxNs91 Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.aux_sym_55 u s').AuxNs91 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [aux_sym_10109.aux_sym_55, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [aux_sym_10109.aux_sym_55, hi, hu0]⟩
theorem AuxNs91.aux_sym_39 [DecidableEq ρ] [DecidableEq ρ'] {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (h : s.AuxNs91 Q)
    (h' : s'.AuxNs91 Q) : (s.aux_sym_39 s').AuxNs91 Q :=
  h.aux_sym_55 h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end aux_sym_10109

namespace AuxNs263
variable (h : AuxNs263 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem aux_le_lem_4188 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (aux_sym_6589 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, aux_sym_6589]
  · intro k i hq
    obtain rfl : c i = k := by by_contra aux_sym_8036; simp [aux_sym_8036] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem aux_eq_lem_16501 {s : aux_sym_10109 N ρ κ} {s' : aux_sym_10109 N ρ' κ'} (hs : s.AuxNs91 Q) (hs' : s'.AuxNs91 Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (aux_sym_6589 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.aux_le_lem_4188 hs hs' e c aux_sym_6589 hx fun i => (hβ i).le)
    (h.aux_le_lem_4188 hs' hs e.symm c.symm (fun j i => by simpa using (aux_sym_6589 (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem aux_eq_lem_14935 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (aux_sym_10109.aux_sym_105 x β x' β') = f (aux_sym_10109.aux_sym_352 x x' (β' - β)) + β := by
  have e : aux_sym_10109.aux_sym_105 x β x' β' = (aux_sym_10109.aux_sym_352 x x' (β' - β)).aux_sym_2890 fun i => (aux_sym_10109.aux_sym_352 x x' (β' - β)).β i
      + β := by
    simp only [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_sym_352, aux_sym_10109.aux_sym_2890]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (aux_sym_10109.aux_sym_10654 hx hx' _)]
  simp

theorem aux_lem_10216 {x x' : aux_sym_1917 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (aux_sym_10109.aux_sym_105 x β x' β') = f (aux_sym_10109.aux_sym_105 x' β' x β) :=
  h.aux_eq_lem_16501 (aux_sym_10109.aux_lem_12895 hx' hx β' β) (aux_sym_10109.aux_lem_12895 hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem aux_eq_lem_13079 {x : aux_sym_1917 N} (hx : Q x) (β : ℝ) : f (aux_sym_10109.aux_sym_105 x β x β) = β := by
  have hd : (aux_sym_10109.aux_decl_431 (fun _ : Unit => x) fun _ => β).AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hx) _
  have ht := aux_sym_10109.aux_lem_12895 hx hx β β
  have h_step_37899 : f (aux_sym_10109.aux_decl_431 (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans h_step_37899
  · exact h.aux_le_lem_4188 hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431])
      (fun _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431]) fun _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431]
  · exact h.aux_le_lem_4188 ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431])
      (fun _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431]) fun _ => by simp [aux_sym_10109.aux_sym_105, aux_sym_10109.aux_decl_431]

theorem aux_le_lem_4996 {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) [DecidableEq κ] (i : κ) {x' : aux_sym_1917 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) x' β') := by
  have hS : (s.auxDef_3340 i x' β').AuxNs91 Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [aux_sym_10109.auxDef_3340] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.auxDef_3340 i x' β') := by
    refine h.aux_le_lem_4188 hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [aux_sym_10109.auxDef_3340, hk]
  set D : aux_sym_10109 N Unit Unit := aux_sym_10109.aux_decl_431 (fun _ => s.x i) fun _ => s.β i with hD
  set T := aux_sym_10109.aux_sym_105 (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have h_step_38058 : D.AuxNs91 Q := aux_sym_10109.aux_lem_4578 (fun _ => hs.1 i) _
  have h_step_52567 : T.AuxNs91 Q := aux_sym_10109.aux_lem_12895 (hs.1 i) hx' _ _
  have hB : (D.aux_sym_55 u (s.auxDef_3340 i x' β')).AuxNs91 Q := h_step_38058.aux_sym_55 hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [aux_sym_10109.auxDef_3340] using hk, fun _ => by simp [hu]⟩
  have h_step_9062 : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.aux_sym_9805 D u _ h_step_38058 hS hB
  have h3 := h.add D _ h_step_38058 hS
  have h4 := h.add T s h_step_52567 hs
  have h5 : f (D.aux_sym_55 u (s.auxDef_3340 i x' β')) ≤ f (T.aux_sym_39 s) := by
    refine h.mono (T.aux_sym_39 s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (h_step_52567.aux_sym_39 hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_10109.aux_decl_431,
          aux_sym_10109.aux_sym_105, aux_sym_10109.auxDef_3340]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, aux_sym_10109.aux_decl_431, aux_sym_10109.aux_sym_105, aux_sym_10109.auxDef_3340] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem sum_le_lem_314 {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) {x' : κ → aux_sym_1917 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (aux_sym_10109.aux_sym_105 (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set aux_sym_10768 : aux_sym_10109 N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have aux_sym_6589 : aux_sym_10768.AuxNs91 Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.aux_le_lem_4996 aux_sym_6589 a (hx' a) (β' a)
    rw [show aux_sym_10768.x a = s.x a by simp [hsA, ha], show aux_sym_10768.β a = s.β a by simp [hsA, ha]] at key
    have aux_sym_10764 : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : aux_sym_10109 N ρ κ) =
        ⟨aux_sym_10768.v, Function.update aux_sym_10768.x a (x' a), Function.update aux_sym_10768.β a (β' a)⟩ := by
      simp only [hsA, aux_sym_10109.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [aux_sym_10764, Finset.sum_insert ha]
    linarith

theorem aux_le_lem_5036 {s : aux_sym_10109 N ρ κ} (hz : Q aux_sym_1917.aux_sym_256) (hs : s.AuxNs91 Q) (φ : ℝ) : f s ≤ f (s.aux_sym_3054 φ) :=
  h.aux_le_lem_4188 (aux_sym_10109.aux_lem_26596 hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [aux_sym_10109.aux_sym_3054])
    (fun _ => rfl) fun _ => le_rfl
end AuxNs263

section Model
variable [DecidableEq N] (hQ : AuxNs3830 Q)
include hQ

theorem AuxNs3830.aux_le_lem_8278 (hp : ∀ I x x' ϑ, Q x → Q x' → aux_sym_1917.AuxNs6159 I x x' →
      f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ) {x : aux_sym_1917 N} (hx : Q x) (ϑ : ℝ) :
    f (aux_sym_10109.aux_sym_352 x aux_sym_1917.aux_sym_256 ϑ) - ϑ ≤ integralDef_4 x.norm ϑ ∧
      f (aux_sym_10109.aux_sym_352 aux_sym_1917.aux_sym_256 x ϑ) - ϑ ≤ integralDef_4 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : aux_sym_1917.integralFinsetDef I x aux_sym_1917.aux_sym_256 = x.norm := hI.norm_eq_lem_45
  have hd' : aux_sym_1917.integralFinsetDef I aux_sym_1917.aux_sym_256 x = x.norm := by
    rw [← hd]; unfold aux_sym_1917.integralFinsetDef; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x aux_sym_1917.aux_sym_256 ϑ hx hQ.zero hI.aux_lem_25131
    rw [hd] at this; linarith
  · have := hp I aux_sym_1917.aux_sym_256 x ϑ hQ.zero hx hI.aux_lem_25131.symm
    rw [hd'] at this; linarith

variable (h : AuxNs6188 Q J Δ) (hf : AuxNs144 Q J f)
include h hf
omit hQ in
theorem AuxNs144.aux_le_lem_1871 (I : Finset N) (x x' : aux_sym_1917 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : aux_sym_1917.AuxNs6159 I x x') :
    f (aux_sym_10109.aux_sym_352 x x' ϑ) ≤ ϑ + integralDef_4 (aux_sym_1917.integralFinsetDef I x x') ϑ :=
  (hf.le _ (aux_sym_10109.aux_sym_10654 hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem AuxNs144.aux_le_lem_8278 {x : aux_sym_1917 N} (hx : Q x) (ϑ : ℝ) :
    f (aux_sym_10109.aux_sym_352 x aux_sym_1917.aux_sym_256 ϑ) - ϑ ≤ integralDef_4 x.norm ϑ ∧
      f (aux_sym_10109.aux_sym_352 aux_sym_1917.aux_sym_256 x ϑ) - ϑ ≤ integralDef_4 x.norm ϑ :=
  hQ.aux_le_lem_8278 (fun I _ _ ϑ hx hx' hc => AuxNs144.aux_le_lem_1871 h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem AuxNs144.tendsto_nhds_lem_79 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 N ρ κ} (hs : s.AuxNs91 Q) :
    Tendsto (fun φ => f (s.aux_sym_3054 φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : aux_sym_10109 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have h_step_38058 : D.AuxNs91 Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.aux_sym_8186.aux_le_lem_4188 hs h_step_38058 (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have h_step_17066 : ∀ φ, f (s.aux_sym_3054 φ) ≤ f s + ∑ j, integralDef_4 (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.aux_sym_8186.sum_le_lem_314 h_step_38058 (x' := Sum.elim s.x fun _ => aux_sym_1917.aux_sym_256)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (aux_sym_10109.aux_sym_105 (s.x (k j)) (s.β (k j)) aux_sym_1917.aux_sym_256 (-φ)) - s.β (k j) ≤
        integralDef_4 (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.aux_sym_8186.aux_lem_10216 (hs.1 _) hQ.zero, hf.aux_sym_8186.aux_eq_lem_14935 hQ.zero (hs.1 _)]
      have := (AuxNs144.aux_le_lem_8278 hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (aux_sym_10109.aux_sym_105 (D.x c) (D.β c) (Sum.elim s.x (fun _ => aux_sym_1917.aux_sym_256) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, integralDef_4 (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.aux_sym_8186.aux_eq_lem_13079 (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have aux_sym_10764 : Tendsto (fun φ => f s + ∑ j, integralDef_4 (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_nhds_lem_140 _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds aux_sym_10764
    (fun φ => hf.aux_sym_8186.aux_le_lem_5036 hQ.zero hs φ) h_step_17066
end Model

end aux_sym_4249
