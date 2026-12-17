module
public import Proofs.Measure.MeasureMatrixPrime

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs5728
variable (W : AuxNs5728) {ρ κ ρ' κ' : Type}

theorem aux_lem_25905 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (W.AuxNs283 x).AuxNs392 :=
  Exists.elim h fun _ hI => ⟨_, W.aux_lem_25177 hI⟩

theorem aux_lem_4043 [DecidableEq ρ] {s : aux_sym_10109 aux_sym_247 ρ κ} (h : s.AuxNs91 aux_sym_1917.AuxNs392) :
    (s.auxDef_11642 W.AuxNs283).AuxNs91 aux_sym_1917.AuxNs392 :=
  ⟨fun i => W.aux_lem_25905 (h.1 i), h.2⟩

theorem eq_of_matrix_lem_926 (s : aux_sym_10109 aux_sym_247 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 aux_sym_247 ρ' κ') :
    (s.aux_sym_55 u s').auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).aux_sym_55 u (s'.auxDef_11642 W.AuxNs283) := by
  unfold aux_sym_10109.aux_sym_55 aux_sym_10109.auxDef_11642
  congr 1
  funext i
  cases i <;> rfl

private theorem aux_eq_lem_1497 (s : aux_sym_10109 aux_sym_247 ρ κ) (s' : aux_sym_10109 aux_sym_247 ρ' κ') :
    (s.aux_sym_39 s').auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).aux_sym_39 (s'.auxDef_11642 W.AuxNs283) :=
  W.eq_of_matrix_lem_926 s 0 s'

theorem aux_eq_lem_10835 (x x' : aux_sym_1917 aux_sym_247) (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).auxDef_11642 W.AuxNs283 = aux_sym_10109.aux_sym_352 (W.AuxNs283 x) (W.AuxNs283 x') ϑ := by
  unfold aux_sym_10109.aux_sym_352 aux_sym_10109.auxDef_11642
  congr 1
  funext b
  cases b <;> rfl

theorem aux_eq_lem_7711 (s : aux_sym_10109 aux_sym_247 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.aux_sym_226 ξ).auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).aux_sym_226 ξ := by
  unfold aux_sym_10109.aux_sym_226 aux_sym_10109.auxDef_11642
  congr 1
  funext i
  exact W.aux_eq_lem_10177 hξ _

theorem aux_eq_lem_5576 [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392)
    {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : AuxNs4763 g) : ∃ g', AuxNs4763 g' ∧
      (s.auxDef_11642 (aux_sym_1917.move g)).auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).auxDef_11642 (aux_sym_1917.move g') := by
  obtain ⟨I₀, hI₀⟩ := hg
  obtain ⟨I₁, hI₁⟩ := aux_sym_1917.aux_lem_6477 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.aux_lem_16621 (hI₀.mono (Finset.subset_union_left : I₀ ⊆ I₀ ∪ I₁))
  refine ⟨g', hg', ?_⟩
  unfold aux_sym_10109.auxDef_11642
  congr 1
  funext i
  exact e _ ((hI₁ i).aux_lem_256 Finset.subset_union_right)

theorem eq_of_finset_lem_287 {s : aux_sym_10109 aux_sym_247 ρ κ} {I I' : Finset aux_sym_247} {x' : aux_sym_1917 aux_sym_247} (hs : s.aux_sym_7508 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') :
    (s.auxDef_11642 fun x => x.add x').auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).auxDef_11642 fun x => x.add (W.AuxNs283 x') := by
  unfold aux_sym_10109.auxDef_11642
  congr 1
  funext i
  exact W.aux_eq_lem_14549 (hs i) hx' hd
end AuxNs5728

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 aux_sym_247 → Prop}

private theorem aux_lem_26103 {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) :
    (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i
    · exact h.1 _
    · exact h'.1 _
  · cases j with
    | inl j =>
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨Sum.inl i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
    | inr j =>
      obtain ⟨i, hi⟩ := h'.2 j
      exact ⟨Sum.inr i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

private theorem aux_lem_4578 {x : ρ → aux_sym_1917 aux_sym_247} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (aux_sym_10109.aux_decl_431 x β).AuxNs91 Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩

end Valid

private theorem aux_lem_7136 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) {ξ : ℝ} (hξ : 0 < ξ) : (x.aux_sym_226 ξ).AuxNs392 :=
  Exists.elim h fun _ hI => ⟨_, hI.aux_sym_226 hξ⟩

structure AuxNs5917 {I : Type*} (l : Filter I) (W : I → AuxNs5728) (f f' : auxDef_6965 aux_sym_247) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : aux_sym_10109 aux_sym_247 ρ κ), s.AuxNs91 aux_sym_1917.AuxNs392 →
    Tendsto (fun i => f (s.auxDef_11642 (W i).AuxNs283)) l (𝓝 (f' s))

namespace AuxNs5917
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → AuxNs5728} {f f' : auxDef_6965 aux_sym_247} (lim : AuxNs5917 l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) (hs' : s'.AuxNs91 aux_sym_1917.AuxNs392)
    (h : ∀ i, f (s.auxDef_11642 (W i).AuxNs283) = f (s'.auxDef_11642 (W i).AuxNs283)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) (hs' : s'.AuxNs91 aux_sym_1917.AuxNs392)
    (h : ∀ i, f (s.auxDef_11642 (W i).AuxNs283) ≤ f (s'.auxDef_11642 (W i).AuxNs283)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem aux_sym_8186 (h : AuxNs263 aux_sym_1917.AuxNs392 f) : AuxNs263 aux_sym_1917.AuxNs392 f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique (lim.tendsto _ (aux_lem_26103 hs hs')) ?_
    refine ((lim.tendsto s hs).add (lim.tendsto s' hs')).congr fun i => ?_
    rw [AuxNs5728.aux_eq_lem_1497, h.add _ _ ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs')]
  diag x β hx := by
    refine tendsto_nhds_unique (lim.tendsto _ (aux_lem_4578 hx β)) ?_
    exact tendsto_const_nhds.congr fun i =>
      (h.diag (fun j => (W i).AuxNs283 (x j)) β fun j => (W i).aux_lem_25905 (hx j)).symm
  mono s s' p p' q hs hs' hpp hp'p aux_sym_6589 hx :=
    lim.le hs' hs fun i => h.mono _ _ p p' q ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs') hpp hp'p aux_sym_6589
      fun a b hq => ⟨congrArg (W i).AuxNs283 (hx a b hq).1, (hx a b hq).2⟩
  aux_sym_9805 s u s' hs hs' hb := by
    refine lim.le (aux_lem_26103 hs hs') hb fun i => ?_
    have hb' := (W i).aux_lem_4043 hb
    rw [AuxNs5728.eq_of_matrix_lem_926] at hb'
    rw [AuxNs5728.aux_eq_lem_1497, AuxNs5728.eq_of_matrix_lem_926]
    exact h.aux_sym_9805 _ u _ ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs') hb'
  move s g hs hg := by
    have aux_sym_6589 : (s.auxDef_11642 (aux_sym_1917.move g)).AuxNs91 aux_sym_1917.AuxNs392 := ⟨fun i => (hs.1 i).move hg, hs.2⟩
    refine lim.eq aux_sym_6589 hs fun i => ?_
    obtain ⟨g', hg', e⟩ := (W i).aux_eq_lem_5576 hs hg
    rw [e]
    exact h.move _ g' ((W i).aux_lem_4043 hs) hg'
  context s I I' x' hs h_step_52889 hx' h_step_41635 hd := by
    have aux_sym_6589 : (s.auxDef_11642 fun x => x.add x').AuxNs91 aux_sym_1917.AuxNs392 :=
      ⟨fun i => ⟨_, (h_step_52889 i).add h_step_41635 hd⟩, hs.2⟩
    refine lim.eq aux_sym_6589 hs fun i => ?_
    rw [(W i).eq_of_finset_lem_287 h_step_52889 h_step_41635 hd]
    exact h.context _ _ _ _ ((W i).aux_lem_4043 hs) (fun j => (W i).aux_lem_25177 (h_step_52889 j)) ((W i).aux_lem_25905 hx')
      ((W i).aux_lem_25177 h_step_41635) ((W i).aux_lem_15025 hd)
  raise s c hs :=
    tendsto_nhds_unique (lim.tendsto (s.aux_sym_2890 fun i => s.β i + c) hs)
      (((lim.tendsto s hs).add_const _).congr fun i => (h.raise _ c ((W i).aux_lem_4043 hs)).symm)

theorem aux_sym_226 {Δ : ℕ → auxDef_6965 aux_sym_247} (h : AuxNs6188 aux_sym_1917.AuxNs392 f Δ) (s : aux_sym_10109 aux_sym_247 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : f' (s.aux_sym_226 ξ) = ξ * f' s := by
  have aux_sym_6589 : (s.aux_sym_226 ξ).AuxNs91 aux_sym_1917.AuxNs392 := ⟨fun i => aux_lem_7136 (hs.1 i) hξ, hs.2⟩
  refine tendsto_nhds_unique (lim.tendsto _ aux_sym_6589) (((lim.tendsto s hs).const_mul ξ).congr fun i => ?_)
  rw [(W i).aux_eq_lem_7711 s hξ]
  exact (h.scale _ ξ hξ ((W i).aux_lem_4043 hs)).symm

theorem aux_lem_141 {Δ : ℕ → auxDef_6965 aux_sym_247} (h : AuxNs6188 aux_sym_1917.AuxNs392 f Δ) (s : aux_sym_10109 aux_sym_247 ρ κ) (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    ConvexOn ℝ Set.univ fun β => f' (s.aux_sym_2890 β) := by
  refine ⟨convex_univ, ?_⟩
  intro β _ β' _ a b ha hb hab
  have t : ∀ γ, Tendsto (fun i => f ((s.aux_sym_2890 γ).auxDef_11642 (W i).AuxNs283)) l (𝓝 (f' (s.aux_sym_2890 γ))) :=
    fun γ => lim.tendsto (s.aux_sym_2890 γ) hs
  simp only [smul_eq_mul]
  refine le_of_tendsto_of_tendsto' (t _) (((t β).const_mul a).add ((t β').const_mul b)) fun i => ?_
  have hi := (h.convex _ ((W i).aux_lem_4043 hs)).2 (Set.mem_univ β) (Set.mem_univ β') ha hb hab
  simp only [smul_eq_mul] at hi
  exact hi

theorem aux_sym_1155 {Δ Δ' : ℕ → auxDef_6965 aux_sym_247} (h : AuxNs6835 aux_sym_1917.AuxNs392 f Δ)
    (h_step_5520 : ∀ ℓ : ℕ, ℓ.Prime → AuxNs5917 l W (Δ ℓ) (Δ' ℓ)) : AuxNs6835 aux_sym_1917.AuxNs392 f' Δ' where
  aux_sym_8186 ℓ hℓ := (h_step_5520 ℓ hℓ).aux_sym_8186 (h.aux_sym_8186 ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (h_step_5520 ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((h_step_5520 ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).aux_lem_4043 hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, aux_sym_8509, aux_sym_4185⟩ := sum_le_of_matrix_tendsto_lem l s.v s.β
      (fun i β => f ((s.aux_sym_2890 β).auxDef_11642 (W i).AuxNs283)) (fun β => f' (s.aux_sym_2890 β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.auxDef_11642 (W i).AuxNs283) - Δ ℓ (s.auxDef_11642 (W i).AuxNs283)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.aux_sym_2890 β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((h_step_5520 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).aux_lem_4043 hs) P hP)
    exact ⟨sh, w, share, aux_sym_8509, aux_sym_4185.trans (le_add_of_nonneg_right hε.le)⟩
end AuxNs5917

namespace AuxNs5145
variable (P : AuxNs5145) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem aux_le_lem_4658 {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    ∃ C, ∀ W : AuxNs5728, P.J (s.auxDef_11642 W.AuxNs283) ≤ C := by
  have z : (aux_sym_1917.aux_sym_256 : aux_sym_1917 aux_sym_247).AuxNs392 := ⟨∅, aux_sym_1917.aux_lem_14245⟩
  refine ⟨aux_sym_1282 s.v (fun _ => P.F aux_sym_1917.aux_sym_256) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have hx : ∀ i, (W.AuxNs283 (s.x i)).AuxNs392 := fun i => W.aux_lem_25905 (hs.1 i)
  have hd : ∀ i, dist (P.F (W.AuxNs283 (s.x i))) (P.F aux_sym_1917.aux_sym_256) = (s.x i).norm := fun i => by
    obtain ⟨I, hI⟩ := hx i
    rw [P.rep.dist_eq_of_finset_lem aux_sym_10855 P.model (hx i) z hI.aux_lem_25131, hI.norm_eq_lem_45, W.norm_eq_lem_22 (hs.1 i)]
  rw [← P.rep.deg _ (W.aux_lem_4043 hs), aux_eq_lem_11755]
  show aux_sym_1282 s.v (fun i => P.F (W.AuxNs283 (s.x i))) s.β ≤ _
  have e := dist_sum_le_lem_12 P.rep.mass hs.2 (fun i => P.F (W.AuxNs283 (s.x i))) (fun _ => P.F aux_sym_1917.aux_sym_256) s.β
  simp only [hd] at e
  linarith [le_abs_self (aux_sym_1282 s.v (fun i => P.F (W.AuxNs283 (s.x i))) s.β - aux_sym_1282 s.v (fun _ => P.F aux_sym_1917.aux_sym_256) s.β)]

theorem aux_le_lem_8558 {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {s : aux_sym_10109 aux_sym_247 ρ κ}
    (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : ∃ C, ∀ W : AuxNs5728, |f (s.auxDef_11642 W.AuxNs283)| ≤ C := by
  obtain ⟨C, hC⟩ := P.aux_le_lem_4658 hs
  choose c hc using hs.2
  have low : ∀ W : AuxNs5728, ∑ j, s.β (c j) ≤ f (s.auxDef_11642 W.AuxNs283) := fun W => by
    classical
    have hx : ∀ j, (W.AuxNs283 (s.x (c j))).AuxNs392 := fun j => W.aux_lem_25905 (hs.1 (c j))
    refine (hf.aux_sym_8186.diag (fun j => W.AuxNs283 (s.x (c j))) (fun j => s.β (c j)) hx).symm.le.trans ?_
    refine hf.aux_sym_8186.mono _ _ 1 1 (Matrix.of fun i j => if i = c j then 1 else 0) (W.aux_lem_4043 hs)
      (aux_lem_4578 hx _) (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ fun i j hq => ?_
    · ext j' j
      simp [aux_sym_10109.aux_decl_431, aux_sym_10109.auxDef_11642, Matrix.mul_apply, Matrix.one_apply, hc]
    · have e : i = c j := by
        by_contra aux_sym_8036
        exact hq (by simp [aux_sym_8036])
      subst e
      exact ⟨rfl, le_rfl⟩
  refine ⟨max C (-∑ j, s.β (c j)), fun W => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [low W, le_max_right C (-∑ j, s.β (c j))]
  · exact (hf.le _ (W.aux_lem_4043 hs)).trans ((hC W).trans (le_max_left _ _))

theorem aux_lem_10330 {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → AuxNs5728) : AuxNs5917 𝒰 W f fun s => aux_sym_10758 𝒰 fun i => f (s.auxDef_11642 (W i).AuxNs283) where
  tendsto s hs := by
    obtain ⟨C, hC⟩ := P.aux_le_lem_8558 hf hs
    exact tendsto_nhds_lem_109 𝒰 (Filter.Eventually.of_forall fun i => hC (W i))
end AuxNs5145

end aux_sym_4249
