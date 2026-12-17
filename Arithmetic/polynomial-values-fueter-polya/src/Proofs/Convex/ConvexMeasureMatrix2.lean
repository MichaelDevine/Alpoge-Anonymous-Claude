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

theorem aux_lem_25905 {x : aux_sym_1917 aux_sym_247} (h : x.AuxNs392) : (W.AuxNs283 x).AuxNs392 := let ⟨_, h⟩ := h; ⟨_, W.aux_lem_25177 h⟩

theorem aux_lem_4043 [DecidableEq ρ] {s : aux_sym_10109 aux_sym_247 ρ κ} (h : s.AuxNs91 aux_sym_1917.AuxNs392) :
    (s.auxDef_11642 W.AuxNs283).AuxNs91 aux_sym_1917.AuxNs392 := ⟨fun i => W.aux_lem_25905 (h.1 i), h.2⟩

theorem eq_of_matrix_lem_926 (s : aux_sym_10109 aux_sym_247 ρ κ) (u : Matrix ρ κ' ℤ) (s' : aux_sym_10109 aux_sym_247 ρ' κ') :
    (s.aux_sym_55 u s').auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).aux_sym_55 u (s'.auxDef_11642 W.AuxNs283) := by
  simp only [aux_sym_10109.aux_sym_55, aux_sym_10109.auxDef_11642, aux_sym_10109.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem aux_eq_lem_10835 (x x' : aux_sym_1917 aux_sym_247) (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).auxDef_11642 W.AuxNs283 = aux_sym_10109.aux_sym_352 (W.AuxNs283 x) (W.AuxNs283 x') ϑ := by
  simp only [aux_sym_10109.aux_sym_352, aux_sym_10109.auxDef_11642, apply_ite W.AuxNs283]

theorem aux_eq_lem_7711 (s : aux_sym_10109 aux_sym_247 ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.aux_sym_226 ξ).auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).aux_sym_226 ξ := by
  simp only [aux_sym_10109.aux_sym_226, aux_sym_10109.auxDef_11642, W.aux_eq_lem_10177 hξ]

theorem aux_eq_lem_5576 [DecidableEq ρ] [Fintype κ] {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392)
    {g : Equiv.Perm (auxDef_77 aux_sym_247)} (hg : AuxNs4763 g) : ∃ g', AuxNs4763 g' ∧
      (s.auxDef_11642 (aux_sym_1917.move g)).auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).auxDef_11642 (aux_sym_1917.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := aux_sym_1917.aux_lem_6477 s.x hs.1
  obtain ⟨g', hg', e⟩ := W.aux_lem_16621 (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [aux_sym_10109.auxDef_11642, fun i => e _ ((hI' i).aux_lem_256 Finset.subset_union_right)]

theorem eq_of_finset_lem_287 {s : aux_sym_10109 aux_sym_247 ρ κ} {I I' : Finset aux_sym_247} {x' : aux_sym_1917 aux_sym_247} (hs : s.aux_sym_7508 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') :
    (s.auxDef_11642 fun x => x.add x').auxDef_11642 W.AuxNs283 = (s.auxDef_11642 W.AuxNs283).auxDef_11642 fun x => x.add (W.AuxNs283 x') := by
  simp only [aux_sym_10109.auxDef_11642, fun i => W.aux_eq_lem_14549 (hs i) hx' hd]
end AuxNs5728

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : aux_sym_1917 aux_sym_247 → Prop}

private theorem aux_lem_26103 {s : aux_sym_10109 aux_sym_247 ρ κ} {s' : aux_sym_10109 aux_sym_247 ρ' κ'} (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) :
    (s.aux_sym_39 s').AuxNs91 Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [aux_sym_10109.aux_sym_39, aux_sym_10109.aux_sym_55, hi]⟩

private theorem aux_lem_4578 {x : ρ → aux_sym_1917 aux_sym_247} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (aux_sym_10109.aux_decl_431 x β).AuxNs91 Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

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
    refine tendsto_nhds_unique ((lim.tendsto _ (aux_lem_26103 hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [aux_sym_10109.aux_sym_39, AuxNs5728.eq_of_matrix_lem_926]
    exact h.add _ _ ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (aux_lem_4578 hx β)).congr fun i => h.diag _ β fun j => (W i).aux_lem_25905 (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' aux_sym_6589 hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs') e e' aux_sym_6589 fun k k' hk =>
      ⟨congrArg (W i).AuxNs283 (hq k k' hk).1, (hq k k' hk).2⟩
  aux_sym_9805 s u s' hs hs' hb := lim.le (aux_lem_26103 hs hs') hb fun i => by
    have valid := (W i).aux_lem_4043 hb
    rw [AuxNs5728.eq_of_matrix_lem_926] at valid
    rw [aux_sym_10109.aux_sym_39, AuxNs5728.eq_of_matrix_lem_926, AuxNs5728.eq_of_matrix_lem_926]
    exact h.aux_sym_9805 _ u _ ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).aux_eq_lem_5576 hs hg
    rw [e, h.move _ g' ((W i).aux_lem_4043 hs) hg']
  context s A A' x' hs on hx' aux_sym_10396 hd := lim.eq ⟨fun k => ⟨_, (on k).add aux_sym_10396 hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).eq_of_finset_lem_287 on aux_sym_10396 hd]
    exact h.context _ _ _ _ ((W i).aux_lem_4043 hs) (fun k => (W i).aux_lem_25177 (on k)) ((W i).aux_lem_25905 hx')
      ((W i).aux_lem_25177 aux_sym_10396) ((W i).aux_lem_15025 hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.aux_sym_2890 fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).aux_lem_4043 hs))
    ((lim.tendsto s hs).add_const _)

theorem aux_sym_226 {Δ : ℕ → auxDef_6965 aux_sym_247} (h : AuxNs6188 aux_sym_1917.AuxNs392 f Δ) (s : aux_sym_10109 aux_sym_247 ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : f' (s.aux_sym_226 ξ) = ξ * f' s := by
  have valid : (s.aux_sym_226 ξ).AuxNs91 aux_sym_1917.AuxNs392 := ⟨fun k => aux_sym_10855.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).aux_eq_lem_7711 s hξ]
  exact h.scale _ ξ hξ ((W i).aux_lem_4043 hs)

theorem aux_lem_141 {Δ : ℕ → auxDef_6965 aux_sym_247} (h : AuxNs6188 aux_sym_1917.AuxNs392 f Δ) (s : aux_sym_10109 aux_sym_247 ρ κ) (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    ConvexOn ℝ Set.univ fun β => f' (s.aux_sym_2890 β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.aux_sym_2890 _) hs)
    (((lim.tendsto (s.aux_sym_2890 β) hs).const_smul a).add ((lim.tendsto (s.aux_sym_2890 β') hs).const_smul b))
    fun i => (h.convex _ ((W i).aux_lem_4043 hs)).2 trivial trivial ha hb hab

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
  refine ⟨aux_sym_1282 s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have aux_sym_10973 := dist_sum_le_lem_12 P.rep.mass hs.2 (fun i => P.F (W.AuxNs283 (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.AuxNs283 (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.aux_sym_5814 aux_sym_10855 P.model (W.aux_lem_25905 (hs.1 i))).2.trans (W.norm_eq_lem_22 (hs.1 i))
  rw [← P.rep.deg _ (W.aux_lem_4043 hs), aux_eq_lem_11755]
  simp only [norm] at aux_sym_10973
  exact sub_le_iff_le_add'.1 (le_of_abs_le aux_sym_10973)

theorem aux_le_lem_8558 {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {s : aux_sym_10109 aux_sym_247 ρ κ}
    (hs : s.AuxNs91 aux_sym_1917.AuxNs392) : ∃ C, ∀ W : AuxNs5728, |f (s.auxDef_11642 W.AuxNs283)| ≤ C := by
  obtain ⟨C, hC⟩ := P.aux_le_lem_4658 hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.aux_sym_8186.sum_le_lem_324 _ c (W.aux_lem_4043 hs) hc)
    ((hf.le _ (W.aux_lem_4043 hs)).trans (hC W))⟩

theorem aux_lem_10330 {f : auxDef_6965 aux_sym_247} (hf : AuxNs144 aux_sym_1917.AuxNs392 P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → AuxNs5728) : AuxNs5917 𝒰 W f fun s => aux_sym_10758 𝒰 fun i => f (s.auxDef_11642 (W i).AuxNs283) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.aux_le_lem_8558 hf hs
    tendsto_nhds_lem_109 𝒰 (.of_forall fun i => hC (W i))
end AuxNs5145

end aux_sym_4249
