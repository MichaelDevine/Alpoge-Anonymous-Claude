import Proofs.General.AuxLemmas957
import Proofs.Polynomial.PolySubgroupComplexEq2
import Proofs.Polynomial.PolyComplexTendstoEq2
import Proofs.Polynomial.PolyComplexTendstoEq3
import Proofs.Polynomial.PolyMatrixDetEq15

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open _root_.aux_sym_5167.aux_sym_7962.Order AuxNs102 Complex

theorem aux_lem_26372 : auxDef_11035 := by
  intro aux_sym_3050 aux_sym_1774 aux_sym_10737 aux_sym_7662 aux_sym_7158 aux_sym_451 aux_sym_4606 k d Q u L a β t b hu h_step_26491 ht
    hframe h_step_25427
  have hk : 0 < k := Q.pos
  have h_step_52551 : (β t).re ∈ Ioo (a t) (a (t + 1)) := h_step_26491.2.1 t ht
  have h_step_28688 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (aux_decl_332 (u 0).2).eval T ≠ 0 := by
    intro T hT h_step_39657
    by_contra h_step_21078
    have aux_sym_6598 : ¬((u 0).F T).Separable ∨ (aux_decl_332 (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => h_step_21078 ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := h_step_26491.2.2 T aux_sym_6598
    have h1 := h_step_26491.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := h_step_26491.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact h_step_39657 (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := h_step_26491.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with h_step_21960
  have h_step_8417 : 0 < ρ₀ := lt_min (by linarith [h_step_52551.1]) (by linarith [h_step_52551.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (aux_decl_332 (u 0).2).eval T ≠ 0 := by
    intro T hT h_step_39657
    refine h_step_28688 T ?_ h_step_39657
    have aux_sym_8919 : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at aux_sym_8919
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with h_step_47297
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    AuxNs4869.complex_eventually_le_of_continuous_lem aux_sym_10737 aux_sym_4606 u (β t) b hk hu hframe ρ₀ h_step_8417 hiso O hO h_step_52551
  set h' : ℝ := (β t).im + 1 with h_step_21798
  have hh' : (β t).im < h' := by linarith
  have hroots := PolyComplexNs5.complex_eventually_lt_of_continuous_lem aux_sym_1774 Q u L a β t hu h_step_26491 h' hh'
  have hA : a t ≤ a (t + 1) := h_step_26491.1.monotone (Nat.le_succ t)
  have hadm : aux_sym_7570 (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(h_step_28688 _ ⟨le_rfl, hA⟩ ?_).1, (h_step_28688 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (h_step_28688 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_step_52551.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [h_step_52551.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have h_step_9400 := hu.eventually (aux_sym_7662 k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have h_step_30908 := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).aux_sym_5632 univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (h_step_30908.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine PolyComplexNs15.eventually_nhds_le_of_complex_lem aux_sym_10737 aux_sym_7158 Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    h_step_52551 (fun T hT h_step_39657 => (h_step_28688 T hT h_step_39657).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have h_step_46230 : ∀ y', aux_sym_8954 (u 0) x y' := fun y' => (h_step_28688 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, h_step_42453⟩ := Q.S.line (u 0) x y h_step_46230
  have h_step_38872 : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have h_step_27461 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', aux_sym_8954 (u s) x y' := h_step_38872.eventually h_step_42453
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have h_step_27533 : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).aux_sym_5632 univ := by
    intro i
    have hi := (Q.S.line (u 0) x y h_step_46230).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, h_step_46230 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (h_step_30908.1 _ (h_step_27533 i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have h_step_43930 : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (h_step_25427.and_eventually (hbound.and (hroots.and (h_step_9400.and h_step_27461)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, h_step_9405⟩, aux_sym_7917, hat, ⟨h_step_29033, hM⟩, hreg⟩
    rw [← hw] at aux_sym_7917 h_step_29033 hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := PolySubgroupNs.complex_eventually_le_lem_6 aux_sym_3050 aux_sym_451 Q w L a col t h' h_step_26491.1 hcol h_step_9405
      (hat w col hw hcol) h_step_29033 j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.aux_sym_5632 (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have h_step_54970 := he₂ x hx hreg y j
    have h_step_13185 := he₂ x hx hreg y j'
    rw [hM] at h_step_54970 h_step_13185
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at h_step_54970
    simp only [hnot, ite_false] at h_step_13185
    have := aux_sym_7917 e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [h_step_54970, h_step_13185] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto h_step_43930 hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end aux_sym_5167.aux_sym_7962.AuxNs5779
