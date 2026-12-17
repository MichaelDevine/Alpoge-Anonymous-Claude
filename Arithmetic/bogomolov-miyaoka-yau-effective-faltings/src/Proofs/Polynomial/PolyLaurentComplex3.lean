import Proofs.Polynomial.PolyLaurentAlgHom3
import Proofs.MvPolynomial.MvpolyPolyLaurentNe2
import Proofs.MvPolynomial.MvpolyPolyLaurentMem

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_31400 : auxDef_2592 := by
  intro cl aux_sym_8265 pf sc nm sp aux_sym_1945 g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := aux_sym_398.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).AuxNs199 (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, AuxNs6060 (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (aux_lem_18303 _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := complex_continuous_mem_of_finset_lem_2 pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).aux_sym_7455)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (continuous_of_laurent_alg_hom_lem (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (continuous_of_laurent_alg_hom_lem (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : AuxNs1909 k d, AuxNs6060 (C' s)
      (auxDef_13524 (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (auxDef_13524 (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.aux_sym_226 (s ^ (-e)) = y (s ^ N) ∧ (aux_decl_332 v.2).Separable := fun s hs v aux_sym_6589 => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := AuxNs6060.complex_of_laurent_alg_hom_lem cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ aux_sym_6589)
    have h₁ : v.aux_sym_226 (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact AuxNs6060.aux_lem_392 cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, aux_sym_10764, hsep⟩ :=
    complex_analytic_ne_of_deriv_lem cl aux_sym_8265 pf sp aux_sym_1945 hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, aux_sym_6589⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).aux_sym_226 (p.1 ^ (-e)), ?_⟩, hcusp,
    (aux_sym_10764 0 (mem_ball_self hr)).iff_of_complex_lem cl aux_sym_8265 nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [aux_sym_398, hsep] with s hs hsep
  have aux_sym_1515 := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (iff_of_laurent_alg_hom_lem_7 (hI s hs).choose_spec.2).1
    (((hyp _).iff_of_complex_lem cl aux_sym_8265 nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).aux_sym_226 (s ^ (-e))).AuxNs285 := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((aux_sym_6589 s hs l).2.iff_of_complex_lem cl aux_sym_8265 nm aux_sym_1515 hk hg').2 hn)
  have h₀ := (aux_sym_6589 s hs 0).2
  have h₁ := (aux_sym_6589 s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨continuous_of_complex_lem_19 ?_ (aux_sym_6589 s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((aux_sym_10764 s hs.1).iff_of_complex_lem cl aux_sym_8265 nm aux_sym_1515 hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (aux_lem_2465 cl pf aux_sym_1515 hk hg' hd (fun l => (aux_sym_6589 s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [AuxNs6060.aux_lem_392 cl pf aux_sym_1515 hk hg' hd h₁ (aux_sym_10764 s hs.1)]

end aux_sym_5167.aux_sym_7962.AuxNs5282
