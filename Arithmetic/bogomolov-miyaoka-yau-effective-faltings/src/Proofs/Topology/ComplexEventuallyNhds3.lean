import Proofs.Calculus.DetComplexDeriv

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32

open Set Filter Topology Metric
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

namespace AuxNs6247

theorem of_complex_eventually_lem_6 {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → aux_sym_126 ℂ g n} (h : AuxNs6188 M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : AuxNs6188 M₁ N e D := by
  obtain ⟨hN, r, hr, hd, aux_sym_6589, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => aux_sym_6589 s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem aux_lem_5896 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {β β' : X → ℝ}
    (h : U.aux_sym_7037 β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.aux_sym_7037 β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem aux_lem_1142 {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X 0} (hU : U.auxDef_10289)
    (β : X → ℝ) : U.aux_sym_7037 β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem eq_of_complex_lem_57 {g n : ℕ} {M M' : aux_sym_126 ℂ g n} (hg : M.aux_sym_7455 = M'.aux_sym_7455)
    (he : ∀ p, M.aux_sym_201 p = M'.aux_sym_201 p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [aux_sym_126.aux_sym_201, AuxNs3968.AuxStruct209.c] using this
  have aux_sym_6589 : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst aux_sym_6589
  rfl

theorem aux_lem_26173 {g n : ℕ} (p : AuxNs73 n) (hp : p ∈ (aux_sym_8337 g n).filter fun p => 0 < p.aux_sym_257) :
    p.aux_sym_257.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [aux_sym_8337, Finset.inl_mem_disjSum, AuxNs3968.aux_sym_8337, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inl] at hw ⊢
    have aux_sym_5848 : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 aux_sym_5848
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [aux_sym_8337, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [AuxNs73.aux_sym_257, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end AuxNs6247

theorem AuxNs6247 : auxDef_5625 := by
  intro aux_sym_8186 aux_sym_5141 aux_sym_5624 aux_sym_7269 constant g n k S₀ X _ U M ψ hg hU hψ aux_sym_3024 aux_sym_4336 h_step_6774
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → aux_sym_126 ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have aux_sym_3246 : ∀ x, (M' x).AuxNs2025 S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact aux_sym_4336 x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact aux_sym_4336 x₀ hx₀
  have h_step_43319 : ∀ p, U.AuxNs3221 fun x => (M' x).aux_sym_201 p := fun p =>
    (aux_sym_8186.aux_sym_11016 k X U hU.1).2.2.1 _ _ (aux_sym_3024 p) fun x hx => by simp only [hM' x hx]
  have h_step_38998 : ∀ σ, U.auxDef_9398 σ → ∃ N e D, AuxNs6188 (M' ∘ σ) N e D ∧ complexEventuallyNhdsDef_13 σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := h_step_6774 σ hσ
    exact ⟨N, e, D, AuxNs6247.of_complex_eventually_lem_6 hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have h_step_30569 : ∀ C : aux_sym_2191 X 1, C.mvpolyEvalDef_9 → (∀ f, U.AuxNs3221 f → C.AuxNs3221 f) →
      (∀ σ, C.auxDef_9398 σ → U.auxDef_9398 σ) →
        auxDef_11617 C ψ (fun p x => (M' x).aux_sym_201 p) (fun p => p.aux_sym_257.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => aux_sym_5624 g n S₀ X C M' ψ hg hC (fun p => hm _ (h_step_43319 p)) aux_sym_3246
      fun σ hσ => h_step_38998 σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact AuxNs6247.aux_lem_1142 hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (aux_sym_8337 g n).filter (fun p => 0 < p.aux_sym_257),
        (fun p x => (M' x).aux_sym_201 p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨aux_sym_6589, -, hn, -⟩, -⟩, hi⟩ := aux_sym_4336 x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := aux_sym_5141.aux_sym_7213 ℂ g (M x).toAuxStruct209 hg aux_sym_6589
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [AuxNs3968.finsetDef_352, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [AuxNs73.aux_sym_257, Sum.elim_inl]; omega⟩)
      simpa [aux_sym_126.aux_sym_201] using this
    refine AuxNs6247.aux_lem_5896 (aux_sym_7269 k (small g) (∑ i ∈ S₀, i) X (AuxNs73 n) U ψ
      (fun p x => (M' x).aux_sym_201 p) (fun p => p.aux_sym_257.toNat)
      ((aux_sym_8337 g n).filter fun p => 0 < p.aux_sym_257) hU hψ h_step_43319 (Nat.factorial_pos _)
      AuxNs6247.aux_lem_26173 hnz h_step_30569 ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, aux_sym_126.aux_sym_127, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (AuxNs73 n) U ψ (fun p x => (M' x).aux_sym_201 p)
      (fun p => p.aux_sym_257.toNat) hU h_step_43319 (aux_sym_5624 g n S₀ X U M' ψ hg hU.1 h_step_43319 aux_sym_3246 h_step_38998) hle
    refine ⟨M x₀, fun x hx => AuxNs6247.eq_of_complex_lem_57 ?_ fun p => ?_⟩
    · exact (aux_sym_4336 x hx).1.1.2.2.2.trans (aux_sym_4336 x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
