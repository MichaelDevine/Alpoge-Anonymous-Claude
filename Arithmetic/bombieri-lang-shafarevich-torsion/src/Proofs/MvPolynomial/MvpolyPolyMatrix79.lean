import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixIdeal20
import Proofs.Matrix.MatrixSubmoduleLinearMap2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem AuxNs5657.of_complex_lem_2 {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : AuxNs5657 D a) {φ : d' → d}
    (hφ : Function.Injective φ) : AuxNs5657 D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem AuxNs1017.of_complex_lem_106 {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : AuxNs1017 D (fun w k => a w (φ k)) f) : AuxNs1017 D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold aux_sym_7206 at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem aux_lem_27995 : auxDef_6891 := by
  intro aux_sym_5190 aux_sym_4350 aux_sym_4079 aux_sym_4520 aux_sym_7474 aux_sym_1112 aux_sym_9946 aux_sym_6905 h_step_38288 h_step_15486 g M 𝒯 hL c₀ v1 aux_sym_6589 h0
  obtain ⟨L₁, W, aux_sym_9303, hW, aux_sym_6395, h_step_25479⟩ := aux_sym_4520 g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 aux_sym_6589 h0
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := aux_sym_5190 g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos aux_sym_7333 aux_sym_9303
  obtain ⟨h_step_53088, hL'⟩ := h_step_21305 (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : aux_sym_6119 g M → aux_sym_6119 g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have aux_sym_10764 : ∀ τ c, aux_sym_9136 (M * (M₀ * L₁)) τ (up c) = aux_sym_9136 M τ c := fun τ c => by
    unfold aux_sym_9136
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.aux_sym_4076 _ aux_sym_6589
  obtain ⟨U, hU⟩ := aux_sym_1112 g _ h_step_53088 hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := aux_sym_9946 g M 𝒯 hL c₀ v1 aux_sym_6589 h0
  obtain ⟨𝓜, hM, aux_sym_3024, hinv⟩ := aux_sym_6905 g _ h_step_53088 hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := aux_sym_7474 g _ h_step_53088 hL'
  obtain ⟨hΓ, h_step_54887, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = aux_sym_177 M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [complexFinsetOptionDef, Option.elim, aux_sym_177, aux_sym_10764]
  have hmem : ∀ v ∈ U.Ω, v ∈ aux_sym_7103 g ∧ aux_sym_9136 M (sym v) c₀ ≠ 0 := fun v h => by
    rw [h_step_54887] at h
    exact ⟨h.1, aux_sym_10764 _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [h_step_54887]
    exact ⟨aux_sym_6589, by rw [aux_sym_10764]; exact h0, hχ⟩
  simp only [aux_sym_10764] at hinv
  obtain ⟨X, G, hF⟩ := h_step_38288 g _ U _ 𝓜 hM v1 hv1 (fun v => (aux_sym_9136 M (sym v) c₀)⁻¹ • W v)
    (fun v => (aux_sym_9136 M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (aux_sym_3024 _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) aux_sym_6395)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ aux_sym_472 g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := h_step_25479 γ ((hB.aux_sym_6874 γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v aux_sym_6589 => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v aux_sym_6589
      have h3 := (hmem _ (U.aux_sym_940 γ hγ v aux_sym_6589).1).2
      have h4 : aux_sym_9136 M (sym v) c₀ • W (auxDef_2809 γ v) =
        (ε * aux_sym_9136 M (sym (auxDef_2809 γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (auxDef_2809 γ v) = (aux_sym_9136 M (sym v) c₀)⁻¹ • aux_sym_9136 M (sym v) c₀ • W (auxDef_2809 γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [aux_sym_10764, aux_sym_10764, ← ((aux_sym_4079 g v).2 γ (U.aux_sym_8917 γ hγ v aux_sym_6589)).2.1] at h5
        have aux_sym_10106 := U.aux_sym_8917 γ hγ v aux_sym_6589
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := h_step_15486 g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem aux_eq_lem_14156 {g : ℕ} (τ : aux_sym_3628 g) : aux_sym_19 τ = pp (aux_sym_5531 τ) := by
  unfold aux_sym_19 pp
  rw [add_comm]
  rfl

theorem card_le_of_complex_dist_lem {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : mvpolyComplexEventuallyDef_8 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : mvpolyComplexDistDef_12 r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem aux_lem_20272 : auxDef_12013 := by
  intro aux_sym_5190 aux_sym_4350 aux_sym_9967 aux_sym_9222 conn aux_sym_6696 g
  classical
  obtain ⟨M₀, aux_sym_7333, h_step_21305⟩ := aux_sym_5190 g
  refine ⟨M₀, aux_sym_7333, fun M hM hd τ c₀ ⟨aux_sym_5811, hs, t1, aux_sym_799, aux_sym_8036⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_step_21305 M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (aux_sym_1184 (τ t)) = τ t := fun t ht => (aux_sym_4350 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_1184 (τ t) ∈ aux_sym_7103 g := fun t ht => by
    show sym _ ∈ aux_sym_5808 g
    rw [hsym t ht]
    exact hs t ht
  have aux_sym_5952 : ∀ t ∈ ball (0 : ℂ) 1, aux_sym_10930 (aux_sym_1184 (τ t)) = aux_sym_822 (τ t) := fun t ht => by
    unfold aux_sym_10930
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => aux_sym_1184 (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (aux_sym_5811 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (aux_sym_1184 (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, aux_sym_2720, h_step_28412, aux_sym_398, s, hind, hdim⟩ := aux_sym_6696 g _ U (fun t => aux_sym_1184 (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h aux_sym_799
    exact aux_sym_8036 (by rw [← hsym _ aux_sym_799, ← hsym _ hz]; exact congrArg sym this))
  have h3 := aux_sym_9222 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz h_step_28412 (aux_sym_9967 g 𝔫).1 aux_sym_398
  refine ⟨𝔫, ⟨hs 0 hz, aux_sym_2720, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← aux_sym_5952 0 hz]
    exact h_step_28412 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← aux_sym_5952 0 hz, ← aux_sym_5952 t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_complex_dist_lem s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (aux_sym_10930 (aux_sym_1184 (τ 0))) = aux_sym_19 (τ 0) := by rw [aux_eq_lem_14156, aux_sym_10930, hsym 0 hz]
    unfold aux_sym_5355 aux_sym_4713
    rw [← h5]
    beta_reduce at hdim
    omega

end aux_sym_9078.aux_sym_5475
