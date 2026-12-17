import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs5779
open _root_.aux_sym_5167.aux_sym_7962.Order

variable {P B G : Type} [TopologicalSpace P] [Group G] {K : B → B → G}

private lemma AuxNs136.aux_lem_602 {x : P → B} {f : P → G} (hf : AuxNs136 K x f) (c : G) :
    AuxNs136 K x (fun p => f p * c) := fun p =>
  (hf p).mono fun p' hp' => by simp only [hp', mul_assoc]

private lemma AuxNs136.comp {Q : Type} [TopologicalSpace Q] {x : P → B} {f : P → G}
    (hf : AuxNs136 K x f) {φ : Q → P} (hφ : Continuous φ) : AuxNs136 K (x ∘ φ) (f ∘ φ) :=
  fun q => hφ.continuousAt.eventually (hf (φ q))

private lemma AuxNs136.aux_eq_lem_96 [PreconnectedSpace P] {x : P → B} {f f' : P → G}
    (hf : AuxNs136 K x f) (hf' : AuxNs136 K x f') {p₀ : P} (h₀ : f p₀ = f' p₀) : f = f' := by
  have hopen : IsOpen {p | f p = f' p} := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2, hp]
  have hclosed : IsOpen {p | f p = f' p}ᶜ := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_compl_iff, mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2]
      exact fun h' => hp (mul_left_cancel h')
  have huniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ {p | f p = f' p} := huniv ▸ mem_univ p
  exact hp

private lemma AuxNs136.eq_of_continuous_lem_2 [TopologicalSpace B] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : nhdsDef_3) (hK : auxDef_7880 K) {x : P → B} (hx : Continuous x) (p₀ : P) :
    ∃ f : P → G, AuxNs136 K x f ∧ f p₀ = 1 := by
  obtain ⟨t, aux_sym_5928, hnhds⟩ := hcov B G G K hK
  let := t
  obtain ⟨F, ⟨hF₀, h_step_36299⟩, -⟩ := aux_sym_5928.existsUnique_continuousMap_lifts ⟨x, hx⟩ p₀ (x p₀, 1) rfl
  have hfst : ∀ p, (F p).1 = x p := fun p => congrFun h_step_36299 p
  refine ⟨fun p => (F p).2, fun p => ?_, by simp [hF₀]⟩
  have h : Tendsto F (𝓝 p) (map (fun x' => (x', K (F p).1 x' • (F p).2)) (𝓝 (F p).1)) := by
    rw [← hnhds]
    exact F.continuous.continuousAt
  filter_upwards [h range_mem_map] with p' hp'
  obtain ⟨x', hx'⟩ := hp'
  have h1 : x' = x p' := by rw [← hfst p', ← hx']
  have h2 : (F p').2 = K (F p).1 x' • (F p).2 := by rw [← hx']
  rw [h2, h1, hfst p, smul_eq_mul]

private lemma aux_sym_8435.aux_lem_392 {x : ℝ → B} {g g' : G} (h : aux_sym_8435 K x g) (h' : aux_sym_8435 K x g') : g = g' := by
  obtain ⟨f, hf, aux_sym_706, rfl⟩ := h
  obtain ⟨f', hf', h_step_14599, rfl⟩ := h'
  rw [hf.aux_eq_lem_96 hf' (p₀ := 0) (aux_sym_706.trans h_step_14599.symm)]

private lemma AuxNs136.aux_eq_lem_13050 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi)) {f : ℝ → G}
    (hf : AuxNs136 K x f) (aux_sym_706 : f 0 = 1) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ * f (2 * Real.pi) := by
  have h := hf.comp (continuous_add_const (2 * Real.pi))
  rw [show (x ∘ fun θ => θ + 2 * Real.pi) = x from funext hx] at h
  have := h.aux_eq_lem_96 (hf.aux_lem_602 (f (2 * Real.pi))) (p₀ := 0) (by simp [aux_sym_706])
  exact congrFun this θ

private lemma AuxNs136.aux_eq_lem_7634 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi))
    {f : ℝ → G} (hf : AuxNs136 K x f) (aux_sym_706 : f 0 = 1) (n : ℤ) :
    f (n * (2 * Real.pi)) = f (2 * Real.pi) ^ n := by
  refine Int.induction_on n (by simp [aux_sym_706]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf.aux_eq_lem_13050 hx aux_sym_706, ih, zpow_add_one]
  · have h := hf.aux_eq_lem_13050 hx aux_sym_706 (((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem aux_lem_12365 : auxDef_6176 := by
  intro hcov B G _ _ K hK
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, aux_sym_706⟩ := AuxNs136.eq_of_continuous_lem_2 hcov hK hx (0 : ℝ)
    exact ⟨f (2 * Real.pi), ⟨f, hf, aux_sym_706, rfl⟩, fun g' h' => h'.aux_lem_392 ⟨f, hf, aux_sym_706, rfl⟩⟩
  · rintro g hper ⟨f, hf, aux_sym_706, rfl⟩ n
    exact ⟨fun θ => f (n * θ), hf.comp (continuous_const_mul _), by simp [aux_sym_706],
      hf.aux_eq_lem_7634 hper aux_sym_706 n⟩
  · rintro x g g' hx hp1 hp2 ⟨f1, hf1, h_step_26556, rfl⟩ ⟨f2, hf2, h_step_44121, rfl⟩
    obtain ⟨φ, hφ, h_step_1004⟩ := AuxNs136.eq_of_continuous_lem_2 hcov hK hx ((0, 0) : ℝ × ℝ)
    have r1 : φ (2 * Real.pi, 0) = f1 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_id.prodMk continuous_const : Continuous fun θ : ℝ => (θ, (0 : ℝ)))).aux_eq_lem_96
        hf1 (p₀ := 0) (by simp [h_step_1004, h_step_26556])) _
    have r2 : φ (0, 2 * Real.pi) = f2 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_const.prodMk continuous_id : Continuous fun θ : ℝ => ((0 : ℝ), θ))).aux_eq_lem_96
        hf2 (p₀ := 0) (by simp [h_step_1004, h_step_44121])) _
    have shift : ∀ c : ℝ × ℝ, Function.Periodic x c → ∀ q, φ (q + c) = φ q * φ c := by
      intro c hc q
      have h := hφ.comp (continuous_add_const c)
      rw [show (x ∘ fun q => q + c) = x from funext hc] at h
      exact congrFun (h.aux_eq_lem_96 (hφ.aux_lem_602 (φ c)) (p₀ := 0) (by simp; exact h_step_1004)) q
    have d1 : φ (2 * Real.pi, 2 * Real.pi) = f2 (2 * Real.pi) * f1 (2 * Real.pi) := by
      have := shift _ hp1 (0, 2 * Real.pi)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    have d2 : φ (2 * Real.pi, 2 * Real.pi) = f1 (2 * Real.pi) * f2 (2 * Real.pi) := by
      have := shift _ hp2 (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    refine ⟨d2.symm.trans d1, fun θ => φ (θ, θ),
      hφ.comp (continuous_id.prodMk continuous_id : Continuous fun θ : ℝ => (θ, θ)), ?_, d1⟩
    exact h_step_1004

end aux_sym_5167.aux_sym_7962.AuxNs5779
