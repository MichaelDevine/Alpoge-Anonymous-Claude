import Proofs.General.AuxLemmas772

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma aux_eq_lem_8363 (ξ : AuxStruct22 1) : aux_sym_283 (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def aux_sym_182 (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / aux_sym_134 π s (π z)

private def aux_sym_3333 (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def aux_sym_363 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : aux_sym_2191 X 1) (π : Z → X)
    (τ : Fin C.aux_sym_377 → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.aux_sym_377, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma aux_le_lem_1875 {c : T → T → ℝ} (hc : AuxStruct220 c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = aux_sym_10413 c r b β - c b β := by unfold aux_sym_10413; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma aux_le_lem_1687 (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ aux_sym_182 π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma aux_lem_18571 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (aux_le_lem_1875 hc _ _ _) (hp0 h)

private lemma sum_eq_lem_719 {c : T → T → ℝ} (hc : AuxStruct220 c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    aux_sym_3333 c t₀ b' β p - aux_sym_3333 c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold aux_sym_3333
  rw [← (aux_lem_18571 hc t₀ b' β hp hp0).tsum_sub (aux_lem_18571 hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma le_of_complex_lem_45 {C : aux_sym_2191 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : aux_decl_860 G C π c s L) (hL : convexMvpolyPolyDef) (hC : complexDerivNormDef_14) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : aux_decl_654 (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (aux_sym_181 κ (aux_sym_10912 fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, aux_sym_182 (G := G) π s (τ t) = aux_sym_10912 (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (aux_sym_182 (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, h_step_38439⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
  obtain ⟨-, -, -, aux_sym_9871⟩ := h_step_38439 O τ hτ
  obtain ⟨hf, h_step_25190⟩ := aux_sym_9871 s L hD.aux_sym_1052 hD.cont
  have h_step_18833 : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨h_step_54887, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (aux_sym_283 t) (π (τ t)) ⟨h_step_54887, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_step_54887 hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, h_step_47938, -⟩ := hC G O _ hf h_step_18833
  have heq : ∀ t ∈ O, aux_sym_182 (G := G) π s (τ t) = aux_sym_10912 (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [aux_sym_182, aux_sym_10912, h_step_25190 t ht]
  exact ⟨h_step_47938, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma of_complex_lem_128 {C : aux_sym_2191 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : aux_decl_860 G C π c s L) (hL : convexMvpolyPolyDef) (hC : complexDerivNormDef_14) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (aux_sym_182 (G := G) π s z) 1 := by
  obtain ⟨-, -, -, h_step_11490, -⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
  obtain ⟨O, τ, hτ, hO, h_step_25136⟩ := h_step_11490 z hz
  have := ((le_of_complex_lem_45 hD hL hC hτ).2 _ hO).2
  rwa [h_step_25136] at this

private lemma eq_of_complex_lem_874 {C : aux_sym_2191 X 1} {π : Z → X} (hP : AuxNs186 G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    aux_sym_182 π s (g • z) (g * h) = aux_sym_182 π s z h := by
  simp only [aux_sym_182, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma eq_of_complex_lem_882 {C : aux_sym_2191 X 1} {π : Z → X} (hP : AuxNs186 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.aux_sym_377 → ℂ → Z} (hτ : ∀ k, aux_decl_654 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.aux_sym_124 (aux_sym_283 t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.aux_sym_377), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (aux_eq_lem_8363 _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma aux_sym_1131 {C : aux_sym_2191 X 1} {π : Z → X} (hP : AuxNs186 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.aux_sym_377 → ℂ → Z} (hτ : ∀ k, aux_decl_654 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.aux_sym_124 (aux_sym_283 t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.aux_sym_377} (hg : g • τ k (C.p (π z) 0) = z) :
    aux_sym_363 G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.aux_sym_377, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold aux_sym_363
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have h_step_54887 := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z h_step_54887 e₂
  rw [huniq g' hq, huniq g hg]

theorem aux_lem_20416 : auxDef_3941 := by
  intro _ hL hC h_step_11423 X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, h_step_38439⟩ := hL X Z G C π hD.aux_sym_10485 hD.principal
  have hopen : IsOpen (aux_decl_388 C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ aux_decl_388 C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ aux_decl_388 C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := h_step_11423 _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have aux_sym_5102 : ∀ x ∈ C.Ω, C.p x 0 ∉ aux_decl_388 C := fun x hx h => by
    change MvPolynomial.eval (aux_sym_283 (C.p x 0)) C.Δ = 0 at h
    rw [aux_eq_lem_8363] at h
    exact hD.aux_sym_10485.2.1 x hx h
  have hloc : ∀ t ∉ aux_decl_388 C, ∃ A : Finset {t // t ∉ aux_decl_388 C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, aux_sym_398⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, aux_sym_398⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * aux_sym_3333 c t₀ b (aux_sym_363 G C π (τ i) t₀ z) (aux_sym_182 (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, aux_sym_398⟩ := hloc _ (aux_sym_5102 _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := eq_of_complex_lem_882 hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := aux_sym_1131 hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : aux_sym_363 G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        aux_sym_1131 hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold aux_sym_3333
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, eq_of_complex_lem_874 hD.principal, mul_smul, hD.aux_sym_5559]
    · rw [aux_sym_398.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, aux_sym_398⟩ := hloc _ (aux_sym_5102 _ hz)
    have h1 := aux_sym_398.self_of_nhds
    have hs := of_complex_lem_128 hD hL hC hz
    have hs0 := aux_le_lem_1687 (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, sum_eq_lem_719 hD.fld_912 _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have h_step_22769 := le_of_complex_lem_45 hD hL hC hτ'
    obtain ⟨h_step_29818, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have h_step_40667 : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ aux_decl_388 C := by
      have := aux_sym_5102 _ h_step_29818
      rwa [h_step_40667 t₁ ht₁] at this
    obtain ⟨A, hA, hcd, aux_sym_398⟩ := hloc t₁ hr
    have h_step_12338 : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => aux_sym_3333 c t₀ b (aux_sym_363 G C π (τ i) t₀ (τ' t)) (aux_sym_182 (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨h_step_29818, hp₁⟩
      obtain ⟨-, -, h_step_6623, -⟩ := h_step_38439 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := h_step_6623 O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => aux_le_lem_1875 hD.fld_912 _ _ _
      refine ((h_step_22769.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw h_step_18087 hwi
      have hc := h_step_40667 w h_step_18087
      rw [aux_sym_1131 hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (h_step_22769.2 w h_step_18087).1]
      rfl
    have h_step_33668 : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        aux_sym_3333 c t₀ b (aux_sym_363 G C π (τ i) t₀ (τ' t)) (aux_sym_182 (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * aux_sym_3333 c t₀ b (aux_sym_363 G C π (τ i) t₀ (τ' t)) (aux_sym_182 (G := G) π s (τ' t)) := by
      filter_upwards [aux_sym_398, hO.mem_nhds ht₁] with w hw h_step_18087
      rw [h_step_40667 w h_step_18087]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (h_step_12338 i hi)).congr_of_eventuallyEq h_step_33668

end aux_sym_5167.aux_sym_7962.Order
