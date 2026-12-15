import Proofs.CoreArithmetic.OrderCoreArithmeticEq

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.Order
open Hyperbolic (Space2)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma polynomial_rings_eq_lem_3742 (ξ : Space2 1) : IsConvexMeasureExistsPred2 (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def tendstoCardNcardDef (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / matrix_linear_eq_lem_60 π s (π z)

private def IsAbsExistsPred108 (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def ArtinGaloisStruct12 (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : MatrixLinearNs626 X 1) (π : Z → X)
    (τ : Fin C.deg_ne_lem → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.deg_ne_lem, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma abs_le_lem_424 {c : T → T → ℝ} (hc : AbsStruct70 c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = coreArithmeticDef_2782 c r b β - c b β := by unfold coreArithmeticDef_2782; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma convex_measure_ne_lem_22 (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ tendstoCardNcardDef π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma polynomial_rings_eq_of_has_sum_lem {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (abs_le_lem_424 hc _ _ _) (hp0 h)

private lemma polynomial_rings_prop_of_has_sum_sum_lem {c : T → T → ℝ} (hc : AbsStruct70 c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    IsAbsExistsPred108 c t₀ b' β p - IsAbsExistsPred108 c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold IsAbsExistsPred108
  rw [← (polynomial_rings_eq_of_has_sum_lem hc t₀ b' β hp hp0).tsum_sub (polynomial_rings_eq_of_has_sum_lem hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma abs_le_lem_902 {C : MatrixLinearNs626 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsMatrixLinearExistsPred468 G C π c s L) (hL : MvpolyPolyConvexStruct) (hC : HasSumLogNormStruct) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : MatrixStruct46 (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (integrable_integral_eq_of_tendsto_lem κ (normDef_24 fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, tendstoCardNcardDef (G := G) π s (τ t) = normDef_24 (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (tendstoCardNcardDef (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, h_not_hyp_146⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
  obtain ⟨-, -, -, sumDef_588⟩ := h_not_hyp_146 O τ hτ
  obtain ⟨hf, h_le_hyp_7034⟩ := sumDef_588 s L hD.sum_le_lem_116 hD.cont
  have h_exists_hyp_168 : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨h_step_hyp_61992, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (IsConvexMeasureExistsPred2 t) (π (τ t)) ⟨h_step_hyp_61992, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z h_step_hyp_61992 hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, h_eq_hyp_8354, -⟩ := hC G O _ hf h_exists_hyp_168
  have heq : ∀ t ∈ O, tendstoCardNcardDef (G := G) π s (τ t) = normDef_24 (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [tendstoCardNcardDef, normDef_24, h_le_hyp_7034 t ht]
  exact ⟨h_eq_hyp_8354, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma has_sum_prop_lem_4 {C : MatrixLinearNs626 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsMatrixLinearExistsPred468 G C π c s L) (hL : MvpolyPolyConvexStruct) (hC : HasSumLogNormStruct) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (tendstoCardNcardDef (G := G) π s z) 1 := by
  obtain ⟨-, -, -, h_step_hyp_13034, -⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
  obtain ⟨O, τ, hτ, hO, h_eq_hyp_4402⟩ := h_step_hyp_13034 z hz
  have := ((abs_le_lem_902 hD hL hC hτ).2 _ hO).2
  rwa [h_eq_hyp_4402] at this

private lemma polynomial_rings_eq_lem_5882 {C : MatrixLinearNs626 X 1} {π : Z → X} (hP : MatrixLinearNs54 G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    tendstoCardNcardDef π s (g • z) (g * h) = tendstoCardNcardDef π s z h := by
  simp only [tendstoCardNcardDef, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma polynomial_rings_exists_lem_662 {C : MatrixLinearNs626 X 1} {π : Z → X} (hP : MatrixLinearNs54 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.deg_ne_lem → ℂ → Z} (hτ : ∀ k, MatrixStruct46 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.deg_ne_lem), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (polynomial_rings_eq_lem_3742 _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma convex_measure_mem_lem_62 {C : MatrixLinearNs626 X 1} {π : Z → X} (hP : MatrixLinearNs54 G π C.Ω) {O : Set ℂ}
    {τ : Fin C.deg_ne_lem → ℂ → Z} (hτ : ∀ k, MatrixStruct46 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.abs_le_lem_6 (IsConvexMeasureExistsPred2 t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.deg_ne_lem} (hg : g • τ k (C.p (π z) 0) = z) :
    ArtinGaloisStruct12 G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.deg_ne_lem, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold ArtinGaloisStruct12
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
  have h_step_hyp_61992 := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z h_step_hyp_61992 e₂
  rw [huniq g' hq, huniq g hg]

theorem artin_galois_eq_lem_6402 : IsArtinGaloisEqPred652 := by
  intro _ hL hC h_step_hyp_12948 X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, h_not_hyp_146⟩ := hL X Z G C π hD.MatrixLinearNs2798 hD.principal
  have hopen : IsOpen (InjMvpolyPolyStruct C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ InjMvpolyPolyStruct C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ InjMvpolyPolyStruct C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := h_step_hyp_12948 _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x ∈ C.Ω, C.p x 0 ∉ InjMvpolyPolyStruct C := fun x hx h => by
    change MvPolynomial.eval (IsConvexMeasureExistsPred2 (C.p x 0)) C.Δ = 0 at h
    rw [polynomial_rings_eq_lem_3742] at h
    exact hD.MatrixLinearNs2798.2.1 x hx h
  have hloc : ∀ t ∉ InjMvpolyPolyStruct C, ∃ A : Finset {t // t ∉ InjMvpolyPolyStruct C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, matrix_linear_eq_of_mvpoly_poly_lem_12⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * IsAbsExistsPred108 c t₀ b (ArtinGaloisStruct12 G C π (τ i) t₀ z) (tendstoCardNcardDef (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hloc _ (witt_subspace_prop_of_mvpoly_poly_lem_138 _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := polynomial_rings_exists_lem_662 hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := convex_measure_mem_lem_62 hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : ArtinGaloisStruct12 G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        convex_measure_mem_lem_62 hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold IsAbsExistsPred108
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, polynomial_rings_eq_lem_5882 hD.principal, mul_smul, hD.matrix_eq_lem_1508]
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hloc _ (witt_subspace_prop_of_mvpoly_poly_lem_138 _ hz)
    have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds
    have hs := has_sum_prop_lem_4 hD hL hC hz
    have hs0 := convex_measure_ne_lem_22 (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, polynomial_rings_prop_of_has_sum_sum_lem hD.val_fld_2056 _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have h_eq_hyp_4038 := abs_le_lem_902 hD hL hC hτ'
    obtain ⟨h_step_hyp_33844, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have h_step_hyp_46074 : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ InjMvpolyPolyStruct C := by
      have := witt_subspace_prop_of_mvpoly_poly_lem_138 _ h_step_hyp_33844
      rwa [h_step_hyp_46074 t₁ ht₁] at this
    obtain ⟨A, hA, hcd, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hloc t₁ hr
    have h_abs_hyp_36 : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => IsAbsExistsPred108 c t₀ b (ArtinGaloisStruct12 G C π (τ i) t₀ (τ' t)) (tendstoCardNcardDef (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨h_step_hyp_33844, hp₁⟩
      obtain ⟨-, -, h_eq_hyp_1154, -⟩ := h_not_hyp_146 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := h_eq_hyp_1154 O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => abs_le_lem_424 hD.val_fld_2056 _ _ _
      refine ((h_eq_hyp_4038.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw h_ideal_mem_hyp_32 hwi
      have hc := h_step_hyp_46074 w h_ideal_mem_hyp_32
      rw [convex_measure_mem_lem_62 hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (h_eq_hyp_4038.2 w h_ideal_mem_hyp_32).1]
      rfl
    have h_step_hyp_38134 : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        IsAbsExistsPred108 c t₀ b (ArtinGaloisStruct12 G C π (τ i) t₀ (τ' t)) (tendstoCardNcardDef (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * IsAbsExistsPred108 c t₀ b (ArtinGaloisStruct12 G C π (τ i) t₀ (τ' t)) (tendstoCardNcardDef (G := G) π s (τ' t)) := by
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, hO.mem_nhds ht₁] with w hw h_ideal_mem_hyp_32
      rw [h_step_hyp_46074 w h_ideal_mem_hyp_32]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (h_abs_hyp_36 i hi)).congr_of_eventuallyEq h_step_hyp_38134

end Arithmetic2.MilnorWood.Order
