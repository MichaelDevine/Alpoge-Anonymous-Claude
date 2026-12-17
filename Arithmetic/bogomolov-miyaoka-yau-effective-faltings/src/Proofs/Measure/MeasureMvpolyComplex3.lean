import Proofs.General.AuxLemmas772

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma aux_sym_8660 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma aux_lem_27348 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (h : EqOn f g U.Ω) : U.aux_sym_8435 g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma mvpoly_eval_ne_zero_of_complex_lem (aux_sym_8186 : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {g : X → ℂ}
    (hg : U.aux_sym_8435 g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (h_step_31226 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, h_step_30374, h_step_28580, hdiff⟩ := ((aux_sym_8186.aux_sym_8886 n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, h_step_4301⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨h_step_30374, by simpa [h_step_28580] using h_step_31226⟩
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨h_step_28739, h_step_42621⟩ := h_step_4301 hξ
  have h_step_44372 := hσ.2.2 ξ h_step_28739
  simpa [h_step_44372.2] using aux_sym_8036 (σ ξ) h_step_44372.1 h_step_42621

private lemma finset_sum_le_of_continuous_lem {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have h_step_6020 : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have h_step_17829 : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have h_step_13983 : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have h_step_52143 : π z ∈ W := hz ▸ hxW
    have h_step_31632 : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, h_step_52143, h_step_31632, ↓reduceDIte] at he
    have h2 : (H ⟨z, h_step_52143⟩).2 = (H ⟨z', h_step_31632⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, h_step_52143⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', h_step_31632⟩).2))
      simpa using this
    have h1 : (H ⟨z, h_step_52143⟩).1 = (H ⟨z', h_step_31632⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have h_step_43155 : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have h_step_52143 : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((h_step_43155 z h_step_52143).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [h_step_6020 y hy.1 z h_step_52143]
    exact hy.2
  have aux_sym_446 : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) aux_sym_446
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => h_step_13983 y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact h_step_6020 y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := h_step_17829 z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_le_lem_319 (ξ : AuxStruct22 n) : ‖ξ‖ ^ 2 ≤ aux_sym_1914 ξ := by
  have h : ‖ξ‖ ≤ √(aux_sym_1914 ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(aux_sym_1914 ξ) ^ 2 := by gcongr
    _ = aux_sym_1914 ξ := Real.sq_sqrt (aux_sym_6697 ξ)

private lemma norm_le_lem_108 (ξ h_step_30717 : AuxStruct22 n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - h_step_30717‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + aux_sym_1914 h_step_30717) / r ^ 2) * (1 + aux_sym_1914 ξ) := by
  have h1 := norm_le_lem_319 ξ
  have h2 := norm_le_lem_319 h_step_30717
  have hn := aux_sym_6697 ξ
  have hn₀ := aux_sym_6697 h_step_30717
  have ht : ‖ξ - h_step_30717‖ ^ 2 ≤ 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 h_step_30717 := by
    have := norm_sub_le ξ h_step_30717
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖h_step_30717‖)]
  have hm : max 1 (‖ξ - h_step_30717‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - h_step_30717‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - h_step_30717‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * aux_sym_1914 ξ + 2 * aux_sym_1914 h_step_30717 ≤ 2 * (1 + aux_sym_1914 h_step_30717) * (1 + aux_sym_1914 ξ) := by nlinarith
  have h4 : (2 * aux_sym_1914 ξ + 2 * aux_sym_1914 h_step_30717) / r ^ 2 ≤ 2 * (1 + aux_sym_1914 h_step_30717) * (1 + aux_sym_1914 ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - h_step_30717‖ ^ 2 / r ^ 2 ≤ (2 * aux_sym_1914 ξ + 2 * aux_sym_1914 h_step_30717) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - h_step_30717‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + aux_sym_1914 h_step_30717) * (1 + aux_sym_1914 ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma aux_lem_27047 {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.AuxNs151 π e) (ξ : AuxStruct22 n) : ((U.pull π).aux_sym_124 ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma complex_norm_le_lem_5 (aux_sym_8186 : AuxNs263) {U V : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) (hV : V.mvpolyEvalDef_9)
    (h_step_30291 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.aux_sym_8435 (k i)) :
    ∃ (K : Set (AuxStruct22 n)) (C : ℝ), aux_decl_707 U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.AuxNs151 π e → V.AuxNs151 π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).aux_sym_8435 f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * aux_sym_273 k (π z) ≤ c * (1 + aux_sym_1914 (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).aux_sym_124 ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * aux_sym_273 k x ≤ C * b * (1 + aux_sym_1914 (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h_step_30291
  set h_step_30717 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball h_step_30717 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) h_step_30717 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with h_step_7004
  have hr : 0 < r := by positivity
  have hrε : closedBall h_step_30717 r ⊆ ball h_step_30717 ε := closedBall_subset_ball (by rw [h_step_7004]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (aux_sym_8186.aux_sym_8886 n X V hV).2.2.1 (ball h_step_30717 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (aux_sym_8186.aux_sym_8886 n X U hU).1
  have h_step_2579 : ∀ i, ContinuousOn (fun ξ => aux_sym_7962.aux_sym_273 k (σ i ξ)) (ball h_step_30717 ε) := fun i => by
    simp only [aux_sym_7962.aux_sym_273, aux_sym_1914]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall h_step_30717 r).exists_bound_of_continuousOn ((h_step_2579 i).mono hrε)
  set aux_sym_5046 := ∑ i, |M i|
  have h_step_13727 : ∀ i, ∀ ξ ∈ closedBall h_step_30717 r, aux_sym_7962.aux_sym_273 k (σ i ξ) ≤ aux_sym_5046 := fun i ξ hξ =>
    calc _ ≤ ‖aux_sym_7962.aux_sym_273 k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ aux_sym_5046 := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h_step_54493 : 0 ≤ aux_sym_5046 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall h_step_30717 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall h_step_30717 r
  set C₁ := 1 + 2 * (1 + aux_sym_1914 h_step_30717) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := aux_sym_6697 h_step_30717; positivity
  refine ⟨K, V.aux_sym_377 * aux_sym_5046 * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU h_step_5169 hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := aux_sym_8186.cover n X X' V π e hV h_step_5169
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have h_step_14301 : ∀ z, π z ∈ V.Ω → aux_sym_7962.aux_sym_273 g z = ‖f z‖ ^ 2 * aux_sym_7962.aux_sym_273 k (π z) := by
    intro z hz
    simp only [aux_sym_7962.aux_sym_273, aux_sym_1914, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have h_step_49404 : ∀ z, 0 ≤ aux_sym_7962.aux_sym_273 g z := fun z => aux_sym_6697 _
  have hg : ∀ i, g i ∈ (V.pull π).aux_decl_379 (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨aux_lem_27348 (aux_sym_8660 hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ aux_sym_7962.aux_sym_273 g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have aux_sym_4200 : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + aux_sym_1914 (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, aux_sym_2191.α, aux_sym_2191.pull, Function.comp]
        exact Real.exp_log (by have := aux_sym_6697 (V.p (π z)); positivity)
      rw [aux_sym_4200]
      have := aux_sym_6697 (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ aux_sym_7962.aux_sym_273 g z := h1
        _ = ‖f z‖ ^ 2 * aux_sym_7962.aux_sym_273 k (π z) := h_step_14301 z hz'
        _ ≤ c * (1 + aux_sym_1914 (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + aux_sym_1914 (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := aux_sym_8186.bernstein n X' (V.pull π) ι g 1 h_step_30717 r (V.aux_sym_377 * aux_sym_5046 * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have h_step_23817 : (V.pull π).aux_sym_124 ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [aux_sym_2191.aux_sym_124, aux_sym_2191.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, h_step_33580⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.aux_sym_124 ξ from ⟨hz, h_step_33580⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (h_step_5169.2 _ (hmem i ξ hξ))
    rw [h_step_23817, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, aux_sym_7962.aux_sym_273 g z ≤ ∑ _i : Fin V.aux_sym_377, aux_sym_5046 * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := aux_lem_27047 hU hcU (U.p (σ i ξ))
          have h_step_15994 := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at h_step_15994
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, aux_sym_7962.aux_sym_273 g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * aux_sym_7962.aux_sym_273 k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [h_step_14301 z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) h_step_15994
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm aux_sym_5046 b]
          exact mul_le_mul hle (h_step_13727 i ξ hξ) (aux_sym_6697 _) hb
      _ = V.aux_sym_377 * aux_sym_5046 * b := by simp [Finset.sum_const, mul_assoc])
  have h_step_50517 := aux_lem_27047 hV h_step_5169 (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ h_step_50517] at hx'
  have hA' : ∑ z ∈ A, aux_sym_7962.aux_sym_273 g z ≤ ∑ z ∈ h_step_50517.toFinset, aux_sym_7962.aux_sym_273 g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => h_step_50517.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [aux_sym_2191.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => h_step_49404 z
  have h_step_25880 : ∑ z ∈ A, aux_sym_7962.aux_sym_273 g z = (∑ z ∈ A, ‖f z‖ ^ 2) * aux_sym_7962.aux_sym_273 k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [h_step_14301 z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.aux_sym_377 : ℝ) * aux_sym_5046 * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * aux_sym_7962.aux_sym_273 k x = ∑ z ∈ A, aux_sym_7962.aux_sym_273 g z := h_step_25880.symm
    _ ≤ V.aux_sym_377 * aux_sym_5046 * b * max 1 (‖V.p x - h_step_30717‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.aux_sym_377 * aux_sym_5046 * b * (C₁ * (1 + aux_sym_1914 (V.p x))) := by gcongr; exact norm_le_lem_108 _ _ hr
    _ = V.aux_sym_377 * aux_sym_5046 * C₁ * b * (1 + aux_sym_1914 (V.p x)) := by ring

private def optionDef_118 (ξ : AuxStruct22 n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma aux_eq_lem_12860 (ξ : AuxStruct22 n) : aux_sym_1914 (optionDef_118 ξ) = 1 + aux_sym_1914 ξ := by
  simp [aux_sym_1914, optionDef_118, Fintype.sum_option]

private lemma eq_of_complex_lem_572 {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    aux_sym_1914 (fun q : ι × κ => u q.1 * v q.2) = aux_sym_1914 u * aux_sym_1914 v := by
  rw [aux_sym_1914, aux_sym_1914, aux_sym_1914, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma norm_eq_of_complex_lem_23 {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    aux_sym_1914 (fun i => u i * c) = aux_sym_1914 u * ‖c‖ ^ 2 := by
  simp [aux_sym_1914, mul_pow, Finset.sum_mul]

theorem aux_lem_23766 : auxDef_2153 := by
  intro aux_sym_8186 n X _ U L hU hL
  obtain ⟨B, B', ⟨aux_sym_4330, aux_sym_7915, h_step_40153, hA⟩, ⟨aux_sym_8628, aux_sym_9159, h_step_9734, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have aux_sym_3024 := aux_sym_8186.aux_sym_11016 n X U hU.1
  have h_step_19512 := aux_sym_8186.aux_sym_8886 n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, aux_sym_7915 k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [aux_sym_7962.aux_sym_273, aux_sym_1914, h0] at this
  have aux_sym_8159 : ∀ l : Option (Fin n), U.AuxNs3221 fun x => optionDef_118 (U.p x) l := by
    intro l
    refine aux_sym_3024.2.2.1 _ _ (aux_sym_3024.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [optionDef_118]
  set W : Fin aux_sym_4330 × Option (Fin n) → X → ℂ := fun q x => aux_sym_7915 q.1 x * optionDef_118 (U.p x) q.2 with h_step_33335
  have h_step_13028 : ∀ q, U.AuxNs3221 (W q) := fun q => (aux_sym_3024.2.1 _ _ (h_step_40153 q.1) (aux_sym_8159 q.2)).2
  have h_step_22832 : ∀ x, aux_sym_7962.aux_sym_273 W x = aux_sym_7962.aux_sym_273 aux_sym_7915 x * (1 + aux_sym_1914 (U.p x)) := fun x => by
    simp only [aux_sym_7962.aux_sym_273, W]
    rw [eq_of_complex_lem_572 (fun k => aux_sym_7915 k x) (optionDef_118 (U.p x)), aux_eq_lem_12860]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := mvpoly_eval_ne_zero_of_complex_lem aux_sym_8186 hU.1 (h_step_40153 k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, optionDef_118] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, optionDef_118, hgx]
  obtain ⟨V, J, h, aux_sym_2962, hV, h_step_8225, h_step_23220⟩ :=
    aux_sym_8186.aux_sym_3263 n X U (Fin aux_sym_4330 × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU h_step_13028 hind
  obtain ⟨h_step_11055, h_step_30291, ⟨h', h_step_17892, h_step_46993, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [h_step_46993]; exact fun x hx => hx.1
  set k : Fin aux_sym_8628 × Option (Fin n) → X → ℂ := fun q x => aux_sym_9159 q.1 x * optionDef_118 (U.p x) q.2 * (h x)⁻¹ with h_step_4589
  have hk : ∀ q, V.aux_sym_8435 (k q) := fun q => by
    have h_step_8883 := aux_sym_8186.aux_sym_11016 n X V h_step_11055
    have hinv : V.AuxNs3221 h⁻¹ := h_step_8883.2.2.2.2.1 h (hUV h h_step_8225) fun x hx => (h_step_23220 x hx).1
    exact ((h_step_8883.2.1 _ _ (h_step_8883.2.1 _ _ (hUV _ (h_step_9734 q.1)) (hUV _ (aux_sym_8159 q.2))).2 hinv).2).1
  have h_step_2579 : ∀ x, aux_sym_7962.aux_sym_273 k x = aux_sym_7962.aux_sym_273 aux_sym_9159 x * (1 + aux_sym_1914 (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [aux_sym_7962.aux_sym_273, k]
    rw [norm_eq_of_complex_lem_23 (fun q : Fin aux_sym_8628 × Option (Fin n) => aux_sym_9159 q.1 x * optionDef_118 (U.p x) q.2) (h x)⁻¹,
      eq_of_complex_lem_572 (fun j => aux_sym_9159 j x) (optionDef_118 (U.p x)), aux_eq_lem_12860, norm_inv, inv_pow]
  have aux_sym_4200 : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = aux_sym_7962.aux_sym_273 aux_sym_7915 x / aux_sym_7962.aux_sym_273 aux_sym_9159 x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, aux_sym_9176, hbound⟩ := complex_norm_le_lem_5 aux_sym_8186 hU.1 h_step_11055 h_step_30291 hVU hk
  refine ⟨K, C * max aux_sym_2962 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf h_step_33515
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (aux_sym_8186.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * aux_sym_7962.aux_sym_273 k (π z) ≤ c' * (1 + aux_sym_1914 (V.p (π z))) := by
    refine ⟨max c 0 * aux_sym_2962, fun z hz => ?_⟩
    have h_step_25586 := hVU hz
    obtain ⟨aux_sym_8602, aux_sym_10764, -⟩ := h_step_23220 (π z) hz
    have h_step_37854 := (hA _ h_step_25586).1
    have hB0 := (hB _ h_step_25586).1
    have hP : 0 < 1 + aux_sym_1914 (U.p (π z)) := by linarith [aux_sym_6697 (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 aux_sym_8602) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (aux_sym_7962.aux_sym_273 aux_sym_7915 (π z) / aux_sym_7962.aux_sym_273 aux_sym_9159 (π z)) := by
      have := hc z h_step_25586
      rw [Function.comp_apply, aux_sym_4200 _ h_step_25586] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h_step_2579, h_step_22832] at *
    calc ‖f z‖ ^ 2 * (aux_sym_7962.aux_sym_273 aux_sym_9159 (π z) * (1 + aux_sym_1914 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (aux_sym_7962.aux_sym_273 aux_sym_7915 (π z) / aux_sym_7962.aux_sym_273 aux_sym_9159 (π z)) *
          (aux_sym_7962.aux_sym_273 aux_sym_9159 (π z) * (1 + aux_sym_1914 (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (aux_sym_7962.aux_sym_273 aux_sym_7915 (π z) * (1 + aux_sym_1914 (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (aux_sym_2962 * (‖h (π z)‖ ^ 2 * (1 + aux_sym_1914 (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * aux_sym_2962 * (1 + aux_sym_1914 (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd h_step_33515
  have aux_sym_3375 := (aux_sym_8186.cover n X X' U π e hU.1 hcov).1
  have h_step_2795 : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.AuxNs3221 (Y i)) →
      ContinuousOn (aux_sym_7962.aux_sym_273 Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((h_step_19512.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have h_step_36079 : ContinuousOn (B - B') U.Ω :=
    (((h_step_2795 aux_sym_7915 h_step_40153).log fun x hx => (hA x hx).1.ne').sub ((h_step_2795 aux_sym_9159 h_step_9734).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := h_step_30291
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := h_step_46993 ▸ hy
  have h_step_39047 : U.Ω ⊆ closure V.Ω := by
    rw [h_step_46993]; exact (h_step_19512.2.2.2.2.2.2.1 hU.2.isPreconnected h' h_step_17892.1 ⟨y, hy'.1, hy'.2⟩).1
  refine finset_sum_le_of_continuous_lem hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((aux_sym_8186.aux_sym_8886 n X' (U.pull π) aux_sym_3375).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (h_step_36079.rexp)) hVU h_step_39047 fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨aux_sym_8602, -, aux_sym_8976⟩ := h_step_23220 x hx
  have hs := hV' x hx A hA'
  have h_step_37854 := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + aux_sym_1914 (U.p x) := by linarith [aux_sym_6697 (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 aux_sym_8602) 2
  rw [h_step_2579] at hs
  rw [h_step_22832] at aux_sym_8976
  rw [aux_sym_4200 x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have h_step_8670 : 0 ≤ C * b := mul_nonneg aux_sym_9176 hb
  have h1 : s * aux_sym_7962.aux_sym_273 aux_sym_9159 x * (1 + aux_sym_1914 (U.p x)) ≤ C * b * ((1 + aux_sym_1914 (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * aux_sym_7962.aux_sym_273 aux_sym_9159 x * (1 + aux_sym_1914 (U.p x)) ≤
      C * max aux_sym_2962 0 * b * (aux_sym_7962.aux_sym_273 aux_sym_7915 x * (1 + aux_sym_1914 (U.p x))) := by
    refine h1.trans ?_
    have : (1 + aux_sym_1914 (V.p x)) * ‖h x‖ ^ 2 ≤ max aux_sym_2962 0 * (aux_sym_7962.aux_sym_273 aux_sym_7915 x * (1 + aux_sym_1914 (U.p x))) := by
      rw [mul_comm]; exact aux_sym_8976.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + aux_sym_1914 (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max aux_sym_2962 0 * (aux_sym_7962.aux_sym_273 aux_sym_7915 x * (1 + aux_sym_1914 (U.p x)))) :=
          mul_le_mul_of_nonneg_left this h_step_8670
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * aux_sym_7962.aux_sym_273 aux_sym_9159 x * (1 + aux_sym_1914 (U.p x)) ≤
      C * max aux_sym_2962 0 * b * aux_sym_7962.aux_sym_273 aux_sym_7915 x * (1 + aux_sym_1914 (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end aux_sym_5167.aux_sym_7962.Order
