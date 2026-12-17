import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_subset_lem_103 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) {φ ψ : X → ℝ}
    (h : ∀ x, φ x ≤ ψ x) : U.aux_decl_76 φ ⊆ U.aux_decl_76 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold aux_sym_2191.aux_sym_127
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  dsimp only
  gcongr
  exact h _

private lemma aux_lem_19057 {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, (Homeomorph.prodUnique _ Unit).symm,
      fun _ => rfl⟩, fun x _ => ?_⟩
  simp

private lemma aux_le_lem_7164 {N : ℕ} (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma aux_le_lem_10145 {X : Type} {N : ℕ} (U : aux_sym_2191 X N) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (aux_le_lem_7164 _))

private lemma aux_le_lem_6090 (l : AuxNs263) {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) (hU : U.mvpolyEvalDef_9)
    {φ ψ : X → ℝ} (hψ : U.AuxNs627 ψ) (h : ∀ x, φ x ≤ ψ x) : dim (U.aux_decl_76 φ) ≤ dim (U.aux_decl_76 ψ) := by
  have := ((l.fld_1041 _ X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (aux_subset_lem_103 U h))

private lemma filter_le_of_eventually_lem_2 {u : ℝ → ℝ} (h : ∀ᶠ s in atTop, 0 ≤ u s) : 0 ≤ limsup u atTop := by
  rw [limsup_eq]
  refine Real.sInf_nonneg fun a ha => ?_
  have ha' : ∀ᶠ s in atTop, u s ≤ a := ha
  obtain ⟨s, hs1, aux_sym_4074⟩ := (h.and ha').exists
  linarith

private lemma eventually_filter_le_of_complex_lem_4 (l : AuxNs263) (aux_sym_4992 : complexDef_50) {X : Type} [TopologicalSpace X] {N : ℕ}
    (W : aux_sym_2191 X N) (hW : W.auxDef_10289) {ψ P Q : X → ℝ} (hψ : W.AuxNs627 ψ) (hP : W.AuxNs627 P) (hQ : W.AuxNs627 Q)
    (hP0 : ∀ x, 0 ≤ P x) (h_step_17208 : ∀ x, 0 ≤ Q x) {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) {g : X → ℂ}
    (hg : g ∈ W.aux_decl_379 (a • P - b • Q)) (hg0 : g ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop, dim (W.aux_decl_76 (s • (ψ + ε • Q))) ≤ dim (W.aux_decl_76 (s • (ψ + δ • P))) := by
  set ε := δ * b / (2 * (a + 1)) with h_step_14735
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (a + 1) / δ)] with s hs
  have hsδ : 2 * (a + 1) ≤ s * δ := (div_le_iff₀ hδ).1 hs
  have hs0 : 0 ≤ s := by
    have : 0 ≤ 2 * (a + 1) / δ := by positivity
    linarith
  set m := ⌈s * ε / b⌉₊
  have aux_sym_9449 : 0 ≤ s * ε / b := by positivity
  have hm1 : s * ε / b ≤ m := Nat.le_ceil _
  have aux_sym_3668 : (m : ℝ) < s * ε / b + 1 := Nat.ceil_lt_add_one aux_sym_9449
  have hmb : s * ε ≤ m * b := by rwa [div_le_iff₀ hb] at hm1
  have ht : s * ε / b * (2 * (a + 1)) = s * δ := by
    rw [h_step_14735]
    field_simp
  have aux_sym_10627 : (m : ℝ) * a ≤ s * δ := by
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_3668.le ha, mul_nonneg aux_sym_9449 ha]
  have aux_sym_9572 : W.AuxNs627 (s • (ψ + ε • Q)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hQ))
  have h_step_49283 : W.AuxNs627 (a • P - b • Q) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  have aux_sym_10464 : W.AuxNs627 (s • (ψ + δ • P)) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hP))
  have hmul := (aux_sym_4992 N X X W id 1 (s • (ψ + ε • Q)) (a • P - b • Q) g m hW (aux_lem_19057 W) aux_sym_9572 h_step_49283 hg hg0).1
  refine hmul.trans (aux_le_lem_6090 l W hW.1 aux_sym_10464 fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hmb (h_step_17208 x), mul_le_mul_of_nonneg_right aux_sym_10627 (hP0 x)]

private lemma le_of_eventually_filter_lem_12 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : aux_sym_2191 X (n + 1))
    (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ)
    (h : ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ in atTop,
      dim (V.aux_decl_76 (s • (φ + ε • V.α))) ≤ dim (U.aux_decl_76 (s • (φ + δ • U.α)))) :
    V.aux_sym_10069 φ ≤ U.aux_sym_10069 φ := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold aux_sym_2191.aux_sym_10069
  refine le_ciInf fun δ => ?_
  obtain ⟨ε, hε, aux_sym_398⟩ := h δ δ.2
  have h_step_54287 : U.AuxNs627 U.α := Submodule.subset_span (l.aux_sym_11016 _ X U hU).2.2.2.2.2.2.1
  have h_step_6903 : U.AuxNs627 (φ + (δ : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_54287)
  obtain ⟨C, hC⟩ := ((l.fld_1041 _ X U hU).2 _ h_step_6903).2.2.2.2
  refine (ciInf_le ⟨0, ?_⟩ ⟨ε, hε⟩).trans ?_
  · rintro _ ⟨e, rfl⟩
    refine filter_le_of_eventually_lem_2 ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_nonneg (by positivity) (pow_nonneg hs.le _)
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [aux_sym_398, eventually_gt_atTop 0] with s hs hs0
      have hd : (dim (V.aux_decl_76 (s • (φ + ε • V.α))) : ℝ) ≤ dim (U.aux_decl_76 (s • (φ + (δ : ℝ) • U.α))) := by
        exact_mod_cast hs
      gcongr
    · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_gt_atTop 0] with s hs; exact div_nonneg (by positivity) (pow_nonneg hs.le _))
    · refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hpos : (0 : ℝ) < s ^ (n + 1) := pow_pos (lt_of_lt_of_le one_pos hs) _
      rw [div_le_iff₀ hpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

private lemma norm_eval_le_lem (l : AuxNs263) {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) (hU : U.mvpolyEvalDef_9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (U.Δ.totalDegree + 1) := by
  obtain ⟨-, a, C₀, hC₀⟩ := (l.aux_sym_11016 N X U hU).1 U.Δ
  have aux_sym_9197 : (1 : ℝ) ≤ max 1 C₀ := le_max_left _ _
  refine ⟨max 1 C₀, zero_le_one.trans aux_sym_9197, fun x hx => ?_⟩
  have hP : 1 ≤ 1 + aux_sym_1914 (U.p x) := le_add_of_nonneg_right (aux_le_lem_7164 _)
  have hP0 : 0 ≤ 1 + aux_sym_1914 (U.p x) := zero_le_one.trans hP
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans aux_sym_9197) (pow_nonneg hP0 _))
    (Nat.succ_ne_zero a)).1 ?_
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + 1)
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖MvPolynomial.eval (U.p x) U.Δ‖ := pow_succ _ _
    _ ≤ C₀ * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := hC₀ x hx
    _ ≤ max 1 C₀ ^ (a + 1) * (1 + aux_sym_1914 (U.p x)) ^ ((a + 1) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ aux_sym_9197 (Nat.succ_ne_zero a)))
          (pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ (Nat.le_succ a))) (pow_nonneg hP0 _)
          (pow_nonneg (zero_le_one.trans aux_sym_9197) _)
    _ = (max 1 C₀ * (1 + aux_sym_1914 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ (a + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (a + 1)]

private lemma mvpoly_norm_le_of_complex_lem (l : AuxNs263) {X : Type} [TopologicalSpace X] {N : ℕ} (U : aux_sym_2191 X N) (hU : U.mvpolyEvalDef_9)
    {f : X → ℂ} (hf : U.AuxNs3221 f) : ∃ a : ℕ, ∀ A, a ≤ A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (A * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, hC⟩ := hf
  obtain ⟨C₁, h_step_12040, hC₁⟩ := norm_eval_le_lem l U hU
  refine ⟨a, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hA
  refine ⟨C₁ ^ k * max C 0, by positivity, fun x hx => ?_⟩
  have hP0 : 0 ≤ 1 + aux_sym_1914 (U.p x) := add_nonneg zero_le_one (aux_le_lem_7164 _)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (C₁ * (1 + aux_sym_1914 (U.p x)) ^ (U.Δ.totalDegree + 1)) ^ k *
        (max C 0 * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC₁ x hx) k)
          ((hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP0 _)))
          (by positivity) (by positivity)
    _ = C₁ ^ k * max C 0 * (1 + aux_sym_1914 (U.p x)) ^ ((a + k) * (U.Δ.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul, show (a + k) * (U.Δ.totalDegree + 1) =
          (U.Δ.totalDegree + 1) * k + a * (U.Δ.totalDegree + 1) by ring, pow_add]
        ring

private lemma complex_ne_zero_lem_66 (l : AuxNs263) {X : Type} [TopologicalSpace X] {n : ℕ} (U V : aux_sym_2191 X n) (J : X → ℂ)
    (hU : U.mvpolyEvalDef_9) (hUV : U.auxDef_8378 V J) :
    ∃ (N : ℕ) (g : X → ℂ), g ∈ V.aux_decl_379 ((N : ℝ) • U.α - (1 : ℝ) • V.α) ∧ g ≠ 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨h, hh, h_step_54887, hpf⟩, h_step_52323, -⟩ := hUV
  choose f hf hfe using hpf
  obtain ⟨a₀, ha₀⟩ := mvpoly_norm_le_of_complex_lem l U hU hh
  choose a ha using fun i => mvpoly_norm_le_of_complex_lem l U hU (hf i)
  set A := a₀ + ∑ i, a i
  obtain ⟨C₀, -, hC₀⟩ := ha₀ A (Nat.le_add_right _ _)
  choose C aux_sym_9176 hC using fun i => ha i A
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))
  set d := U.Δ.totalDegree + 1
  have hD : V.aux_sym_8435 fun x => MvPolynomial.eval (U.p x) U.Δ := (h_step_52323 _ ((l.aux_sym_11016 n X U hU).1 U.Δ)).1
  have h_step_12512 : V.aux_sym_8435 h := (h_step_52323 h hh).1
  have h_step_13169 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by rw [h_step_54887] at hx₀; exact hx₀
  refine ⟨2 * (A * d), V.Ω.indicator fun x => MvPolynomial.eval (U.p x) U.Δ ^ A * h x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O σ hσ
    refine (((hD O σ hσ).pow A).mul (h_step_12512 O σ hσ)).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · exact fun x hx => indicator_of_notMem hx _
  · refine ⟨C₀ ^ 2 + ∑ i, C i ^ 2, fun x hx => ?_⟩
    have hxU : x ∈ U.Ω ∧ h x ≠ 0 := by rw [h_step_54887] at hx; exact hx
    rw [indicator_of_mem hx]
    have hP : 0 < 1 + aux_sym_1914 (U.p x) := add_pos_of_pos_of_nonneg one_pos (aux_le_lem_7164 _)
    have hQ : 0 < 1 + aux_sym_1914 (V.p x) := add_pos_of_pos_of_nonneg one_pos (aux_le_lem_7164 _)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, aux_sym_2191.α]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hP, Real.exp_log hQ, ← mul_div_assoc, le_div_iff₀ hQ]
    have e1 : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 * ‖V.p x i‖ ^ 2 =
        (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
      intro i
      rw [← hfe i x hx, norm_mul]
      ring
    have aux_sym_3389 : (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 ≤ (C₀ * (1 + aux_sym_1914 (U.p x)) ^ (A * d)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hC₀ x hxU.1) 2
    have bi : ∀ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 ≤
        (C i * (1 + aux_sym_1914 (U.p x)) ^ (A * d)) ^ 2 := fun i =>
      pow_le_pow_left₀ (by positivity) (hC i x hxU.1) 2
    calc ‖MvPolynomial.eval (U.p x) U.Δ ^ A * h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x))
        = (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖h x‖) ^ 2 +
            ∑ i, (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ A * ‖f i x‖) ^ 2 := by
          rw [mul_add, mul_one, norm_mul, norm_pow]
          unfold AuxNs5459.aux_sym_1914
          rw [Finset.mul_sum]
          simp_rw [e1]
      _ ≤ (C₀ * (1 + aux_sym_1914 (U.p x)) ^ (A * d)) ^ 2 + ∑ i, (C i * (1 + aux_sym_1914 (U.p x)) ^ (A * d)) ^ 2 :=
          add_le_add aux_sym_3389 (Finset.sum_le_sum fun i _ => bi i)
      _ = (C₀ ^ 2 + ∑ i, C i ^ 2) * (1 + aux_sym_1914 (U.p x)) ^ (2 * (A * d)) := by
          rw [add_mul (C₀ ^ 2), Finset.sum_mul]
          simp_rw [mul_pow, ← pow_mul, mul_comm (A * d) 2]
  · intro h0
    have := congrFun h0 x₀
    rw [indicator_of_mem hx₀] at this
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 x₀ h_step_13169.1)) h_step_13169.2 this

theorem aux_lem_24589 : auxDef_916 := by
  intro l _ aux_sym_4992 _ aux_sym_1624 n X _ U V J φ hU hUV hφ
  have hUs := hU.1
  have aux_sym_446 := l.change (n + 1) X U V J hU hUV
  have hV : V.auxDef_10289 := aux_sym_446.1
  have h_step_6745 : ∀ ψ, U.AuxNs627 ψ → V.AuxNs627 ψ := aux_sym_446.2.2.1
  have hcov := aux_sym_446.2.2.2 X id 1 (aux_lem_19057 U)
  have aux_sym_8145 := l.aux_sym_11016 (n + 1) X U hUs
  have h_step_42900 := l.aux_sym_11016 (n + 1) X V hV.1
  have h_step_54287 : U.AuxNs627 U.α := Submodule.subset_span aux_sym_8145.2.2.2.2.2.2.1
  have h_step_30271 : V.AuxNs627 V.α := Submodule.subset_span h_step_42900.2.2.2.2.2.2.1
  have hcont : ∀ ψ, U.AuxNs627 ψ → ContinuousOn ψ U.Ω := fun ψ hψ => (aux_sym_8145.2.2.2.2.2.2.2.2 ψ hψ).1
  have hdim : ∀ ψ, U.AuxNs627 ψ → dim (V.aux_decl_76 ψ) = dim (U.aux_decl_76 ψ) := fun ψ hψ =>
    (hcov.2.2.2.2 ψ (hcont ψ hψ)).2.2.1
  have hsU : ∀ s δ : ℝ, U.AuxNs627 (s • (φ + δ • U.α)) := fun s δ =>
    Submodule.smul_mem _ _ (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_54287))
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨N, g, hg, hg0⟩ := complex_ne_zero_lem_66 l U V J hUs hUV
    refine le_of_eventually_filter_lem_12 l U V hUs hφ fun δ hδ => ?_
    obtain ⟨ε, hε, aux_sym_398⟩ := eventually_filter_le_of_complex_lem_4 l aux_sym_4992 V hV (h_step_6745 φ hφ) (h_step_6745 _ h_step_54287) h_step_30271 (aux_le_lem_10145 U)
      (aux_le_lem_10145 V) one_pos (Nat.cast_nonneg N) hg hg0 hδ
    exact ⟨ε, hε, aux_sym_398.mono fun s hs => hs.trans (hdim _ (hsU s δ)).le⟩
  · obtain ⟨c, k, hk, g, hg, hg0⟩ := (aux_sym_1624 n X V U.α hV (h_step_6745 _ h_step_54287)).2.2.2.2.2.2.2.2
    rw [smul_sub, smul_smul] at hg
    refine le_of_eventually_filter_lem_12 l V U hV.1 (h_step_6745 φ hφ) fun δ hδ => ?_
    obtain ⟨ε, hε, aux_sym_398⟩ := eventually_filter_le_of_complex_lem_4 l aux_sym_4992 V hV (h_step_6745 φ hφ) h_step_30271 (h_step_6745 _ h_step_54287) (aux_le_lem_10145 V)
      (aux_le_lem_10145 U) (Nat.cast_pos.2 hk) (by positivity) hg hg0 hδ
    exact ⟨ε, hε, aux_sym_398.mono fun s hs => (hdim _ (hsU s ε)).symm.le.trans hs⟩
  · obtain ⟨h, hh, h_step_54887, -⟩ := hUV.2.2.1
    constructor
    · rintro ⟨k, hk, f, hf, aux_sym_706⟩
      have h_step_193 : U.AuxNs627 ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
      obtain ⟨g, hg, hgf⟩ := (hcov.2.2.2.2 _ (hcont _ h_step_193)).2.1 f hf
      obtain ⟨x, hx⟩ := Function.ne_iff.1 aux_sym_706
      have hxV : x ∈ V.Ω := by
        by_contra hxV
        exact hx (hf.2.1 x hxV)
      refine ⟨k, hk, g, hg, fun hg0 => hx ?_⟩
      have := hgf hxV
      rw [hg0] at this
      exact this.symm
    · rintro ⟨k, hk, g, hg, hg0⟩
      have hsub : V.Ω ⊆ U.Ω := fun x hx => by
        rw [h_step_54887] at hx
        exact hx.1
      have hgV : V.aux_sym_8435 g := hcov.2.1 g hg.1
      refine ⟨k, hk, V.Ω.indicator g, ⟨?_, fun x hx => indicator_of_notMem hx _, ?_⟩, ?_⟩
      · intro O σ hσ
        refine (hgV O σ hσ).congr fun ξ hξ => ?_
        simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
      · obtain ⟨C, hC⟩ := hg.2.2
        exact ⟨C, fun x hx => by rw [indicator_of_mem hx]; exact hC x (hsub hx)⟩
      · obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hg0
        have h_step_44283 : x₁ ∈ U.Ω := by
          by_contra h'
          exact hx₁ (hg.2.1 x₁ h')
        have aux_sym_8886 := l.aux_sym_8886 (n + 1) X U hUs
        have hclo := (aux_sym_8886.2.2.2.2.2.2.1 hU.2.isPreconnected g hg.1 ⟨x₁, h_step_44283, hx₁⟩).1
        obtain ⟨x₀, hx₀⟩ := hUV.2.1
        have h_step_15177 : ContinuousOn h U.Ω := aux_sym_8886.2.2.2.2.2.1 h hh.1
        obtain ⟨t, ht, h_step_7602⟩ := continuousOn_iff'.1 h_step_15177 {0}ᶜ isOpen_compl_singleton
        have h_step_13169 : x₀ ∈ U.Ω ∧ h x₀ ≠ 0 := by
          rw [h_step_54887] at hx₀
          exact hx₀
        have h_step_33774 : x₀ ∈ t := by
          have : x₀ ∈ h ⁻¹' {0}ᶜ ∩ U.Ω := ⟨h_step_13169.2, h_step_13169.1⟩
          rw [h_step_7602] at this
          exact this.1
        obtain ⟨y, aux_sym_5826, hyU, hy⟩ := mem_closure_iff.1 (hclo h_step_13169.1) t ht h_step_33774
        have hyV : y ∈ V.Ω := by
          have : y ∈ t ∩ U.Ω := ⟨aux_sym_5826, hyU⟩
          rw [← h_step_7602] at this
          rw [h_step_54887]
          exact ⟨this.2, this.1⟩
        intro h0
        have := congrFun h0 y
        rw [indicator_of_mem hyV] at this
        exact hy this

end aux_sym_5167.aux_sym_7962.aux_sym_116
