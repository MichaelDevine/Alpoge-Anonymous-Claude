import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.Core
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem aux_le_lem_10145 {n : ℕ} {X : Type} (U : aux_sym_2191 X n) (x : X) : 0 ≤ U.α x := by
  unfold aux_sym_2191.α
  apply Real.log_nonneg
  have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem aux_subset_lem_126 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.aux_decl_76 ψ₁ ⊆ U.aux_decl_76 ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold aux_sym_2191.aux_sym_127
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem aux_subset_lem_96 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.aux_decl_379 ψ₁ ⊆ U.aux_decl_379 ψ₂ := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (ψ₁ x) := hC x hx
    _ ≤ max C 0 * Real.exp (ψ₁ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ₂ x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x hx)) (le_max_right _ _)

private theorem aux_le_lem_8664 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (hl : AuxNs263)
    (hU : U.mvpolyEvalDef_9) (φ : X → ℝ) (hφ : U.AuxNs627 φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.aux_decl_379 (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.aux_sym_10069 φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.aux_sym_11016 (n + 1) X U hU
  have hfd := (hl.fld_1041 (n + 1) X U hU).2
  have h_step_21576 : U.AuxNs627 U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold aux_sym_2191.aux_sym_10069
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.AuxNs627 (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_21576)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with h_step_20199
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [h_step_20199]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with h_step_2211
    have hms : (m : ℝ) ≤ s := by
      rw [h_step_2211]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have h_step_11817 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have h_step_43690 : U.AuxNs627 (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ h_step_21576)
    have hsub := (hfd _ h_step_43690).2.2.2.1
    have hincl : U.aux_decl_379 (s • φ + (b : ℝ) • U.α) ⊆ U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (aux_subset_lem_126 U fun x _ => ?_)
      have := aux_le_lem_10145 U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have h_step_27260 : dim (U.aux_decl_379 (s • φ + (b : ℝ) • U.α)) ≤ dim (U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_379 (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem card_le_of_lin_indep_complex_lem_4 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) (hl : AuxNs263) (hU : U.mvpolyEvalDef_9)
    {ψ : X → ℝ} (hψ : U.AuxNs627 ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.aux_decl_379 ψ) : Fintype.card κ ≤ dim (U.aux_decl_379 ψ) := by
  have := ((hl.fld_1041 n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.aux_decl_379 ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.aux_decl_379 ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem mem_of_complex_lem_100 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.aux_decl_379 φ) (hg : U.aux_sym_8435 g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.aux_decl_379 (φ + ψ) := by
  obtain ⟨hfh, aux_sym_706, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [aux_sym_706 y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem of_complex_lem_457 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.aux_decl_379 φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.aux_decl_379 ((p : ℝ) • φ) := by
  obtain ⟨hfh, aux_sym_706, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [aux_sym_706 y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem of_complex_eventually_lem {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {f g : X → ℂ} {x : X} {N : ℕ}
    (hf : U.AuxNs4283 f x N) (B : ℝ) (hg : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ ≤ B) :
    U.AuxNs4283 (fun z => f z * g z) x N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * max B 0, ?_⟩
  filter_upwards [hC, hg] with z h1 h2
  rw [norm_mul]
  have h3 : ‖g z‖ ≤ max B 0 := h2.trans (le_max_left _ _)
  calc ‖f z‖ * ‖g z‖ ≤ (C * ‖U.p z - U.p x‖ ^ N) * max B 0 :=
        mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * max B 0 * ‖U.p z - U.p x‖ ^ N := by ring

private theorem sum_mem_of_complex_finset_lem_25 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {κ : Type} (t : Finset κ)
    (f : κ → X → ℂ) {x : X} {N : ℕ} (hf : ∀ i ∈ t, U.AuxNs4283 (f i) x N) :
    U.AuxNs4283 (fun z => ∑ i ∈ t, f i z) x N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z h1 h2
    rw [Finset.sum_insert ha]
    calc ‖f a z + ∑ i ∈ t, f i z‖ ≤ ‖f a z‖ + ‖∑ i ∈ t, f i z‖ := norm_add_le _ _
      _ ≤ C * ‖U.p z - U.p x‖ ^ N + D * ‖U.p z - U.p x‖ ^ N := add_le_add h1 h2
      _ = (C + D) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem of_complex_lem_57 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {f : X → ℂ} {x : X} {a : ℕ}
    (hf : U.AuxNs4283 f x a) (p : ℕ) : U.AuxNs4283 (fun z => f z ^ p) x (p * a) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C ^ p, ?_⟩
  filter_upwards [hC] with z h
  rw [norm_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h p

private theorem of_complex_lem_93 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {s h : X → ℂ} {x : X}
    {N : ℕ} (aux_sym_6589 : U.AuxNs4283 (fun z => s z * h z) x N) (hs : ContinuousWithinAt s U.Ω x) (hs0 : s x ≠ 0) :
    U.AuxNs4283 h x N := by
  obtain ⟨C, hC⟩ := aux_sym_6589
  have hpos : 0 < ‖s x‖ := norm_pos_iff.2 hs0
  have h_step_42453 : ∀ᶠ z in 𝓝[U.Ω] x, ‖s x‖ / 2 < ‖s z‖ := hs.norm.eventually (lt_mem_nhds (half_lt_self hpos))
  refine ⟨C * (2 / ‖s x‖), ?_⟩
  filter_upwards [hC, h_step_42453] with z h1 h2
  rw [norm_mul] at h1
  have h4 : ‖h z‖ * (‖s x‖ / 2) ≤ C * ‖U.p z - U.p x‖ ^ N :=
    le_trans (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)) (by rw [mul_comm]; exact h1)
  calc ‖h z‖ = ‖h z‖ * (‖s x‖ / 2) * (2 / ‖s x‖) := by field_simp
    _ ≤ C * ‖U.p z - U.p x‖ ^ N * (2 / ‖s x‖) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = C * (2 / ‖s x‖) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem lin_indep_complex_of_continuous_lem_2 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {r : ℕ}
    {ι : Fin r → Type} [∀ j, Fintype (ι j)] (N : ℕ) (x : Fin r → X) (hx : ∀ j, x j ∈ U.Ω)
    (s : Fin r → X → ℂ) (hs : ∀ j, ContinuousOn (s j) U.Ω) (hs0 : ∀ j, s j (x j) ≠ 0)
    (aux_sym_4750 : ∀ i j, i < j → U.AuxNs4283 (s j) (x i) N) (F : ∀ j, ι j → X → ℂ)
    (hF : ∀ j a, ContinuousOn (F j a) U.Ω)
    (hind : ∀ j (g : ι j → ℂ), U.AuxNs4283 (∑ a, g a • F j a) (x j) N → g = 0) :
    LinearIndependent ℂ (fun y : (Σ j, ι j) => fun z => s y.1 z * F y.1 y.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∀ z, ∑ y, g y * (s y.1 z * F y.1 y.2 z) = 0 := by
    intro z
    have := congrFun hg z
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a, g ⟨j, a⟩ = 0 by
    intro y; exact h y.1 y.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ z, s j z * ∑ a, g ⟨j, a⟩ * F j a z =
      -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
    intro z
    rw [eq_neg_iff_add_eq_zero]
    have e1 : s j z * ∑ a, g ⟨j, a⟩ * F j a z =
        ∑ y, if y.1 = j then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · ring
        · exact absurd rfl h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [e1, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hg' z)
    rcases lt_trichotomy y.1 j with h | h | h
    · have : g y = 0 := ih y.1 h y.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.AuxNs4283 (fun z => ∑ y ∈ Finset.univ,
      (fun y z => if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0) y z) (x j) N := by
    refine sum_mem_of_complex_finset_lem_25 U Finset.univ _ fun y _ => ?_
    by_cases h : j < y.1
    · simp only [h, ↓reduceIte]
      have hc := ((hF y.1 y.2) (x j) (hx j)).norm
      have h1 := of_complex_eventually_lem U (aux_sym_4750 j y.1 h) (‖g y‖ * (‖F y.1 y.2 (x j)‖ + 1))
        (g := fun z => g y * F y.1 y.2 z) (by
          filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one _))] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
      refine (congrArg (fun f => U.AuxNs4283 f (x j) N) ?_).mp h1
      funext z; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  have hG : U.AuxNs4283 (fun z => s j z * (∑ a, g ⟨j, a⟩ • F j a) z) (x j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with z hz
    have e : s j z * (∑ a, g ⟨j, a⟩ • F j a) z =
        -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsplit z
    rw [e, norm_neg]
    exact hz
  have := hind j (fun a => g ⟨j, a⟩) (of_complex_lem_93 U hG ((hs j) (x j) (hx j)) (hs0 j))
  intro a
  exact congrFun this a

theorem aux_lem_20578 : auxDef_4216 := by
  intro hl _ n c μ t r X _ U Λ x hU hΛ ht hx
  classical
  have hS : U.mvpolyEvalDef_9 := hU.1
  have hαt : U.AuxNs627 U.α := Submodule.subset_span (hl.aux_sym_11016 (n + 1) X U hS).2.2.2.2.2.2.1
  have hcont : ∀ f, U.aux_sym_8435 f → ContinuousOn f U.Ω := (hl.aux_sym_8886 (n + 1) X U hS).2.2.2.2.2.1
  simp only [aux_sym_2191.AuxNs1114] at hx
  have h_step_30220 : ∀ i, x i ∈ U.Ω := fun i => (hx i).1
  choose c' F h_step_35926 h_step_4494 using fun i => (hx i).2.1
  choose k hk σ h_step_31041 h_step_20038 h_step_19508 using fun i => (hx i).2.2
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ∏ i, k i := ⟨∏ i, k i, rfl⟩
  have h_step_10799 : 0 < K₀ := hK₀ ▸ Finset.prod_pos fun i _ => hk i
  have hdvd : ∀ i, ∃ e, k i * e = K₀ := fun i =>
    by
    obtain ⟨e, h⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    exact ⟨e, by rw [hK₀, h]⟩
  choose e he using hdvd
  have h_step_1284 : ∀ i, 0 < e i := fun i => by
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · have := he i; rw [h, mul_zero] at this; omega
    · exact h
  set b : ℕ := ∑ i, c' i with hb
  have hcb : ∀ i, (c' i : ℝ) ≤ b := fun i => by
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c' j)) (Finset.mem_univ i)
  have h_step_41314 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hφ : U.AuxNs627 (Λ + ((c : ℝ) / t) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine aux_le_lem_8664 U hl hS _ hφ _ (t * K₀) b (Nat.mul_pos ht h_step_10799) fun m hm => ?_
  set M : ℕ := m * (t * K₀) with hM
  set l : ℕ := m * K₀ with hl'
  have hψ : U.AuxNs627 ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hG := lin_indep_complex_of_continuous_lem_2 U (ι := fun _ => Fin ((l * (t * μ) + n).choose (n + 1)))
    (l * (t * μ)) x h_step_30220 (fun i z => σ i z ^ (m * t * e i))
    (fun i => (hcont _ (h_step_31041 i).1).pow _) (fun i => pow_ne_zero _ (h_step_20038 i))
    (fun i j hij => by
      have h1 := of_complex_lem_57 U (h_step_19508 j i hij) (m * t * e j)
      have h2 : m * t * e j * (k j * μ) = l * (t * μ) := by rw [hl', ← he j]; ring
      rwa [h2] at h1)
    (fun i => F i l) (fun i a => hcont _ (h_step_35926 i l a).1) (fun i => h_step_4494 i l)
  have hmem : ∀ y : (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))),
      (fun z => σ y.1 z ^ (m * t * e y.1) * F y.1 l y.2 z) ∈
        U.aux_decl_379 ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) := by
    rintro ⟨i, a⟩
    have h1 := of_complex_lem_457 U (h_step_31041 i) (m * t * e i) (Nat.mul_pos (Nat.mul_pos hm ht) (h_step_1284 i))
    obtain ⟨h_step_1316, -, C, hC⟩ := h_step_35926 i l a
    have h2 := mem_of_complex_lem_100 U h1 h_step_1316 ⟨C, hC⟩
    refine aux_subset_lem_96 U (fun z _ => ?_) h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ((m * t * e i : ℕ) : ℝ) * ((k i : ℝ) * Λ z) = (M : ℝ) * Λ z := by
      rw [← mul_assoc]; congr 1; rw [hM, ← he i]; push_cast; ring
    have h4 : ((l * c + c' i : ℕ) : ℝ) = (M : ℝ) * ((c : ℝ) / t) + c' i := by
      rw [hM, hl']; push_cast; field_simp
    rw [h3, h4]
    have := mul_le_mul_of_nonneg_right (hcb i) (aux_le_lem_10145 U z)
    nlinarith
  have hcard := card_le_of_lin_indep_complex_lem_4 U hl hS hψ _ hG hmem
  have h_step_38854 : (l * (t * μ)) ^ (n + 1) ≤ (n + 1).factorial * (l * (t * μ) + n).choose (n + 1) := by
    have h := Nat.pow_sub_le_descFactorial (l * (t * μ) + n) (n + 1)
    rwa [Nat.descFactorial_eq_factorial_mul_choose, show l * (t * μ) + n + 1 - (n + 1) = l * (t * μ) by omega] at h
  have key : r * μ ^ (n + 1) * M ^ (n + 1) ≤
      (n + 1).factorial * dim (U.aux_decl_379 ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α)) := by
    calc r * μ ^ (n + 1) * M ^ (n + 1) = r * (l * (t * μ)) ^ (n + 1) := by rw [hM, hl']; ring
      _ ≤ r * ((n + 1).factorial * (l * (t * μ) + n).choose (n + 1)) := Nat.mul_le_mul_left _ h_step_38854
      _ = (n + 1).factorial * Fintype.card (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))) := by
        simp [Fintype.card_sigma]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  exact_mod_cast key

end aux_sym_5167.aux_sym_7962.Core
