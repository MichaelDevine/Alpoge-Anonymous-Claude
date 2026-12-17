import Proofs.Measure.MeasureMvpolyLinIndep
import Proofs.MvPolynomial.MvpolyPolyComplex19

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open MvpolyPolyNs35

private theorem of_complex_continuous_lem_12 {n : ℕ} {X : Type} (U : aux_sym_2191 X n) {f g : X → ℂ} {ξ : AuxStruct22 n} {N : ℕ}
    (hf : U.auxDef_2247 f ξ N) (B : AuxStruct22 n → ℝ) (hB : ContinuousAt B ξ) (hg : ∀ y ∈ U.Ω, ‖g y‖ ≤ B (U.p y)) :
    U.auxDef_2247 (fun y => f y * g y) ξ N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (|B ξ| + 1), ?_⟩
  have hB' : ∀ᶠ ζ in 𝓝 ξ, B ζ < |B ξ| + 1 :=
    hB.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  filter_upwards [hC, hB'] with ζ hζ h_step_23433 y hy
  have h1 := hζ y hy
  have h2 : ‖g y‖ ≤ |B ξ| + 1 := by
    have := hg y hy.1
    rw [show U.p y = ζ from hy.2] at this
    linarith
  rw [norm_mul]
  calc ‖f y‖ * ‖g y‖ ≤ ‖f y‖ * (|B ξ| + 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * ‖ζ - ξ‖ ^ N * (|B ξ| + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (|B ξ| + 1) * ‖ζ - ξ‖ ^ N := by ring

private theorem sum_mem_of_complex_finset_lem_20 {n : ℕ} {X : Type} (U : aux_sym_2191 X n) {κ : Type} (t : Finset κ) (f : κ → X → ℂ)
    {ξ : AuxStruct22 n} {N : ℕ} (hf : ∀ i ∈ t, U.auxDef_2247 (f i) ξ N) :
    U.auxDef_2247 (fun y => ∑ i ∈ t, f i y) ξ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with ζ hζ hζ' y hy
    rw [Finset.sum_insert ha]
    calc ‖f a y + ∑ i ∈ t, f i y‖ ≤ ‖f a y‖ + ‖∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ C * ‖ζ - ξ‖ ^ N + D * ‖ζ - ξ‖ ^ N := add_le_add (hζ y hy) (hζ' y hy)
      _ = (C + D) * ‖ζ - ξ‖ ^ N := by ring

private theorem eq_zero_of_complex_sum_lem_4 {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {ι : Type} [Fintype ι]
    [DecidableEq ι] (O : Set (AuxStruct22 n)) (σ : ι → AuxStruct22 n → X) (hσ : ∀ b, U.auxDef_2664 O (σ b)) (ξ : AuxStruct22 n)
    (hξ : ξ ∈ O) (N : ℕ) (s : X → ℂ) (hs : U.aux_sym_8435 s) (hs0 : ∀ b, s (σ b ξ) ≠ 0) (e : ι → X → ℂ)
    (he : ∀ a, U.aux_sym_8435 (e a)) (he0 : ∀ a b, e a (σ b ξ) = if a = b then 1 else 0) (g : ι → finsetDef_396 n N → ℂ)
    (aux_sym_6589 : U.auxDef_2247 (fun y => s y * ∑ a, e a y * ∑ α, g a α * auxDef_2078 α.1 (U.p y - ξ)) ξ N) :
    ∀ a α, g a α = 0 := by
  intro a α
  classical
  let c : ι → (Fin n →₀ ℕ) → ℂ := fun a β => if h : β ∈ finsetDef_396 n N then g a ⟨β, h⟩ else 0
  have hsum : ∀ a z, ∑ β ∈ finsetDef_396 n N, c a β * auxDef_2078 β z = ∑ β, g a β * auxDef_2078 β.1 z := by
    intro a z
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [c, β.2]
  suffices h : ∀ a, ∀ β ∈ finsetDef_396 n N, c a β = 0 by
    have := h a α.1 α.2
    simpa [c, α.2] using this
  intro a
  refine eq_zero_of_complex_sum_lem_8 (c a) fun v => ?_
  rw [hsum]
  obtain ⟨C, hC⟩ := aux_sym_6589
  let ℓ : ℂ → AuxStruct22 n := fun t => ξ + t • v
  have h_step_1867 : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have h_step_6812 : ℓ 0 = ξ := by simp [ℓ]
  have h_step_50186 : Tendsto ℓ (𝓝 0) (𝓝 ξ) := h_step_6812 ▸ h_step_1867.tendsto 0
  have hO : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ t ∈ O := h_step_50186 (((hσ a).1).mem_nhds hξ)
  let q : ι → Polynomial ℂ := fun a =>
    ∑ β, Polynomial.C (g a β * auxDef_2078 β.1 v) * Polynomial.X ^ (∑ i, β.1 i)
  have h_step_12378 : ∀ a t, (q a).eval t = ∑ β, g a β * auxDef_2078 β.1 (t • v) := by
    intro a t
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sum_eq_of_complex_lem_90]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcont : ∀ (f : X → ℂ), U.aux_sym_8435 f → ∀ b, ContinuousAt (fun t => f (σ b (ℓ t))) 0 := by
    intro f hf b
    have h1 : ContinuousAt (f ∘ σ b) ξ :=
      ((hf O (σ b) (hσ b)).continuousOn).continuousAt (((hσ b).1).mem_nhds hξ)
    exact h1.comp_of_eq h_step_1867.continuousAt h_step_6812
  have key := eq_zero_of_poly_complex_lem_5 N q ?_ (fun b t => s (σ b (ℓ t))) (fun a b t => e a (σ b (ℓ t)))
    (fun b => hcont s hs b) (fun b => by simpa [h_step_6812] using hs0 b) (fun a b => hcont (e a) (he a) b)
    (fun a b => by simpa [h_step_6812] using he0 a b) ?_ a
  · have := congrArg (Polynomial.eval 1) key
    rw [h_step_12378] at this
    simpa using this
  · intro a d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun β _ => ?_
    have := (sum_iff_lem_11 β.1).1 β.2
    simp [show d ≠ ∑ i, (β : Fin n →₀ ℕ) i by omega]
  · intro b
    refine ⟨C * ‖v‖ ^ N, ?_⟩
    filter_upwards [h_step_50186.eventually hC, hO] with t ht h_step_38711
    have hmem : σ b (ℓ t) ∈ U.aux_sym_124 (ℓ t) := ⟨((hσ b).2.2 _ h_step_38711).1, ((hσ b).2.2 _ h_step_38711).2⟩
    have hp : U.p (σ b (ℓ t)) - ξ = t • v := by
      rw [((hσ b).2.2 _ h_step_38711).2]; simp [ℓ]
    have := ht _ hmem
    simp only [hp] at this
    have hlt : ℓ t - ξ = t • v := by simp [ℓ]
    rw [hlt, norm_smul, mul_pow] at this
    simp only [h_step_12378]
    linarith

private theorem lin_indep_complex_of_continuous_lem {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (N : ℕ) (ξ : Fin r → AuxStruct22 n) (O : Fin r → Set (AuxStruct22 n))
    (σ : Fin r → ι → AuxStruct22 n → X) (hσ : ∀ j b, U.auxDef_2664 (O j) (σ j b)) (hξ : ∀ j, ξ j ∈ O j)
    (s : Fin r → X → ℂ) (hs : ∀ j, U.aux_sym_8435 (s j)) (hs0 : ∀ j b, s j (σ j b (ξ j)) ≠ 0)
    (aux_sym_4750 : ∀ i j, i < j → U.auxDef_2247 (s j) (ξ i) N) (e : Fin r → ι → X → ℂ) (he : ∀ j a, U.aux_sym_8435 (e j a))
    (he0 : ∀ j a b, e j a (σ j b (ξ j)) = if a = b then 1 else 0) (B : Fin r → ι → AuxStruct22 n → ℝ)
    (hB : ∀ j a, Continuous (B j a)) (heB : ∀ j a, ∀ y ∈ U.Ω, ‖e j a y‖ ≤ B j a (U.p y)) :
    LinearIndependent ℂ (fun x : Fin r × ι × finsetDef_396 n N =>
      fun y => s x.1 y * e x.1 x.2.1 y * auxDef_2078 x.2.2.1 (U.p y - ξ x.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : Fin r × ι × finsetDef_396 n N → X → ℂ :=
    fun x y => s x.1 y * e x.1 x.2.1 y * auxDef_2078 x.2.2.1 (U.p y - ξ x.1) with hF
  have hg' : ∀ y, ∑ x, g x * F x y = 0 := by
    intro y
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a α, g (j, a, α) = 0 by
    intro x; exact h x.1 x.2.1 x.2.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ y, (∑ x, if x.1 = j then g x * F x y else 0) =
      -∑ x, if j < x.1 then g x * F x y else 0 := by
    intro y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hg' y)
    rcases lt_trichotomy x.1 j with h | h | h
    · have : g x = 0 := ih x.1 h x.2.1 x.2.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.auxDef_2247 (fun y => ∑ x, if j < x.1 then g x * F x y else 0) (ξ j) N := by
    refine sum_mem_of_complex_finset_lem_20 U _ _ fun x _ => ?_
    by_cases h : j < x.1
    · simp only [h, ↓reduceIte]
      have h1 := of_complex_continuous_lem_12 U (aux_sym_4750 j x.1 h)
        (fun ζ => ‖g x‖ * B x.1 x.2.1 ζ * ‖auxDef_2078 x.2.2.1 (ζ - ξ x.1)‖) (by
          refine Continuous.continuousAt ?_
          refine (continuous_const.mul (hB _ _)).mul (continuous_norm.comp ?_)
          unfold auxDef_2078
          fun_prop)
        (g := fun y => g x * e x.1 x.2.1 y * auxDef_2078 x.2.2.1 (U.p y - ξ x.1)) (by
          intro y hy
          rw [norm_mul, norm_mul]
          gcongr
          exact heB _ _ y hy)
      refine (congrArg (fun f => U.auxDef_2247 f (ξ j) N) ?_).mp h1
      funext y; simp only [hF]; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  have hG : U.auxDef_2247 (fun y => s j y * ∑ a, e j a y * ∑ α, g (j, a, α) * auxDef_2078 α.1 (U.p y - ξ j))
      (ξ j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    rw [← norm_neg, ← hsplit y] at h1
    convert h1 using 2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Fintype.sum_prod_type, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact eq_zero_of_complex_sum_lem_4 U (O j) (σ j) (hσ j) (ξ j) (hξ j) N (s j) (hs j) (hs0 j) (e j) (he j) (he0 j)
    (fun a α => g (j, a, α)) hG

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

private theorem aux_le_lem_7164 {d : ℕ} (z : AuxStruct22 d) : 0 ≤ aux_sym_1914 z := by
  unfold aux_sym_1914; positivity

private theorem norm_le_of_sum_lem_5 {d N : ℕ} (α : Fin d →₀ ℕ) (hα : ∑ i, α i ≤ N) (z ξ : AuxStruct22 d) :
    ‖auxDef_2078 α (z - ξ)‖ ^ 2 ≤ (2 * (1 + aux_sym_1914 ξ)) ^ N * (1 + aux_sym_1914 z) ^ N := by
  have hw : ∀ w : AuxStruct22 d, ‖auxDef_2078 α w‖ ^ 2 ≤ (1 + aux_sym_1914 w) ^ (∑ i, α i) := by
    intro w
    rw [auxDef_2078, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ‖w i‖ ^ 2 ≤ aux_sym_1914 w := by
      unfold aux_sym_1914
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have h2 : 1 + aux_sym_1914 (z - ξ) ≤ 2 * (1 + aux_sym_1914 ξ) * (1 + aux_sym_1914 z) := by
    have h3 : aux_sym_1914 (z - ξ) ≤ 2 * aux_sym_1914 z + 2 * aux_sym_1914 ξ := by
      unfold aux_sym_1914
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (z i) (ξ i)
      have h0 : 0 ≤ ‖(z - ξ) i‖ := norm_nonneg _
      simp only [Pi.sub_apply] at h0 ⊢
      nlinarith [norm_nonneg (z i), norm_nonneg (ξ i), sq_nonneg (‖z i‖ - ‖ξ i‖)]
    nlinarith [aux_le_lem_7164 z, aux_le_lem_7164 ξ, mul_nonneg (aux_le_lem_7164 z) (aux_le_lem_7164 ξ)]
  calc ‖auxDef_2078 α (z - ξ)‖ ^ 2 ≤ (1 + aux_sym_1914 (z - ξ)) ^ (∑ i, α i) := hw _
    _ ≤ (1 + aux_sym_1914 (z - ξ)) ^ N := pow_le_pow_right₀ (by linarith [aux_le_lem_7164 (z - ξ)]) hα
    _ ≤ (2 * (1 + aux_sym_1914 ξ) * (1 + aux_sym_1914 z)) ^ N := pow_le_pow_left₀ (by linarith [aux_le_lem_7164 (z - ξ)]) h2 _
    _ = (2 * (1 + aux_sym_1914 ξ)) ^ N * (1 + aux_sym_1914 z) ^ N := mul_pow _ _ _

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

private theorem continuous_norm_le_of_complex_lem {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) {f : X → ℂ} (c : ℕ)
    (hf : f ∈ U.aux_decl_379 ((c : ℝ) • U.α)) :
    ∃ B : AuxStruct22 n → ℝ, Continuous B ∧ ∀ y ∈ U.Ω, ‖f y‖ ≤ B (U.p y) := by
  obtain ⟨-, -, C, hC⟩ := hf
  refine ⟨fun ζ => 1 + C * (1 + aux_sym_1914 ζ) ^ c, by unfold aux_sym_1914; fun_prop, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 : Real.exp (((c : ℝ) • U.α) y) = (1 + aux_sym_1914 (U.p y)) ^ c := by
    rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, aux_sym_2191.α, Real.exp_log (by linarith [aux_le_lem_7164 (U.p y)])]
  rw [h2] at h1
  nlinarith [sq_nonneg (‖f y‖ - 1)]

private theorem norm_exp_le_of_sum_lem {n : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X n) (hl : AuxNs263) (hU : U.mvpolyEvalDef_9)
    {N : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ N) (ξ : AuxStruct22 n) :
    U.aux_sym_8435 (fun y => auxDef_2078 α (U.p y - ξ)) ∧
      ∃ C : ℝ, ∀ y ∈ U.Ω, ‖auxDef_2078 α (U.p y - ξ)‖ ^ 2 ≤ C * Real.exp (((N : ℝ) • U.α) y) := by
  refine ⟨?_, (2 * (1 + aux_sym_1914 ξ)) ^ N, fun y _ => ?_⟩
  · have h := ((hl.aux_sym_11016 n X U hU).1 (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))).1
    have heq : (fun y => MvPolynomial.eval (U.p y) (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))) =
        fun y => auxDef_2078 α (U.p y - ξ) := by
      funext y; simp [auxDef_2078]
    rwa [heq] at h
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, aux_sym_2191.α, Real.exp_log (by linarith [aux_le_lem_7164 (U.p y)])]
    exact norm_le_of_sum_lem_5 α hα _ _

theorem aux_lem_20578 : auxDef_4216 := by
  intro hl hc _ n μ r X _ U Λ ξ hU hΛ hξ
  classical
  have hS : U.mvpolyEvalDef_9 := hU.1
  have hαt : U.AuxNs627 U.α := Submodule.subset_span (hl.aux_sym_11016 (n + 1) X U hS).2.2.2.2.2.2.1
  choose hΔ k hk σ' h_step_49097 h_step_40002 h_step_49684 using hξ
  set K₀ := ∏ i, k i with hK₀
  have h_step_10799 : 0 < K₀ := Finset.prod_pos fun i _ => hk i
  have hex : ∀ i, k i * (K₀ / k i) = K₀ := fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h_step_41599 : ∀ i, 0 < K₀ / k i := fun i => by
    rcases Nat.eq_zero_or_pos (K₀ / k i) with h | h
    · have := hex i; rw [h, mul_zero] at this; omega
    · exact h
  have hball : ∀ i, ∃ ρ > 0, ∀ ζ ∈ ball (ξ i) ρ, MvPolynomial.eval ζ U.Δ ≠ 0 := fun i =>
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) (ξ i) (hΔ i)
  choose ρ hρ h_step_5300 using hball
  have h_step_45126 := (hl.aux_sym_8886 (n + 1) X U hS).2.2.1
  choose σ hσ hbij using fun i => h_step_45126 (ball (ξ i) (ρ i)) isOpen_ball (convex_ball _ _) (h_step_5300 i)
  have aux_sym_2202 : ∀ i b, σ i b (ξ i) ∈ U.aux_sym_124 (ξ i) := fun i b =>
    ⟨((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).1, ((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).2⟩
  obtain ⟨c, hsep⟩ := hc.separation (n + 1) X U hS
  choose e h_step_28032 he1 he0 using fun i b => hsep (σ i b (ξ i)) (aux_sym_2202 i b).1
  have h_step_30069 : ∀ i a b, e i a (σ i b (ξ i)) = if a = b then 1 else 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp [he1]
    · simp only [hab, ↓reduceIte]
      refine he0 i a _ ⟨(aux_sym_2202 i b).1, ?_⟩ fun h => hab ?_
      · rw [(aux_sym_2202 i a).2]; exact (aux_sym_2202 i b).2
      · exact ((hbij i (ξ i) (mem_ball_self (hρ i))).injOn (Set.mem_univ b) (Set.mem_univ a) h).symm
  choose B hBc h_step_50523 using fun i a => continuous_norm_le_of_complex_lem U c (h_step_28032 i a)
  have hφ : U.AuxNs627 (Λ + (μ : ℝ) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine aux_le_lem_8664 U hl hS _ hφ _ K₀ c h_step_10799 fun m hm => ?_
  set N := m * K₀ * μ with hN
  let s : Fin r → X → ℂ := fun i y => σ' i y ^ (m * (K₀ / k i))
  have h_step_48857 : ∀ i, s i ∈ U.aux_decl_379 (((m * K₀ : ℕ) : ℝ) • Λ) := by
    intro i
    have h := of_complex_lem_457 U (h_step_49097 i) (m * (K₀ / k i)) (Nat.mul_pos hm (h_step_41599 i))
    have hw : ((m * (K₀ / k i) : ℕ) : ℝ) • ((k i : ℝ) • Λ) = ((m * K₀ : ℕ) : ℝ) • Λ := by
      have aux_sym_1068 : m * (K₀ / k i) * k i = m * K₀ := by rw [mul_assoc, mul_comm (K₀ / k i), hex i]
      rw [smul_smul, ← Nat.cast_mul, aux_sym_1068]
    rwa [hw] at h
  have hs0 : ∀ i b, s i (σ i b (ξ i)) ≠ 0 := fun i b => pow_ne_zero _ (h_step_40002 i _ (aux_sym_2202 i b))
  have aux_sym_4750 : ∀ i j, i < j → U.auxDef_2247 (s j) (ξ i) N := by
    intro i j hij
    obtain ⟨C, hC⟩ := h_step_49684 j i hij
    refine ⟨C ^ (m * (K₀ / k j)), ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    simp only [s, norm_pow]
    calc ‖σ' j y‖ ^ (m * (K₀ / k j)) ≤ (C * ‖ζ - ξ i‖ ^ (k j * μ)) ^ (m * (K₀ / k j)) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = C ^ (m * (K₀ / k j)) * ‖ζ - ξ i‖ ^ N := by
          rw [mul_pow, ← pow_mul, hN]
          congr 2
          conv_rhs => rw [← hex j]
          ring
  have hli := lin_indep_complex_of_continuous_lem U N ξ (fun i => ball (ξ i) (ρ i)) σ hσ (fun i => mem_ball_self (hρ i))
    s (fun i => (h_step_48857 i).1) hs0 aux_sym_4750 e (fun i a => (h_step_28032 i a).1) h_step_30069 B hBc h_step_50523
  set ψ : X → ℝ := ((m * K₀ : ℕ) : ℝ) • (Λ + (μ : ℝ) • U.α) + (c : ℝ) • U.α with hψ
  have h_step_1804 : U.AuxNs627 ψ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hmem : ∀ x : Fin r × Fin U.aux_sym_377 × finsetDef_396 (n + 1) N,
      (fun y => s x.1 y * e x.1 x.2.1 y * auxDef_2078 x.2.2.1 (U.p y - ξ x.1)) ∈ U.aux_decl_379 ψ := by
    intro x
    have aux_sym_8921 : ∑ i, x.2.2.1 i ≤ N := ((sum_iff_lem_11 _).1 x.2.2.2).le
    obtain ⟨h_step_20972, hmb⟩ := norm_exp_le_of_sum_lem U hl hS x.2.2.1 aux_sym_8921 (ξ x.1)
    obtain ⟨-, -, aux_sym_9224, hCe⟩ := h_step_28032 x.1 x.2.1
    have h := mem_of_complex_lem_100 U (mem_of_complex_lem_100 U (h_step_48857 x.1) (h_step_28032 x.1 x.2.1).1 ⟨aux_sym_9224, hCe⟩) h_step_20972 hmb
    have hw : ((m * K₀ : ℕ) : ℝ) • Λ + (c : ℝ) • U.α + (N : ℝ) • U.α = ψ := by
      funext y; simp only [hψ, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [hw] at h
  have hcard := card_le_of_lin_indep_complex_lem_4 U hl hS h_step_1804 _ hli hmem
  have h_step_40890 := card_le_lem_275 (n + 1) N (Nat.succ_pos n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have aux_sym_1276 : r * U.aux_sym_377 * μ ^ (n + 1) * (m * K₀) ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_379 ψ) := by
    calc r * U.aux_sym_377 * μ ^ (n + 1) * (m * K₀) ^ (n + 1) = r * U.aux_sym_377 * N ^ (n + 1) := by rw [hN]; ring
      _ ≤ r * U.aux_sym_377 * ((n + 1).factorial * (finsetDef_396 (n + 1) N).card) := Nat.mul_le_mul_left _ h_step_40890
      _ = (n + 1).factorial * (r * (U.aux_sym_377 * (finsetDef_396 (n + 1) N).card)) := by ring
      _ ≤ (n + 1).factorial * dim (U.aux_decl_379 ψ) := Nat.mul_le_mul_left _ hcard
  exact_mod_cast aux_sym_1276

end aux_sym_5167.aux_sym_7962.aux_sym_116
