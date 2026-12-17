import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
private lemma aux_le_lem_10145 (U : aux_sym_2191 X n) (x : X) : 0 ≤ U.α x := by
  unfold aux_sym_2191.α
  apply Real.log_nonneg
  have : 0 ≤ aux_sym_1914 (U.p x) := by simp only [AuxNs5459.aux_sym_1914]; positivity
  linarith

private lemma aux_subset_lem_126 (U : aux_sym_2191 X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.aux_decl_76 φ ⊆ U.aux_decl_76 ψ := by
  intro f hf
  obtain ⟨h₁, h₂, h₃⟩ := hf
  refine ⟨h₁, h₂, lt_of_le_of_lt (MeasureTheory.lintegral_mono fun ξ =>
    ENNReal.tsum_le_tsum fun x => ?_) h₃⟩
  simp only
  gcongr
  exact h x

private lemma aux_subset_lem_96 (U : aux_sym_2191 X n) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.aux_decl_379 φ ⊆ U.aux_decl_379 ψ := by
  intro f hf
  obtain ⟨h₁, h₂, C, hC⟩ := hf
  refine ⟨h₁, h₂, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ max C 0 * Real.exp (φ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ x) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x)) (le_max_right _ _)

omit [TopologicalSpace X] in
private lemma le_of_submodule_complex_lem_8 {A B : Set (X → ℂ)} (h : A ⊆ B) (hB : Module.Finite ℂ (Submodule.span ℂ B)) :
    dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono h)

private lemma le_of_mvpoly_submodule_lem_2 (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (E : ℕ)
    (h : ∀ f ∈ U.aux_decl_76 φ, (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.aux_decl_379 ψ)
    (hfin : Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 ψ))) : dim (U.aux_decl_76 φ) ≤ dim (U.aux_decl_379 ψ) := by
  set D : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E
  let M : (X → ℂ) →ₗ[ℂ] (X → ℂ) := LinearMap.mulLeft ℂ D
  have hM : ∀ f, M f = fun x => D x * f x := fun f => rfl
  have hmaps : ∀ f ∈ Submodule.span ℂ (U.aux_decl_76 φ), M f ∈ Submodule.span ℂ (U.aux_decl_379 ψ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (by rw [hM]; exact h g hg)
    | zero => simp
    | add g g' _ _ hg hg' => rw [map_add]; exact Submodule.add_mem _ hg hg'
    | smul a g _ hg => rw [map_smul]; exact Submodule.smul_mem _ a hg
  have aux_sym_6647 : ∀ f ∈ Submodule.span ℂ (U.aux_decl_76 φ), ∀ x ∉ U.Ω, f x = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg => exact hg.2.1
    | zero => simp
    | add g g' _ _ hg hg' => intro x hx; simp [hg x hx, hg' x hx]
    | smul a g _ hg => intro x hx; simp [hg x hx]
  let L : Submodule.span ℂ (U.aux_decl_76 φ) →ₗ[ℂ] Submodule.span ℂ (U.aux_decl_379 ψ) :=
    LinearMap.codRestrict _ (M.domRestrict _) fun f => hmaps f.1 f.2
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun f hf => ?_
    have hf' : M f.1 = 0 := congrArg Subtype.val hf
    ext x
    by_cases hx : x ∈ U.Ω
    · have hD : D x ≠ 0 := pow_ne_zero E (hU.2.1 x hx)
      have := congrFun hf' x
      rw [hM] at this
      simpa [hD] using this
    · simpa using aux_sym_6647 f.1 f.2 x hx
  exact LinearMap.finrank_le_finrank_of_injective hL

private lemma aux_lem_9772 {U : aux_sym_2191 X n} {φ ψ : X → ℝ} (hφ : U.AuxNs627 φ) (hψ : U.AuxNs627 ψ) :
    U.AuxNs627 (φ + ψ) :=
  Submodule.add_mem _ hφ hψ

private lemma aux_lem_2875 {U : aux_sym_2191 X n} (c : ℝ) {φ : X → ℝ} (hφ : U.AuxNs627 φ) : U.AuxNs627 (c • φ) :=
  Submodule.smul_mem _ c hφ

private lemma aux_lem_26197 (hL : AuxNs263) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9) : U.AuxNs627 U.α :=
  Submodule.subset_span (hL.aux_sym_11016 n X U hU).2.2.2.2.2.2.1

private lemma filter_le_lem_2 (hL : AuxNs263) {U : aux_sym_2191 X (n + 1)} (hU : U.mvpolyEvalDef_9) {ψ : X → ℝ}
    (hψ : U.AuxNs627 ψ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.aux_decl_76 (s • ψ)) : ℝ) / s ^ (n + 1)) := by
  obtain ⟨C, hC⟩ := ((hL.fld_1041 (n + 1) X U hU).2 ψ hψ).2.2.2.2
  refine isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [div_le_iff₀ hpos, mul_assoc]
  gcongr
  exact hC s hs

private lemma eventually_filter_le_lem_29 {U : aux_sym_2191 X (n + 1)} {ψ : X → ℝ} :
    ∀ᶠ s : ℝ in atTop, 0 ≤ ((n + 1).factorial * dim (U.aux_decl_76 (s • ψ)) : ℝ) / s ^ (n + 1) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  positivity

private lemma le_of_frequently_filter_lem_2 (hL : AuxNs263) (hA : auxDef_10178) {U : aux_sym_2191 X (n + 1)} (hU : U.mvpolyEvalDef_9) {φ χ : X → ℝ} {c : ℝ}
    (hφ : U.AuxNs627 φ) (hχ : U.AuxNs627 χ)
    (h : ∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_76 (s • φ + χ))) : c ≤ U.aux_sym_10069 φ := by
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U χ hU hχ
  have hα := aux_lem_26197 hL hU
  unfold aux_sym_2191.aux_sym_10069
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.AuxNs627 (φ + (ε : ℝ) • U.α) := aux_lem_9772 hφ (aux_lem_2875 _ hα)
  refine le_limsup_of_frequently_le ?_ (filter_le_lem_2 hL hU hψ)
  have aux_sym_398 : ∀ᶠ s : ℝ in atTop, 1 ≤ s ∧ (c₀ : ℝ) ≤ s * ε := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((c₀ : ℝ) / ε)] with s h₁ h₂
    exact ⟨h₁, (div_le_iff₀ hε).1 h₂⟩
  refine (h.and_eventually aux_sym_398).mono fun s ⟨hs, h₁, h₂⟩ => ?_
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [le_div_iff₀ hpos]
  have d₁ := (hc₀ (s • φ) (aux_lem_2875 s hφ) 1 ⟨by norm_num, le_rfl⟩).1
  rw [one_smul] at d₁
  have d₂ : dim (U.aux_decl_76 (s • φ + (c₀ : ℝ) • U.α)) ≤ dim (U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α))) := by
    refine le_of_submodule_complex_lem_8 (aux_subset_lem_126 U fun x => ?_)
      ((hL.fld_1041 (n + 1) X U hU).2 _ (aux_lem_2875 s hψ)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := aux_le_lem_10145 U x
    nlinarith
  have d : (dim (U.aux_decl_76 (s • φ + χ)) : ℝ) ≤ dim (U.aux_decl_76 (s • (φ + (ε : ℝ) • U.α))) := by
    exact_mod_cast d₁.trans d₂
  calc c * s ^ (n + 1) ≤ _ := hs
    _ ≤ _ := by gcongr

private lemma frequently_filter_le_lem (hL : AuxNs263) (hA : auxDef_10178) {U : aux_sym_2191 X (n + 1)} (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    {c : ℝ} (hφ : U.AuxNs627 φ) (hc : c < U.aux_sym_10069 φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k : ℕ in atTop, c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.aux_decl_379 ((k : ℝ) • (φ + ε • U.α))) := by
  by_cases hc0 : c ≤ 0
  · refine Frequently.of_forall fun k => le_trans ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hc0 (by positivity)
  replace hc0 : 0 < c := not_le.1 hc0
  have hα := aux_lem_26197 hL hU
  have hψ : U.AuxNs627 (φ + (ε / 2) • U.α) := aux_lem_9772 hφ (aux_lem_2875 _ hα)
  have hvol : U.aux_sym_10069 φ ≤ limsup (fun s : ℝ =>
      ((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + (ε / 2) • U.α))) : ℝ) / s ^ (n + 1)) atTop := by
    unfold aux_sym_2191.aux_sym_10069
    refine ciInf_le ⟨0, fun y hy => ?_⟩ (⟨ε / 2, half_pos hε⟩ : Ioi (0 : ℝ))
    obtain ⟨δ, rfl⟩ := hy
    exact le_limsup_of_frequently_le eventually_filter_le_lem_29.frequently
      (filter_le_lem_2 hL hU (aux_lem_9772 hφ (aux_lem_2875 _ hα)))
  have hfr := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le atTop eventually_filter_le_lem_29) (hc.trans_le hvol)
  obtain ⟨E, c₁, hP⟩ := hL.pointwise (n + 1) X U (Fin 2) ![φ, U.α] hU
    (by intro i; fin_cases i <;> simpa)
  obtain ⟨c₀, hc₀⟩ := hA (n + 1) X U φ hU hφ
  have hfin : ∀ w, U.AuxNs627 w → Module.Finite ℂ (Submodule.span ℂ (U.aux_decl_379 w)) := fun w hw =>
    ((hL.fld_1041 (n + 1) X U hU).2 w hw).2.1
  rw [frequently_atTop]
  intro a
  obtain ⟨s, hs, hcs⟩ := frequently_atTop.1 hfr (max (a : ℝ) (max 1 (2 * (c₁ + c₀ + ε) / ε)))
  have hs₁ : 1 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
  have hs₂ : 2 * (c₁ + c₀ + ε) / ε ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
  have hs₃ : (a : ℝ) ≤ s := le_trans (le_max_left _ _) hs
  have hs0 : 0 ≤ s := by linarith
  set k := ⌊s⌋₊ with hk
  have hk₁ : (k : ℝ) ≤ s := Nat.floor_le hs0
  have hk₂ : s < k + 1 := Nat.lt_floor_add_one s
  refine ⟨k, Nat.le_floor hs₃, ?_⟩
  have hpos : 0 < s ^ (n + 1) := by positivity
  rw [lt_div_iff₀ hpos] at hcs
  have hmem : s • (φ + (ε / 2) • U.α) ∈ Submodule.span ℝ (range ![φ, U.α]) := by
    refine Submodule.smul_mem _ s (Submodule.add_mem _ (Submodule.subset_span ⟨0, by simp⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)))
  have hψ₁ : U.AuxNs627 (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α) :=
    aux_lem_9772 (aux_lem_2875 s hψ) (aux_lem_2875 _ hα)
  have d₁ : dim (U.aux_decl_76 (s • (φ + (ε / 2) • U.α))) ≤ dim (U.aux_decl_379 (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) :=
    le_of_mvpoly_submodule_lem_2 U hU E (hP _ hmem) (hfin _ hψ₁)
  set φ'' : X → ℝ := (k : ℝ) • φ + (s * (ε / 2) + c₁) • U.α
  have h_step_31780 : U.AuxNs627 φ'' := aux_lem_9772 (aux_lem_2875 _ hφ) (aux_lem_2875 _ hα)
  have ht : s - k ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have d₂ := (hc₀ φ'' h_step_31780 (s - k) ht).2
  have d₃ : dim (U.aux_decl_379 (s • (φ + (ε / 2) • U.α) + (c₁ : ℝ) • U.α)) ≤ dim (U.aux_decl_379 (φ'' + (s - k) • φ)) := by
    refine le_of_submodule_complex_lem_8 (aux_subset_lem_96 U fun x => le_of_eq ?_)
      (hfin _ (aux_lem_9772 h_step_31780 (aux_lem_2875 _ hφ)))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h_step_25487 : dim (U.aux_decl_379 (φ'' + (c₀ : ℝ) • U.α)) ≤ dim (U.aux_decl_379 ((k : ℝ) • (φ + ε • U.α))) := by
    refine le_of_submodule_complex_lem_8 (aux_subset_lem_96 U fun x => ?_)
      (hfin _ (aux_lem_2875 _ (aux_lem_9772 hφ (aux_lem_2875 _ hα))))
    simp only [φ'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := aux_le_lem_10145 U x
    have h1 : s * (ε / 2) + c₁ + c₀ ≤ k * ε := by
      have : 2 * (c₁ + c₀ + ε) ≤ s * ε := (div_le_iff₀ hε).1 hs₂
      nlinarith
    nlinarith
  have d : (dim (U.aux_decl_76 (s • (φ + (ε / 2) • U.α))) : ℝ) ≤ dim (U.aux_decl_379 ((k : ℝ) • (φ + ε • U.α))) := by
    exact_mod_cast d₁.trans (d₃.trans (d₂.trans h_step_25487))
  have aux_sym_1427 : c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := by
    gcongr
  calc c * (k : ℝ) ^ (n + 1) ≤ c * s ^ (n + 1) := aux_sym_1427
    _ ≤ _ := hcs.le
    _ ≤ _ := by gcongr

theorem aux_lem_22852 : auxDef_956 := by
  intro hL hA n X _ U φ c hU hφ
  exact ⟨fun χ hχ h => le_of_frequently_filter_lem_2 hL hA hU hφ hχ h, fun hc ε hε => frequently_filter_le_lem hL hA hU hφ hc hε⟩

end aux_sym_5167.aux_sym_7962.aux_sym_116
