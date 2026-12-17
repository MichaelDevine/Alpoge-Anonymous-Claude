import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma le_of_frequently_filter_lem {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, aux_sym_969, aux_sym_6640⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6640
  have h_step_38854 : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_38854 hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right aux_sym_969 (pow_pos h_step_17142 _)
  linarith

private lemma eq_zero_of_complex_lem_48 {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma le_of_submodule_linear_map_lem_2 {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have aux_sym_5060 : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => aux_sym_5060 ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma aux_lem_28605 (hL : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9)
    {h : X → ℂ} (hh : U.AuxNs3221 h) (k : ℕ) : U.AuxNs3221 (h ^ k) := by
  obtain ⟨aux_sym_8159, h_step_35653, -⟩ := hL.aux_sym_11016 n X U hU
  induction k with
  | zero =>
    have := aux_sym_8159 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (h_step_35653 _ _ ih hh).2

private lemma eq_zero_of_complex_lem_177 (hL : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : aux_sym_2191 X n}
    {J : X → ℂ} (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V J) {f : X → ℂ} (hf : U.aux_sym_8435 f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (aux_sym_6647 : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, h_step_38991, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, aux_sym_8526, -⟩ := hL.aux_sym_8886 n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have aux_sym_446 := (aux_sym_8526 hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [h_step_38991] at hx₀
  obtain ⟨h_step_17379, h_step_31226⟩ := hx₀
  have aux_sym_398 : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ h_step_17379).eventually_ne h_step_31226
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := aux_sym_446 h_step_17379
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((aux_sym_398.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (aux_sym_6647 y (by rw [h_step_38991]; exact ⟨hy.1, hgy⟩))

private lemma aux_le_lem_4956 {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have aux_sym_5406 := pow_le_pow_left₀ ha hb k
  have aux_sym_4074 : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, aux_sym_4074, ← pow_mul, mul_assoc]
    _ ≤ _ := aux_sym_5406
    _ = _ := by ring

private lemma le_of_mvpoly_complex_lem_9 (hL : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : aux_sym_2191 X n}
    {J : X → ℂ} (hU : U.auxDef_10289) (hUV : U.auxDef_8378 V J) {ψ : X → ℝ} (hψ : U.AuxNs627 ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.AuxNs3221 h) (aux_sym_8602 : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.aux_decl_379 ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + aux_sym_1914 (V.p x)) ^ k)) :
    dim (U.aux_decl_379 ψ) ≤ dim (V.aux_decl_379 ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, h_step_38991, -⟩, aux_sym_3024, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [h_step_38991] at hx; exact hx.1
  obtain ⟨aux_sym_8159, -⟩ := hL.aux_sym_11016 n X U hUs
  obtain ⟨-, h_step_24973, h_step_12137, -, h_step_12149, -, h_step_20323, -⟩ := hL.aux_sym_11016 n X V hVs
  obtain ⟨-, h_step_21607⟩ := hL.fld_1041 n X U hUs
  obtain ⟨-, h_step_20280⟩ := hL.fld_1041 n X V hVs
  obtain ⟨-, -, h_step_26873, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.AuxNs3221 (P * (h ^ k)⁻¹) :=
    (h_step_24973 _ _ (aux_sym_3024 _ (aux_sym_8159 _))
      (h_step_12149 _ (aux_sym_3024 _ (aux_lem_28605 hL hUs hh k)) fun x hx => pow_ne_zero _ (aux_sym_8602 x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (aux_sym_8602 x hx)))
  have h_step_6745 : V.AuxNs627 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_step_20323)
  apply le_of_submodule_linear_map_lem_2 (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (h_step_20280 _ h_step_6745).2.1
  · intro σ hσ
    have h_step_8565 : U.AuxNs3221 σ := (h_step_21607 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (h_step_12137 _ _ (h_step_24973 _ _ hm (aux_sym_3024 _ h_step_8565)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (aux_sym_8602 x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + aux_sym_1914 (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, aux_sym_2191.α, Real.exp_log (by
          have := aux_sym_6697 (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf h_step_16102
    have hfA : f ∈ U.aux_decl_379 ψ := (h_step_26873 ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, h_step_23838, -⟩ := hfA
    refine eq_zero_of_complex_lem_177 hL hU hUV hfhol h_step_23838 fun x hx => ?_
    have := congrFun h_step_16102 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem aux_lem_785 : auxDef_13796 := by
  intro hL _ h_step_16029 h_step_35752 _ h_step_51856 h_step_24391 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, h_step_13895, -⟩ := hL.aux_sym_11016 (n + 1) X U hUs
  have h_step_56059 : U.AuxNs627 U.α := Submodule.subset_span h_step_13895
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := aux_sym_6697 (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have h_step_5422 : U.AuxNs627 φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_step_56059)
  obtain ⟨E, c, hdom⟩ := h_step_24391 (n + 1) X U φ' hUs h_step_5422
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have aux_sym_446 : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have h_step_21294 : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have h_step_17229 : 0 < l := by exact_mod_cast h_step_21294
  obtain ⟨r, W, hW, h_step_47398⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.aux_decl_379 ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.aux_sym_10069 φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := h_step_35752 n X U φ hU hφ
    rw [← hhom l h_step_21294]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have h_step_25427 := (h_step_16029 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine le_of_frequently_filter_lem (n := n) hD ((h_step_25427.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, aux_sym_6640⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k aux_sym_6640) (by positivity)
  by_cases h_step_30850 : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.aux_sym_10069 φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine eq_zero_of_complex_lem_48 fun σ hσ => ?_
      have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := h_step_47398 k h_step_17142 σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : aux_sym_273 W x = 0 := by simp [h_step_30850, aux_sym_273, aux_sym_1914]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra aux_sym_8036
          push Not at aux_sym_8036
          have := mul_pos aux_sym_8036 hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have h_step_23964 : U.AuxNs627 ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ h_step_5422) (Submodule.smul_mem _ _ h_step_56059)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', h_step_54827, h_step_10660⟩, h_step_8225, h_step_18525⟩ :=
    h_step_51856 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU h_step_23964 hW h_step_30850
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, h_step_38991, -⟩, -⟩ := hUV
    intro x hx
    rw [h_step_38991] at hx
    exact hx.1
  refine ⟨V, l, h_step_17229, ⟨⟨J, hUV⟩, h', ?_, h_step_10660⟩, ?_⟩
  · obtain ⟨h_step_52819, hoff, C, hC⟩ := h_step_54827
    refine ⟨h_step_52819, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right aux_sym_446 (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.mvpolyEvalDef_9 := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.aux_decl_379 ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.aux_decl_379 ((k : ℝ) • V.α)) := by
      intro k hk
      have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
      refine le_of_mvpoly_complex_lem_9 hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h_step_5422)) E k h_step_8225
        (fun x hx => (h_step_18525 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := h_step_47398 k h_step_17142 σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => aux_le_lem_4956 hk (norm_nonneg _) (norm_nonneg _)
        (aux_sym_6697 _) (by have := aux_sym_6697 (U.p x); linarith) (hC₁ x (hVU x hx)) (h_step_18525 x hx).2⟩
    have h_step_26588 := key V.aux_sym_377 (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.fld_1041 (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast h_step_26588

end aux_sym_5167.aux_sym_7962.aux_sym_116
