import Proofs.General.AuxLemmas812

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open aux_sym_279

variable {X : Type} {n : ℕ}

private lemma dist_eq_lem_17 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) :
    aux_decl_80 h_step_10285 ρ = univ.pi fun i => ball (h_step_10285 i) (ρ i) := by
  ext ζ
  simp [aux_decl_80, dist_eq_norm]

private lemma aux_lem_7944 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) : IsOpen (aux_decl_80 h_step_10285 ρ) := by
  rw [dist_eq_lem_17]
  exact isOpen_set_pi finite_univ fun i _ => isOpen_ball

private lemma convex_lem_13 (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) : Convex ℝ (aux_decl_80 h_step_10285 ρ) := by
  rw [dist_eq_lem_17]
  exact convex_pi fun i _ => convex_ball _ _

private lemma dist_subset_lem {h_step_10285 c : AuxStruct22 n} {ρ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (h₀ : h_step_10285 ∈ ball c r)
    (hρ : ∀ i, ρ i ≤ r) : aux_decl_80 h_step_10285 ρ ⊆ ball c (2 * r) := by
  intro ζ hζ
  rw [mem_ball, dist_pi_lt_iff (by linarith)]
  rw [mem_ball, dist_pi_lt_iff hr] at h₀
  intro i
  have h1 := hζ i
  have h2 := h₀ i
  rw [dist_eq_norm] at h2 ⊢
  calc ‖ζ i - c i‖ = ‖(ζ i - h_step_10285 i) + (h_step_10285 i - c i)‖ := by congr 1; ring
    _ ≤ ‖ζ i - h_step_10285 i‖ + ‖h_step_10285 i - c i‖ := norm_add_le _ _
    _ < ρ i + r := add_lt_add h1 h2
    _ ≤ 2 * r := by linarith [hρ i]

private lemma norm_prod_lt_lem (a : Fin n → ℕ) (ζ : AuxStruct22 n) :
    ‖AuxNs225 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [AuxNs225, norm_prod, Finset.prod_filter]

private lemma aux_ne_zero_lem_531 {a : Fin n → ℕ} {ζ : AuxStruct22 n} (h : AuxNs225 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma complex_deriv_of_mvpoly_lem_6 (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : AuxStruct22 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (AuxStruct22 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma aux_lem_8765 (T : AuxNs444 X n) : IsOpen T.aux_sym_94 :=
  isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

private lemma eq_of_dist_prod_lem [TopologicalSpace X] (aux_sym_10410 : complexSumProdDef_2) (aux_sym_1915 : convexComplexDerivDef)
    {U : aux_sym_2191 X n} {A : AuxStruct14 X} {T : AuxNs444 X n} {θ : X → ℝ} {a : Fin n → ℕ} (hU : U.auxDef_10289) (hT : T.AuxNs6217 U)
    (hθ : T.AuxNs202 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (aux_sym_6395 : A.auxDef_11063 U θ) {h_step_10285 : AuxStruct22 n} {ρ : Fin n → ℝ}
    (hsub : aux_decl_80 h_step_10285 ρ ⊆ ball T.c (2 * T.r)) (hO : ∀ ζ ∈ aux_decl_80 h_step_10285 ρ, ∀ i, 0 < a i → ζ i ≠ 0)
    (j : ℕ) (z : A.AuxNs345 j) (hz : A.proj j z = T.ι h_step_10285) :
    ∃ τ, (T.V.pull (A.proj j)).auxDef_2664 (aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94) τ ∧ τ h_step_10285 = z ∧
      ∀ ζ ∈ aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94, A.proj j (τ ζ) = T.ι ζ := by
  have h_step_16355 := hT.2.2
  have hmono : ∀ ζ ∈ aux_decl_80 h_step_10285 ρ, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), MvPolynomial.eval (ζ + s • v) T.V.Δ ≠ 0) →
      AuxNs1947 A.G A.π (fun s => T.ι (ζ + s • v)) (· = 1) := by
    intro ζ hζ v hΔ
    have h_step_39849 : Continuous fun s : ℂ => ζ + s • v := continuous_const.add (continuous_id.smul continuous_const)
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ + s • v ∈ ball T.c (2 * T.r) := by
      refine nhdsWithin_le_nhds (h_step_39849.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hsub hζ)
    have hdisc : auxDef_12769 T fun s => ζ + s • v :=
      ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simpa using hsub hζ,
        (hball.and hΔ).mono fun s hs => ⟨hs.1, hs.2⟩⟩
    obtain ⟨h_step_38998, h_step_26621⟩ := aux_sym_10410 n X U T θ a _ hU hT hθ hdisc
    have aux_sym_6647 : ∑ i, a i * analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos (a i) with hi | hi
      · rw [hi, zero_mul]
      · have h0 : analyticOrderNatAt (fun s : ℂ => (ζ + s • v) i) 0 = 0 := by
          by_contra h
          exact hO ζ hζ i hi (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
        rw [h0, mul_zero]
    have h := aux_sym_6395 _ _ h_step_38998 h_step_26621
    filter_upwards [h] with r hr γ hγ hπ g hg
    exact (hr γ hγ hπ g hg).2 (by rw [aux_sym_6647]; simp)
  obtain ⟨-, hlift⟩ := aux_sym_1915 n X A.Z A.G A.π T.ι (aux_decl_80 h_step_10285 ρ) (fun ζ => MvPolynomial.eval ζ T.V.Δ)
    A.principal (aux_lem_7944 h_step_10285 ρ) (convex_lem_13 h_step_10285 ρ) (complex_deriv_of_mvpoly_lem_6 T.V.Δ).differentiableOn
    (h_step_16355.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩) hmono
  obtain ⟨w, rfl⟩ := Quotient.exists_rep z
  obtain ⟨τ, h_step_13612, h_step_13602, h_step_18506⟩ := hlift h_step_10285 w hz
  refine ⟨fun ζ => (Quotient.mk'' (τ ζ) : A.AuxNs345 j), ⟨aux_lem_7944 h_step_10285 ρ |>.inter (aux_lem_8765 T), ?_, ?_⟩,
    by simp [h_step_13602], fun ζ _ => h_step_18506 ζ⟩
  · exact continuous_quotient_mk'.comp_continuousOn (h_step_13612.mono fun ζ hζ => ⟨hζ.1, hζ.2.2⟩)
  · intro ζ hζ
    have hπ : A.proj j (Quotient.mk'' (τ ζ)) = T.ι ζ := h_step_18506 ζ
    exact ⟨show A.proj j _ ∈ T.V.Ω by rw [hπ]; exact (h_step_16355.2.2 ζ hζ.2).1,
      show T.V.p (A.proj j _) = ζ by rw [hπ]; exact (h_step_16355.2.2 ζ hζ.2).2⟩

private lemma norm_exp_le_of_complex_lem_13 [TopologicalSpace X] (aux_sym_10410 : complexSumProdDef_2) (aux_sym_1915 : convexComplexDerivDef)
    {U : aux_sym_2191 X n} {A : AuxStruct14 X} {T : AuxNs444 X n} {θ κ φ : X → ℝ} {a : Fin n → ℕ} (hU : U.auxDef_10289)
    (hT : T.AuxNs6217 U) (hθ : T.AuxNs202 θ fun ζ => (∏ i, ζ i ^ a i)⁻¹) (aux_sym_6395 : A.auxDef_11063 U θ) {j : ℕ}
    {f : A.AuxNs345 j → ℂ} {M C h_step_26211 : ℝ}
    (hcan : ∀ ζ ∈ T.aux_sym_94, T.J (T.ι ζ) / AuxNs225 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / AuxNs225 a ζ‖ ^ 2)| ≤ h_step_26211) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) (τ : AuxStruct22 n → A.AuxNs345 j), (∀ i, 0 < ρ i) → h_step_10285 ∈ T.aux_sym_94 →
      aux_decl_80 h_step_10285 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull (A.proj j)).auxDef_2664 (aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94) τ →
      (∀ ζ ∈ aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94, A.proj j (τ ζ) = T.ι ζ) →
        ‖f (τ h_step_10285)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_10285)) * ‖T.J (T.ι h_step_10285)‖ ^ 2)
    {z : A.AuxNs345 j} (hz : A.proj j z ∈ T.V.Ω) (hball : T.V.p (A.proj j z) ∈ ball T.c T.r)
    (hι : T.ι (T.V.p (A.proj j z)) = A.proj j z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_step_26211 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) *
      Real.exp (κ (A.proj j z) + φ (A.proj j z)) := by
  have h_step_37212 := hT.1.1
  have hr := hT.2.1
  set x := A.proj j z with h_step_5469
  set h_step_10285 := T.V.p x
  set R := ‖T.c‖ + T.r + 1
  have hc0 := norm_nonneg T.c
  have hR1 : 1 ≤ R := by linarith
  have h_step_33797 : T.r ≤ R := by linarith
  set s := T.r / R with h_step_2211
  have hs0 : 0 < s := div_pos hr (by linarith)
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 h_step_33797
  have hsr : s ≤ T.r := div_le_self hr.le hR1
  have hdom : h_step_10285 ∈ T.aux_sym_94 := ⟨ball_subset_ball (by linarith) hball, h_step_37212.2.1 _ hz⟩
  obtain ⟨hl, hκ⟩ := hcan h_step_10285 hdom
  have h_step_7725 : AuxNs225 a h_step_10285 ≠ 0 := fun h => hl (by rw [h, div_zero])
  have hnorm : ∀ i, ‖h_step_10285 i‖ ≤ R := by
    intro i
    have h1 : ‖h_step_10285 i - T.c i‖ < T.r := by
      rw [mem_ball, dist_pi_lt_iff hr] at hball
      simpa [dist_eq_norm] using hball i
    have h2 : ‖T.c i‖ ≤ ‖T.c‖ := norm_le_pi_norm T.c i
    calc ‖h_step_10285 i‖ = ‖(h_step_10285 i - T.c i) + T.c i‖ := by congr 1; ring
      _ ≤ ‖h_step_10285 i - T.c i‖ + ‖T.c i‖ := norm_add_le      _ _
      _ ≤ R := by linarith
  set w : Fin n → ℝ := fun i => if 0 < a i then ‖h_step_10285 i‖ else 1 with hw
  set ρ : Fin n → ℝ := fun i => s * w i with hρ
  have h_step_4685 : ∀ i, 0 < ρ i := by
    intro i
    refine mul_pos hs0 ?_
    simp only [hw]
    split_ifs with h
    · exact norm_pos_iff.2 (aux_ne_zero_lem_531 h_step_7725 h)
    · exact one_pos
  have h_step_6880 : ∀ i, ρ i ≤ T.r := by
    intro i
    simp only [hρ, hw]
    split_ifs with h
    · calc s * ‖h_step_10285 i‖ ≤ s * R := mul_le_mul_of_nonneg_left (hnorm i) hs0.le
        _ = T.r := by rw [h_step_2211]; field_simp
    · linarith
  have h_step_2585 : ∀ i, 0 < a i → ρ i ≤ ‖h_step_10285 i‖ := by
    intro i hi
    simp only [hρ, hw, hi, ite_true]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  have hsub : aux_decl_80 h_step_10285 ρ ⊆ ball T.c (2 * T.r) := dist_subset_lem hr hball h_step_6880
  have hO : ∀ ζ ∈ aux_decl_80 h_step_10285 ρ, ∀ i, 0 < a i → ζ i ≠ 0 := by
    intro ζ hζ i hi h0
    have h1 := hζ i
    rw [h0, zero_sub, norm_neg] at h1
    linarith [h_step_2585 i hi]
  obtain ⟨τ, hτ, h_step_13602, h_step_18506⟩ := eq_of_dist_prod_lem aux_sym_10410 aux_sym_1915 hU hT hθ aux_sym_6395 hsub hO j z hι.symm
  have hB := hbound h_step_10285 ρ τ h_step_4685 hdom hsub hτ h_step_18506
  rw [h_step_13602, hι] at hB
  rw [hι] at hκ hl
  have aux_sym_8200 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
    rw [norm_prod_lt_lem, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_step_34225 : ‖T.J x‖ ^ 2 ≤ Real.exp (κ x + h_step_26211) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
    have hpos : 0 < ‖T.J x / AuxNs225 a h_step_10285‖ ^ 2 := by positivity
    have aux_sym_5417 : Real.log (‖T.J x / AuxNs225 a h_step_10285‖ ^ 2) ≤ κ x + h_step_26211 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 aux_sym_5417
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖AuxNs225 a h_step_10285‖ ^ 2 := by positivity
  have h_step_2030 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_step_26211 * Real.exp (κ x + φ x) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 ≤
        C * M * Real.exp h_step_26211 * Real.exp (κ x + φ x) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [aux_sym_8200]; ring
        _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ x) * (Real.exp (κ x + h_step_26211) * ‖AuxNs225 a h_step_10285‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_step_34225 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_step_26211 * Real.exp (κ x + φ x) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
          rw [show κ x + φ x = φ x + κ x by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_step_2664 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_step_2211, ← inv_pow, inv_div]
  rw [h_step_2664, mul_assoc (C * M * Real.exp h_step_26211), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h_step_2030

theorem aux_lem_3700 : auxDef_2309 := by
  intro aux_sym_8186 common bound aux_sym_6226 aux_sym_1915 aux_sym_10410 n N X _ U A T θ κ Λ a hU hcov h_step_46623 h_step_36391 hT aux_sym_6395 j f hf
  obtain ⟨hfhol, hfzero, h_step_54813⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  set π := A.proj j
  have hπ : U.AuxNs151 π (A.N j).index := (aux_sym_6226 X A j).2.1 n U
  set M : ℝ≥0 := ((U.pull π).aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))).toNNReal
    with h_step_20107
  have hM : ((U.pull π).aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ (π z)))) ≤ M := by
    rw [h_step_20107]
    exact (ENNReal.coe_toNNReal h_step_54813.ne).ge
  have hSB := fun γ => bound n X U (T γ) Λ hU (hcov.1 γ) h_step_36391 (hT γ).2.1
  choose h_step_3274 h_step_6060 h_step_1882 using hSB
  choose h_step_26211 h_step_18526 using fun γ => (hT γ).2.2
  set K : Fin N → ℝ := fun γ => h_step_3274 γ * M * Real.exp (h_step_26211 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_step_23840
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hcov.1 γ).2.1
    have := h_step_6060 γ
    positivity
  have h_step_2030 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z)) := by
    intro z hz aux_sym_3246
    obtain ⟨γ, hb, hι⟩ := hcov.2 (π z) hz aux_sym_3246
    have h := norm_exp_le_of_complex_lem_13 aux_sym_10410 aux_sym_1915 hU (hcov.1 γ) (hT γ).1 aux_sym_6395 (h_step_18526 γ)
      (mul_nonneg (h_step_6060 γ) M.2)
      (fun h_step_10285 ρ τ h1 h2 h3 h4 h5 => h_step_1882 γ _ π _ f M h_step_10285 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (aux_sym_3246 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_step_37212 := (aux_sym_8186.cover n X _ U π _ hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (aux_sym_8186.aux_sym_8886 n _ (U.pull π) h_step_37212).2.2.2.2.2.1 f hfhol
  have h_step_38609 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have aux_sym_8786 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + Λ (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_step_46623.comp h_step_38609 fun _ hz => hz).add (h_step_36391.comp h_step_38609 fun _ hz => hz)).rexp
  have h_step_39047 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hcov.1 γ).1).2.2 _ π _ hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_step_39047 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((aux_sym_8786 z hz).mono hsub)
    fun z' hz' => h_step_2030 z' hz'.1 hz'.2

end aux_sym_5167.aux_sym_7962.AuxNs896
