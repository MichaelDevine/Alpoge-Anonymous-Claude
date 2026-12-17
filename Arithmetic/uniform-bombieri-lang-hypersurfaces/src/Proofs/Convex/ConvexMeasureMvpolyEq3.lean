import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {n d : ℕ}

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

private lemma aux_injective_lem_116 {y : AuxStruct22 d} (h : aux_sym_10411 y ≠ 0) : Function.Injective y := by
  intro i j hij
  by_contra aux_sym_8036
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm aux_sym_8036, Finset.mem_univ j⟩) (by rw [hij, sub_self]))

private lemma norm_prod_lt_lem (a : Fin n → ℕ) (ζ : AuxStruct22 n) :
    ‖AuxNs225 a ζ‖ = ∏ i, if 0 < a i then ‖ζ i‖ else 1 := by
  rw [AuxNs225, norm_prod, Finset.prod_filter]

private lemma aux_ne_zero_lem_531 {a : Fin n → ℕ} {ζ : AuxStruct22 n} (h : AuxNs225 a ζ ≠ 0) {i : Fin n}
    (hi : 0 < a i) : ζ i ≠ 0 := fun h0 =>
  h (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) h0)

private lemma prod_ne_zero_lem_8 {a : Fin n → ℕ} {ζ : AuxStruct22 n} (h : ∀ i, 0 < a i → ζ i ≠ 0) :
    ∏ i, ζ i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by
    rcases Nat.eq_zero_or_pos (a i) with hi | hi
    · simp [hi]
    · exact pow_ne_zero _ (h i hi)

private def aux_decl_231 (Y : AuxStruct22 (d + 2)) : AuxStruct22 (d + 2) := fun j => (Y j - Y 0) / (Y 1 - Y 0)

private lemma aux_ne_zero_lem_265 : (1 : Fin (d + 2)) ≠ 0 := by simp

private lemma aux_injective_lem_395 {Y : AuxStruct22 (d + 2)} (h : Function.Injective Y) :
    Function.Injective (aux_decl_231 Y) := by
  have aux_sym_3145 : Y 1 - Y 0 ≠ 0 := sub_ne_zero.2 (h.ne aux_ne_zero_lem_265)
  intro i j hij
  apply h
  have hij' : (Y i - Y 0) / (Y 1 - Y 0) = (Y j - Y 0) / (Y 1 - Y 0) := hij
  rwa [div_left_inj' aux_sym_3145, sub_left_inj] at hij'

private lemma aux_eq_lem_162 {y Y : AuxStruct22 (d + 2)} {l : Fin (d + 2)} (h : y = y l • Y) (h0 : y 0 = 0)
    (h1 : y 1 = 1) : aux_decl_231 Y = y := by
  have aux_sym_7117 : ∀ j, y j = y l * Y j := fun j => by
    have hj := congrFun h j
    rwa [Pi.smul_apply, smul_eq_mul] at hj
  have e1 : y l * Y 1 = 1 := by rw [← aux_sym_7117, h1]
  have hl : y l ≠ 0 := left_ne_zero_of_mul_eq_one e1
  have h_step_33655 : Y 0 = 0 := (mul_eq_zero.1 (by rw [← aux_sym_7117, h0])).resolve_left hl
  have h_step_40752 : Y 1 ≠ 0 := right_ne_zero_of_mul_eq_one e1
  funext j
  simp only [aux_decl_231, h_step_33655, sub_zero]
  rw [aux_sym_7117 j, div_eq_iff h_step_40752]
  linear_combination (-Y j) * e1

private lemma continuous_lem_184 {O : Set (AuxStruct22 n)} {Y : AuxStruct22 n → AuxStruct22 (d + 2)} (hY : ContinuousOn Y O)
    (hinj : ∀ ζ ∈ O, Function.Injective (Y ζ)) : ContinuousOn (fun ζ => aux_decl_231 (Y ζ)) O := by
  have hc : ∀ j, ContinuousOn (fun ζ => Y ζ j) O := fun j => (continuous_apply j).comp_continuousOn hY
  refine continuousOn_pi.2 fun j => ?_
  exact ((hc j).sub (hc 0)).div ((hc 1).sub (hc 0)) fun ζ hζ => sub_ne_zero.2 ((hinj ζ hζ).ne aux_ne_zero_lem_265)

private lemma norm_exp_le_of_complex_lem_13 [TopologicalSpace X] {X' : Type} [TopologicalSpace X'] (lift : convexMvpolyContinuousDef)
    {U : aux_sym_2191 X n} {T : AuxNs444 X n} {y : X → AuxStruct22 (d + 2)} {κ φ : X → ℝ} {a : Fin n → ℕ} {π : X' → X} {e : ℕ}
    {f : X' → ℂ} {M C h_step_26211 : ℝ} (hT : T.AuxNs6217 U) (hcover : T.V.AuxNs151 π e) (hlift : continuousDef_19 y π)
    (hy : ∀ x, y x 0 = 0 ∧ y x 1 = 1) (hmono : T.AuxNs5304 y a)
    (hcan : ∀ ζ ∈ T.aux_sym_94, T.J (T.ι ζ) / AuxNs225 a ζ ≠ 0 ∧
      |κ (T.ι ζ) - Real.log (‖T.J (T.ι ζ) / AuxNs225 a ζ‖ ^ 2)| ≤ h_step_26211) (hC : 0 ≤ C * M)
    (hbound : ∀ (h_step_10285 : AuxStruct22 n) (ρ : Fin n → ℝ) (τ : AuxStruct22 n → X'), (∀ i, 0 < ρ i) → h_step_10285 ∈ T.aux_sym_94 →
      aux_decl_80 h_step_10285 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).auxDef_2664 (aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94) τ →
      (∀ ζ ∈ aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94, π (τ ζ) = T.ι ζ) →
        ‖f (τ h_step_10285)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_step_10285)) * ‖T.J (T.ι h_step_10285)‖ ^ 2)
    {z : X'} (hz : π z ∈ T.V.Ω) (hball : T.V.p (π z) ∈ ball T.c T.r) (hι : T.ι (T.V.p (π z)) = π z) :
    ‖f z‖ ^ 2 ≤ C * M * Real.exp h_step_26211 * ((‖T.c‖ + T.r + 1) / T.r) ^ (2 * n) * Real.exp (κ (π z) + φ (π z)) := by
  have h_step_37212 := hT.1.1
  obtain ⟨-, hr, h_step_16355⟩ := hT
  set h_step_10285 := T.V.p (π z)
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
  obtain ⟨l, Y, h_step_29312, h_step_43800, h_step_5948, h_step_5484⟩ := hmono
  have hinj : ∀ ζ ∈ aux_decl_80 h_step_10285 ρ, Function.Injective (Y ζ) := by
    intro ζ hζ
    refine aux_injective_lem_116 fun hg => ?_
    have h1 := (h_step_5484 ζ (hsub hζ)).2.1
    rw [hg, norm_zero, mul_zero] at h1
    exact prod_ne_zero_lem_8 (hO ζ hζ) (norm_le_zero_iff.1 h1)
  have h_step_19133 : T.V.auxDef_2664 {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} T.ι :=
    ⟨(aux_lem_7944 h_step_10285 ρ).inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const),
      h_step_16355.2.1.mono fun ζ hζ => ⟨hsub hζ.1, hζ.2⟩, fun ξ hξ => h_step_16355.2.2 ξ ⟨hsub hξ.1, hξ.2⟩⟩
  have h_step_10179 : {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0} = aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94 := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hsub h1, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
  have hmem : h_step_10285 ∈ aux_decl_80 h_step_10285 ρ := fun i => by simpa using h_step_4685 i
  obtain ⟨τ, hτ, h_step_13602, h_step_18506⟩ := lift n (d + 2) e X X' T.V y π (aux_decl_80 h_step_10285 ρ) T.ι (fun ζ => aux_decl_231 (Y ζ)) h_step_10285 z hcover
    hlift (aux_lem_7944 h_step_10285 ρ) (convex_lem_13 h_step_10285 ρ) h_step_19133 (continuous_lem_184 (h_step_43800.mono hsub) hinj)
    (fun ζ hζ => ⟨aux_injective_lem_395 (hinj ζ hζ),
      fun hΔ => aux_eq_lem_162 (h_step_5948 ζ ⟨hsub hζ, hΔ⟩) (hy _).1 (hy _).2⟩) hmem hdom.2 hι.symm
  rw [h_step_10179] at hτ
  have hB := hbound h_step_10285 ρ τ h_step_4685 hdom hsub hτ fun ζ hζ => h_step_18506 ζ hζ.1 hζ.2.2
  rw [h_step_13602, hι] at hB
  rw [hι] at hκ hl
  have aux_sym_8200 : ∏ i, ρ i ^ 2 = s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
    rw [norm_prod_lt_lem, ← Finset.prod_pow]
    simp only [hρ, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, hw]
  have h_step_34225 : ‖T.J (π z)‖ ^ 2 ≤ Real.exp (κ (π z) + h_step_26211) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
    have hpos : 0 < ‖T.J (π z) / AuxNs225 a h_step_10285‖ ^ 2 := by positivity
    have aux_sym_5417 : Real.log (‖T.J (π z) / AuxNs225 a h_step_10285‖ ^ 2) ≤ κ (π z) + h_step_26211 := by linarith [(abs_le.1 hκ).1]
    have h := (Real.log_le_iff_le_exp hpos).1 aux_sym_5417
    rw [norm_div, div_pow, div_le_iff₀ (by positivity)] at h
    exact h
  have hW : 0 < ‖AuxNs225 a h_step_10285‖ ^ 2 := by positivity
  have h_step_2030 : ‖f z‖ ^ 2 * s ^ (2 * n) ≤ C * M * Real.exp h_step_26211 * Real.exp (κ (π z) + φ (π z)) := by
    have h2 : ‖f z‖ ^ 2 * s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 ≤
        C * M * Real.exp h_step_26211 * Real.exp (κ (π z) + φ (π z)) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
      calc ‖f z‖ ^ 2 * s ^ (2 * n) * ‖AuxNs225 a h_step_10285‖ ^ 2 = ‖f z‖ ^ 2 * ∏ i, ρ i ^ 2 := by rw [aux_sym_8200]; ring
        _ ≤ C * M * Real.exp (φ (π z)) * ‖T.J (π z)‖ ^ 2 := hB
        _ ≤ C * M * Real.exp (φ (π z)) * (Real.exp (κ (π z) + h_step_26211) * ‖AuxNs225 a h_step_10285‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_step_34225 (mul_nonneg hC (Real.exp_pos _).le)
        _ = C * M * Real.exp h_step_26211 * Real.exp (κ (π z) + φ (π z)) * ‖AuxNs225 a h_step_10285‖ ^ 2 := by
          rw [show κ (π z) + φ (π z) = φ (π z) + κ (π z) by ring, Real.exp_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h2 hW
  have h_step_2664 : (R / T.r) ^ (2 * n) = (s ^ (2 * n))⁻¹ := by rw [h_step_2211, ← inv_pow, inv_div]
  rw [h_step_2664, mul_assoc (C * M * Real.exp h_step_26211), mul_comm ((s ^ (2 * n))⁻¹), ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h_step_2030

theorem aux_lem_25737 : auxDef_12877 := by
  intro aux_sym_8186 common lift bound comb n d N c X _ U y κ T σ a hU hy hA v X' _ π e hπ hlift f hf
  obtain ⟨hfhol, hfzero, h_step_54813⟩ := hf
  refine ⟨hfhol, hfzero, ?_⟩
  have h_step_50466 := comb n d N c X U y κ T σ a hU hy hA
  have hφc : ContinuousOn (U.aux_sym_113 y κ v) U.Ω := (h_step_50466 v).2.1
  have h_step_46623 : ContinuousOn κ U.Ω := by
    have h := (h_step_50466 (0, 0, 1)).2.1
    convert h using 1
    funext x
    simp [aux_sym_2191.aux_sym_113]
  set M : ℝ≥0 := ((U.pull π).aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.aux_sym_113 y κ v (π z)))).toNNReal
    with h_step_20107
  have hM : ((U.pull π).aux_sym_127 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-U.aux_sym_113 y κ v (π z)))) ≤ M := by
    rw [h_step_20107]
    exact (ENNReal.coe_toNNReal h_step_54813.ne).ge
  have hSB := fun γ => bound n X U (T γ) (U.aux_sym_113 y κ v) hU (hA.covers.1 γ) hφc ((h_step_50466 v).2.2 γ)
  choose h_step_3274 h_step_6060 h_step_1882 using hSB
  choose h_step_26211 h_step_18526 using hA.canonical
  set K : Fin N → ℝ := fun γ => h_step_3274 γ * M * Real.exp (h_step_26211 γ) *
    ((‖(T γ).c‖ + (T γ).r + 1) / (T γ).r) ^ (2 * n) with h_step_23840
  have hK0 : ∀ γ, 0 ≤ K γ := by
    intro γ
    have hr := (hA.covers.1 γ).2.1
    have := h_step_6060 γ
    positivity
  have h_step_2030 : ∀ z, π z ∈ U.Ω → (∀ γ, π z ∈ (T γ).V.Ω) →
      ‖f z‖ ^ 2 ≤ (∑ γ, K γ) * Real.exp (κ (π z) + U.aux_sym_113 y κ v (π z)) := by
    intro z hz aux_sym_3246
    obtain ⟨γ, hb, hι⟩ := hA.covers.2 (π z) hz aux_sym_3246
    have hcover : (T γ).V.AuxNs151 π e :=
      ((aux_sym_8186.change n X U (T γ).V (T γ).J hU (hA.covers.1 γ).1).2.2.2 X' π e hπ).1
    have h := norm_exp_le_of_complex_lem_13 lift (hA.covers.1 γ) hcover hlift (fun x => (hy.2.1 x).2) (hA.monomial γ)
      (h_step_18526 γ) (mul_nonneg (h_step_6060 γ) M.2)
      (fun h_step_10285 ρ τ h1 h2 h3 h4 h5 => h_step_1882 γ X' π e f M h_step_10285 ρ τ hπ hfhol hM h1 h2 h3 h4 h5) (aux_sym_3246 γ) hb hι
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => hK0 γ) (Finset.mem_univ γ))
      (Real.exp_pos _).le)
  have h_step_37212 := (aux_sym_8186.cover n X X' U π e hU.1 hπ).1
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) := (aux_sym_8186.aux_sym_8886 n X' (U.pull π) h_step_37212).2.2.2.2.2.1 f hfhol
  have h_step_38609 : ContinuousOn π (π ⁻¹' U.Ω) := hπ.1.continuousOn
  have aux_sym_8786 : ContinuousOn (fun z => (∑ γ, K γ) * Real.exp (κ (π z) + U.aux_sym_113 y κ v (π z))) (π ⁻¹' U.Ω) :=
    continuousOn_const.mul ((h_step_46623.comp h_step_38609 fun _ hz => hz).add (hφc.comp h_step_38609 fun _ hz => hz)).rexp
  have h_step_39047 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hA.covers.1 γ).1).2.2 X' π e hπ
  refine ⟨∑ γ, K γ, fun z hz => ?_⟩
  have hsub : π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} ⊆ π ⁻¹' U.Ω := fun _ h => h.1
  exact ContinuousWithinAt.closure_le (h_step_39047 hz) (((hfc.norm.pow 2) z hz).mono hsub) ((aux_sym_8786 z hz).mono hsub)
    fun z' hz' => h_step_2030 z' hz'.1 hz'.2

end aux_sym_5167.aux_sym_7962.aux_sym_279
