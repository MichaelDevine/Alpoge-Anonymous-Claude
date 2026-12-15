import Proofs.PolynomialRings.AllDegreesFormMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

private lemma prod_mem_lem_200 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    absProdMatrixDef s ∅ J = ∏ i ∈ J, s i := by
  simp [absProdMatrixDef]

private def wittSubspaceDef_480 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma witt_subspace_eq_lem_558 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : wittSubspaceDef_480 f c (J.map f) = c J := by
  simp [wittSubspaceDef_480, Finset.preimage_map]

private lemma witt_subspace_eq_zero_lem_140 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (matrix_eq_zero_lem_168 : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : wittSubspaceDef_480 f c J = 0 := by
  unfold wittSubspaceDef_480
  split_ifs with h
  · exact absurd ⟨_, h⟩ matrix_eq_zero_lem_168
  · rfl

private lemma witt_subspace_eq_lem_2766 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : value_2 s (wittSubspaceDef_480 f c) = value_2 (s ∘ f) c := by
  unfold value_2
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, witt_subspace_eq_lem_558,
      prod_mem_lem_200, Finset.prod_map, Function.comp_apply]
  · intro J _ matrix_eq_zero_lem_168
    rw [witt_subspace_eq_zero_lem_140 f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact matrix_eq_zero_lem_168 (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma witt_subspace_prop_lem_156 {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : PolynomialRingsNs1378 ℓ c B) : PolynomialRingsNs1378 ℓ (wittSubspaceDef_480 f c) B := by
  intro J
  by_cases matrix_eq_zero_lem_168 : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := matrix_eq_zero_lem_168
    rw [witt_subspace_eq_lem_558, Finset.card_map]
    exact h J₀
  · rw [witt_subspace_eq_zero_lem_140 f c J matrix_eq_zero_lem_168]
    simpa using hB

private lemma witt_subspace_prop_lem_724 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : ExpAbsStruct14 s Λ) (hΛ : Λ ≤ Λ') :
    ExpAbsStruct14 s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.sum_ne_zero_of_abs_lem x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma witt_subspace_eq_lem_2456 {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma witt_subspace_eq_lem_2968 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def IsAbsNePred8 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma witt_subspace_ne_of_abs_lem {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (IsAbsNePred8 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - IsAbsNePred8 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [witt_subspace_eq_lem_2968, witt_subspace_eq_lem_2456] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((IsAbsNePred8 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - IsAbsNePred8 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [IsAbsNePred8] at habs hh
  push_cast at habs hh
  linarith

private lemma abs_le_lem_1530 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(IsAbsNePred8 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold IsAbsNePred8
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma witt_subspace_le_lem_246 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (IsAbsNePred8 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((IsAbsNePred8 K x : ℤ) : F)
  rw [house_intCast] at h
  have := abs_le_lem_1530 K x
  rw [witt_subspace_eq_lem_2968]
  push_cast at h
  linarith

private lemma witt_subspace_le_of_exp_lem_6 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma log_le_lem_1510 (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  unfold discrFinrankLogDef_4
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma finrank_le_lem_208 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma witt_subspace_le_lem_160 (F : Type) [Field F] [NumberField F] :
    1 ≤ logDef_62 F := by
  have hl := log_le_lem_1510 F
  have hn := finrank_le_lem_208 F
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ 3 * finrankExpDef_4 F := by
    unfold finrankExpDef_4
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logDef_62
  linarith [Real.log_le_log (by norm_num) core_arithmetic_eq_lem_23628]

private lemma finrank_exp_le_lem_10 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logDef_62 F) ∧
      finrankExpDef_4 F ≤ Real.exp (logDef_62 F) := by
  have hl := log_le_lem_1510 F
  have hn := finrank_le_lem_208 F
  have hc : 0 < finrankExpDef_4 F := by unfold finrankExpDef_4; positivity
  have he : Real.exp (logDef_62 F) = 3 * finrankExpDef_4 F * Real.exp (discrFinrankLogDef_4 F) := by
    unfold logDef_62
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have core_arithmetic_mem_lem_832 : (finrank ℚ F : ℝ) ≤ finrankExpDef_4 F := by
    unfold finrankExpDef_4
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma finrank_log_le_lem_10 (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ zmod_eq_of_measurable_lem F := by
  have hn := finrank_le_lem_208 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold zmod_eq_of_measurable_lem
  push_cast
  nlinarith

private lemma finrank_exp_le_lem_8 (F : Type) [Field F] [NumberField F] :
    8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F ≤
      Real.exp (10 * zmod_eq_of_measurable_lem F * logDef_62 F) := by
  obtain ⟨hn, hc⟩ := finrank_exp_le_lem_10 F
  have hD := witt_subspace_le_lem_160 F
  have hd : (2 : ℝ) ≤ zmod_eq_of_measurable_lem F := by
    have : 2 ≤ zmod_eq_of_measurable_lem F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h_dvd_hyp_98 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have h_diff_on_diff_hyp_6 : (zmod_eq_of_measurable_lem F : ℝ) ≤ Real.exp (zmod_eq_of_measurable_lem F * logDef_62 F) := by
    have := Real.add_one_le_exp ((zmod_eq_of_measurable_lem F : ℝ) * logDef_62 F)
    nlinarith
  calc 8 * (zmod_eq_of_measurable_lem F : ℝ) * finrank ℚ F * finrankExpDef_4 F
      ≤ Real.exp 7 * Real.exp (zmod_eq_of_measurable_lem F * logDef_62 F) * Real.exp (logDef_62 F) *
          Real.exp (logDef_62 F) := by
        gcongr
        unfold finrankExpDef_4
        have := log_le_lem_1510 F
        positivity
    _ = Real.exp (7 + zmod_eq_of_measurable_lem F * logDef_62 F + logDef_62 F + logDef_62 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * zmod_eq_of_measurable_lem F * logDef_62 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma witt_subspace_le_lem_508 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have core_arithmetic_eq_lem_23628 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h_dvd_hyp_98 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_eq_hyp_32 : d ^ 2 * L = d * (d * L) := by ring
  have h_step_hyp_48100 : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h_step_hyp_13094 : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem witt_subspace_eq_lem_930 : IsWittSubspaceEqPred494 := by
  intro h_le_hyp_12420 hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, h_step_hyp_37068⟩ := h_le_hyp_12420 F
  have has_deriv_eq_lem_62 : 2 ≤ zmod_eq_of_measurable_lem F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ zmod_eq_of_measurable_lem F := by exact_mod_cast has_deriv_eq_lem_62
  have hD := witt_subspace_le_lem_160 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logDef_62 F + Real.log ((K : ℝ) + 1) with hL
  have val_fld_5668 : 1 ≤ L := by linarith
  obtain ⟨norm_le_lem_826, h_eq_hyp_4126, h_step_hyp_49480, h_step_hyp_30760, h_step_hyp_36634, h_step_hyp_43268, h_step_hyp_46102, h_step_hyp_28386⟩ :=
    witt_subspace_le_lem_508 (d := (zmod_eq_of_measurable_lem F : ℝ)) (D := logDef_62 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * zmod_eq_of_measurable_lem F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have h_exp_lt_hyp_12 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_eq_hyp_6070 : Real.exp 1 * Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) := Real.one_le_exp (by positivity)
  have matrix_linear_eq_lem_6442 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ h_eq_hyp_6070
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ h_eq_hyp_6070
    have h_le_hyp_910 : 2 ≤ Real.exp 1 * Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) := by
      have := mul_le_mul matrix_linear_eq_lem_6442 hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right h_le_hyp_910 (by linarith)
  have h_step_hyp_21130 : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have h_finrank_le_hyp_52 : 8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F ≤ (g : ℝ) := by
    refine (finrank_exp_le_lem_8 F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, h_step_hyp_44462⟩ := hCF F g h_finrank_le_hyp_52
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have h_exp_hyp_142 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have h_le_hyp_13276 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have h_le_hyp_7590 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => IsAbsNePred8 K (s₀ i)
  let s' : Fin (r₀ + (zmod_eq_of_measurable_lem F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (IsAbsNePred8 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (zmod_eq_of_measurable_lem F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (zmod_eq_of_measurable_lem F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (zmod_eq_of_measurable_lem F + 1) ↪ Fin (r₀ + (zmod_eq_of_measurable_lem F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (zmod_eq_of_measurable_lem F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have h_step_hyp_2212 : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have h_step_hyp_40380 : s' (Fin.natAdd (r₀ + (zmod_eq_of_measurable_lem F + 1)) 0) = θ + (IsAbsNePred8 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have h_step_hyp_27092 : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have h_card_lt_hyp : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * zmod_eq_of_measurable_lem F * logDef_62 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := witt_subspace_le_of_exp_lem_6 hx hX1 hK1 h_eq_hyp_6070
    linarith
  have h_step_hyp_7268 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [h_exp_hyp_142]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (witt_subspace_le_lem_246 K (s₀ i)).trans (h_card_lt_hyp _ (hs₀ i))
      · rw [h_step_hyp_2212 j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, h_step_hyp_40380]
      exact (witt_subspace_le_lem_246 K θ).trans (h_card_lt_hyp _ h_step_hyp_27092)
  set Λ₁ : ℝ := 10 ^ 5 * (zmod_eq_of_measurable_lem F : ℝ) ^ 2 * L with h_step_hyp_27026
  have hr' : ((r₀ + (zmod_eq_of_measurable_lem F + 1) + 1 : ℕ) : ℝ) ≤ 9 * zmod_eq_of_measurable_lem F := by
    have : r₀ + (zmod_eq_of_measurable_lem F + 1) + 1 ≤ 9 * zmod_eq_of_measurable_lem F := by omega
    exact_mod_cast this
  have h_step_hyp_19148 : ℓ * ((r₀ + (zmod_eq_of_measurable_lem F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (zmod_eq_of_measurable_lem F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (zmod_eq_of_measurable_lem F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * zmod_eq_of_measurable_lem F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, h_step_hyp_27026]; exact h_step_hyp_36634
  have h_step_hyp_27152 : ExpAbsStruct14 s₀ Λ₁ := witt_subspace_prop_lem_724 h_step_hyp_37068 (by rw [h_step_hyp_27026]; exact h_step_hyp_43268)
  have h_step_hyp_39478 : ExpAbsStruct14 s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ h_step_hyp_27152 (fun i => hs'₀ i) h_le_hyp_13276 h_step_hyp_19148
      (fun i => by
        rw [h_exp_hyp_142]
        have := abs_le_lem_1530 K (s₀ i)
        have := h_card_lt_hyp _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      h_step_hyp_7268
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (zmod_eq_of_measurable_lem F : ℝ) ^ 2 * L := by rw [h_step_hyp_27026]; exact h_step_hyp_46102
  have hG : (0 : ℝ) < (2 * g) ^ zmod_eq_of_measurable_lem F * g := by positivity
  refine ⟨r₀ + (zmod_eq_of_measurable_lem F + 1) + 1, s', Fin.natAdd (r₀ + (zmod_eq_of_measurable_lem F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), IsAbsNePred8 K θ, ℓ, ?_, ?_, h_step_hyp_40380, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact witt_subspace_ne_of_abs_lem K (s₀ i) u hu
      · rw [h_step_hyp_2212 j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, h_step_hyp_40380]
      exact witt_subspace_ne_of_abs_lem K θ u hu
  · refine ⟨witt_subspace_prop_lem_724 h_step_hyp_39478 hΛ, h_step_hyp_7268, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := finrank_log_le_lem_10 F
      have polynomial_rings_eq_lem_496 : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (zmod_eq_of_measurable_lem F : ℝ) ^ 2 := by gcongr
      unfold finrankLogExpDef
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => wittSubspaceDef_480 e₁ (c i), (2 * g) ^ zmod_eq_of_measurable_lem F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => value_2 s' (wittSubspaceDef_480 e₁ (c i))) = fun i => value_2 t (c i) :=
          funext fun i => by rw [witt_subspace_eq_lem_2766, show s' ∘ e₁ = t from funext h_step_hyp_2212]
        rw [this]
        exact hframe
      · exact witt_subspace_prop_lem_156 e₁ (by positivity) (h_step_hyp_44462 i)

theorem witt_subspace_eq_lem_1856 : IsWittSubspaceEqPred494 := witt_subspace_eq_lem_930

end Arithmetic2.AllDegreesForm
