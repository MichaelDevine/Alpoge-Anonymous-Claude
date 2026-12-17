import Proofs.NumberField.NumberFieldMvpolyFinrank77

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

private lemma prod_eq_of_finset_lem_17 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    auxDef_10582 s ∅ J = ∏ i ∈ J, s i := by
  simp [auxDef_10582]

private def finsetDef_198 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma eq_of_finset_lem_77 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : finsetDef_198 f c (J.map f) = c J := by
  simp [finsetDef_198, Finset.preimage_map]

private lemma eq_zero_of_finset_lem_27 {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (aux_sym_5952 : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : finsetDef_198 f c J = 0 := by
  unfold finsetDef_198
  split_ifs with h
  · exact absurd ⟨_, h⟩ aux_sym_5952
  · rfl

private lemma eq_of_finset_lem_345 {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : aux_sym_42 s (finsetDef_198 f c) = aux_sym_42 (s ∘ f) c := by
  unfold aux_sym_42
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, eq_of_finset_lem_77,
      prod_eq_of_finset_lem_17, Finset.prod_map, Function.comp_apply]
  · intro J _ aux_sym_5952
    rw [eq_zero_of_finset_lem_27 f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact aux_sym_5952 (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma of_finset_lem_60 {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : AuxNs4017 ℓ c B) : AuxNs4017 ℓ (finsetDef_198 f c) B := by
  intro J
  by_cases aux_sym_5952 : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := aux_sym_5952
    rw [eq_of_finset_lem_77, Finset.card_map]
    exact h J₀
  · rw [eq_zero_of_finset_lem_27 f c J aux_sym_5952]
    simpa using hB

private lemma of_number_field_lem_67 {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : NumberFieldRingHomComplexStruct s Λ) (hΛ : Λ ≤ Λ') :
    NumberFieldRingHomComplexStruct s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.aux_sym_3679 x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma aux_eq_lem_11386 {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma aux_eq_lem_13829 {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def numberFieldDef_64 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma ne_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (numberFieldDef_64 K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - numberFieldDef_64 K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [aux_eq_lem_13829, aux_eq_lem_11386] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((numberFieldDef_64 K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - numberFieldDef_64 K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [numberFieldDef_64] at habs hh
  push_cast at habs hh
  linarith

private lemma le_of_number_field_lem_91 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(numberFieldDef_64 K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold numberFieldDef_64
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma le_of_number_field_lem_31 {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (numberFieldDef_64 K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((numberFieldDef_64 K x : ℤ) : F)
  rw [house_intCast] at h
  have := le_of_number_field_lem_91 K x
  rw [aux_eq_lem_13829]
  push_cast at h
  linarith

private lemma le_of_exp_lem_47 {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma finrank_le_lem_56 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma aux_le_lem_1362 (F : Type) [Field F] [NumberField F] :
    1 ≤ logDef_110 F := by
  have hl := aux_le_lem_9731 F
  have hn := finrank_le_lem_56 F
  have aux_sym_10106 : (6 : ℝ) ≤ 3 * finrankExpDef F := by
    unfold finrankExpDef
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold logDef_110
  linarith [Real.log_le_log (by norm_num) aux_sym_10106]

private lemma finrank_exp_le_of_number_field_lem_5 (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (logDef_110 F) ∧
      finrankExpDef F ≤ Real.exp (logDef_110 F) := by
  have hl := aux_le_lem_9731 F
  have hn := finrank_le_lem_56 F
  have hc : 0 < finrankExpDef F := by unfold finrankExpDef; positivity
  have he : Real.exp (logDef_110 F) = 3 * finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) := by
    unfold logDef_110
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have aux_sym_7077 : (finrank ℚ F : ℝ) ≤ finrankExpDef F := by
    unfold finrankExpDef
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma finrank_log_le_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ aux_decl_193 F := by
  have hn := finrank_le_lem_56 F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold aux_decl_193
  push_cast
  nlinarith

private lemma finrank_exp_le_of_number_field_lem_4 (F : Type) [Field F] [NumberField F] :
    8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F ≤
      Real.exp (10 * aux_decl_193 F * logDef_110 F) := by
  obtain ⟨hn, hc⟩ := finrank_exp_le_of_number_field_lem_5 F
  have hD := aux_le_lem_1362 F
  have hd : (2 : ℝ) ≤ aux_decl_193 F := by
    have : 2 ≤ aux_decl_193 F := Nat.le_add_left 2 _
    exact_mod_cast this
  have h_step_21241 : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have h_step_12493 : (aux_decl_193 F : ℝ) ≤ Real.exp (aux_decl_193 F * logDef_110 F) := by
    have := Real.add_one_le_exp ((aux_decl_193 F : ℝ) * logDef_110 F)
    nlinarith
  calc 8 * (aux_decl_193 F : ℝ) * finrank ℚ F * finrankExpDef F
      ≤ Real.exp 7 * Real.exp (aux_decl_193 F * logDef_110 F) * Real.exp (logDef_110 F) *
          Real.exp (logDef_110 F) := by
        gcongr
        unfold finrankExpDef
        have := aux_le_lem_9731 F
        positivity
    _ = Real.exp (7 + aux_decl_193 F * logDef_110 F + logDef_110 F + logDef_110 F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * aux_decl_193 F * logDef_110 F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma aux_le_lem_4103 {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have aux_sym_10106 : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have h_step_21241 : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_256 : d ^ 2 * L = d * (d * L) := by ring
  have h_step_42554 : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have h_step_11541 : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem aux_lem_8592 : auxDef_4191 := by
  intro h_step_44574 hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, h_step_32743⟩ := h_step_44574 F
  have aux_sym_5488 : 2 ≤ aux_decl_193 F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ aux_decl_193 F := by exact_mod_cast aux_sym_5488
  have hD := aux_le_lem_1362 F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := logDef_110 F + Real.log ((K : ℝ) + 1) with hL
  have aux_sym_9303 : 1 ≤ L := by linarith
  obtain ⟨aux_sym_7573, h_step_23343, h_step_43798, h_step_27154, h_step_32334, h_step_38205, h_step_40689, h_step_25097⟩ :=
    aux_le_lem_4103 (d := (aux_decl_193 F : ℝ)) (D := logDef_110 F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * aux_decl_193 F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have h_step_54567 : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_step_34892 : Real.exp 1 * Real.exp (200 * aux_decl_193 F * logDef_110 F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * aux_decl_193 F * logDef_110 F) := Real.one_le_exp (by positivity)
  have aux_sym_5187 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * aux_decl_193 F * logDef_110 F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ h_step_34892
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ h_step_34892
    have h_step_3210 : 2 ≤ Real.exp 1 * Real.exp (200 * aux_decl_193 F * logDef_110 F) := by
      have := mul_le_mul aux_sym_5187 hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right h_step_3210 (by linarith)
  have h_step_18697 : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have h_step_16030 : 8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F ≤ (g : ℝ) := by
    refine (finrank_exp_le_of_number_field_lem_4 F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, h_step_39268⟩ := hCF F g h_step_16030
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have h_step_44029 : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have h_step_47870 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have h_step_27121 : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => numberFieldDef_64 K (s₀ i)
  let s' : Fin (r₀ + (aux_decl_193 F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (numberFieldDef_64 K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (aux_decl_193 F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (aux_decl_193 F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (aux_decl_193 F + 1) ↪ Fin (r₀ + (aux_decl_193 F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (aux_decl_193 F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have h_step_1901 : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have h_step_35644 : s' (Fin.natAdd (r₀ + (aux_decl_193 F + 1)) 0) = θ + (numberFieldDef_64 K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have h_step_23956 : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * aux_decl_193 F * logDef_110 F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have h_step_4520 : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * aux_decl_193 F * logDef_110 F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := le_of_exp_lem_47 hx hX1 hK1 h_step_34892
    linarith
  have h_step_6378 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [h_step_44029]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (le_of_number_field_lem_31 K (s₀ i)).trans (h_step_4520 _ (hs₀ i))
      · rw [h_step_1901 j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, h_step_35644]
      exact (le_of_number_field_lem_31 K θ).trans (h_step_4520 _ h_step_23956)
  set Λ₁ : ℝ := 10 ^ 5 * (aux_decl_193 F : ℝ) ^ 2 * L with h_step_23900
  have hr' : ((r₀ + (aux_decl_193 F + 1) + 1 : ℕ) : ℝ) ≤ 9 * aux_decl_193 F := by
    have : r₀ + (aux_decl_193 F + 1) + 1 ≤ 9 * aux_decl_193 F := by omega
    exact_mod_cast this
  have h_step_16932 : ℓ * ((r₀ + (aux_decl_193 F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (aux_decl_193 F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (aux_decl_193 F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * aux_decl_193 F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, h_step_23900]; exact h_step_32334
  have h_step_24009 : NumberFieldRingHomComplexStruct s₀ Λ₁ := of_number_field_lem_67 h_step_32743 (by rw [h_step_23900]; exact h_step_38205)
  have h_step_34879 : NumberFieldRingHomComplexStruct s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ h_step_24009 (fun i => hs'₀ i) h_step_47870 h_step_16932
      (fun i => by
        rw [h_step_44029]
        have := le_of_number_field_lem_91 K (s₀ i)
        have := h_step_4520 _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      h_step_6378
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (aux_decl_193 F : ℝ) ^ 2 * L := by rw [h_step_23900]; exact h_step_40689
  have hG : (0 : ℝ) < (2 * g) ^ aux_decl_193 F * g := by positivity
  refine ⟨r₀ + (aux_decl_193 F + 1) + 1, s', Fin.natAdd (r₀ + (aux_decl_193 F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), numberFieldDef_64 K θ, ℓ, ?_, ?_, h_step_35644, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact ne_of_number_field_lem_3 K (s₀ i) u hu
      · rw [h_step_1901 j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, h_step_35644]
      exact ne_of_number_field_lem_3 K θ u hu
  · refine ⟨of_number_field_lem_67 h_step_34879 hΛ, h_step_6378, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := finrank_log_le_of_number_field_lem_7 F
      have aux_sym_989 : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (aux_decl_193 F : ℝ) ^ 2 := by gcongr
      unfold finrankExpLogDef
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => finsetDef_198 e₁ (c i), (2 * g) ^ aux_decl_193 F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => aux_sym_42 s' (finsetDef_198 e₁ (c i))) = fun i => aux_sym_42 t (c i) :=
          funext fun i => by rw [eq_of_finset_lem_345, show s' ∘ e₁ = t from funext h_step_1901]
        rw [this]
        exact hframe
      · exact of_finset_lem_60 e₁ (by positivity) (h_step_39268 i)

theorem aux_lem_17443 : auxDef_4191 := aux_lem_8592

end aux_sym_5167.aux_sym_10058
