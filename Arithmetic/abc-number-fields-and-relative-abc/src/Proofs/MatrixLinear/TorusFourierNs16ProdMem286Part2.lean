import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm.TorusFourierNs16
open NumberField Module Arithmetic2.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem prod_mem_lem_286 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    absProdMatrixDef s ∅ J = ∏ i ∈ J, s i := by
  simp [absProdMatrixDef]

theorem norm_prop_of_abs_sum_lem (z : F) :
    |((Algebra.trace ℚ F z : ℚ) : ℝ)| ≤ finrank ℚ F * house z := by
  have h : ((Algebra.trace ℚ F z : ℚ) : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ z) (fun σ => σ z) fun _ => rfl]
    exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F)
  have h2 : |((Algebra.trace ℚ F z : ℚ) : ℝ)| = ‖((Algebra.trace ℚ F z : ℚ) : ℂ)‖ := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, h]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun φ _ => norm_embedding_le_house z φ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]

theorem sum_eq_of_finrank_lem_6 {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (b' i * z) • b i := by
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have := congrArg (fun x => Algebra.trace ℚ F (b' j * x)) hα
    simpa [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hb, Finset.sum_ite_eq] using this
  have mvpoly_poly_submodule_exists_lem_6 : Submodule.span ℚ (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hz : z ∈ Submodule.span ℚ (Set.range b) := mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.mem_top
  obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp [Finset.mul_sum, map_sum, map_smul, hb, Finset.sum_ite_eq]

theorem sum_eq_of_finrank_lem_14 {b b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * b j) = if i = j then 1 else 0) (z : F) :
    z = ∑ i, Algebra.trace ℚ F (z * b i) • b' i := by
  have hb2 : ∀ i j, Algebra.trace ℚ F (b i * b' j) = if i = j then 1 else 0 := fun i j => by
    rw [mul_comm, hb j i]; simp [eq_comm]
  simpa [mul_comm] using sum_eq_of_finrank_lem_6 hb2 z

theorem matrix_linear_eq_lem_1072 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (artin_galois_eq_lem_7136 : ∀ j, s (e j) = sc j) (J : Finset (Fin a)) :
    ((absProdMatrixDef s ∅ (J.map e) : 𝓞 F) : F) = ((absProdMatrixDef sc ∅ J : 𝓞 F) : F) := by
  simp [prod_mem_lem_286, Finset.prod_map, artin_galois_eq_lem_7136]

theorem sum_eq_lem_2084 {r : ℕ} (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    ((value_2 s c : 𝓞 F) : F) = ∑ J, (c J : F) * ((absProdMatrixDef s ∅ J : 𝓞 F) : F) := by
  simp [value_2]

theorem finrank_abs_le_lem (Y : F →ₗ[ℚ] ℝ) (k : ℤ) (v : F) : Y ((k : F) * v) = k * Y v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, Rat.smul_def]
  simp

theorem matrix_linear_prop_of_finrank_abs_lem {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (artin_galois_eq_lem_7136 : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ) (hη : 0 ≤ η)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F)| ≤ η) :
    ∃ g : F, IsWittSubspaceExistsPred106 (fun i => value_2 sc (c i)) g ∧
      ∀ x : F, |Y x - (Algebra.trace ℚ F (g * x) : ℝ)| ≤
        η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by
  classical
  let n : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (J.map e)
  refine ⟨∑ i, (n i : ℚ) • b' i, fun j => ⟨n j, ?_⟩, fun x => ?_⟩
  · simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']
  have h_le_hyp_1480 : ∀ i, |Y ((value_2 sc (c i) : 𝓞 F) : F) - n i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((value_2 sc (c i) : 𝓞 F) : F) - n i =
        ∑ J, (c i J : ℝ) * (Y ((absProdMatrixDef s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e)) := by
      rw [sum_eq_lem_2084, map_sum]
      simp only [n, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib,
          matrix_linear_eq_lem_1072 s sc e artin_galois_eq_lem_7136]
      congr 1
      exact Finset.sum_congr rfl fun J _ => finrank_abs_le_lem Y _ _
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((absProdMatrixDef s ∅ (J.map e) : 𝓞 F) : F) - ξ (J.map e))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hx := sum_eq_of_finrank_lem_6 hb x
  have h_step_hyp_6890 : Y x = ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * Y
      ((value_2 sc (c i) : 𝓞 F) : F) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Rat.smul_def]
  have htx : ((Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℚ) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * n i := by
    rw [Finset.sum_mul, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have hdiff : Y x - (Algebra.trace ℚ F ((∑ i, (n i : ℚ) • b' i) * x) : ℝ) =
      ∑ i, ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((value_2 sc (c i) : 𝓞 F) : F) - n i) := by
    rw [h_step_hyp_6890, htx, ← Finset.sum_sub_distrib]
    simp [mul_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h_abs_hyp_36 : ∀ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) *
      (Y ((value_2 sc (c i) : 𝓞 F) : F) - n i)| ≤
      η * (finrank ℚ F * 2 ^ a * 8) * house x := by
    intro i
    rw [abs_mul]
    have ht := (norm_prop_of_abs_sum_lem (b' i * x)).trans
      (mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _))
    have matrix_linear_eq_lem_7622 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    have hhx := house_nonneg x
    have h_step_hyp_32836 := house_nonneg (b' i)
    calc |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)| * |Y ((value_2 sc (c i) : 𝓞 F) : F) - n i|
        ≤ (finrank ℚ F * (4 / G * house x)) * (2 ^ a * (2 * G) * η) :=
          mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_7622 hhx) (Nat.cast_nonneg _))) (h_le_hyp_1480 i) (abs_nonneg _)
            (by positivity)
      _ = η * (finrank ℚ F * 2 ^ a * 8) * house x := by field_simp; ring
  calc ∑ i, |((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ) * (Y ((value_2 sc (c i) : 𝓞 F) : F) - n i)|
      ≤ ∑ _i : Fin (finrank ℚ F), η * (finrank ℚ F * 2 ^ a * 8) * house x :=
          Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = η * (finrank ℚ F ^ 2 * 2 ^ a * 8) * house x := by simp [Finset.card_univ]; ring

theorem matrix_linear_eq_lem_2510 (k : ℤ) (v : F) :
    Algebra.trace ℚ F ((k : F) * v) = k * Algebra.trace ℚ F v := by
  rw [show ((k : F) * v) = (k : ℚ) • v by simp [Rat.smul_def], map_smul, smul_eq_mul]

theorem matrix_linear_prop_of_abs_lem_24 (g : F)
    (h : ∀ x : 𝓞 F, ∃ m : ℤ, |((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) - m| ≤ 1 / 4) :
    IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) g := by
  let t : 𝓞 F → ℝ := fun y => ((Algebra.trace ℚ F (g * y) : ℚ) : ℝ)
  have h0 : ∀ y, |t y - round (t y)| ≤ 1 / 4 := fun y => by
    obtain ⟨m, hm⟩ := h y
    exact (round_le _ m).trans hm
  have h2 : ∀ y : 𝓞 F, t (2 * y) = 2 * t y := fun y => by
    simp only [t]
    rw [show g * ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (g * y) by
      rw [show ((2 * y : 𝓞 F) : F) = ((2 : ℤ) : F) * (y : F) by
        simp only [map_mul, RingOfIntegers.coe_eq_algebraMap, map_ofNat, Int.cast_ofNat]]; ring,
      matrix_linear_eq_lem_2510]
    push_cast; ring
  have key : ∀ n : ℕ, ∀ y, |t y - round (t y)| ≤ 1 / 4 / 2 ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro y
      have hA := ih (2 * y)
      have hB := h0 y
      rw [h2] at hA
      have val_fld_2332 : round (2 * t y) = 2 * round (t y) := by
        have hlt : |((round (2 * t y) : ℤ) : ℝ) - ((2 * round (t y) : ℤ) : ℝ)| < 1 := by
          have : (1 : ℝ) / 4 / 2 ^ n ≤ 1 / 4 := by
            apply div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
          push_cast
          calc |((round (2 * t y) : ℤ) : ℝ) - 2 * round (t y)|
              = |(2 * t y - 2 * round (t y)) - (2 * t y - round (2 * t y))| := by ring_nf
            _ ≤ |2 * t y - 2 * round (t y)| + |2 * t y - round (2 * t y)| := abs_sub _ _
            _ = 2 * |t y - round (t y)| + |2 * t y - round (2 * t y)| := by
                rw [← mul_sub, abs_mul, abs_two]
            _ < 1 := by linarith
        have h' : |round (2 * t y) - 2 * round (t y)| < 1 := by exact_mod_cast hlt
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h')
      rw [val_fld_2332] at hA
      push_cast at hA
      rw [← mul_sub, abs_mul, abs_two] at hA
      rw [pow_succ, ← div_div]
      linarith
  intro x
  refine ⟨round (t x), ?_⟩
  have hz : |t x - round (t x)| = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have hpos : 0 < |t x - round (t x)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm coeff_ne_zero_of_val_lem)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
    have := key n x
    have h4 : (1 : ℝ) / 4 / 2 ^ n ≤ (1 / 2) ^ n := by
      rw [one_div_pow, div_div]
      exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)])
    linarith
  have : t x = round (t x) := by linarith [abs_eq_zero.1 hz]
  have h5 : ((Algebra.trace ℚ F (g * x) : ℚ) : ℝ) = ((round (t x) : ℤ) : ℝ) := this
  exact_mod_cast h5

theorem abs_sum_le_lem_114 {r : ℕ} (s : Fin r → 𝓞 F) (g : F) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (g * (absProdMatrixDef s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    {κ : Type} [Fintype κ] (n : κ → ℤ) (K : κ → Finset (Fin r)) :
    |((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (absProdMatrixDef s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ)| ≤ (∑ k, |(n k : ℝ)|) * η := by
  have he : ((Algebra.trace ℚ F (g * ∑ k, (n k : F) * (absProdMatrixDef s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) -
      ((∑ k, n k * ξ (K k) : ℤ) : ℝ) = ∑ k, (n k : ℝ) *
        (((Algebra.trace ℚ F (g * (absProdMatrixDef s ∅ (K k) : 𝓞 F)) : ℚ) : ℝ) - ξ (K k)) := by
    rw [Finset.mul_sum, map_sum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, matrix_linear_eq_lem_2510]
    push_cast
    ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hξ _) (abs_nonneg _)

theorem sum_prop_of_finrank_lem {b : Fin (finrank ℚ F) → 𝓞 F} {b' : Fin (finrank ℚ F) → F}
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0)
    (m : Fin (finrank ℚ F) → ℤ) : IsWittSubspaceExistsPred106 b (∑ i, (m i : ℚ) • b' i) := fun j =>
  ⟨m j, by simp [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hb, Finset.sum_ite_eq']⟩

theorem abs_eq_lem_378 (q : ℚ) : house (q : F) = |(q : ℝ)| := by
  have h : canonicalEmbedding F (q : F) = fun _ => ((q : ℝ) : ℂ) :=
    funext fun φ => by simp [canonicalEmbedding.apply_at]
  rw [house, h, pi_norm_const, Complex.norm_real, Real.norm_eq_abs]

theorem finrank_abs_ne_lem (q : ℚ) (x : F) : house (q • x) ≤ |(q : ℝ)| * house x := by
  rw [Rat.smul_def]
  exact (house_mul_le _ _).trans (by rw [abs_eq_lem_378])

theorem matrix_linear_prop_of_finrank_abs_lem_2 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F) (e : Fin a ↪ Fin r)
    (artin_galois_eq_lem_7136 : ∀ j, s (e j) = sc j) (k : Fin r) (hk : ∀ j, e j ≠ k)
    (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ) (G : ℝ) (hG : 0 < G)
    (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_2 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (h_tendsto_hyp_68 : ∀ i, house ((value_2 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η C : ℝ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hξ : ∀ J, |(ξ J : ℝ) - Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F)| ≤ η) (h : F)
    (hh : ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x) :
    IsFinrankExistsPred82 (fun i => value_2 sc (c i)) ((s k : F) * h)
      (η * (8 * finrank ℚ F * (2 ^ a + C * house ((s k : 𝓞 F) : F)))) := by
  classical
  let m : Fin (finrank ℚ F) → ℤ := fun i => ∑ J, c i J * ξ (insert k (J.map e))
  refine ⟨∑ i, (m i : ℚ) • b' i, sum_prop_of_finrank_lem hb m, ?_⟩
  have hsk := house_nonneg ((s k : 𝓞 F) : F)
  have hmono : ∀ J : Finset (Fin a), ((absProdMatrixDef s ∅ (insert k (J.map e)) : 𝓞 F) : F) =
      (s k : F) * ((absProdMatrixDef sc ∅ J : 𝓞 F) : F) := by
    intro J
    have h_le_hyp_7752 : k ∉ J.map e := by
      simp only [Finset.mem_map]; rintro ⟨j, _, hj⟩; exact hk j hj
    simp [prod_mem_lem_286, Finset.prod_insert h_le_hyp_7752, Finset.prod_map, artin_galois_eq_lem_7136]
  have h_log_le_hyp_598 : ∀ i, |Y ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F)) - m i| ≤ 2 ^ a * (2 * G) * η := by
    intro i
    have h1 : Y ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F)) - m i = ∑ J, (c i J : ℝ) *
        (Y ((absProdMatrixDef s ∅ (insert k (J.map e)) : 𝓞 F) : F) - ξ (insert k (J.map e))) := by
      rw [sum_eq_lem_2084, Finset.mul_sum, map_sum]
      simp only [m, Int.cast_sum, Int.cast_mul, mul_sub, Finset.sum_sub_distrib, hmono]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_left_comm, finrank_abs_le_lem]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ J, |(c i J : ℝ) * (Y ((absProdMatrixDef s ∅ (insert k (J.map e)) : 𝓞 F) : F) -
          ξ (insert k (J.map e)))|
        ≤ ∑ _J : Finset (Fin a), 2 * G * η := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hc i J) (hξ _) (abs_nonneg _) (by linarith)
      _ = 2 ^ a * (2 * G) * η := by simp [Finset.card_univ]; ring
  have hT : ∀ i, |((Algebra.trace ℚ F ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) : ℚ) :
      ℝ) - m i|
      ≤ 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by
    intro i
    have h2 := hh ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F))
    have h3 : house ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F)) ≤
        house ((s k : 𝓞 F) : F) * (2 * G) :=
      (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h_tendsto_hyp_68 i) hsk)
    rw [show (s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F) =
      h * ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F)) by ring]
    calc _ ≤ |((Algebra.trace ℚ F (h * ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F))) : ℚ) : ℝ) -
            Y ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F))| +
          |Y ((s k : F) * ((value_2 sc (c i) : 𝓞 F) : F)) - m i| := abs_sub_le _ _ _
      _ ≤ η * C * (house ((s k : 𝓞 F) : F) * (2 * G)) + 2 ^ a * (2 * G) * η := by
          rw [abs_sub_comm]
          exact add_le_add (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hη hC))) (h_log_le_hyp_598 i)
      _ = 2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F)) := by ring
  have matrix_linear_eq_lem_5150 := sum_eq_of_finrank_lem_14 hb ((s k : F) * h)
  have hdiff : (s k : F) * h - ∑ i, (m i : ℚ) • b' i =
      ∑ i, (Algebra.trace ℚ F ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) - m i) • b' i := by
    conv_lhs => rw [matrix_linear_eq_lem_5150]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff]
  refine (house_sum_le_sum_house _ _).trans ?_
  have h_abs_hyp_36 : ∀ i, house ((Algebra.trace ℚ F
      ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) - m i) •
      b' i) ≤ η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by
    intro i
    refine (finrank_abs_ne_lem _ _).trans ?_
    rw [show (((Algebra.trace ℚ F ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) - m i : ℚ) : ℝ)) =
      ((Algebra.trace ℚ F ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) - m i by
        push_cast; rfl]
    have matrix_linear_eq_lem_7622 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    calc _ ≤ (2 * G * η * (2 ^ a + C * house ((s k : 𝓞 F) : F))) * (4 / G) :=
          mul_le_mul (hT i) matrix_linear_eq_lem_7622 (house_nonneg _) (by positivity)
      _ = η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) := by field_simp; ring
  calc ∑ i, house ((Algebra.trace ℚ F ((s k : F) * h * ((value_2 sc (c i) : 𝓞 F) : F)) - m i) • b' i)
      ≤ ∑ _i : Fin (finrank ℚ F), η * (8 * (2 ^ a + C * house ((s k : 𝓞 F) : F))) :=
        Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = _ := by simp [Finset.card_univ]; ring

theorem matrix_linear_prop_lem_1804 {ι : Type} {b : ι → 𝓞 F} {x : F} {ε ε' : ℝ} (h : IsFinrankExistsPred82 b x ε)
    (hε : ε ≤ ε') : IsFinrankExistsPred82 b x ε' := by
  obtain ⟨g, hg, hx⟩ := h
  exact ⟨g, hg, hx.trans hε⟩

theorem card_sum_mem_lem_8 {ι : Type} {b : ι → 𝓞 F} (s' : F) (ε : ℝ) (t : Finset F)
    (ht : ∀ g ∈ t, IsWittSubspaceExistsPred106 b g ∧ IsFinrankExistsPred82 b (s' * g) ε) :
    IsWittSubspaceExistsPred106 b (∑ g ∈ t, g) ∧ IsFinrankExistsPred82 b (s' * ∑ g ∈ t, g) (t.card * ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun i => ⟨0, by simp⟩, 0, fun i =>
        ⟨0, by simp⟩, by simpa using (house_intCast (K := F) 0).le⟩
  | insert g t hgt ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨hg1, hg2⟩ := ht g (Finset.mem_insert_self g t)
    rw [Finset.sum_insert hgt, Finset.card_insert_of_notMem hgt]
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hg1 i
      obtain ⟨m', hm'⟩ := h1 i
      exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
    · obtain ⟨u, hu, hu'⟩ := hg2
      obtain ⟨u', hu2, h_mem_hyp_2058⟩ := h2
      refine ⟨u + u', fun i => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hu i
        obtain ⟨m', hm'⟩ := hu2 i
        exact ⟨m + m', by rw [add_mul, map_add, hm, hm']; push_cast; ring⟩
      · rw [show s' * (g + ∑ x ∈ t, x) - (u + u') = (s' * g - u) + (s' * ∑ x ∈ t, x - u') by ring]
        refine (house_add_le _ _).trans ?_
        push_cast
        linarith

theorem matrix_linear_le_lem_656 {m : ℕ} (t : Fin m → 𝓞 F) (B : ℝ) (hB : 1 ≤ B)
    (ht : ∀ i, house ((t i : 𝓞 F) : F) ≤ B) (J : Finset (Fin m)) :
    house ((absProdMatrixDef t ∅ J : 𝓞 F) : F) ≤ B ^ m := by
  classical
  have h1 : house ((absProdMatrixDef t ∅ J : 𝓞 F) : F) ≤ B ^ J.card := by
    rw [prod_mem_lem_286]
    induction J using Finset.induction_on with
    | empty => simpa using (house_intCast (K := F) 1).le
    | insert i J h_step_hyp_1844 ih =>
      rw [Finset.prod_insert h_step_hyp_1844, Finset.card_insert_of_notMem h_step_hyp_1844, pow_succ']
      push_cast
      exact (house_mul_le _ _).trans (mul_le_mul (ht i) (by simpa using ih) (house_nonneg _)
        (by linarith))
  exact h1.trans (pow_le_pow_right₀ hB (by simpa using J.card_le_univ))

end Arithmetic2.AllDegreesForm.TorusFourierNs16
