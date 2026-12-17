import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceFinrankLe91

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5808
open NumberField Module aux_sym_5167.aux_sym_10058

variable {F : Type} [Field F] [NumberField F]

lemma le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

lemma le_of_place_lem_37 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

lemma trace_finrank_le_lem (y : F) :
    |((Algebra.trace ℚ F y : ℚ) : ℝ)| ≤ finrank ℚ F * house y := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := y)
  have h1 : |((Algebra.trace ℚ F y : ℚ) : ℝ)| =
      ‖algebraMap ℚ ℂ (Algebra.trace ℚ F y)‖ := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  calc ‖∑ σ : F →ₐ[ℚ] ℂ, σ y‖ ≤ ∑ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : F →ₐ[ℚ] ℂ, house y :=
        Finset.sum_le_sum fun σ _ => norm_embedding_le_house y (σ : F →+* ℂ)
    _ = finrank ℚ F * house y := by
        rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

lemma aux_le_lem_2946 (q : ℚ) : house (q : F) ≤ |(q : ℝ)| := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma finrank_sum_le_lem_5 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : traceFinrankDef_3 b G)
    (ξ : F) : ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * house ξ + 1) ∧
      house (ξ - ∑ i, (n i : F) * (b i : F)) ≤ 2 * finrank ℚ F * G := by
  obtain ⟨h_step_29025, b', h_step_35907, hb'⟩ := hb
  have hli : LinearIndependent ℚ (fun i => (b i : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun z => Algebra.trace ℚ F (b' i * z)) hg
    simpa [Finset.mul_sum, map_sum, map_smul, h_step_35907] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  have hB : ∀ i, B i = (b i : F) := fun i => by simp [B]
  have h_step_24246 : ∀ j, B.repr ξ j = Algebra.trace ℚ F (b' j * ξ) := by
    intro j
    conv_rhs => rw [← B.sum_repr ξ]
    simp [Finset.mul_sum, map_sum, hB, h_step_35907]
  refine ⟨fun i => ⌊B.repr ξ i⌋, fun i => ?_, ?_⟩
  · have h_step_31446 : house (b' i) ≤ 4 := by
      have := hb' i
      nlinarith [house_nonneg (b' i)]
    have hr : |((B.repr ξ i : ℚ) : ℝ)| ≤ 4 * finrank ℚ F * house ξ := by
      rw [h_step_24246]
      calc _ ≤ finrank ℚ F * house (b' i * ξ) := trace_finrank_le_lem _
        _ ≤ finrank ℚ F * (house (b' i) * house ξ) := by gcongr; exact house_mul_le _ _
        _ ≤ finrank ℚ F * (4 * house ξ) := by gcongr; exact house_nonneg _
        _ = 4 * finrank ℚ F * house ξ := by ring
    have h1 : (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) ≤ ((B.repr ξ i : ℚ) : ℝ) := by
      exact_mod_cast Int.floor_le (B.repr ξ i)
    have h2 : ((B.repr ξ i : ℚ) : ℝ) - 1 < (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by
      exact_mod_cast Int.sub_one_lt_floor (B.repr ξ i)
    have h3 : ((⌊B.repr ξ i⌋ : ℤ) : ℝ) = (((⌊B.repr ξ i⌋ : ℤ) : ℚ) : ℝ) := by push_cast; rfl
    rw [h3, abs_le]
    constructor <;> linarith [le_abs_self ((B.repr ξ i : ℚ) : ℝ), neg_abs_le ((B.repr ξ i : ℚ) : ℝ)]
  · have hsum : ξ - ∑ i, ((⌊B.repr ξ i⌋ : ℤ) : F) * (b i : F) =
        ∑ i, ((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F) := by
      nth_rewrite 1 [← B.sum_repr ξ]
      simp only [hB, Rat.smul_def, ← Finset.sum_sub_distrib, ← sub_mul, Int.fract]
      push_cast
      rfl
    rw [hsum]
    calc _ ≤ ∑ i, house (((Int.fract (B.repr ξ i) : ℚ) : F) * (b i : F)) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := Finset.sum_le_sum fun i _ => ?_
      _ = 2 * finrank ℚ F * G := by simp; ring
    have hq : |((Int.fract (B.repr ξ i) : ℚ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ ((Int.fract (B.repr ξ i) : ℚ) : ℝ) := by
        exact_mod_cast Int.fract_nonneg _
      have h1 : ((Int.fract (B.repr ξ i) : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one _
      constructor <;> linarith
    calc _ ≤ house ((Int.fract (B.repr ξ i) : ℚ) : F) * house (b i : F) := house_mul_le _ _
      _ ≤ 1 * (2 * G) :=
          mul_le_mul ((aux_le_lem_2946 _).trans hq) (h_step_29025 i) (house_nonneg _) zero_le_one
      _ = 2 * G := one_mul _

lemma place_finrank_le_lem_10 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : traceFinrankDef_3 b G)
    (ρ M : 𝓞 F) (hM : M ≠ 0) (R : ℝ) (hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ R * w (M : F)) :
    ∃ n : Fin (finrank ℚ F) → ℤ, (∀ i, |(n i : ℝ)| ≤ 4 * finrank ℚ F * R + 1) ∧
      ∀ w : InfinitePlace F,
        w ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) ≤ 2 * finrank ℚ F * G * w (M : F) := by
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  have h_step_43837 : ∀ w : InfinitePlace F, 0 < w (M : F) := fun w => w.pos_iff.mpr hM'
  have hq : house ((ρ : F) / M) ≤ R := le_of_place_lem_37 fun w => by
    rw [map_div₀, div_le_iff₀ (h_step_43837 w)]
    exact hR w
  obtain ⟨n, hn, hε⟩ := finrank_sum_le_lem_5 hG hb ((ρ : F) / M)
  refine ⟨n, fun i => (hn i).trans (by gcongr), fun w => ?_⟩
  have heq : ((ρ - M * ∑ i, (n i : 𝓞 F) * b i : 𝓞 F) : F) =
      (M : F) * ((ρ : F) / M - ∑ i, (n i : F) * (b i : F)) := by
    have hc : ∀ m : ℤ, ((m : 𝓞 F) : F) = (m : F) := fun m => by simp
    push_cast
    simp only [hc]
    field_simp
  rw [heq, map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_of_place_lem_115 w _).trans hε) (h_step_43837 w).le

lemma sum_eq_lem_344 (D k : ℕ) (hk : k < 2 ^ D) :
    ∑ i : Fin D, (if k.testBit i then 2 ^ (i : ℕ) else 0) = k := by
  induction D generalizing k with
  | zero => simp at hk; simp [hk]
  | succ D ih =>
    rw [Fin.sum_univ_succ]
    have aux_sym_969 : k / 2 < 2 ^ D := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hk; exact hk
    have h := ih (k / 2) aux_sym_969
    have hs : ∑ i : Fin D,
        (if k.testBit (i.succ : ℕ) then 2 ^ ((i.succ : Fin (D + 1)) : ℕ) else 0) =
        2 * ∑ i : Fin D, (if (k / 2).testBit i then 2 ^ (i : ℕ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, Nat.testBit_add_one, pow_succ]
      split_ifs <;> ring
    rw [hs, h]
    simp only [Fin.val_zero, Nat.testBit_zero, pow_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

omit [NumberField F] in
lemma exp_sum_le_of_place_lem_2 {n : ℕ} (f : Fin n → 𝓞 F) (w : InfinitePlace F) (E : ℝ)
    (x : Fin n → ℝ) (hE : 0 ≤ E)
    (h : ∀ j, E * Real.exp (-x j) ≤ w (f j : F) ∧ w (f j : F) ≤ 4 * E * Real.exp (-x j)) :
    E ^ n * Real.exp (-∑ j, x j) ≤ w ((∏ j, f j : 𝓞 F) : F) ∧
      w ((∏ j, f j : 𝓞 F) : F) ≤ (4 * E) ^ n * Real.exp (-∑ j, x j) := by
  have hw : w ((∏ j, f j : 𝓞 F) : F) = ∏ j, w (f j : F) := by
    rw [show ((∏ j, f j : 𝓞 F) : F) = ∏ j, (f j : F) by push_cast; rfl]
    exact map_prod w.1 _ _
  have hl : E ^ n * Real.exp (-∑ j, x j) = ∏ j, (E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  have hu : (4 * E) ^ n * Real.exp (-∑ j, x j) = ∏ j, (4 * E * Real.exp (-x j)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hw, hl, hu]
  constructor
  · gcongr with j
    · exact (h j).1
  · gcongr with j
    · exact (h j).2

lemma norm_le_lem_86 (a : 𝓞 F) (ha : a ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℚ (a : F) : ℚ) : ℝ)| := by
  rw [← Algebra.coe_norm_int]
  have h : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have h1 : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs h
  push_cast
  exact_mod_cast h1

lemma aux_le_lem_136 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    (∀ w : InfinitePlace F, 0 < w (a : F) ∧ 0 ≤ A - Real.log (w (a : F))) ∧
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) ≤ finrank ℚ F * A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  have hpos : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => InfinitePlace.pos_iff.mpr ha'
  refine ⟨fun w => ⟨hpos w, ?_⟩, ?_⟩
  · have h1 : w (a : F) ≤ Real.exp A := (le_of_place_lem_115 w _).trans hA
    have h2 := Real.log_le_log (hpos w) h1
    rw [Real.log_exp] at h2
    linarith
  · have aux_sym_5417 : Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Real.log_prod (fun w _ => pow_ne_zero _ (hpos w).ne')]
      simp [Real.log_pow]
    have aux_sym_1561 : 0 ≤ Real.log (∏ w : InfinitePlace F, w (a : F) ^ w.mult) := by
      rw [InfinitePlace.prod_eq_abs_norm]
      exact Real.log_nonneg (by exact_mod_cast norm_le_lem_86 a ha)
    have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - Real.log (w (a : F))) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A -
          ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd, ← aux_sym_5417]
    linarith

lemma aux_lem_187 (a : 𝓞 F) (ha : a ≠ 0) (A : ℝ) (hA : house (a : F) ≤ Real.exp A) :
    ∃ z : 𝓞 F, ∀ w : InfinitePlace F, finrankExpDef F * Real.exp A ≤ w ((a * z : 𝓞 F) : F) ∧
      w ((a * z : 𝓞 F) : F) ≤ 3 * finrankExpDef F * Real.exp A := by
  have ha' : (a : F) ≠ 0 := by exact_mod_cast ha
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a : F) with h_step_23368
  have hI : I ≠ 0 := by
    rw [h_step_23368, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun _ => Real.exp A) w ^ w.mult := by
    rw [h_step_23368, FractionalIdeal.absNorm_span_singleton]
    have h := InfinitePlace.prod_eq_abs_norm (a : F)
    push_cast at h ⊢
    rw [← h]
    gcongr with w
    exact (le_of_place_lem_115 w _).trans hA
  obtain ⟨u, hu, hb⟩ := aux_lem_30585 F I (fun _ => Real.exp A) hI (fun _ => Real.exp_pos A) hnorm
  obtain ⟨z, hz⟩ := (FractionalIdeal.mem_spanSingleton _).mp hu
  refine ⟨z, fun w => ?_⟩
  have hzu : ((a * z : 𝓞 F) : F) = u := by
    rw [← hz, Algebra.smul_def, mul_comm]
    push_cast
    rfl
  rw [hzu]
  exact hb w

lemma place_exp_le_of_finrank_lem_3 (A : ℝ) (x : InfinitePlace F → ℝ)
    (hx : ∑ w : InfinitePlace F, (w.mult : ℝ) * x w ≤ finrank ℚ F * A) :
    ∃ u : 𝓞 F, ∀ w : InfinitePlace F, finrankExpDef F * Real.exp (A - x w) ≤ w (u : F) ∧
      w (u : F) ≤ 3 * finrankExpDef F * Real.exp (A - x w) := by
  have hd : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hnorm :
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (fun w => Real.exp (A - x w)) w ^ w.mult := by
    rw [FractionalIdeal.absNorm_one]
    simp only [← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    push_cast
    apply Real.one_le_exp
    have hsplit : ∑ w : InfinitePlace F, (w.mult : ℝ) * (A - x w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * A - ∑ w : InfinitePlace F, (w.mult : ℝ) * x w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, hd]
    linarith
  obtain ⟨u, hu, hb⟩ := aux_lem_30585 F 1 (fun w => Real.exp (A - x w)) one_ne_zero
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).mp hu
  refine ⟨y, fun w => ?_⟩
  have h_step_241 : ((y : 𝓞 F) : F) = u := hy
  rw [h_step_241]
  exact hb w

lemma aux_lem_12659 {b : Fin (finrank ℚ F) → 𝓞 F} {G : ℝ} (hG : 1 ≤ G) (hb : traceFinrankDef_3 b G)
    (M : ℕ → 𝓞 F) (hM : ∀ k, M k ≠ 0) (R H : ℝ)
    (h_step_28292 : ∀ k (w : InfinitePlace F), w (M k : F) ≤ R * w (M (k + 1) : F))
    (y : 𝓞 F) (hy : ∀ w : InfinitePlace F, w (y : F) ≤ H * w (M 0 : F)) (K : ℕ) :
    ∃ (n : ℕ → Fin (finrank ℚ F) → ℤ) (ρ : 𝓞 F),
      y = ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i + ρ ∧
      (∀ w : InfinitePlace F, w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F)) ∧
      ∀ k i, |(n k i : ℝ)| ≤ 4 * finrank ℚ F * max H (2 * finrank ℚ F * G * R) + 1 := by
  have hd : (0 : ℝ) ≤ 4 * finrank ℚ F := by positivity
  induction K with
  | zero =>
    obtain ⟨n₀, hn₀, hρ⟩ := place_finrank_le_lem_10 hG hb y (M 0) (hM 0) H hy
    refine ⟨fun _ => n₀, y - M 0 * ∑ i, (n₀ i : 𝓞 F) * b i, ?_, hρ, fun _ i => ?_⟩
    · simp
    · have := mul_le_mul_of_nonneg_left (le_max_left H (2 * finrank ℚ F * G * R)) hd
      linarith [hn₀ i]
  | succ K ih =>
    obtain ⟨n, ρ, hy', hρ, hn⟩ := ih
    have hR : ∀ w : InfinitePlace F, w (ρ : F) ≤ (2 * finrank ℚ F * G * R) * w (M (K + 1) : F) := by
      intro w
      have h2 : (0 : ℝ) ≤ 2 * finrank ℚ F * G := by positivity
      calc w (ρ : F) ≤ 2 * finrank ℚ F * G * w (M K : F) := hρ w
        _ ≤ 2 * finrank ℚ F * G * (R * w (M (K + 1) : F)) :=
          mul_le_mul_of_nonneg_left (h_step_28292 K w) h2
        _ = _ := by ring
    obtain ⟨n', hn', h_step_39170⟩ := place_finrank_le_lem_10 hG hb ρ (M (K + 1)) (hM (K + 1)) _ hR
    refine ⟨fun k => if k = K + 1 then n' else n k,
      ρ - M (K + 1) * ∑ i, (n' i : 𝓞 F) * b i, ?_, h_step_39170, fun k i => ?_⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      simp only [ite_true]
      have hs : ∑ k ∈ Finset.range (K + 1),
          M k * ∑ i, ((if k = K + 1 then n' else n k) i : 𝓞 F) * b i =
          ∑ k ∈ Finset.range (K + 1), M k * ∑ i, (n k i : 𝓞 F) * b i := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≠ K + 1 := by simp at hk; omega
        simp only [hk', ite_false]
      rw [hs]
      nth_rw 1 [hy']
      ring
    · by_cases hk : k = K + 1
      · simp only [hk, ite_true]
        have := mul_le_mul_of_nonneg_left (le_max_right H (2 * finrank ℚ F * G * R)) hd
        linarith [hn' i]
      · simp only [hk, ite_false]
        exact hn k i

end aux_sym_5167.aux_sym_10058.AuxNs5808

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

private theorem le_of_number_field_lem_111 {F : Type} [Field F] [NumberField F] (x y : F) :
    house (x - y) ≤ house x + house y := by
  unfold house
  rw [map_sub]
  exact norm_sub_le _ _

private theorem aux_le_lem_10575 {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hs : aux_decl_163 s ℓ Λ) : 1 ≤ Λ ∧ (r : ℝ) ≤ Λ := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : 0 ≤ numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102
    refine div_nonneg (Real.log_nonneg ?_) (by positivity)
    have h := Int.one_le_abs (NumberField.discr_ne_zero F)
    have h' : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := by exact_mod_cast h
    simpa using h'
  have hdiff : 0 ≤ logDef_110 F := by
    unfold logDef_110 finrankExpDef
    have he := Real.one_le_exp hdisc
    have aux_sym_5488 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h1 : (1 : ℝ) ≤ 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) := by
      nlinarith
    linarith [Real.log_nonneg h1]
  have h_step_19785 : 4 ≤ Real.log (finrankExpLogDef F) := by
    unfold finrankExpLogDef
    rw [Real.log_exp]
    nlinarith [Real.log_nonneg hd]
  have h := hs.size.2.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  constructor <;> linarith

private theorem eq_of_mvpoly_lem_191 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_6628 s (P - Q) = aux_sym_6628 s P - aux_sym_6628 s Q := by
  simp only [aux_sym_6628, map_sub]

private theorem eq_of_mvpoly_lem_80 {F : Type} [Field F] {r : ℕ} (s : Fin r → 𝓞 F)
    (P Q : MvPolynomial (Fin r) ℤ) : aux_sym_6628 s (P + Q) = aux_sym_6628 s P + aux_sym_6628 s Q := by
  simp only [aux_sym_6628, map_add]

private theorem of_number_field_mvpoly_lem_7 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {a m : ℕ}
    {η : MvPolynomial (Fin r) (𝓞 F)} (ha : a ≤ m) (hB : B ≤ B') (h : mvpolyExpCoeffDef_3 ℓ m η B) :
    mvpolyExpCoeffDef_3 ℓ a η B' :=
  fun μ hμ => (h μ (lt_of_lt_of_le hμ ha)).trans hB

private theorem of_number_field_mvpoly_lem_12 {F : Type} [Field F] [NumberField F] {r : ℕ} {ℓ B B' : ℝ} {m : ℕ}
    {η η' : MvPolynomial (Fin r) (𝓞 F)} (h : mvpolyExpCoeffDef_3 ℓ m η B) (h' : mvpolyExpCoeffDef_3 ℓ m η' B') :
    mvpolyExpCoeffDef_3 ℓ m (η - η') (B + B') := by
  intro μ hμ
  rw [coeff_sub]
  have hsub : (((η.coeff μ - η'.coeff μ : 𝓞 F)) : F) = (η.coeff μ : F) - (η'.coeff μ : F) := by
    push_cast; rfl
  rw [hsub]
  calc house ((η.coeff μ : F) - (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree)
      ≤ (house (η.coeff μ : F) + house (η'.coeff μ : F)) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact le_of_number_field_lem_111 _ _
    _ = house (η.coeff μ : F) * Real.exp (ℓ * μ.degree)
        + house (η'.coeff μ : F) * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h μ hμ) (h' μ hμ)

private theorem mvpoly_lem_164 {r : ℕ} {ℓ B : ℝ} (k : ℕ) (hB : 0 ≤ B) :
    AuxNs3545 ℓ k (0 : MvPolynomial (Fin r) ℤ) B :=
  ⟨fun i => by simp [degreeOf_zero], fun μ => by simpa using hB⟩

private theorem of_mvpoly_lem_448 {r : ℕ} {ℓ B B' B'' : ℝ} {k k' n : ℕ}
    {P P' : MvPolynomial (Fin r) ℤ} (h : AuxNs3545 ℓ k P B) (h' : AuxNs3545 ℓ k' P' B') (hk : k ≤ n)
    (hk' : k' ≤ n) (hB : B + B' ≤ B'') : AuxNs3545 ℓ n (P + P') B'' := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans
    (max_le ((h.1 i).trans hk) ((h'.1 i).trans hk')), fun μ => ?_⟩
  have hc : (P + P').coeff μ = P.coeff μ + P'.coeff μ := by simp
  rw [hc, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        gcongr
        exact abs_add_le _ _
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
        + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
    _ ≤ B'' := hB

private theorem aux_le_lem_7134 {m a r : ℕ} {Λ C : ℝ} (ham : a + 1 ≤ m) (hr : (r : ℝ) ≤ Λ)
    (hΛ : 1 ≤ Λ) (hC : 1 ≤ C) :
    C + Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) ≤
      Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by
  have h_step_20952 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
  have hm1 : (1 : ℝ) ≤ m := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set X := 2 * ((4 * a + 1 : ℕ) : ℝ) * r + 70 * ((a : ℝ) + 1) ^ 2 * Λ with hX
  clear_value X
  have h_step_54353 : 0 ≤ X := by rw [hX]; push_cast; positivity
  have hmul : Real.exp (2 * ((4 * a + 1 : ℕ) : ℝ) * r) * (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C)
      = Real.exp X * C := by rw [hX, Real.exp_add]; ring
  rw [hmul]
  have h2 : (2 : ℝ) ≤ Real.exp Λ := by linarith [Real.add_one_le_exp 1, Real.exp_le_exp.mpr hΛ]
  have h_step_53387 : X + Λ ≤ 80 * (m : ℝ) ^ 2 * Λ := by
    rw [hX]; push_cast
    have h1 : 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * Λ := by
      have : 2 * (4 * (a : ℝ) + 1) ≤ 8 * m := by linarith
      calc 2 * (4 * (a : ℝ) + 1) * r ≤ 8 * m * r := by gcongr
        _ ≤ 8 * m * Λ := by gcongr
    have h2' : 70 * ((a : ℝ) + 1) ^ 2 * Λ ≤ 70 * (m : ℝ) ^ 2 * Λ := by
      have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
      have h_step_24673 : 0 ≤ Λ := by linarith
      nlinarith
    have h3 : 8 * (m : ℝ) * Λ + Λ ≤ 9 * (m : ℝ) ^ 2 * Λ := by
      have : 8 * (m : ℝ) + 1 ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have aux_sym_9176 : 0 ≤ C := by linarith
  have he1 : 1 ≤ Real.exp X := Real.one_le_exp h_step_54353
  calc C + Real.exp X * C ≤ 2 * Real.exp X * C := by nlinarith
    _ ≤ Real.exp Λ * Real.exp X * C := by gcongr
    _ = Real.exp (X + Λ) * C := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C := by gcongr

private theorem mvpoly_exp_le_of_number_field_lem_3 (hN : numberFieldExpAevalDef) (hS : numberFieldExpDef_5) {F : Type} [Field F]
    [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ Λ : ℝ} (hs : aux_decl_163 s ℓ Λ) :
    ∀ n a : ℕ, a + n = m → ∀ (Q : MvPolynomial (Fin r) ℤ) (C : ℝ), 1 ≤ C →
      AuxNs6423 a (aux_sym_6628 s Q) 0 → mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s Q) C →
      ∃ R, AuxNs6423 m (aux_sym_6628 s R) (aux_sym_6628 s Q) ∧
        AuxNs3545 ℓ (4 * m) R (n * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * C) := by
  obtain ⟨hΛ, hr⟩ := aux_le_lem_10575 hs
  have hD : 1 ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := Real.one_le_exp (by positivity)
  intro n
  induction n with
  | zero =>
    intro a ha Q C hC hQ _
    simp only [add_zero] at ha
    subst ha
    refine ⟨0, fun μ hμ => ?_, mvpoly_lem_164 _ (by simp)⟩
    rw [hQ μ hμ]
    simp [aux_sym_6628]
  | succ n ih =>
    intro a ha Q C hC hQ h_step_34479
    have ham : a + 1 ≤ m := by omega
    obtain ⟨P', h_step_54909, h_step_12138⟩ := hS F r a s ℓ Λ C hs hC Q hQ (of_number_field_mvpoly_lem_7 ham le_rfl h_step_34479)
    have h_step_31635 := (hN F r (4 * a + 1) 0 m s ℓ (Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C) 0
      hs.aux_sym_7599).1 P' h_step_12138
    have hQ' : mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s (Q - P')) (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C) := by
      rw [eq_of_mvpoly_lem_191]
      exact of_number_field_mvpoly_lem_7 le_rfl (aux_le_lem_7134 ham hr hΛ hC) (of_number_field_mvpoly_lem_12 h_step_34479 h_step_31635)
    have h_step_11981 : AuxNs6423 (a + 1) (aux_sym_6628 s (Q - P')) 0 := by
      intro μ hμ
      rw [eq_of_mvpoly_lem_191, coeff_sub, h_step_54909 μ hμ, sub_self]
      simp
    obtain ⟨R, h_step_45235, h_step_31068⟩ := ih (a + 1) (by omega) (Q - P') _
      (one_le_mul_of_one_le_of_one_le hD hC) h_step_11981 hQ'
    refine ⟨R + P', fun μ hμ => ?_, of_mvpoly_lem_448 h_step_31068 h_step_12138 le_rfl (by omega) ?_⟩
    · have hc : (aux_sym_6628 s R + aux_sym_6628 s P').coeff μ
          = (aux_sym_6628 s R).coeff μ + (aux_sym_6628 s P').coeff μ := by simp
      rw [eq_of_mvpoly_lem_80, hc, h_step_45235 μ hμ, eq_of_mvpoly_lem_191, coeff_sub, sub_add_cancel]
    · have hE : Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) := by
        have h_step_20952 : (a : ℝ) + 1 ≤ m := by exact_mod_cast ham
        have : ((a : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
        gcongr
        norm_num
      have h_step_30864 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ≤ Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) :=
        le_self_pow₀ hD (by omega)
      have aux_sym_9176 : 0 ≤ C := by linarith
      have h_step_20001 := mul_le_mul_of_nonneg_right (hE.trans h_step_30864) aux_sym_9176
      calc (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
            + Real.exp (70 * ((a : ℝ) + 1) ^ 2 * Λ) * C
          ≤ (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C
            + Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            have hp : (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ n
                * (Real.exp (80 * (m : ℝ) ^ 2 * Λ) * C)
                = (n : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by ring
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ (n + 1) * C := by
            push_cast; ring

private theorem aux_lem_19674 {m : ℕ} {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤
      Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_24673 : 0 ≤ Λ := by linarith
  have aux_sym_5406 : Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m = Real.exp (80 * (m : ℝ) ^ 3 * Λ) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h_step_38414 : (m : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp (m * Λ) := by
    have := Real.add_one_le_exp (m * Λ)
    nlinarith
  set Y := 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ with hY
  clear_value Y
  have hA : Real.exp (3 * m * Λ) ≤ Real.exp Y := by
    rw [hY]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 3]
  have hB : (m : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ) ≤ Real.exp Y := by
    rw [aux_sym_5406, hY, show 80 * (m : ℝ) ^ 3 * Λ + 11 * m * Λ
      = m * Λ + 80 * (m : ℝ) ^ 3 * Λ + 10 * m * Λ by ring, Real.exp_add, Real.exp_add]
    gcongr
  have hC : Y + m * Λ ≤ 200 * (m : ℝ) ^ 3 * Λ := by
    rw [hY]
    have : 12 * (m : ℝ) ≤ 120 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  calc Real.exp (3 * m * Λ) + m * Real.exp (80 * (m : ℝ) ^ 2 * Λ) ^ m * Real.exp (10 * m * Λ)
      ≤ 2 * Real.exp Y := by linarith
    _ ≤ Real.exp (m * Λ) * Real.exp Y := by gcongr
    _ = Real.exp (Y + m * Λ) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (200 * (m : ℝ) ^ 3 * Λ) := by gcongr

theorem aux_lem_30247 : auxDef_3606 := by
  intro hN hS h_step_44574 F _ _ r m s ℓ Λ B hs hB P hP
  obtain ⟨hΛ, -⟩ := aux_le_lem_10575 hs
  obtain ⟨P₀, h_step_25927, h_step_18830⟩ := h_step_44574 F r m s ℓ Λ B hs hB (aux_sym_6628 s P) hP
  have hQ : mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s (P - P₀)) (Real.exp (10 * m * Λ)) := by
    rw [eq_of_mvpoly_lem_191]; exact h_step_25927
  have h_step_42554 : 1 ≤ Real.exp (10 * m * Λ) := Real.one_le_exp (by positivity)
  obtain ⟨R, h_step_45235, h_step_31068⟩ := mvpoly_exp_le_of_number_field_lem_3 hN hS hs m 0 (zero_add m) (P - P₀) _ h_step_42554
    (fun μ hμ => absurd hμ (Nat.not_lt_zero _)) hQ
  refine ⟨P₀ + R, fun μ hμ => ?_, of_mvpoly_lem_448 h_step_18830 h_step_31068 (by omega) le_rfl ?_⟩
  · have hc : (aux_sym_6628 s P₀ + aux_sym_6628 s R).coeff μ
        = (aux_sym_6628 s P₀).coeff μ + (aux_sym_6628 s R).coeff μ := by simp
    rw [eq_of_mvpoly_lem_80, hc, h_step_45235 μ hμ, eq_of_mvpoly_lem_191, coeff_sub, add_sub_cancel]
  · linarith [aux_lem_19674 (m := m) hΛ]

theorem aux_lem_23093 : auxDef_3606 := aux_lem_30247

end aux_sym_5167.aux_sym_10058

end
