module
public import Proofs.MvPolynomial.MvpolyMatrixFinrank7
public import Proofs.MvPolynomial.MvpolyMatrixAlgHom2
public import Proofs.Matrix.MatrixAlgHomZmod
public import Proofs.IntermediateField.IntermediateFieldMatrixRingHomMem
import Proofs.Matrix.MatrixComplexNormEq2
import Proofs.Matrix.MatrixComplexFinsetNeZero
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

open Filter Topology

private theorem aeval_of_complex_lem_2 {σ : Type} (v : σ → aux_sym_765 g) (P : MvPolynomial σ ℂ) (x : aux_sym_1936 g) :
    (MvPolynomial.aeval v P).1 x = MvPolynomial.eval (fun i => (v i).1 x) P := by
  change AuxNs6910.aux_sym_42 x (MvPolynomial.aeval v P) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem prod_eq_of_finset_lem_6 {ι : Type} (s : Finset ι) (F : ι → aux_sym_765 g) (x : aux_sym_1936 g) :
    (∏ i ∈ s, F i).1 x = ∏ i ∈ s, (F i).1 x :=
  map_prod (AuxNs6910.aux_sym_42 x) F s

private theorem aux_lem_23099 {M : ℕ} (hM : 0 < M) {F : aux_sym_765 g}
    (hF : F ∈ subalgebraComplexDef_4 g M) : AuxNs3064 ⊤ M F := by
  unfold subalgebraComplexDef_4 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF => exact (aux_lem_32849 hM (aux_le_lem_7236 g M hF)).mono le_top
  | algebraMap r => exact alg_hom_complex_of_subfield_lem M (Subfield.mem_top r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

private theorem AuxNs3064.eq_of_subfield_complex_lem_2 {L : Subfield ℂ} {M : ℕ} (hM : M ≠ 0) {F : aux_sym_765 g}
    (hF : AuxNs3064 L M F) {x y : aux_sym_1936 g} (h0 : y.1 none = x.1 none)
    (hs : ∀ p, ∃ n : ℤ, y.1 (some p) = x.1 (some p) + n * (M : ℂ) ^ 2) : F.1 y = F.1 x := by
  obtain ⟨ι, d, m, a, -, -, -, hF⟩ := hF
  choose n hn using hs
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have ht : ∀ i, complexDef_264 M (d i) (m i) y.1 = complexDef_264 M (d i) (m i) x.1 := by
    intro i
    have hsum : ∑ p, (m i p : ℂ) * y.1 (some p) / (M : ℂ) ^ 2 =
        ∑ p, (m i p : ℂ) * x.1 (some p) / (M : ℂ) ^ 2 + ((∑ p, m i p * n p : ℤ) : ℂ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hn p]
      field_simp
    rw [complexDef_264, complexDef_264, h0, hsum, mul_add, exp_add,
      mul_comm (2 * (Real.pi : ℂ) * I) ((∑ p, m i p * n p : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := (hF y).1
  simp only [ht] at h1
  exact h1.unique (hF x).1

private theorem AuxStruct158.aux_eq_lem_8338 {M : ℕ} (Γ : AuxStruct158 g M) {F : aux_sym_765 g}
    (hF : F ∈ subalgebraComplexDef_4 g M) : ∃ G ∈ subalgebraComplexDef_4 g M, Γ.aux_decl_258 G = F := by
  unfold subalgebraComplexDef_4 at hF ⊢
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨S, hS, h_step_2522⟩ := finset_eq_lem_170 hF
    obtain ⟨G, hG, h_step_52251⟩ := h_step_2522 Γ
    exact ⟨G, Algebra.subset_adjoin (hS G hG), h_step_52251⟩
  | algebraMap r => exact ⟨algebraMap ℂ (aux_sym_765 g) r, Subalgebra.algebraMap_mem _ r, Γ.aux_decl_258.commutes r⟩
  | add F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' + G', add_mem hF' hG', map_add _ _ _⟩
  | mul F G _ _ hF hG =>
    obtain ⟨F', hF', rfl⟩ := hF
    obtain ⟨G', hG', rfl⟩ := hG
    exact ⟨F' * G', mul_mem hF' hG', map_mul _ _ _⟩

private theorem AuxStruct158.aux_eq_lem_7350 {M : ℕ} (hM : 0 < M) {Γ Γ' : AuxStruct158 g M}
    (h : Γ.zmodDef_276 = Γ'.zmodDef_276) {F : aux_sym_765 g} (hF : F ∈ subalgebraComplexDef_4 g M) :
    Γ.aux_decl_258 F = Γ'.aux_decl_258 F := by
  have hle : subalgebraComplexDef_4 g M ≤ Γ.aux_decl_258.equalizer Γ'.aux_decl_258 :=
    Algebra.adjoin_le fun G hG => (AlgHom.mem_equalizer _ _ _).2 (Γ.aux_eq_lem_2970 hM h hG)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hF)

private theorem norm_eq_lem_74 (M : ℕ) : ‖auxDef_11426 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [auxDef_11426, h, norm_exp_ofReal_mul_I]

private theorem norm_eq_lem_71 {M : ℕ} (Γ : AuxStruct158 g M) (x : aux_sym_1936 g) (a : aux_sym_10374 g M) :
    ‖(aux_sym_3115 M a).1 x‖ = ‖Γ.map x.1 none‖ * ‖matrixComplexDef_138 M (Γ.act (matrixDef_67 x.1)) (Γ.perm a)‖ := by
  have h := congrArg (fun H : aux_sym_765 g => H.1 x) (Γ.aux_eq_lem_5671 a)
  change (aux_sym_3115 M a).1 x = auxDef_11426 M ^ Γ.exponent a * (aux_sym_3115 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
    at h
  rw [h, aux_eq_lem_710, norm_mul, norm_mul, norm_pow, norm_eq_lem_74, one_pow, one_mul]
  change ‖Γ.map x.1 none‖ * ‖matrixComplexDef_138 M (matrixDef_67 (Γ.map x.1)) (Γ.perm a)‖ = _
  rw [Γ.fld_2967 x]

private theorem complex_eq_lem_261 {x y : optionDef_95 g → ℂ} (h : ∀ p, (y (some p)).im = (x (some p)).im) :
    (matrixDef_67 y).map Complex.im = (matrixDef_67 x).map Complex.im := by
  ext i j
  simp only [Matrix.map_apply, matrixDef_67, le_of_complex_lem_50]
  split_ifs <;> simp [h]

private theorem le_of_complex_lem_4 (v : optionDef_95 g → ℂ) (p : auxDef_8359 g) :
    |(v (some p)).im| ≤ |(matrixDef_67 v p.1.1 p.1.2).im| := by
  rw [matrixDef_67, le_of_complex_lem_50, dite_eq_left p.2]
  split_ifs with h
  · have hp : (⟨(p.1.2, p.1.1), h⟩ : auxDef_8359 g) = p :=
      Subtype.ext (Prod.ext (le_antisymm h p.2) (le_antisymm h p.2).symm)
    rw [hp, Complex.add_im, ← two_mul, abs_mul, abs_two]
    linarith [abs_nonneg (v (some p)).im]
  · simp

private theorem le_of_complex_lem_86 {c : ℝ} (hc : 0 < c) {v : optionDef_95 g → ℂ} (aux_sym_6589 : AuxNs1503 c (matrixDef_67 v))
    (p : auxDef_8359 g) : |(v (some p)).im| ≤ matrixComplexSumDef_3 (matrixDef_67 v) / c := by
  rw [le_div_iff₀ hc]
  calc |(v (some p)).im| * c ≤ |(matrixDef_67 v p.1.1 p.1.2).im| * c :=
        mul_le_mul_of_nonneg_right (le_of_complex_lem_4 v p) hc.le
    _ = c * |(matrixDef_67 v p.1.1 p.1.2).im| := mul_comm _ _
    _ ≤ (matrixDef_67 v p.1.1 p.1.1).im := aux_sym_6589.2.2.2 _ _
    _ ≤ matrixComplexSumDef_3 (matrixDef_67 v) := Finset.single_le_sum (f := fun j => (matrixDef_67 v j j).im)
        (fun j _ => hc.le.trans (aux_sym_6589.2.2.1 j)) (Finset.mem_univ _)

private def complexSumDef_15 (c : ℝ) : Set (optionDef_95 g → ℂ) :=
  {y | (∀ v : Fin g → ℝ, c * ∑ j, (matrixDef_67 y).map Complex.im j j * v j ^ 2 ≤
      v ⬝ᵥ (matrixDef_67 y).map Complex.im *ᵥ v) ∧ ∀ j, c ≤ (matrixDef_67 y).map Complex.im j j}

private theorem complex_continuous_lem_7 (i j : Fin g) :
    Continuous fun y : optionDef_95 g → ℂ => matrixDef_67 y i j := by
  simp only [matrixDef_67, matrixComplexSumDef_14, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem aux_lem_10783 (c : ℝ) : IsClosed (complexSumDef_15 (g := g) c) := by
  simp only [complexSumDef_15, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun v => isClosed_le ?_ ?_).inter
    (isClosed_iInter fun j => isClosed_le continuous_const ?_)
  · simp only [Matrix.map_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_im.comp (complex_continuous_lem_7 j j)).mul continuous_const)
  · have he : (fun y : optionDef_95 g → ℂ => v ⬝ᵥ (matrixDef_67 y).map Complex.im *ᵥ v) =
        fun y => ∑ p, (y (some p)).im * (2 * (v p.1.1 * v p.1.2)) :=
      funext fun y => complex_sum_eq_lem_79 _ v
    rw [he]
    fun_prop
  · exact Complex.continuous_im.comp (complex_continuous_lem_7 j j)

private theorem of_complex_lem_262 {c : ℝ} (hc : 0 < c) {y : optionDef_95 g → ℂ} (hy : y ∈ complexSumDef_15 c) :
    AuxNs1421 (matrixDef_67 y) := by
  refine (sum_iff_of_complex_lem _).2 fun v aux_sym_6589 => ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_6589
  have hpos : 0 < ∑ i, v i ^ 2 := lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hj))) (Finset.single_le_sum
    (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have h1 : c * ∑ i, v i ^ 2 ≤ ∑ i, (matrixDef_67 y).map Complex.im i i * v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hy.2 i) (sq_nonneg _)
  have h2 : 0 < v ⬝ᵥ (matrixDef_67 y).map Complex.im *ᵥ v :=
    (mul_pos hc (mul_pos hc hpos)).trans_le ((mul_le_mul_of_nonneg_left h1 hc.le).trans (hy.1 v))
  exact h2.trans_eq (complex_sum_eq_lem_79 _ v)

private def complexDef_613 (M : ℕ) (v : optionDef_95 g → ℂ) : optionDef_95 g → ℂ :=
  fun o => o.elim (v none) fun p => v (some p) - ((⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 : ℝ) : ℂ)

private theorem eq_of_complex_lem_591 (M : ℕ) (v : optionDef_95 g → ℂ) (p : auxDef_8359 g) :
    (complexDef_613 M v (some p)).im = (v (some p)).im := by
  simp only [complexDef_613, Option.elim_some, Complex.sub_im, Complex.ofReal_im, sub_zero]

private theorem complex_eq_lem_437 (M : ℕ) (v : optionDef_95 g → ℂ) (p : auxDef_8359 g) :
    ∃ n : ℤ, complexDef_613 M v (some p) = v (some p) + n * (M : ℂ) ^ 2 :=
  ⟨-⌊(v (some p)).re / (M : ℝ) ^ 2⌋, by simp only [complexDef_613, Option.elim_some]; push_cast; ring⟩

private theorem le_of_complex_lem_81 {M : ℕ} (hM : 0 < M) (v : optionDef_95 g → ℂ) (p : auxDef_8359 g) :
    |(complexDef_613 M v (some p)).re| ≤ (M : ℝ) ^ 2 := by
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le ((v (some p)).re / (M : ℝ) ^ 2)) hP.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((v (some p)).re / (M : ℝ) ^ 2)) hP
  have e : (v (some p)).re / (M : ℝ) ^ 2 * (M : ℝ) ^ 2 = (v (some p)).re := div_mul_cancel₀ _ hP.ne'
  have aux_sym_8919 : (complexDef_613 M v (some p)).re =
      (v (some p)).re - ⌊(v (some p)).re / (M : ℝ) ^ 2⌋ * (M : ℝ) ^ 2 := by
    simp only [complexDef_613, Option.elim_some, Complex.sub_re, Complex.ofReal_re]
  rw [aux_sym_8919, abs_le]
  constructor <;> nlinarith

private theorem mem_of_complex_lem_54 (M : ℕ) {v : optionDef_95 g → ℂ} (aux_sym_6589 : v ∈ aux_sym_1936 g) :
    complexDef_613 M v ∈ aux_sym_1936 g := by
  have hv' : AuxNs1421 (matrixDef_67 v) := aux_sym_6589
  change AuxNs1421 (matrixDef_67 (complexDef_613 M v))
  exact ⟨of_complex_lem_51 _, by rw [complex_eq_lem_261 (eq_of_complex_lem_591 M v)]; exact hv'.2⟩

private theorem eventually_filter_le_of_complex_lem_3 {e : ℕ → ℕ → ℂ} {u : ℕ → ℂ} {E : ℕ → ℂ} {d : ℕ}
    (hrel : ∀ n, ∑ j ∈ Finset.range (d + 1), e n j * u n ^ j = 0)
    (he : ∀ j, Tendsto (fun n => e n j) atTop (𝓝 (E j))) (hE : E 0 ≠ 0) {R : ℝ}
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ R) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L ≤ ‖u n‖ := by
  set R' := max R 0
  set K := ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j + 1
  have hR' : 0 ≤ R' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have h_step_4308 : 0 < ‖E 0‖ := norm_pos_iff.2 hE
  refine ⟨‖E 0‖ / 2 / K, by positivity, ?_⟩
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range d, ‖e n (j + 1)‖ ≤ ‖E (j + 1)‖ + 1 :=
    (eventually_all_finset _).2 fun j _ =>
      ((he (j + 1)).norm.eventually_lt_const (lt_add_one _)).mono fun n h => h.le
  have h0 : ∀ᶠ n in atTop, ‖E 0‖ / 2 < ‖e n 0‖ := (he 0).norm.eventually_const_lt (by linarith)
  filter_upwards [hu, hb, h0] with n h_step_51652 aux_sym_9715 h_step_41092
  have hsplit := hrel n
  rw [Finset.sum_range_succ', pow_zero, mul_one] at hsplit
  have heq : e n 0 = -(u n * ∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j) := by
    rw [Finset.mul_sum, eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ ≤ K := by
    calc _ ≤ ∑ j ∈ Finset.range d, ‖e n (j + 1)‖ * ‖u n‖ ^ j :=
          (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul, norm_pow]))
      _ ≤ ∑ j ∈ Finset.range d, (‖E (j + 1)‖ + 1) * R' ^ j :=
          Finset.sum_le_sum fun j hj => mul_le_mul (aux_sym_9715 j hj)
            (pow_le_pow_left₀ (norm_nonneg _) (h_step_51652.trans (le_max_left _ _)) j) (by positivity) (by positivity)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  rw [div_le_iff₀ hK0]
  calc ‖E 0‖ / 2 ≤ ‖e n 0‖ := h_step_41092.le
    _ = ‖u n‖ * ‖∑ j ∈ Finset.range d, e n (j + 1) * u n ^ j‖ := by rw [heq, norm_neg, norm_mul]
    _ ≤ ‖u n‖ * K := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)


theorem AuxNs5899.mvpoly_complex_ne_zero_lem_7 {M : ℕ} {c : ℝ} (hL : AuxNs805 g c M) :
    ∀ N : AuxNs5899 g M, ∃ δ₀ : MvPolynomial (optionDef_95 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : optionDef_95 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → aux_sym_1936 g,
        Filter.Tendsto (fun k i => (N.aux_sym_198 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : aux_sym_1936 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ subalgebraComplexDef_4 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  have hc := hL.aux_lem_7816
  have aux_sym_7333 := hL.aux_sym_233
  have h4 := hL.aux_sym_909
  have h_step_23599 : AuxNs4809 g M c := hL.aux_lem_20195 le_rfl
  have hdom := matrix_complex_le_lem_18 aux_sym_7333 hL.aux_lem_2385
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = 1 / 2 := ⟨_, rfl⟩
  have h_step_36896 : 0 < c₀ := by rw [hc₀]; norm_num
  have halg := AuxNs5899.complex_mem_lem_51 hL
  obtain ⟨aux_sym_9729, c', hc', aux_sym_6778⟩ := matrix_complex_le_lem_20 g hc
  intro N
  obtain ⟨t₀, ht₀⟩ := complex_nonempty_lem (g := g)
  obtain ⟨σ₀, h_step_36334, h_step_40494⟩ := ne_zero_of_matrix_complex_lem_2 aux_sym_7333 h4 ht₀
  obtain ⟨χ, hχ⟩ : ∃ χ : aux_sym_765 g, χ = ∏ s, aux_sym_3115 M (σ₀ s) := ⟨_, rfl⟩
  have h_step_30991 : χ ≠ 0 := by
    obtain ⟨x₁, hx₁, hκ⟩ := eq_of_matrix_complex_lem_290 ht₀ 1
    intro h0
    have h1 : χ.1 x₁ = matrixComplexProdDef_3 M (matrixComplexSumDef_14 t₀) σ₀ := by
      rw [hχ, prod_eq_of_finset_lem_6, matrixComplexProdDef_3]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [aux_eq_lem_710, hκ, hx₁, one_mul]
    rw [h0] at h1
    exact h_step_40494 h1.symm
  have h_step_24300 : χ ∈ subalgebraComplexDef_4 g M :=
    hχ ▸ prod_mem fun s _ => Algebra.subset_adjoin (aux_sym_4061 M (σ₀ s))
  obtain ⟨q, aux_sym_2439, hq⟩ := (halg N χ h_step_24300).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h_step_30991)
  have hP : ∀ j, ∃ P : MvPolynomial (optionDef_95 g) ℂ, MvPolynomial.aeval N.aux_sym_198 P = (q.coeff j : aux_sym_765 g) := by
    intro j
    exact (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval ℂ N.aux_sym_198).le (q.coeff j).2)
  choose P hP using hP
  refine ⟨P 0, fun h0 => aux_sym_2439 (Subtype.ext ?_), fun w₀ hw₀ x hx => ?_⟩
  · rw [← hP 0, h0, map_zero]
    rfl
  have hrel : ∀ n, ∑ j ∈ Finset.range (q.natDegree + 1),
      MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 (x n)) (P j) * χ.1 (x n) ^ j = 0 := by
    intro n
    have h1 : AuxNs6910.aux_sym_42 (x n) (Polynomial.aeval χ q) = 0 := by rw [hq, map_zero]
    rw [Polynomial.aeval_eq_sum_range, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, ← hP j]
    change _ = (MvPolynomial.aeval N.aux_sym_198 (P j)).1 (x n) * χ.1 (x n) ^ j
    rw [aeval_of_complex_lem_2]
  have he : ∀ j, Tendsto (fun n => MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 (x n)) (P j)) atTop
      (𝓝 (MvPolynomial.eval w₀ (P j))) := fun j => ((MvPolynomial.continuous_eval (P j)).tendsto w₀).comp hx
  obtain ⟨h_step_4994, h_step_23550⟩ := N.norm_le_lem_179
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max h_step_4994 0 * (‖w₀‖ + 1) := ⟨_, rfl⟩
  have h_step_37854 : 0 ≤ A := hA ▸ mul_nonneg (le_max_right _ _) (by positivity)
  have hθ : ∀ᶠ n in atTop, ‖fun a => (aux_sym_3115 M a).1 (x n)‖ ≤ A :=
    (hx.norm.eventually_lt_const (lt_add_one _)).mono fun n hn => hA ▸
      (h_step_23550 (x n)).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hn.le (le_max_right _ _)))
  have h_step_3596 : ∀ y : aux_sym_1936 g,
      ‖χ.1 y‖ ≤ ‖fun a => (aux_sym_3115 M a).1 y‖ ^ Fintype.card (aux_sym_10374 g 2) := by
    intro y
    rw [hχ, prod_eq_of_finset_lem_6, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ =>
      norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 y) (σ₀ s)
  obtain ⟨L, hL, h_step_25519⟩ := eventually_filter_le_of_complex_lem_3 (e := fun n j => MvPolynomial.eval (fun i => (N.aux_sym_198 i).1 (x n)) (P j))
    (u := fun n => χ.1 (x n)) (E := fun j => MvPolynomial.eval w₀ (P j)) hrel he hw₀
    (hθ.mono fun n hn => (h_step_3596 (x n)).trans (pow_le_pow_left₀ (norm_nonneg _) hn _))
  choose h_step_19213 h_step_50946 using fun n => h_step_23599 _ (x n).2
  have hSn : ∀ n, AuxNs1503 c (matrixDef_67 ((h_step_19213 n).map (x n).1)) := fun n => by
    rw [(h_step_19213 n).fld_2967 (x n)]
    exact h_step_50946 n
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (A / c₀) ^ Fintype.card (aux_sym_10374 g 2) * aux_sym_9729 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ, T₀ = -Real.log (L / K) / c' := ⟨_, rfl⟩
  have h_step_52168 : ∀ n, ‖fun a => (aux_sym_3115 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      ‖(h_step_19213 n).map (x n).1 none‖ ≤ A / c₀ ∧ matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1)) ≤ T₀ := by
    intro n hAn h_step_25519
    obtain ⟨a, ha⟩ := hdom _ (hSn n)
    rw [← hc₀] at ha
    have hκ : ‖(h_step_19213 n).map (x n).1 none‖ ≤ A / c₀ := by
      rw [le_div_iff₀ h_step_36896]
      have h1 := norm_eq_lem_71 (h_step_19213 n) (x n) ((h_step_19213 n).perm.symm a)
      rw [Equiv.apply_symm_apply, ← (h_step_19213 n).fld_2967 (x n)] at h1
      calc ‖(h_step_19213 n).map (x n).1 none‖ * c₀ ≤
            ‖(h_step_19213 n).map (x n).1 none‖ * ‖matrixComplexDef_138 M (matrixDef_67 ((h_step_19213 n).map (x n).1)) a‖ :=
            mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ = ‖(aux_sym_3115 M ((h_step_19213 n).perm.symm a)).1 (x n)‖ := h1.symm
        _ ≤ ‖fun a => (aux_sym_3115 M a).1 (x n)‖ := norm_le_pi_norm (fun a => (aux_sym_3115 M a).1 (x n)) _
        _ ≤ A := hAn
    refine ⟨hκ, ?_⟩
    obtain ⟨σ', hσ'⟩ : ∃ σ' : aux_sym_10374 g 2 → aux_sym_10374 g M,
        σ' = fun s => (h_step_19213 n).perm (σ₀ ((h_step_19213 n).fld_424.symm s)) := ⟨_, rfl⟩
    have h_step_47359 : AuxNs5505 σ' := fun s => by
      have h1 := (h_step_19213 n).fld_809 _ _ (h_step_36334 ((h_step_19213 n).fld_424.symm s))
      rw [Equiv.apply_symm_apply] at h1
      rw [hσ']
      exact h1
    have h_step_43629 : ‖χ.1 (x n)‖ = ‖(h_step_19213 n).map (x n).1 none‖ ^ Fintype.card (aux_sym_10374 g 2) *
        ‖matrixComplexProdDef_3 M (matrixDef_67 ((h_step_19213 n).map (x n).1)) σ'‖ := by
      rw [hχ, prod_eq_of_finset_lem_6, norm_prod, matrixComplexProdDef_3, norm_prod, (h_step_19213 n).fld_2967 (x n), hσ']
      simp only [norm_eq_lem_71 (h_step_19213 n) (x n)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      exact (Equiv.prod_comp (h_step_19213 n).fld_424.symm fun s =>
        ‖matrixComplexDef_138 M ((h_step_19213 n).act (matrixDef_67 (x n).1)) ((h_step_19213 n).perm (σ₀ s))‖).symm
    have hLK : L ≤ K * Real.exp (-c' * matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1))) := by
      calc L ≤ ‖χ.1 (x n)‖ := h_step_25519
        _ = _ := h_step_43629
        _ ≤ (A / c₀) ^ Fintype.card (aux_sym_10374 g 2) *
              (aux_sym_9729 * Real.exp (-c' * matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1)))) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hκ _) (aux_sym_6778 M aux_sym_7333 h4 _ (hSn n) σ' h_step_47359) (norm_nonneg _)
              (pow_nonneg (div_nonneg h_step_37854 h_step_36896.le) _)
        _ = _ := by rw [hK, mul_assoc]
    have hK0 : 0 < K := by
      by_contra hK0
      replace hK0 := not_lt.1 hK0
      nlinarith [Real.exp_pos (-c' * matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1)))]
    have aux_sym_5417 : Real.log (L / K) ≤ -c' * matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1)) := by
      rw [Real.log_le_iff_le_exp (div_pos hL hK0), div_le_iff₀ hK0, mul_comm]
      exact hLK
    rw [hT₀, le_div_iff₀ hc']
    calc matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1)) * c' =
          -(-c' * matrixComplexSumDef_3 (matrixDef_67 ((h_step_19213 n).map (x n).1))) := by ring
      _ ≤ -Real.log (L / K) := neg_le_neg aux_sym_5417
  obtain ⟨y, hy⟩ : ∃ y : ℕ → optionDef_95 g → ℂ, ∀ n, y n = complexDef_613 M ((h_step_19213 n).map (x n).1) :=
    ⟨_, fun _ => rfl⟩
  have h_step_24888 : ∀ n, y n ∈ aux_sym_1936 g := fun n => by
    rw [hy n]
    exact mem_of_complex_lem_54 M ((h_step_19213 n).mapsTo (x n).2)
  obtain ⟨aux_sym_644, h_step_27543⟩ : ∃ aux_sym_644 : ℝ, aux_sym_644 = A / c₀ + (M : ℝ) ^ 2 + |T₀| / c := ⟨_, rfl⟩
  have h_step_30459 : 0 ≤ A / c₀ := div_nonneg h_step_37854 h_step_36896.le
  have h_step_13241 : 0 ≤ |T₀| / c := div_nonneg (abs_nonneg _) hc.le
  have hyb : ∀ n, ‖fun a => (aux_sym_3115 M a).1 (x n)‖ ≤ A → L ≤ ‖χ.1 (x n)‖ →
      y n ∈ Metric.closedBall 0 aux_sym_644 := by
    intro n hAn h_step_25519
    obtain ⟨hκ, hT⟩ := h_step_52168 n hAn h_step_25519
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by rw [h_step_27543]; positivity)]
    intro o
    cases o with
    | none =>
      rw [hy n]
      calc ‖complexDef_613 M ((h_step_19213 n).map (x n).1) none‖ = ‖(h_step_19213 n).map (x n).1 none‖ := rfl
        _ ≤ A / c₀ := hκ
        _ ≤ aux_sym_644 := by
          rw [h_step_27543, add_assoc]
          exact le_add_of_nonneg_right (by positivity)
    | some p =>
      rw [hy n]
      calc ‖complexDef_613 M ((h_step_19213 n).map (x n).1) (some p)‖ ≤
            |(complexDef_613 M ((h_step_19213 n).map (x n).1) (some p)).re| +
              |(complexDef_613 M ((h_step_19213 n).map (x n).1) (some p)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ (M : ℝ) ^ 2 + |T₀| / c := by
          refine add_le_add (le_of_complex_lem_81 aux_sym_7333 _ p) ?_
          rw [eq_of_complex_lem_591]
          exact (le_of_complex_lem_86 hc (hSn n) p).trans
            (div_le_div_of_nonneg_right (hT.trans (le_abs_self _)) hc.le)
        _ ≤ aux_sym_644 := by
          rw [h_step_27543, add_assoc]
          exact le_add_of_nonneg_left h_step_30459
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨key, h_step_2030⟩ := Finite.exists_infinite_fiber fun n => (h_step_19213 n).zmodDef_276
  have hinf : {n | (h_step_19213 n).zmodDef_276 = key}.Infinite := Set.infinite_coe_iff.1 h_step_2030
  obtain ⟨φ₁, hφ₁, h_step_34894⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hinf)
  have h_step_44515 : ∀ k, (h_step_19213 (φ₁ k)).zmodDef_276 = (h_step_19213 (φ₁ 0)).zmodDef_276 := fun k => (h_step_34894 k).trans (h_step_34894 0).symm
  have aux_sym_398 : ∀ᶠ n in atTop, y n ∈ Metric.closedBall 0 aux_sym_644 := (hθ.and h_step_25519).mono fun n hn => hyb n hn.1 hn.2
  obtain ⟨y₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded (x := fun k => y (φ₁ k))
    Metric.isBounded_closedBall (hφ₁.tendsto_atTop.eventually aux_sym_398).frequently
  have hyS : ∀ n, y n ∈ complexSumDef_15 c := by
    intro n
    have hS := hSn n
    have aux_sym_6739 : (matrixDef_67 (y n)).map Complex.im = (matrixDef_67 ((h_step_19213 n).map (x n).1)).map Complex.im :=
      complex_eq_lem_261 fun p => by rw [hy n, eq_of_complex_lem_591]
    refine ⟨fun v => ?_, fun j => ?_⟩ <;> rw [aux_sym_6739]
    · exact hS.2.1 v
    · exact hS.2.2.1 j
  have hy₀ : y₀ ∈ aux_sym_1936 g := of_complex_lem_262 hc
    ((aux_lem_10783 c).mem_of_tendsto hlim (Eventually.of_forall fun k => hyS _))
  obtain ⟨x₀, hx₀, aux_sym_5060⟩ := (h_step_19213 (φ₁ 0)).surjOn hy₀
  refine ⟨⟨x₀, hx₀⟩, φ₁ ∘ ψ, hφ₁.comp hψ, fun F hF => ?_⟩
  obtain ⟨F', h_step_19318, hF'⟩ := (h_step_19213 (φ₁ 0)).aux_eq_lem_8338 hF
  have h_step_5791 := aux_lem_23099 aux_sym_7333 h_step_19318
  have aux_sym_1515 : ∀ k, F.1 (x ((φ₁ ∘ ψ) k)) = F'.1 ⟨y (φ₁ (ψ k)), h_step_24888 _⟩ := by
    intro k
    rw [← hF', AuxStruct158.aux_eq_lem_7350 aux_sym_7333 (h_step_44515 (ψ k)).symm h_step_19318]
    change F'.1 ⟨(h_step_19213 (φ₁ (ψ k))).map (x (φ₁ (ψ k))).1, (h_step_19213 (φ₁ (ψ k))).mapsTo (x (φ₁ (ψ k))).2⟩ = _
    refine (h_step_5791.eq_of_subfield_complex_lem_2 aux_sym_7333.ne' ?_ fun p => ?_).symm
    · change y (φ₁ (ψ k)) none = _
      rw [hy]
      rfl
    · change ∃ n : ℤ, y (φ₁ (ψ k)) (some p) = _
      rw [hy]
      exact complex_eq_lem_437 M _ p
  have h_step_6743 : F.1 ⟨x₀, hx₀⟩ = F'.1 ⟨y₀, hy₀⟩ := by
    rw [← hF']
    change F'.1 ⟨(h_step_19213 (φ₁ 0)).map x₀, (h_step_19213 (φ₁ 0)).mapsTo hx₀⟩ = _
    exact congrArg F'.1 (Subtype.ext aux_sym_5060)
  rw [h_step_6743]
  refine (tendsto_congr aux_sym_1515).2 ?_
  exact ((AuxNs6910.continuous_lem_6 F').tendsto _).comp
    ((tendsto_subtype_rng (f := fun k => (⟨y (φ₁ (ψ k)), h_step_24888 _⟩ : aux_sym_1936 g)) (x := ⟨y₀, hy₀⟩)).2 hlim)


theorem AuxNs5899.aux_lem_17547 (h : auxDef_358) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ N : AuxNs5899 g M, ∃ δ₀ : MvPolynomial (optionDef_95 g) ℂ, δ₀ ≠ 0 ∧
      ∀ w₀ : optionDef_95 g → ℂ, MvPolynomial.eval w₀ δ₀ ≠ 0 → ∀ x : ℕ → aux_sym_1936 g,
        Filter.Tendsto (fun k i => (N.aux_sym_198 i).1 (x k)) Filter.atTop (nhds w₀) →
        ∃ (x₀ : aux_sym_1936 g) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ F ∈ subalgebraComplexDef_4 g M,
          Filter.Tendsto (fun k => F.1 (x (φ k))) Filter.atTop (nhds (F.1 x₀)) := by
  obtain ⟨c, M₀, h_step_7816⟩ := aux_le_lem_2818 h g
  exact ⟨M₀, fun M hM aux_sym_7333 h4 =>
    AuxNs5899.mvpoly_complex_ne_zero_lem_7 (h_step_7816 M hM aux_sym_7333 h4)⟩

end aux_sym_5167.aux_sym_6953
