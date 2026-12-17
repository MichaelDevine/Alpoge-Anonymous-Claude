import Proofs.General.AuxLemmas649
import Proofs.Matrix.MatrixDetLinIndepEq2
import Proofs.MvPolynomial.MvpolyMatrixComplexEq2

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs376

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs662.MatrixDetNs21 aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3344.AuxNs662.MvpolyMatrixNs26

variable {N n : ℕ}

private def sumDef_90 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y : AuxStruct22 N) (c : Fin n → AuxStruct22 C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)), ∑ j, aux_decl_566 y (aux_decl_119 C.field y (c j)),
    aux_decl_156 (C.aux_sym_77 y c) / aux_sym_1914 y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma eq_of_complex_lem_929 (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (c : Fin n → AuxStruct22 C.R)
    {a : ℂ} (ha : a ≠ 0) :
    sumDef_90 C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = sumDef_90 C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have aux_sym_4336 := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have h_step_38784 := fun W : AuxStruct22 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := aux_lt_lem_788 hy.1
  simp only [sumDef_90, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [eq_of_complex_lem_683 C.toPair ha]; simpa using aux_sym_4336 (aux_decl_119 C.field y (c j))
  · rw [eq_of_complex_lem_683 C.toPair ha]; simpa using h_step_38784 (aux_decl_119 C.field y (c j))
  · rw [aux_eq_lem_11612 C.toPair ha, norm_eq_of_complex_lem_3 hG, aux_eq_lem_2454, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma aux_lem_27488 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) (c : Fin n → AuxStruct22 C.R) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ContinuousWithinAt (fun z => sumDef_90 C δ φ z c) C.aux_sym_8060 y := by
  obtain ⟨⟨H, h_step_3871, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [sumDef_90]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have aux_sym_7472 : ContinuousWithinAt (fun z => (H z, z)) C.aux_sym_8060 y := (h_step_3871 y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × AuxStruct22 N =>
        ∑ j, aux_sym_1413 (Matrix.of m.1) (aux_decl_119 C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        matrix_complex_lem_19.comp (continuous_fst.prodMk ((continuous_of_mvpoly_complex_lem_3 _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt aux_sym_7472).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : AuxStruct22 N × AuxStruct22 N => aux_decl_566 q.1 q.2) ∘
        fun z => (z, aux_decl_119 C.field z (c j))) y :=
      ContinuousAt.comp (continuous_lem_210 (V := aux_decl_119 C.field y (c j)) hy0)
        (continuous_id.prodMk (continuous_of_mvpoly_complex_lem_3 _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_lem_36.comp (continuous_lem_145 C.toPair c)).continuousAt).div
      (continuous_lem_26.pow _).continuousAt (pow_ne_zero _ (aux_lt_lem_788 hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma eventually_nhds_mem_lem_4 (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y₀ : AuxStruct22 N} {c₀ : Fin n → AuxStruct22 C.R} (h₀ : C.AuxNs146 y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (sumDef_90 C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.aux_sym_8060 → ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.aux_sym_8060 := h₀.1
  have hpos : 0 < aux_decl_156 (C.aux_sym_77 y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < aux_decl_156 (C.aux_sym_77 z c₀) :=
    ((continuous_lem_36.comp (continuous_lem_145 C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.aux_sym_8060] y₀, sumDef_90 C δ φ z c₀ ∈ O :=
    (aux_lem_27488 hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z aux_sym_10234 hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp aux_sym_10234⟩, hz2 hzC⟩

private lemma complex_norm_mem_lem_2 (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} {c : Fin n → AuxStruct22 C.R} (hc : C.AuxNs146 y c) (j : Fin n)
    (b : AuxStruct22 C.R) (g : Fin (n + 1) → ℂ) (hb : aux_decl_119 C.value y b = ∑ i, g i • C.aux_sym_77 y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.AuxNs146 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      aux_decl_156 (C.aux_sym_77 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * aux_decl_156 (C.aux_sym_77 y c)) ∧
      ∑ i, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.aux_sym_198 δ φ y (aux_decl_119 C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with h_step_4589
  set c' : Fin n → AuxStruct22 C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have h_step_45134 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have aux_sym_10077 : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [aux_sym_10077, Matrix.det_one] at h
    simpa [hM₁] using h
  have aux_sym_8200 : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have aux_sym_6395 : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, aux_sym_8200, h_step_45134]; ring
  have h_step_5008 : M.det ≠ 0 := by
    rw [aux_sym_6395]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have aux_sym_9871 : (fun a => ∑ b', M a b' • C.aux_sym_77 y c b') = C.aux_sym_77 y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.aux_sym_77]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, h_step_4589, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.aux_sym_77, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, eq_of_mvpoly_complex_lem_37]
      · have aux_sym_8036 : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne aux_sym_8036, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.aux_sym_77, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, eq_of_mvpoly_complex_lem_37]
  obtain ⟨hli, h_step_8739⟩ := det_lin_indep_eq_of_matrix_lem hG hc.2 M h_step_5008
  rw [aux_sym_9871] at hli h_step_8739
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [h_step_8739, aux_sym_6395]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have h_step_28212 : (fun i => C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c' i))) = Function.update
        (fun i => C.aux_sym_198 δ φ y (aux_decl_119 C.field y ((s : ℂ) • c i))) j
          (C.aux_sym_198 δ φ y (aux_decl_119 C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.aux_sym_198 δ φ y (aux_decl_119 C.field y v)) _ j _ i
    rw [show ∑ i, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c' i)) =
        ∑ i, (fun i => C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c' i))) i from rfl, h_step_28212,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [eq_of_mvpoly_complex_lem_37, aux_eq_lem_4425 hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma aux_lem_33114 (hG : sum_aux_7) (hP : auxDef_3803) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) (hn : 0 < n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060)
    (hyi : y ∉ C.aux_decl_300) : C.auxDef_2433 δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, h_step_15375⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → AuxStruct22 N := Fin.cons y fun j => aux_decl_119 C.field y (c j) with hB
  set e : Fin (n + 1) → AuxStruct22 C.R := Fin.cons ce c with he
  have heB : ∀ i, aux_decl_119 C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have aux_sym_398 : ∀ i, aux_decl_119 C.value y (e i) = C.aux_sym_77 y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.aux_sym_77] using h_step_15375
    · simp [he, Pair.aux_sym_77]
  have h_step_45328 : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, h_step_2441, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_step_45328
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := h_step_2441
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : AuxStruct22 C.R := ∑ i, g i • e i with h_step_48490
  have h_step_45429 : aux_decl_119 C.field y b = 0 := by
    rw [h_step_48490, sum_eq_of_mvpoly_complex_lem_2]
    simp only [eq_of_mvpoly_complex_lem_37, heB]
    exact h_step_2441
  have h_step_35271 : aux_decl_119 C.value y b = ∑ i, g i • C.aux_sym_77 y c i := by
    rw [h_step_48490, sum_eq_of_mvpoly_complex_lem_2]
    simp only [eq_of_mvpoly_complex_lem_37, aux_sym_398]
  have h0 : C.aux_sym_198 δ φ y 0 = 0 := by simpa using eq_zero_of_complex_lem_87 hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c i))
  set E := Real.exp (-φ y) * aux_sym_1914 y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have aux_sym_4074 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have h_step_8739 : 0 < aux_decl_156 (C.aux_sym_77 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * aux_decl_156 (C.aux_sym_77 y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) h_step_8739
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have aux_sym_4735 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have aux_sym_4050 : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos aux_sym_4735 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos aux_sym_4735 hX)
  obtain ⟨hbasis, h_step_51326, aux_sym_4336⟩ := complex_norm_mem_lem_2 hG hF hφ hc j b g h_step_35271 hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [aux_sym_4336, h_step_45429, h0, mul_zero, zero_add, aux_sym_4074]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [h_step_51326, aux_sym_4050, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma aux_lem_27735 (hG : sum_aux_7) (hP : auxDef_3803) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) (hn : 0 < n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060)
    {V : AuxStruct22 N} (hV : C.AuxNs410 y V) (hneg : C.aux_sym_198 δ φ y V < 0) : C.auxDef_2433 δ φ y := by
  by_cases hyi : y ∈ C.aux_decl_300
  swap
  · exact aux_lem_33114 hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, h_step_26873⟩ := C.fibre y hy
  obtain ⟨b, h_step_35645⟩ := h_step_26873.mpr hyi.2 V hV
  obtain ⟨a₀, a, h_step_41780, h_step_45429⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with h_step_45057
  have h_step_35271 : aux_decl_119 C.value y b = ∑ i, g i • C.aux_sym_77 y c i := by
    rw [h_step_41780, Fin.sum_univ_succ]
    simp [h_step_45057, Pair.aux_sym_77]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h_step_26124 : V = a₀ • y := by
      rw [← h_step_35645, h_step_45429]
      simp [h]
    rw [h_step_26124, eq_zero_of_complex_lem_87 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have h_step_9107 : g j.succ ≠ 0 := by simpa [h_step_45057] using hj
  set f := C.aux_sym_198 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c i))
  set E := Real.exp (-φ y) * aux_sym_1914 y ^ ((n + 1) * (C.k + 1))
  have h_step_8739 : 0 < aux_decl_156 (C.aux_sym_77 y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * aux_decl_156 (C.aux_sym_77 y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr h_step_9107
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) h_step_8739
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have aux_sym_4735 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_step_37854 : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_step_18664 : 0 < Q := div_pos aux_sym_4735 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have aux_sym_4050 : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, h_step_51326, aux_sym_4336⟩ := complex_norm_mem_lem_2 hG hF hφ hc j b g h_step_35271 h_step_9107 one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [aux_sym_4336, h_step_35645, aux_sym_4050, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_18664.le hneg.le
    have hK := le_abs_self K
    have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [h_step_51326]
    change E < t ^ 2 * P
    rw [aux_sym_4050, add_mul]
    have : 0 ≤ A * P := mul_nonneg h_step_37854 hP0.le
    have hE := le_abs_self E
    linarith

private lemma exp_iff_lem_5 {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {y : AuxStruct22 N}
    (hy : y ∈ C.aux_sym_8060) : C.auxDef_2433 δ φ y ↔ ∃ c, C.AuxNs146 y c ∧
      (sumDef_90 C δ φ y c).1 < n ∧ Real.exp (-(sumDef_90 C δ φ y c).2.2.2) < (sumDef_90 C δ φ y c).2.2.1 := by
  have hpos : 0 < aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) := pow_pos (aux_lt_lem_788 hy.1) _
  simp only [aux_sym_1527.auxDef_2433, sumDef_90, lt_div_iff₀ hpos]

private def expDef_64 (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma aux_lem_26955 (m η : ℝ) : IsOpen (expDef_64 m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma aux_le_lem_1176 (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → expDef_64 m η ⊆ expDef_64 m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exp_lt_lem_16 {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private lemma aux_mem_lem_1649 {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {y : AuxStruct22 N}
    (hy : y ∈ C.aux_sym_8060) (h : C.auxDef_2433 δ φ y) :
    ∃ η > 0, ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ expDef_64 n η := by
  obtain ⟨c, hc, h1, h2⟩ := (exp_iff_lem_5 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exp_lt_lem_16 (b := (sumDef_90 C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma eventually_nhds_mem_of_compact_lem_2 (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {S : Set (AuxStruct22 N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 → ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.aux_sym_8060 →
      ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', aux_sym_600, ht⟩
    have aux_sym_2099 : 0 < min η η' := lt_min hη aux_sym_600
    refine ⟨min η η', aux_sym_2099, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_step_32025
      obtain ⟨c, hc, h_step_29086⟩ := hy h_step_32025
      exact ⟨c, hc, hmono _ _ aux_sym_2099 (min_le_left _ _) h_step_29086⟩
    · filter_upwards [ht] with y hy h_step_32025
      obtain ⟨c, hc, h_step_29086⟩ := hy h_step_32025
      exact ⟨c, hc, hmono _ _ aux_sym_2099 (min_le_right _ _) h_step_29086⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, h_step_26703⟩ := h x hx
    have aux_sym_398 := eventually_nhds_mem_lem_4 hG hF hφ hc₀ ((hO η).mem_nhds h_step_26703)
    refine ⟨interior {y | y ∈ C.aux_sym_8060 → ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 aux_sym_398), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma aux_mem_lem_1022 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.aux_sym_8060, aux_sym_1914 y = 1 → ∃ η > 0, ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.aux_sym_8060, ∃ c, C.AuxNs146 y c ∧ sumDef_90 C δ φ y c ∈ O η := by
  obtain ⟨η, hη, aux_sym_398⟩ := eventually_nhds_mem_of_compact_lem_2 hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := aux_lt_lem_788 hy.1
  set r : ℝ := Real.sqrt (aux_sym_1914 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.aux_sym_8060 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : aux_sym_1914 (a • y) = 1 := by
    rw [aux_eq_lem_2454]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, h_step_29086⟩ := aux_sym_398.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h_step_17688 : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := of_complex_lem_917 hC ha' hc
    rwa [h_step_17688] at this
  · have := eq_of_complex_lem_929 hG hF hφ hay c ha' (δ := δ)
    rw [h_step_17688] at this
    rwa [this]

private lemma aux_exists_lem_206 (hG : sum_aux_7) (hC : complexDef_582) (hP : auxDef_3803) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.auxDef_8313 δ fun _ => a := by
  have h_step_1004 : auxDef_262 (fun _ : AuxStruct22 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, aux_sym_3246⟩ := aux_mem_lem_1022 hG hC hF (C := C) (δ := δ) h_step_1004
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have aux_sym_4074 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : aux_decl_119 C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.aux_sym_77 y c i := by
        simp [Pi.single_apply, Pair.aux_sym_77]
      obtain ⟨hc', h_step_8739, hsum⟩ := complex_norm_mem_lem_2 hG hF h_step_1004 hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' h_step_8739 hsum
      have hK : C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y (c i)))).symm
      have h_step_1697 : ∑ i, C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < aux_decl_156 (C.aux_sym_77 y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have h_step_51326 : 0 < aux_decl_156 (C.aux_sym_77 y fun i => (s : ℂ) • c i) := by
        rw [h_step_8739]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have h_step_28292 : 0 < (sumDef_90 C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos h_step_51326 (pow_pos (aux_lt_lem_788 hy.1) _)
      refine ⟨_, half_pos h_step_28292, _, hc', ?_, half_lt_self h_step_28292⟩
      show ∑ i, C.aux_sym_198 δ (fun _ => 0) y (aux_decl_119 C.field y ((s : ℂ) • c i)) < n
      rw [h_step_1697, aux_sym_4074]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := aux_sym_3246 y hy
  have aux_sym_4336 : ∀ V, C.aux_sym_198 δ (fun _ => -Real.log m) y V = C.aux_sym_198 δ (fun _ => 0) y V := by
    intro V; simp [aux_sym_1527.aux_sym_198, aux_sym_3547]
  refine (exp_iff_lem_5 hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [sumDef_90, aux_sym_4336] using hsum
  · simpa [sumDef_90, Real.exp_log hm] using hlt

private lemma eventually_nhds_lem_5 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (h : C.auxDef_8313 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.auxDef_8313 δ' φ := by
  obtain ⟨η, hη, aux_sym_3246⟩ := aux_mem_lem_1022 hG hC hF h.1 (aux_lem_26955 n) (aux_le_lem_1176 n)
    (fun y hy _ => aux_mem_lem_1649 hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' aux_sym_5513
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := aux_sym_3246 y hy
  have h_step_38784 : ∀ j, 0 ≤ aux_decl_566 y (aux_decl_119 C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (aux_decl_119 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.aux_sym_198 δ' φ y (aux_decl_119 C.field y (c j)) ≤
      C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) + η * aux_decl_566 y (aux_decl_119 C.field y (c j)) := by
    intro j
    set V := aux_decl_119 C.field y (c j)
    have e : C.aux_sym_198 δ' φ y V = C.aux_sym_198 δ φ y V + (δ' - δ) * (C.aux_sym_198 (δ + 1) φ y V - C.aux_sym_198 δ φ y V) := by
      simp only [aux_sym_1527.aux_sym_198]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.aux_sym_198 (δ + 1) φ y V - C.aux_sym_198 δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * aux_decl_566 y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_step_38784 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * aux_decl_566 y V) ≤ η * aux_decl_566 y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right aux_sym_5513.le (h_step_38784 j)
    linarith
  have hsum : ∑ j, C.aux_sym_198 δ' φ y (aux_decl_119 C.field y (c j)) ≤ ∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) +
      η * |∑ j, aux_decl_566 y (aux_decl_119 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_38784 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (exp_iff_lem_5 hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [sumDef_90]; linarith)) h2

private lemma of_complex_lem_648 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {a : ℂ} (ha : a ≠ 0)
    (h : C.auxDef_2433 δ φ y) : C.auxDef_2433 δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (exp_iff_lem_5 hy).1 h
  have hay : a • y ∈ C.aux_sym_8060 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := eq_of_complex_lem_929 hG hF hφ hy c ha (δ := δ)
  refine (exp_iff_lem_5 hay).2 ⟨_, of_complex_lem_917 hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma eventually_nhds_le_of_compact_lem (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {S : Set (AuxStruct22 N)} (hSC : S ⊆ C.aux_sym_8060) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.auxDef_2433 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.AuxNs410 y V → aux_sym_3547 ψ y V ≤ aux_sym_3547 φ y V + η * aux_decl_566 y V) → C.auxDef_2433 δ ψ y := by
  obtain ⟨η, hη, aux_sym_398⟩ := eventually_nhds_mem_of_compact_lem_2 hG hF hφ hS (aux_lem_26955 n)
    (aux_le_lem_1176 n) (fun y hy => aux_mem_lem_1649 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [aux_sym_398] with y hy h_step_32025 ψ hψ h_step_2902
  obtain ⟨c, hc, h1, h2⟩ := hy h_step_32025
  have h_step_38784 : ∀ j, 0 ≤ aux_decl_566 y (aux_decl_119 C.field y (c j)) := fun j =>
    ((hG N 0).2 y h_step_32025.1).2 (aux_decl_119 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.aux_sym_198 δ ψ y (aux_decl_119 C.field y (c j)) ≤
      C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) + η * aux_decl_566 y (aux_decl_119 C.field y (c j)) := by
    intro j
    have := h_step_2902 (aux_decl_119 C.field y (c j)) ((C.fibre y h_step_32025).1 (c j))
    simp only [aux_sym_1527.aux_sym_198]; linarith
  have hsum : ∑ j, C.aux_sym_198 δ ψ y (aux_decl_119 C.field y (c j)) ≤ ∑ j, C.aux_sym_198 δ φ y (aux_decl_119 C.field y (c j)) +
      η * |∑ j, aux_decl_566 y (aux_decl_119 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_38784 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) := pow_pos (aux_lt_lem_788 h_step_32025.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * aux_sym_1914 y ^ ((n + 1) * (C.k + 1)) < aux_decl_156 (C.aux_sym_77 y c) := by
    have := h2; simp only [sumDef_90] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem aux_lem_30539 : AuxNs662 := by
  intro hG hC hP hF N n C δ hn
  refine ⟨aux_exists_lem_206 hG hC hP hF δ hn, fun φ hφ => eventually_nhds_lem_5 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => of_complex_lem_648 hG hC hF hφ hy ha h,
      aux_lem_33114 hG hP hF hφ hn hy, fun V hV hneg => aux_lem_27735 hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => eventually_nhds_le_of_compact_lem hG hF hφ hSC hS h⟩

end aux_sym_5167.AuxNs5459.AuxNs376
