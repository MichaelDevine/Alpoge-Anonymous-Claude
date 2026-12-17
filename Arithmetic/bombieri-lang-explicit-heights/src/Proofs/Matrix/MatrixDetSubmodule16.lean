import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixDetLinIndepEq2

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs662.MatrixDetNs21

variable {N n : ℕ}

private def sumDef_104 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y : AuxStruct22 N) (V : Fin n → AuxStruct22 N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.aux_sym_198 δ φ y (V j), ∑ j, aux_decl_566 y (V j),
    aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N) / aux_sym_1914 y ^ (n + 1), φ y)

private lemma of_complex_lem_304 (hG : sum_aux_7) (hC : complexDef_582) {C : Cone N n} {y : AuxStruct22 N}
    {V : Fin n → AuxStruct22 N} {c : ℂ} (hc : c ≠ 0) (h : C.AuxNs564 y (Fin.cons y V)) :
    C.AuxNs564 (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have aux_sym_9897 := ((hC N n C).2.2 y hy).1 c hc
  rw [eq_of_complex_lem_3]
  refine ⟨aux_sym_9897.1, fun a => ?_, ?_⟩
  · intro j
    have := aux_sym_9897.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → AuxStruct22 N))).2.1
    rw [← hg', norm_eq_of_complex_lem_3 hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma eq_of_complex_lem_608 (hG : sum_aux_7) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (V : Fin n → AuxStruct22 N)
    {c : ℂ} (hc : c ≠ 0) : sumDef_104 C δ φ (c • y) (c • V) = sumDef_104 C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have aux_sym_4336 := ((hb y hy).2 · |>.2.2 c 0 hc)
  have h_step_38784 := fun W : AuxStruct22 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := aux_lt_lem_788 hy.1
  simp only [sumDef_104, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using aux_sym_4336 (V j)
  · simpa using h_step_38784 (V j)
  · rw [eq_of_complex_lem_3, norm_eq_of_complex_lem_3 hG, aux_eq_lem_2454]
    field_simp
    ring

private lemma aux_mem_lem_854 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {p : AuxStruct22 N × (Fin n → AuxStruct22 N)} (hp : p.1 ∈ C.aux_sym_8060) :
    ContinuousWithinAt (fun q : AuxStruct22 N × (Fin n → AuxStruct22 N) => sumDef_104 C δ φ q.1 q.2)
      {q | q.1 ∈ C.aux_sym_8060} p := by
  obtain ⟨⟨H, h_step_3871, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [sumDef_104]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have aux_sym_7472 : ContinuousWithinAt (fun q : AuxStruct22 N × (Fin n → AuxStruct22 N) => (H q.1, q.2))
        {q | q.1 ∈ C.aux_sym_8060} p :=
      ((h_step_3871 p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → AuxStruct22 N) =>
        ∑ j, aux_sym_1413 (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        matrix_complex_lem_19.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt aux_sym_7472).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have h_step_16059 : ContinuousAt (fun q : AuxStruct22 N × (Fin n → AuxStruct22 N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : AuxStruct22 N × AuxStruct22 N => aux_decl_566 q.1 q.2) ∘
        fun q : AuxStruct22 N × (Fin n → AuxStruct22 N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (continuous_lem_210 (V := p.2 j) hy) h_step_16059
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : AuxStruct22 N × (Fin n → AuxStruct22 N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → AuxStruct22 N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((continuous_lem_36.comp hcons).continuousAt).div
      ((continuous_lem_26.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (aux_lt_lem_788 hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma eventually_nhds_mem_lem_2 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y₀ : AuxStruct22 N}
    {V₀ : Fin n → AuxStruct22 N} (h₀ : C.AuxNs564 y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (sumDef_104 C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.aux_sym_8060 → ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.aux_sym_8060 := h₀.1
  obtain ⟨-, -, h_step_5525⟩ := hC N n C.toCone
  obtain ⟨-, -, -, h_step_206, hcover⟩ := h_step_5525 y₀ hy₀
  obtain ⟨χ, hχ, h_step_31635, hfr⟩ := h_step_206 V₀ h₀
  obtain ⟨h_step_30991, h_step_41444⟩ := Fin.cons_injective2 h_step_31635
  set g : AuxStruct22 n → AuxStruct22 N × (Fin n → AuxStruct22 N) := fun t => (χ t, fun j => fderiv ℂ χ t (aux_decl_1015 j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, h_step_30991, Prod.mk.injEq, true_and]
    exact h_step_41444
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have h_step_41195 : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.aux_sym_8060}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), sumDef_104 C δ φ (g t).1 (g t).2 ∈ O :=
    ((aux_mem_lem_854 hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp h_step_41195) hO
  have hW : {t | C.AuxNs564 (χ t) (complexDerivDef_41 χ t) ∧ sumDef_104 C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ h_step_30991 hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, h_step_38711⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (aux_decl_1015 j), of_complex_lem_304 hG hC hc htF, ?_⟩
  rw [eq_of_complex_lem_608 hG hF hφ htF.1 _ hc]
  exact h_step_38711

private lemma norm_eq_of_complex_lem_19 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (c : ℂ) (V : AuxStruct22 N) :
    C.aux_sym_198 δ φ y (c • V) = ‖c‖ ^ 2 * C.aux_sym_198 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [aux_sym_1413, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma eq_zero_of_complex_lem_84 (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (a : ℂ) : C.aux_sym_198 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := norm_eq_of_complex_lem_19 hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma sum_lt_lem_31 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} {δ : ℝ} (hn : 0 < n) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ ∑ j, C.aux_sym_198 δ (fun _ => 0) y (V j) < n := by
  have hφ : auxDef_262 (fun _ : AuxStruct22 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, h_step_47763⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.aux_sym_198 δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have aux_sym_4050 : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have h_step_12154 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have aux_sym_6395 : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, h_step_12154.ne']
  obtain ⟨hli, -⟩ := det_lin_indep_eq_of_matrix_lem hG h_step_47763.2.2 _ aux_sym_6395
  have aux_sym_9871 : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → AuxStruct22 N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → AuxStruct22 N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, aux_sym_9871 ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using h_step_47763.2.1 0
    · simpa using of_complex_lem_67 (h_step_47763.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.aux_sym_198 δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_eq_of_complex_lem_19 hF hφ hy]
      simp [Complex.norm_real, abs_of_pos h_step_12154]
    rw [hsum, aux_sym_4050]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma aux_lem_27735 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {V : AuxStruct22 N}
    (hV : C.AuxNs410 y V) (hneg : C.aux_sym_198 δ φ y V < 0) : C.auxDef_2433 δ φ y := by
  have h_step_5525 := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, h_step_47763⟩ := h_step_5525.2.1
  set B : Fin (n + 1) → AuxStruct22 N := Fin.cons y V₀ with h_step_18648
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h_step_5525.2.2.1 B h_step_47763 V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, eq_zero_of_complex_lem_84 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.aux_sym_198 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.aux_sym_198 δ φ y (V₀ i)
  set E := Real.exp (-φ y) * aux_sym_1914 y ^ (n + 1)
  have hg : 0 < aux_decl_156 B := ((hG N (n + 1)).1 B).2.1.mpr h_step_47763.2.2
  set P := ‖a k‖ ^ 2 * aux_decl_156 B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_step_37854 : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_step_17208 : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg h_step_37854 h_step_17208
  have aux_sym_9274 : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_step_17208 hneg.le
    have hK := le_abs_self K
    have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg h_step_37854 hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have aux_sym_4050 : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → AuxStruct22 N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have aux_sym_6395 : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have aux_sym_9871 : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → AuxStruct22 N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → AuxStruct22 N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have h_step_12154 : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have h_step_5008 : M.det ≠ 0 := by rw [aux_sym_6395]; exact mul_ne_zero (by exact_mod_cast h_step_12154.ne') hj
  obtain ⟨hli, h_step_8739⟩ := det_lin_indep_eq_of_matrix_lem hG h_step_47763.2.2 M h_step_5008
  rw [aux_sym_9871] at hli h_step_8739
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using h_step_47763.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using of_complex_lem_67 hV (t : ℂ)
      · simpa [W, h, B] using h_step_47763.2.1 i'.succ
  · have h_step_28212 : (fun i => C.aux_sym_198 δ φ y (W i)) =
        Function.update (fun i => C.aux_sym_198 δ φ y (V₀ i)) j (C.aux_sym_198 δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.aux_sym_198 δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.aux_sym_198 δ φ y (W i) = C.aux_sym_198 δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.aux_sym_198 δ φ y (W i) = ∑ i, (fun i => C.aux_sym_198 δ φ y (W i)) i from rfl, h_step_28212,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, norm_eq_of_complex_lem_19 hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_12154, aux_sym_4050]
    linarith
  · rw [h_step_8739, aux_sym_6395, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_step_12154, aux_sym_4050,
      mul_assoc]
    exact hsP


private lemma exp_iff_lem_11 {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {y : AuxStruct22 N}
    (hy : y ∈ C.aux_sym_8060) : C.auxDef_2433 δ φ y ↔ ∃ V, C.AuxNs564 y (Fin.cons y V) ∧
      (sumDef_104 C δ φ y V).1 < n ∧ Real.exp (-(sumDef_104 C δ φ y V).2.2.2) < (sumDef_104 C δ φ y V).2.2.1 := by
  have hpos : 0 < aux_sym_1914 y ^ (n + 1) := pow_pos (aux_lt_lem_788 hy.1) _
  simp only [aux_sym_1527.auxDef_2433, sumDef_104, lt_div_iff₀ hpos]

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

private lemma aux_mem_lem_1649 {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} {y : AuxStruct22 N}
    (hy : y ∈ C.aux_sym_8060) (h : C.auxDef_2433 δ φ y) :
    ∃ η > 0, ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ expDef_64 n η := by
  obtain ⟨V, hV, h1, h2⟩ := (exp_iff_lem_11 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exp_lt_lem_16 (b := (sumDef_104 C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma eventually_nhds_mem_of_compact_lem_2 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {S : Set (AuxStruct22 N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 →
      ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.aux_sym_8060 →
      ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', aux_sym_600, ht⟩
    have aux_sym_2099 : 0 < min η η' := lt_min hη aux_sym_600
    refine ⟨min η η', aux_sym_2099, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_step_32025
      obtain ⟨V, hV, h_step_34579⟩ := hy h_step_32025
      exact ⟨V, hV, hmono _ _ aux_sym_2099 (min_le_left _ _) h_step_34579⟩
    · filter_upwards [ht] with y hy h_step_32025
      obtain ⟨V, hV, h_step_34579⟩ := hy h_step_32025
      exact ⟨V, hV, hmono _ _ aux_sym_2099 (min_le_right _ _) h_step_34579⟩
  · intro x hx
    obtain ⟨η, hη, V₀, h_step_47763, h_step_26703⟩ := h x hx
    have aux_sym_398 := eventually_nhds_mem_lem_2 hG hC hF hφ h_step_47763 ((hO η).mem_nhds h_step_26703)
    refine ⟨interior {y | y ∈ C.aux_sym_8060 → ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 aux_sym_398), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma aux_mem_lem_1022 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.aux_sym_8060, aux_sym_1914 y = 1 → ∃ η > 0, ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.aux_sym_8060, ∃ V, C.AuxNs564 y (Fin.cons y V) ∧ sumDef_104 C δ φ y V ∈ O η := by
  obtain ⟨η, hη, aux_sym_398⟩ := eventually_nhds_mem_of_compact_lem_2 hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := aux_lt_lem_788 hy.1
  set r : ℝ := Real.sqrt (aux_sym_1914 y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_step_52055 : c • y ∈ C.aux_sym_8060 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : aux_sym_1914 (c • y) = 1 := by
    rw [aux_eq_lem_2454]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, h_step_34579⟩ := aux_sym_398.self_of_nhdsSet (c • y) ⟨h_step_52055, hnorm⟩ h_step_52055
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have h_step_17688 : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := of_complex_lem_304 hG hC hc' hV
    rwa [h_step_17688] at this
  · have := eq_of_complex_lem_608 hG hF hφ h_step_52055 V hc' (δ := δ)
    rw [h_step_17688] at this
    rwa [this]

private lemma aux_lem_33045 (C : aux_sym_1527 N n) (δ a : ℝ) (y V : AuxStruct22 N) :
    C.aux_sym_198 δ (fun _ => a) y V = C.aux_sym_198 δ (fun _ => 0) y V := by
  simp [aux_sym_1527.aux_sym_198, aux_sym_3547]

private lemma aux_lem_22760 (a : ℝ) : auxDef_262 (fun _ : AuxStruct22 N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma aux_exists_lem_206 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.auxDef_8313 δ fun _ => a := by
  obtain ⟨m, hm, aux_sym_3246⟩ := aux_mem_lem_1022 hG hC hF (C := C) (δ := δ) (aux_lem_22760 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := sum_lt_lem_31 hG hC hF (δ := δ) hn hy
      have h_step_8739 : 0 < aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have h_step_28292 : 0 < (sumDef_104 C δ (fun _ => 0) y V).2.2.1 :=
        div_pos h_step_8739 (pow_pos (aux_lt_lem_788 hy.1) _)
      exact ⟨_, half_pos h_step_28292, V, hV, hsum, half_lt_self h_step_28292⟩)
  refine ⟨-Real.log m, aux_lem_22760 _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := aux_sym_3246 y hy
  refine (exp_iff_lem_11 hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [sumDef_104, aux_lem_33045] using hsum
  · simpa [sumDef_104, Real.exp_log hm] using hlt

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
  obtain ⟨V, hV, h1, h2⟩ := aux_sym_3246 y hy
  have h_step_38784 : ∀ j, 0 ≤ aux_decl_566 y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.aux_sym_198 δ' φ y (V j) ≤ C.aux_sym_198 δ φ y (V j) + η * aux_decl_566 y (V j) := by
    intro j
    have e : C.aux_sym_198 δ' φ y (V j) = C.aux_sym_198 δ φ y (V j) +
        (δ' - δ) * (C.aux_sym_198 (δ + 1) φ y (V j) - C.aux_sym_198 δ φ y (V j)) := by
      simp only [aux_sym_1527.aux_sym_198]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.aux_sym_198 (δ + 1) φ y (V j) - C.aux_sym_198 δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * aux_decl_566 y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_step_38784 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * aux_decl_566 y (V j)) ≤ η * aux_decl_566 y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right aux_sym_5513.le (h_step_38784 j)
    linarith
  have hsum : ∑ j, C.aux_sym_198 δ' φ y (V j) ≤ ∑ j, C.aux_sym_198 δ φ y (V j) + η * |∑ j, aux_decl_566 y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_38784 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (exp_iff_lem_11 hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [sumDef_104]; linarith)) h2

private lemma of_complex_lem_648 (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) {c : ℂ} (hc : c ≠ 0)
    (h : C.auxDef_2433 δ φ y) : C.auxDef_2433 δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (exp_iff_lem_11 hy).1 h
  have h_step_52055 : c • y ∈ C.aux_sym_8060 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := eq_of_complex_lem_608 hG hF hφ hy V hc (δ := δ)
  refine (exp_iff_lem_11 h_step_52055).2 ⟨c • V, of_complex_lem_304 hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma eventually_nhds_le_of_compact_lem (hG : sum_aux_7) (hC : complexDef_582) (hF : aux_decl_748)
    {C : aux_sym_1527 N n} {δ : ℝ} {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {S : Set (AuxStruct22 N)}
    (hSC : S ⊆ C.aux_sym_8060) (hS : IsCompact S) (h : ∀ y ∈ S, C.auxDef_2433 δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.aux_sym_8060 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.AuxNs410 y V → aux_sym_3547 ψ y V ≤ aux_sym_3547 φ y V + η * aux_decl_566 y V) → C.auxDef_2433 δ ψ y := by
  obtain ⟨η, hη, aux_sym_398⟩ := eventually_nhds_mem_of_compact_lem_2 hG hC hF hφ hS (aux_lem_26955 n)
    (aux_le_lem_1176 n) (fun y hy => aux_mem_lem_1649 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [aux_sym_398] with y hy h_step_32025 ψ hψ h_step_2902
  obtain ⟨V, hV, h1, h2⟩ := hy h_step_32025
  have h_step_38784 : ∀ j, 0 ≤ aux_decl_566 y (V j) := fun j => ((hG N 0).2 y h_step_32025.1).2 (V j) |>.2.1
  have hj : ∀ j, C.aux_sym_198 δ ψ y (V j) ≤ C.aux_sym_198 δ φ y (V j) + η * aux_decl_566 y (V j) := by
    intro j
    have := h_step_2902 (V j) (by simpa using hV.2.1 j.succ)
    simp only [aux_sym_1527.aux_sym_198]; linarith
  have hsum : ∑ j, C.aux_sym_198 δ ψ y (V j) ≤ ∑ j, C.aux_sym_198 δ φ y (V j) + η * |∑ j, aux_decl_566 y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_38784 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < aux_sym_1914 y ^ (n + 1) := pow_pos (aux_lt_lem_788 h_step_32025.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * aux_sym_1914 y ^ (n + 1) < aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N) := by
    have := h2; simp only [sumDef_104] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem aux_lem_30539 : AuxNs662 := by
  intro hG hC hF N n C δ hn
  refine ⟨aux_exists_lem_206 hG hC hF δ hn, fun φ hφ => eventually_nhds_lem_5 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => of_complex_lem_648 hG hC hF hφ hy hc h,
      fun V hV hneg => aux_lem_27735 hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => eventually_nhds_le_of_compact_lem hG hC hF hφ hSC hS h⟩

end aux_sym_5167.AuxNs5459
