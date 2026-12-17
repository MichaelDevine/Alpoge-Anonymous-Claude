import Proofs.Measure.MeasureMatrixDetEqZero2
import Proofs.NumberField.NumberFieldPlaceMatrix59

namespace aux_sym_5167.aux_sym_10058
open scoped InnerProductSpace
open InnerProductSpace Submodule
private theorem norm_sum_eq_of_lin_indep_lem {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) {x : E} (hx : x ∈ span ℝ (Set.range b)) :
    ‖x‖ ^ 2 = ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 := by
  have he := gramSchmidtNormed_orthonormal hb
  rw [← span_gramSchmidt ℝ b, ← span_gramSchmidtNormed_range] at hx
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℝ).1 hx
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, he.inner_right_fintype, pow_two]

theorem aux_lem_27963 : submoduleDef_107 := by
  intro E _ _ d b hd hb
  set e := gramSchmidtNormed ℝ b
  set v : Fin d → Fin d → ℝ := fun j i => ⟪e i, b j⟫_ℝ with h_step_50439
  set P := ∏ i, ‖gramSchmidt ℝ b i‖
  have aux_sym_6395 : |(Matrix.of v).det| = P := matrix_det_eq_lem_88 b
  have hpos : 0 < P := Finset.prod_pos fun i _ => norm_pos_iff.2 (gramSchmidt_ne_zero i hb)
  have h_step_33958 : (Matrix.of v).det ≠ 0 := by
    intro h
    rw [h, abs_zero] at aux_sym_6395
    exact hpos.ne' aux_sym_6395.symm
  have h_step_50135 : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_det_ne_zero h_step_33958
  obtain ⟨y, hy, hy0, h_step_33460⟩ := matrix_det_ne_zero_of_lin_indep_lem_4 d hd v h_step_50135
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hy
  set x := ∑ j, c j • b j with h_step_20676
  have h_step_40667 : ∀ i, ⟪e i, x⟫_ℝ = (∑ j, c j • v j) i := by
    intro i
    simp only [h_step_20676, h_step_50439, inner_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  have hxR : x ∈ span ℝ (Set.range b) :=
      sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  refine ⟨x, sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _, ?_, ?_⟩
  · intro h0
    apply hy0
    funext i
    rw [← h_step_40667 i, h0, inner_zero_right, Pi.zero_apply]
  set y := ∑ j, c j • v j with h_step_54288
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩)
  have hsq : ‖x‖ ^ 2 ≤ (√d * |y i₀|) ^ 2 := by
    rw [norm_sum_eq_of_lin_indep_lem b hb hxR, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ⟪gramSchmidtNormed ℝ b i, x⟫_ℝ ^ 2 = ∑ i, |y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq_abs, ← h_step_40667 i]
      _ ≤ ∑ _i : Fin d, |y i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2
      _ = d * |y i₀| ^ 2 := by simp
  have hle : ‖x‖ ≤ √d * |y i₀| :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  calc ‖x‖ ^ d ≤ (√d * |y i₀|) ^ d := pow_le_pow_left₀ (norm_nonneg _) hle d
    _ = √d ^ d * |y i₀| ^ d := mul_pow _ _ _
    _ ≤ √d ^ d * P := by
        rw [← aux_sym_6395]
        exact mul_le_mul_of_nonneg_left (h_step_33460 i₀) (by positivity)

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem aux_mem_lem_1941 {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) : f n - gramSchmidt ℝ f n ∈ span ℝ (f '' Set.Iio n) := by
  rw [← span_gramSchmidt_Iio ℝ f n, gramSchmidt_def ℝ f n, sub_sub_cancel]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hmem : gramSchmidt ℝ f l ∈ span ℝ (gramSchmidt ℝ f '' Set.Iio n) :=
    subset_span (Set.mem_image_of_mem _ (Finset.mem_Iio.1 hl))
  exact (span_singleton_le_iff_mem _ _).2 hmem (starProjection_apply_mem _ _)

private theorem aux_eq_lem_13969 {ι : Type} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι]
    (f : ι → E) (n : ι) (v : E) (aux_sym_6589 : f n - v ∈ span ℝ (f '' Set.Iio n))
    (ho : ∀ l < n, ⟪f l, v⟫_ℝ = 0) :
    gramSchmidt ℝ f n = v := by
  have hw : gramSchmidt ℝ f n - v ∈ span ℝ (f '' Set.Iio n) := by
    have h := (span ℝ (f '' Set.Iio n)).sub_mem aux_sym_6589 (aux_mem_lem_1941 f n)
    rwa [sub_sub_sub_cancel_left] at h
  have hK : span ℝ (f '' Set.Iio n) ≤ (ℝ ∙ (gramSchmidt ℝ f n - v))ᗮ := by
    rw [span_le]
    rintro _ ⟨l, hl, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ), inner_sub_left,
      gramSchmidt_inv_triangular ℝ f hl, real_inner_comm, ho l hl, sub_self]
  have h := (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hK hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h

theorem norm_finset_le_of_lin_indep_lem {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (h_step_49685 : submoduleInnerProdNormDef b)
    (i j : Fin d) (hij : i ≤ j) :
    ‖gramSchmidt ℝ b i‖ ^ ((j : ℕ) - i + 1) ≤
      √((j : ℕ) - i + 1 : ℕ) ^ ((j : ℕ) - i + 1) * ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
  classical
  set m := (j : ℕ) - i + 1 with hm
  have hij' : (i : ℕ) ≤ j := hij
  have h_step_4516 : (j : ℕ) < d := j.2
  let s : Fin m → Fin d := fun k => ⟨i + k, by have := k.2; omega⟩
  have aux_sym_4750 : ∀ k, (s k : ℕ) = i + k := fun _ => rfl
  have hs : StrictMono s := fun a b h => by
    rw [Fin.lt_def, aux_sym_4750, aux_sym_4750]
    have : (a : ℕ) < b := h
    omega
  set K := span ℝ (b '' Set.Iio i) with hK
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio i).image b)
  let c : Fin m → E := fun k => Kᗮ.starProjection (b (s k))
  have aux_sym_7095 : ∀ k, c k = b (s k) - K.starProjection (b (s k)) :=
      fun k => starProjection_orthogonal_val _
  have hP : ∀ v, ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) v = v - K.starProjection v :=
    fun v => by rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
                  starProjection_orthogonal_val]
  have h_step_32509 : ∀ n : Fin d, ∀ w ∈ span ℝ (b '' Set.Iio n), ⟪w, gramSchmidt ℝ b n⟫_ℝ = 0 := by
    intro n w hw
    have hle : span ℝ (b '' Set.Iio n) ≤ (ℝ ∙ gramSchmidt ℝ b n)ᗮ := by
      rw [span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).2
          (gramSchmidt_inv_triangular ℝ b hl)
    rw [real_inner_comm]
    exact (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (hle hw)
  have h_step_10229 : ∀ k, K ≤ span ℝ (b '' Set.Iio (s k)) := fun k =>
    span_mono (Set.image_mono (Set.Iio_subset_Iio (by rw [Fin.le_def, aux_sym_4750]; omega)))
  have hgs : ∀ k, gramSchmidt ℝ c k = gramSchmidt ℝ b (s k) := by
    intro k
    apply aux_eq_lem_13969
    · have hfix : Kᗮ.starProjection (gramSchmidt ℝ b (s k)) = gramSchmidt ℝ b (s k) :=
        starProjection_eq_self_iff.2 ((mem_orthogonal _ _).2 fun u hu => h_step_32509 _ u (h_step_10229 k hu))
      have hle : span ℝ (b '' Set.Iio (s k)) ≤
          (span ℝ (c '' Set.Iio k)).comap (Kᗮ.starProjection : E →ₗ[ℝ] E) := by
        rw [span_le]
        rintro _ ⟨l, hl, rfl⟩
        rw [SetLike.mem_coe, mem_comap, ContinuousLinearMap.coe_coe]
        by_cases hli : l < i
        · rw [starProjection_orthogonal_val, starProjection_eq_self_iff (K := K).2
              (subset_span (Set.mem_image_of_mem b hli)), sub_self]
          exact zero_mem _
        · have hl' : (l : ℕ) < s k := hl
          have h_step_21558 : (i : ℕ) ≤ l := not_lt.1 (fun h => hli (Fin.lt_def.2 h))
          rw [aux_sym_4750] at hl'
          refine subset_span ⟨⟨l - i, by have := k.2; omega⟩, ?_, ?_⟩
          · show (l : ℕ) - i < k
            omega
          · show Kᗮ.starProjection (b (s _)) = _
            congr 2
            exact Fin.ext (by rw [aux_sym_4750]; show (i : ℕ) + (l - i) = l; omega)
      have h := hle (aux_mem_lem_1941 b (s k))
      rwa [mem_comap, ContinuousLinearMap.coe_coe, map_sub, hfix] at h
    · intro l hl
      rw [aux_sym_7095, inner_sub_left, h_step_32509 (s k) _ (subset_span ⟨s l, hs hl, rfl⟩),
        h_step_32509 (s k) _ (h_step_10229 k (K.starProjection_apply_mem _)), sub_zero]
  have hc : LinearIndependent ℝ c := by
    refine (hb.comp s hs.injective).map (f := (Kᗮ.starProjection : E →ₗ[ℝ] E)) ?_
    rw [Submodule.disjoint_def]
    intro v aux_sym_6589 aux_sym_10642
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, starProjection_orthogonal_val,
        sub_eq_zero] at aux_sym_10642
    have h_step_6579 : v ∈ K := by rw [aux_sym_10642]; exact K.starProjection_apply_mem v
    have hdis := hb.disjoint_span_image (s := Set.range s) (t := Set.Iio i) (by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ (h : s k < i)
      rw [Fin.lt_def, aux_sym_4750] at h
      omega)
    rw [Set.range_comp] at aux_sym_6589
    exact Submodule.disjoint_def.1 hdis v aux_sym_6589 h_step_6579
  have aux_sym_8200 : ∏ k, ‖gramSchmidt ℝ c k‖ = ∏ k ∈ Finset.Icc i j, ‖gramSchmidt ℝ b k‖ := by
    simp_rw [hgs]
    refine Finset.prod_nbij s (fun a _ => ?_) (fun a _ a' _ h => hs.injective h)
        (fun l hl => ?_) fun _ _ => rfl
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, aux_sym_4750]
      have := a.2
      omega
    · rw [Finset.mem_coe, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hl
      exact ⟨⟨l - i, by omega⟩, Finset.mem_coe.2 (Finset.mem_univ _),
        Fin.ext (by rw [aux_sym_4750]; show (i : ℕ) + (l - i) = l; omega)⟩
  obtain ⟨x, hx, hx0, h_step_55359⟩ := aux_lem_27963 E m c (by omega) hc
  have h_step_26873 : span ℤ (Set.range c) =
      (span ℤ (Set.range (b ∘ s))).map ((Kᗮ.starProjection : E →ₗ[ℝ] E).restrictScalars ℤ) := by
    rw [map_span, ← Set.range_comp]
    rfl
  rw [h_step_26873] at hx
  obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
  rw [hP] at hx0 h_step_55359
  have h_step_33716 : x' ∈ span ℤ (Set.range b) := span_mono (Set.range_comp_subset_range s b) hx'
  have h_step_29839 : x' ∉ K := fun h => hx0 (by rw [starProjection_eq_self_iff.2 h, sub_self])
  have hle := h_step_49685 i x' h_step_33716 h_step_29839 (K.starProjection x') (K.starProjection_apply_mem x')
  calc ‖gramSchmidt ℝ b i‖ ^ m ≤ ‖x' - K.starProjection x'‖ ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hle m
    _ ≤ √(m : ℝ) ^ m * ∏ k, ‖gramSchmidt ℝ c k‖ := h_step_55359
    _ = _ := by rw [aux_sym_8200]

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_eq_lem_64 {d : ℕ} (b : Fin d → E) (n : Fin d) :
    ⟪gramSchmidt ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
  intro k hk
  rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.1 hk).ne', mul_zero]

private lemma aux_eq_zero_lem_851 {d : ℕ} (b : Fin d → E) {j n : Fin d} (h : j < n) :
    ⟪gramSchmidtNormed ℝ b n, b j⟫_ℝ = 0 := by
  rw [gramSchmidtNormed, real_inner_smul_left, gramSchmidt_inv_triangular ℝ b h, mul_zero]

private lemma norm_eq_of_lin_indep_lem {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (n : Fin d) :
    ⟪gramSchmidtNormed ℝ b n, b n⟫_ℝ = ‖gramSchmidt ℝ b n‖ := by
  have h : ‖gramSchmidt ℝ b n‖ ≠ 0 := norm_ne_zero_iff.2 (gramSchmidt_ne_zero n hb)
  rw [gramSchmidtNormed, real_inner_smul_left, norm_eq_lem_64,
      RCLike.ofReal_real_eq_id, id]
  field_simp

theorem norm_finset_ne_zero_of_lin_indep_lem {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b)
    (i : Fin d) :
    ∃ y ∈ span ℝ (Set.range b), y ≠ 0 ∧ submoduleInnerProdNormDef_2 (span ℤ (Set.range b)) y ∧
      ‖y‖ ^ (d - i : ℕ) * ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ ≤ √(d - i : ℕ) ^ (d - i : ℕ) := by
  classical
  set m : ℕ := d - (i : ℕ) with hm
  have hm0 : 0 < m := by omega
  let emb : Fin m → Fin d := fun k => ⟨i + k, by omega⟩
  have h_step_13798 : Function.Injective emb := fun a c h => by
    simp only [emb, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  let e : Fin m → E := fun k => gramSchmidtNormed ℝ b (emb k)
  have hon : Orthonormal ℝ e := (gramSchmidtNormed_orthonormal hb).comp emb h_step_13798
  let P : ℝ := ∏ k, ‖gramSchmidt ℝ b (emb k)‖
  have hP : 0 < P := Finset.prod_pos fun k _ => norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have aux_sym_8200 : ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖ = P := by
    have hI : Finset.Ici i = Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_image, Finset.mem_univ, true_and, emb, Fin.ext_iff,
          Fin.le_def]
      constructor
      · intro h; exact ⟨⟨k - i, by omega⟩, by simp only; omega⟩
      · rintro ⟨a, ha⟩; omega
    rw [hI, Finset.prod_image fun a _ c _ h => h_step_13798 h]
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => ⟪e l, b (emb j)⟫_ℝ
  have h_step_8530 : A.det = P := by
    rw [Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_congr rfl fun k _ => norm_eq_of_lin_indep_lem b hb (emb k)
    · intro j l hjl
      exact aux_eq_zero_lem_851 b (show emb j < emb l from by
        have : j < l := hjl
        simp only [emb, Fin.lt_def] at this ⊢; omega)
  have h_step_4202 : IsUnit A.transpose.det := by rw [Matrix.det_transpose, h_step_8530]; exact hP.ne'.isUnit
  let W : Matrix (Fin m) (Fin m) ℝ := (A.transpose)⁻¹
  have h_step_40153 : W * A.transpose = 1 := Matrix.nonsing_inv_mul _ h_step_4202
  have h_step_53622 : |W.det| = P⁻¹ := by
    have h := congrArg Matrix.det h_step_40153
    rw [Matrix.det_mul, Matrix.det_transpose, h_step_8530, Matrix.det_one] at h
    rw [eq_inv_of_mul_eq_one_left h, abs_of_pos (inv_pos.2 hP)]
  have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).2 (isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, abs_zero] at h_step_53622; exact (inv_pos.2 hP).ne' h_step_53622.symm)
  let v : Fin m → Fin m → ℝ := fun k l => W k l
  have aux_sym_6589 : LinearIndependent ℝ v := Matrix.linearIndependent_rows_of_isUnit hW
  obtain ⟨x, hx, hx0, h_step_55359⟩ := matrix_det_ne_zero_of_lin_indep_lem_4 m hm0 v aux_sym_6589
  have h_step_144 : Matrix.of v = W := rfl
  rw [h_step_144, h_step_53622] at h_step_55359
  obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hxn : ∀ l, x l = ∑ k, (n k : ℝ) * W k l := fun l => by
    rw [← hn, Finset.sum_apply]; simp [v, zsmul_eq_mul]
  refine ⟨∑ l, x l • e l, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    exact Submodule.smul_mem _ _ (span_mono (Set.image_subset_range _ _)
        (gramSchmidt_mem_span ℝ b le_rfl))
  · intro hy
    exact hx0 (funext fun l => by simpa using Fintype.linearIndependent_iff.1
                                    hon.linearIndependent x hy l)
  · intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      by_cases hij : (i : ℕ) ≤ j
      · let j' : Fin m := ⟨j - i, by omega⟩
        have hj : emb j' = j := Fin.ext (by simp only [emb, j']; omega)
        refine ⟨n j', ?_⟩
        have hc : ∀ k, ∑ l, W k l * A j' l = if k = j' then 1 else 0 := fun k => by
          have := congrFun (congrFun h_step_40153 k) j'
          rw [Matrix.mul_apply, Matrix.one_apply] at this
          simpa [Matrix.transpose_apply] using this
        rw [sum_inner]
        simp_rw [real_inner_smul_left, hxn, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hA : ∀ l, ⟪e l, b j⟫_ℝ = A j' l := fun l => by rw [← hj]; rfl
        simp_rw [hA, hc]
        simp
      · refine ⟨0, ?_⟩
        rw [sum_inner, Int.cast_zero]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [real_inner_smul_left, aux_eq_zero_lem_851 b (show j < emb l from by
          simp only [emb, Fin.lt_def]; omega), mul_zero]
    | zero => exact ⟨0, by simp⟩
    | add z w _ _ hz hw =>
      obtain ⟨a, ha⟩ := hz; obtain ⟨c, hc⟩ := hw
      exact ⟨a + c, by rw [inner_add_right, ha, hc]; push_cast; ring⟩
    | smul a z _ hz =>
      obtain ⟨c, hc⟩ := hz
      exact ⟨a * c, by rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hc]; push_cast; ring⟩
  · obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => |x l|)
      ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    have hsq : ‖∑ l, x l • e l‖ ^ 2 ≤ (√m * |x l₀|) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hon.inner_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ l, (starRingEnd ℝ) (x l) * x l ≤ ∑ _l : Fin m, |x l₀| ^ 2 :=
            Finset.sum_le_sum fun l _ => by
            rw [starRingEnd_apply, star_trivial, ← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl₀ l (Finset.mem_univ _)) 2
        _ = m * |x l₀| ^ 2 := by simp
    have hle : ‖∑ l, x l • e l‖ ≤ √m * |x l₀| :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [aux_sym_8200]
    calc ‖∑ l, x l • e l‖ ^ m * P ≤ (√m * |x l₀|) ^ m * P :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle m) hP.le
      _ = √m ^ m * (|x l₀| ^ m * P) := by ring
      _ ≤ √m ^ m * (P⁻¹ * P) := by gcongr; exact h_step_55359 l₀
      _ = √m ^ m := by rw [inv_mul_cancel₀ hP.ne', mul_one]

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem aux_lem_12770 : submoduleLinIndepInnerProdDef_3 := by
  intro E _ _ d b ρ hb h_step_49685 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have h_step_32804 : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have h_step_19072 := norm_finset_le_of_lin_indep_lem b hb h_step_49685 i j hij
  rw [hm, h_step_32804] at h_step_19072
  obtain ⟨y, h_step_749, hy0, h_step_9959, h_step_33460⟩ := norm_finset_ne_zero_of_lin_indep_lem b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have h_step_8699 : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) h_step_8699.ne').mp key
  have h1 := hρ y h_step_749 hy0 h_step_9959
  have h_step_4685 : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have h_step_23904 : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end aux_sym_5167.aux_sym_10058

namespace aux_sym_5167.aux_sym_10058

open Module Submodule

private theorem det_eq_of_matrix_lem_42 {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (hU : matrixDef_124 U) :
    U.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular U fun i j hij => hU.2 i j (OrderDual.toDual_lt_toDual.mp hij)]
  simp [hU.1]

private theorem sum_eq_of_matrix_lem_49 {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (b : Fin d → E)
    {U : Matrix (Fin d) (Fin d) ℤ} (hU : matrixDef_124 U) :
    span ℤ (Set.range fun i => ∑ j, (U i j : ℝ) • b j) = span ℤ (Set.range b) := by
  have aux_sym_10077 : ∀ i, ∑ j, (U i j : ℝ) • b j = ∑ j, U i j • b j := fun i => by
    simp only [Int.cast_smul_eq_zsmul]
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    beta_reduce
    rw [aux_sym_10077]
    exact sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    have hV : U⁻¹ * U = 1 :=
      Matrix.nonsing_inv_mul U (by rw [det_eq_of_matrix_lem_42 hU]; exact isUnit_one)
    have hk : b k = ∑ i, U⁻¹ k i • ∑ j, (U i j : ℝ) • b j := by
      simp_rw [aux_sym_10077, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hV, Matrix.one_apply, ite_smul, one_smul,
          zero_smul]
      simp
    rw [hk]
    exact sum_mem fun i _ => zsmul_mem (subset_span (Set.mem_range_self i)) _

theorem sum_eq_of_matrix_submodule_lem {M E ι : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {d : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Module.Basis ι ℤ M) (b : Fin d → E)
    (hb : LinearIndependent ℝ b)
    (h_step_26873 : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range (ψ ∘ v)))
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : matrixDef_124 U) :
    ∃ ω : Module.Basis (Fin d) ℤ M, ∀ i, ψ (ω i) = ∑ j, (U i j : ℝ) • b j := by
  set r : Fin d → E := fun i => ∑ j, (U i j : ℝ) • b j
  have hsr : span ℤ (Set.range r) = span ℤ (Set.range b) := sum_eq_of_matrix_lem_49 b hU
  have hrR : LinearIndependent ℝ r := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have h1 : span ℝ (Set.range r) = span ℝ (Set.range b) := by
      rw [← span_span_of_tower ℤ ℝ (Set.range r), hsr, span_span_of_tower]
    rw [Set.finrank, h1]
    exact (finrank_span_eq_card hb).symm
  have h_step_25315 : LinearIndependent ℤ r := hrR.restrict_scalars' ℤ
  let f : M →ₗ[ℤ] E := ψ.toIntLinearMap
  have hrange : LinearMap.range f = span ℤ (Set.range r) := by
    rw [hsr, h_step_26873, LinearMap.range_eq_map, ← v.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  let e : M ≃ₗ[ℤ] span ℤ (Set.range r) :=
    (LinearEquiv.ofInjective f hψ).trans (LinearEquiv.ofEq _ _ hrange)
  refine ⟨(Basis.span h_step_25315).map e.symm, fun i => ?_⟩
  have key : ∀ y, ((e y : span ℤ (Set.range r)) : E) = ψ y := fun y => rfl
  rw [Basis.map_apply, ← key, e.apply_symm_apply, Basis.coe_span_apply]

end aux_sym_5167.aux_sym_10058
