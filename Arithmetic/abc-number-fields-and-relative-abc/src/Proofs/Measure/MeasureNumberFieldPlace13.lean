import Proofs.NumberField.NumberFieldPlaceMatrix57

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open aux_sym_5167.AuxNs191.AuxNs380 (auxDef_10532 aux_eq_lem_2614)
open scoped Classical Kronecker

namespace AuxNs3228

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def numberFieldFinrankDef_57 : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def matrixDef_158 : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (numberFieldFinrankDef_57 F))

theorem place_det_eq_lem :
    |(matrixDef_158 F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (numberFieldFinrankDef_57 F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [matrixDef_158, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem det_ne_zero_lem_51 : (matrixDef_158 F).det ≠ 0 := by
  intro h
  have h1 := place_det_eq_lem F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def auxDef_11727 (p : index F × Fin n) : index F × Fin n → ℝ :=
  auxDef_10532 F n (Pi.single p.2 (integralBasis F ((numberFieldFinrankDef_57 F).symm p.1)))

theorem matrix_eq_lem_198 :
    Matrix.of (auxDef_11727 F n) = (matrixDef_158 F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, auxDef_11727, aux_eq_lem_2614, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, matrixDef_158, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem matrix_det_eq_lem_114 : (Matrix.of (auxDef_11727 F n)).det = (matrixDef_158 F).det ^ n := by
  rw [matrix_eq_lem_198, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def matrixDef_102 : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (auxDef_11727 F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, matrix_det_eq_lem_114]
      exact (pow_ne_zero _ (det_ne_zero_lem_51 F)).isUnit)))

theorem aux_eq_lem_8979 (p : index F × Fin n) : matrixDef_102 F n p = auxDef_11727 F n p := by
  rw [matrixDef_102, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (auxDef_11727 F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem det_submodule_eq_lem :
    ZLattice.covolume (Submodule.span ℤ (Set.range (matrixDef_102 F n))) = |(matrixDef_158 F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (matrixDef_102 F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(matrixDef_102 F n) = Matrix.of (auxDef_11727 F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, aux_eq_lem_8979]
  rw [h, matrix_det_eq_lem_114, abs_pow]

def linearMapAlgHomDef : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((auxDef_10532 F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem alg_hom_eq_lem_221 (y : Fin n → 𝓞 F) :
    linearMapAlgHomDef F n y = auxDef_10532 F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem alg_hom_lem_106 (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem submodule_linear_map_eq_lem :
    LinearMap.range (linearMapAlgHomDef F n) = Submodule.span ℤ (Set.range (matrixDef_102 F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let aux_sym_7225 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← aux_sym_7225.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(numberFieldFinrankDef_57 F q.2, q.1), ?_⟩)
    rw [aux_eq_lem_8979, auxDef_11727, alg_hom_eq_lem_221, Pi.basis_apply, alg_hom_lem_106,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((numberFieldFinrankDef_57 F).symm p.1)), ?_⟩
    rw [aux_eq_lem_8979, auxDef_11727, alg_hom_eq_lem_221, alg_hom_lem_106, integralBasis_apply]

theorem aux_injective_lem_240 : Function.Injective (auxDef_10532 F n) := by
  refine (injective_iff_map_eq_zero (auxDef_10532 F n)).2 fun z hz => ?_
  funext k
  have h_step_14397 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [aux_eq_lem_2614] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 h_step_14397

theorem submodule_lem_8 :
    (Submodule.span ℤ (Set.range (matrixDef_102 F n))).toAddSubgroup =
      (auxDef_8717 F n).map (auxDef_10532 F n) := by
  rw [← submodule_linear_map_eq_lem]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end AuxNs3228

open AuxNs3228 in
theorem aux_lem_28688 : AuxNs3228 := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (matrixDef_102 F n)) with h_step_39855
  set L := (Λ.map (auxDef_10532 F n)).toIntSubmodule with hL
  have h_step_52145 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [h_step_39855, submodule_lem_8] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • auxDef_10532 F n z ∈ L₀.toAddSubgroup := by
      rw [h_step_39855, submodule_lem_8, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono h_step_52145⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((auxDef_8717 F n).addSubgroupOf Λ).index := by
      rw [submodule_lem_8]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (aux_injective_lem_240 F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L h_step_52145
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, det_submodule_eq_lem, place_det_eq_lem]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs2021

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_8623 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem of_place_lem_7 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem aux_sym_10893 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using aux_le_lem_8623 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem sum_le_lem_184 {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem lt_of_finset_lem (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem matrix_eq_lem_83 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem le_of_place_matrix_lem_11 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : AuxNs3334 V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ auxDef_3356 V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨aux_sym_6395, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 aux_sym_6395), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine sum_le_lem_184 w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (aux_le_lem_8623 w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (aux_sym_10893 w N) h1 (apply_nonneg w _) zero_le_one

end AuxNs2021

open AuxNs2021 in
theorem aux_lem_904 : AuxNs2021 := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := matrix_eq_lem_83 V hst.1
  obtain ⟨N, aux_sym_6804, hN⟩ := lt_of_finset_lem
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos aux_sym_6804 aux_sym_6804, fun a ha k => ?_⟩
  have aux_sym_9141 : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    of_place_lem_7 fun w => le_of_place_matrix_lem_11 hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have h_step_22528 : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (h_step_22528 l).mul (aux_sym_9141 l)

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open NumberField Module

private lemma log_le_lem_384 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma log_le_lem_143 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_31351 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have aux_sym_4200 : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [aux_sym_4200]
  nlinarith

theorem aux_lem_20838 : numberFieldFinrankLogDef_64 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_step_42880
  set aux_sym_7133 : ℝ := Real.log |(NumberField.discr F : ℝ)| with h_step_54600
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [h_step_42880]; exact_mod_cast this
  have h_step_40286 : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ aux_sym_7133 := log_le_lem_384 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have aux_sym_903 := log_le_lem_143 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left aux_sym_903 (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * aux_sym_7133 ≤ 2 * ((m : ℝ) + 1) ^ 2 * aux_sym_7133 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * aux_sym_5167.aux_sym_10058.aux_sym_7889 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * aux_sym_7133 := by
    simp only [aux_sym_5167.aux_sym_10058.aux_sym_7889, aux_sym_5167.aux_sym_10058.numberFieldFinrankLogDef_102]
    rw [← h_step_42880, ← h_step_54600]
    field_simp
  rw [hrhs]
  linarith

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open scoped Classical

namespace AuxNs2413

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem le_of_place_matrix_lem_6 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem aux_ne_zero_lem_16 {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (aux_sym_8036 : ((auxDef_8717 F n).addSubgroupOf G).index ≠ 0) :
    ((auxDef_8717 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => aux_sym_8036 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem place_det_le_of_matrix_lem (h_step_39981 : AuxNs1205) (hfin : AuxNs2742)
    (h_step_13455 : numberFieldPlaceMatrixDef_9) (h_step_21866 : AuxNs5406) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : AuxNs3334 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ auxDef_3356 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = auxDef_3356 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = placeMatrixFinsetDef_2 M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((auxDef_8717 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', aux_sym_8036⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((auxDef_8717 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (aux_ne_zero_lem_16 hle' aux_sym_8036)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ h_step_32713
    obtain ⟨G₁, hG₁⟩ := (h_step_39981 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (h_step_39981 F ι n M Φ {w}).2
    have h₁ := ih (fun v aux_sym_6589 => ho v (Finset.mem_insert_of_mem aux_sym_6589)) G₁ hG₁
    have h₂ := h_step_13455 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (le_of_place_matrix_lem_6 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', aux_sym_8036⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG h_step_32713
    have h₃ := h_step_21866 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => le_of_place_matrix_lem_6 hunit v) hG₁ hG₂
      h_step_32713 (aux_ne_zero_lem_16 hle' aux_sym_8036)
    have h₃' : (((auxDef_8717 F n).addSubgroupOf G₁).index : ℝ) *
        ((auxDef_8717 F n).addSubgroupOf G₂).index ≤ ((auxDef_8717 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end AuxNs2413

open AuxNs2413 in
theorem aux_lem_18300 : AuxNs2413 := by
  intro hden h_step_39981 hfin h_step_13455 h_step_21866 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := h_step_39981 F ι n M Φ T
  obtain ⟨N, hN, h_step_39293⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', aux_sym_8036⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, h_step_6662, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => h_step_39293 a (hG ▸ ha) k)
  refine ⟨L, hdisc, h_step_6662, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := place_det_le_of_matrix_lem h_step_39981 hfin h_step_13455 h_step_21866 hst hunit G hG o T ho G' hG'
    have hmono : (((auxDef_8717 F n).addSubgroupOf G').index : ℝ) ≤
        ((auxDef_8717 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' aux_sym_8036
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end aux_sym_5167.AuxNs1036

end
