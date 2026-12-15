import Proofs.MatrixLinear.MatrixLinearNs414Submodule288

noncomputable section

open DirectSum HomogeneousLocalization Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.MatrixLinearNs414

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ArtinGaloisNs80 k K)

lemma matrix_linear_prop_lem_1988 {f : SubmoduleStruct Y} (h0 : value_2 Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((value_2 Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def matrixLinearDef_18 {f : SubmoduleStruct Y} (h0 : value_2 Y f ≠ 0) : Away (submoduleDef_10 Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (matrix_linear_prop_lem_1988 Y h0)).comp (algebraMap (Away (submoduleDef_10 Y) f) (Localization.Away f))

lemma matrix_linear_eq_lem_2408 {f : SubmoduleStruct Y} {m : ℕ} (hf : f ∈ submoduleDef_10 Y m) (h0 : value_2 Y f ≠ 0) (n : ℕ) (a : SubmoduleStruct Y)
    (ha : a ∈ submoduleDef_10 Y (n • m)) :
    matrixLinearDef_18 Y h0 (Away.mk (submoduleDef_10 Y) hf n a ha) = value_2 Y a / value_2 Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (submoduleDef_10 Y) f) (Localization.Away f)) (Away.mk (submoduleDef_10 Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (matrix_linear_prop_lem_1988 Y h0) a
    (matrixLinearDef_18 Y h0 (Away.mk (submoduleDef_10 Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [matrixLinearDef_18, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma inj_prop_lem_54 {f : SubmoduleStruct Y} {m : ℕ} (hf : f ∈ submoduleDef_10 Y m) (h0 : value_2 Y f ≠ 0) :
    Function.Injective (matrixLinearDef_18 Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (submoduleDef_10 Y) hf y
  rw [matrix_linear_eq_lem_2408, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := matrix_linear_eq_zero_lem_866 Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma matrix_linear_eq_lem_6214 {f g x : SubmoduleStruct Y} {m m' : ℕ} (hf : f ∈ submoduleDef_10 Y m) (hg : g ∈ submoduleDef_10 Y m')
    (hx : x = f * g) (h0 : value_2 Y f ≠ 0) (hx0 : value_2 Y x ≠ 0) :
    (matrixLinearDef_18 Y hx0).comp (awayMap (submoduleDef_10 Y) hg hx) = matrixLinearDef_18 Y h0 := by
  have hg0 : value_2 Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (submoduleDef_10 Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, matrix_linear_eq_lem_2408, matrix_linear_eq_lem_2408, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma submodule_abs_mem_lem_46 (b : Fin (Y.M + 1)) {v : K} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_288 Y) : v / Y.x b ∈ Y.artin_galois_eq_lem_7100 b := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma matrix_linear_mem_lem_1736 (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (core_arithmetic_eq_lem_15176 : v ∈ submoduleDef_288 Y ^ n) :
    v / Y.x b ^ n ∈ Y.artin_galois_eq_lem_7100 b := by
  induction core_arithmetic_eq_lem_15176 using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (submodule_abs_mem_lem_46 Y b hw) h

lemma matrix_linear_ne_zero_lem_68 (b : Fin (Y.M + 1)) : value_2 Y (artinGaloisDef_50 Y b) ≠ 0 := by
  rw [matrix_linear_eq_lem_12618]
  exact Y.x_ne b

abbrev matrixLinearDef_1256 (b : Fin (Y.M + 1)) : Away (submoduleDef_10 Y) (artinGaloisDef_50 Y b) →+* K :=
  matrixLinearDef_18 Y (matrix_linear_ne_zero_lem_68 Y b)

lemma matrix_linear_mem_lem_2544 (b : Fin (Y.M + 1)) (y : Away (submoduleDef_10 Y) (artinGaloisDef_50 Y b)) :
    matrixLinearDef_1256 Y b y ∈ Y.artin_galois_eq_lem_7100 b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (submoduleDef_10 Y) (matrix_linear_mem_lem_1166 Y b) y
  rw [matrix_linear_eq_lem_2408, matrix_linear_eq_lem_12618]
  obtain ⟨v, rfl⟩ := matrix_linear_exists_lem_1022 Y (show a ∈ submoduleDef_10 Y n by simpa using ha)
  rw [matrix_linear_eq_zero_lem]
  exact matrix_linear_mem_lem_1736 Y b v.2

lemma matrix_linear_eq_lem_5448 (b i : Fin (Y.M + 1)) :
    matrixLinearDef_1256 Y b (Away.mk (submoduleDef_10 Y) (matrix_linear_mem_lem_1166 Y b) 1 (artinGaloisDef_50 Y i) (by simpa using matrix_linear_mem_lem_1166 Y i)) =
      Y.x i / Y.x b := by
  rw [matrix_linear_eq_lem_2408, matrix_linear_eq_lem_12618, matrix_linear_eq_lem_12618, pow_one]

lemma matrix_linear_exists_lem_258 (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.artin_galois_eq_lem_7100 b) :
    ∃ y, matrixLinearDef_1256 Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, matrix_linear_eq_lem_5448 Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (SubmoduleStruct Y) r ∈ submoduleDef_10 Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact matrix_linear_mem_lem_420 Y 0 _
    refine ⟨Away.mk (submoduleDef_10 Y) (matrix_linear_mem_lem_1166 Y b) 0 _ hr, ?_⟩
    rw [matrix_linear_eq_lem_2408, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨core_arithmetic_le_lem_1694, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨core_arithmetic_le_lem_1694 + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨core_arithmetic_le_lem_1694, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨core_arithmetic_le_lem_1694 * y2, map_mul _ _ _⟩

def bijDef_20 (b : Fin (Y.M + 1)) : Away (submoduleDef_10 Y) (artinGaloisDef_50 Y b) ≃+* Y.artin_galois_eq_lem_7100 b :=
  RingEquiv.ofBijective ((matrixLinearDef_1256 Y b).codRestrict (Y.artin_galois_eq_lem_7100 b) (matrix_linear_mem_lem_2544 Y b))
    ⟨fun _ _ h => inj_prop_lem_54 Y (matrix_linear_mem_lem_1166 Y b) _ (congrArg Subtype.val h),
      fun z => (matrix_linear_exists_lem_258 Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma matrix_linear_eq_lem_6888 (b : Fin (Y.M + 1)) (y : Away (submoduleDef_10 Y) (artinGaloisDef_50 Y b)) :
    (bijDef_20 Y b y : K) = matrixLinearDef_1256 Y b y := rfl

end Arithmetic2.Hyperbolic.MatrixLinearNs414
