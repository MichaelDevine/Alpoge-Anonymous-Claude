module
public import Proofs.MatrixLinear.MatrixLinearNs1664CombinatoricsGraphLe

@[expose] public section

noncomputable section

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def matrixLinearDef_1336 (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem sum_eq_lem_1226 [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem finrank_card_lt_lem_2 [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def logSumFinPlaceDef {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu core_arithmetic_eq_lem_15176 := ⟨H.add_mem hu.1 core_arithmetic_eq_lem_15176.1, fun x hx => by simp [hu.2 x hx, core_arithmetic_eq_lem_15176.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem matrix_linear_iff_of_submodule_lem_22 {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ logSumFinPlaceDef H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem matrix_linear_le_of_submodule_lem_12 {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    logSumFinPlaceDef H B ≤ H := fun _ hu => hu.1

theorem submodule_eq_lem_198 {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem matrix_linear_eq_lem_11060 (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem matrix_linear_eq_lem_920 (f g : ι → K) (v h : Derivation ℚ K K) :
    sumDef_378 f g ⁅v, h⁆ = v (sumDef_378 f g h) - h (sumDef_378 f g v) + submoduleSumDef_2 f g v h := by
  simp only [sumDef_378, submoduleSumDef_2]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_11060 (f i) (g i) v h

def matrixLinearDef_1408 (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def matrixLinearDef_50 (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def matrixLinearDef_108 (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := matrixLinearDef_1336 g ∘ₗ matrixLinearDef_1408 f

theorem matrix_linear_eq_lem_6870 (f g : ι → K) (v : Derivation ℚ K K) : matrixLinearDef_108 f g v = sumDef_378 f g v := rfl

def matrixLinearDef_312 (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (submoduleSumDef_2 f g)
    (fun v w h => by
      simp only [submoduleSumDef_2, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleSumDef_2, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [submoduleSumDef_2, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [submoduleSumDef_2, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem matrix_linear_eq_lem_3432 (f g : ι → K) (v h : Derivation ℚ K K) :
    matrixLinearDef_312 f g v h = submoduleSumDef_2 f g v h := rfl

theorem submodule_eq_lem_326 (f g : ι → K) (v h : Derivation ℚ K K) : matrixLinearDef_312 f g h v = -matrixLinearDef_312 f g v h := by
  simp only [matrix_linear_eq_lem_3432, submoduleSumDef_2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def IsSubmoduleSubmoduleIffPred (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (matrixLinearDef_108 f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem submodule_iff_lem_206 {x : Derivation ℚ K K} : x ∈ IsSubmoduleSubmoduleIffPred W f g ↔ x ∈ W ∧ sumDef_378 f g x = 0 := by
  simp [IsSubmoduleSubmoduleIffPred, Submodule.mem_inf, LinearMap.mem_ker, matrix_linear_eq_lem_6870]

theorem matrix_linear_eq_lem_13696 (bracket : MatrixLinearStruct192) {x y : Derivation ℚ K K} (hx : x ∈ IsSubmoduleSubmoduleIffPred W f g)
    (hy : y ∈ IsSubmoduleSubmoduleIffPred W f g) : sumDef_378 f g ⁅x, y⁆ = matrixLinearDef_312 f g x y :=
  bracket K ι f g x y (submodule_iff_lem_206.1 hx).2 (submodule_iff_lem_206.1 hy).2

theorem matrix_linear_mem_lem_2732 (bracket : MatrixLinearStruct192) (hW : IsSubmoduleMemPred W) {x y : Derivation ℚ K K}
    (hx : x ∈ IsSubmoduleSubmoduleIffPred W f g) (hy : y ∈ IsSubmoduleSubmoduleIffPred W f g) (hxy : matrixLinearDef_312 f g x y = 0) :
    ⁅x, y⁆ ∈ IsSubmoduleSubmoduleIffPred W f g :=
  submodule_iff_lem_206.2 ⟨hW x (submodule_iff_lem_206.1 hx).1 y (submodule_iff_lem_206.1 hy).1,
    by rw [matrix_linear_eq_lem_13696 bracket hx hy, hxy]⟩

theorem matrix_linear_prop_lem_2524 (bracket : MatrixLinearStruct192) (hW : IsSubmoduleMemPred W) :
    IsSubmoduleMemPred (logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)) := by
  intro u hu x hx
  rw [matrix_linear_iff_of_submodule_lem_22] at hu hx ⊢
  have h_step_hyp_61118 := matrix_linear_mem_lem_2732 bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨h_step_hyp_61118, fun y hy => ?_⟩
  have hxy := matrix_linear_mem_lem_2732 bracket hW hx.1 hy (hx.2 y hy)
  have huy := matrix_linear_mem_lem_2732 bracket hW hu.1 hy (hu.2 y hy)
  rw [← matrix_linear_eq_lem_13696 bracket h_step_hyp_61118 hy, lie_lie, ← matrix_linear_eq_lem_6870, map_sub, matrix_linear_eq_lem_6870,
    matrix_linear_eq_lem_6870, matrix_linear_eq_lem_13696 bracket hu.1 hxy, matrix_linear_eq_lem_13696 bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem matrix_linear_eq_zero_lem_772 {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, h_step_hyp_192, core_arithmetic_eq_lem_15176⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have h_mem_hyp_70 : v ∈ IsSubmoduleSubmoduleIffPred W f g := submodule_iff_lem_206.2 ⟨h_step_hyp_192, by
    simp only [sumDef_378, core_arithmetic_eq_lem_15176, sum_eq_lem_1226, hi₀, mul_one, sub_self]⟩
  have h := (matrix_linear_iff_of_submodule_lem_22.1 hu).2 v h_mem_hyp_70
  rw [matrix_linear_eq_lem_3432, submoduleSumDef_2] at h
  simp only [hdu, core_arithmetic_eq_lem_15176, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, sum_eq_lem_1226, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem finrank_card_lt_lem {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)) ∧
      finrank K (logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)) < Fintype.card ι := by
  classical
  let R := logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)
  let S := LinearMap.ker (matrixLinearDef_1336 g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (matrixLinearDef_1408 f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (submodule_iff_lem_206.1 (matrix_linear_iff_of_submodule_lem_22.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : matrixLinearDef_1408 f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (submodule_iff_lem_206.1 (matrix_linear_iff_of_submodule_lem_22.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, matrix_linear_eq_zero_lem_772 hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (finrank_card_lt_lem_2 i₀ (by simp [matrixLinearDef_1336, Pi.single_apply, hi₀]))⟩

theorem finrank_card_le_of_submodule_lem {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ IsSubmoduleSubmoduleIffPred W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (matrixLinearDef_1336 g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (matrixLinearDef_1408 f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (submodule_iff_lem_206.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (matrixLinearDef_50 g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [matrixLinearDef_50, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : matrixLinearDef_1408 f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : matrixLinearDef_50 g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (submodule_iff_lem_206.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := finrank_card_lt_lem_2 (φ := matrixLinearDef_1336 g) i₀ (by simp [matrixLinearDef_1336, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := finrank_card_lt_lem_2 (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem det_ne_zero_of_fin_place_matrix_lem (bracket : MatrixLinearStruct192) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ IsSubmoduleSubmoduleIffPred W f g)
    (hdisj : Disjoint (logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g)) C)
    (hsup : IsSubmoduleSubmoduleIffPred W f g ≤ logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (h_mem_hyp_2074 : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => sumDef_378 f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => h_mem_hyp_2074 ▸ Submodule.subset_span (Set.mem_range_self a)
  intro diff_det_eq_of_matrix_lem_6
  obtain ⟨z, hz, h_step_hyp_58938⟩ := Matrix.exists_vecMul_eq_zero_iff.2 diff_det_eq_of_matrix_lem_6
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', matrixLinearDef_312 f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * sumDef_378 f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun h_step_hyp_58938 a'
    calc matrixLinearDef_312 f g (∑ a, z a • h a) (h a') = ∑ a, z a * matrixLinearDef_312 f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * sumDef_378 f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [matrix_linear_eq_lem_13696 bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have h_le_hyp_10038 : C ≤ LinearMap.ker (matrixLinearDef_312 f g (∑ a, z a • h a)) :=
    h_mem_hyp_2074 ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ logSumFinPlaceDef (IsSubmoduleSubmoduleIffPred W f g) (matrixLinearDef_312 f g) := by
    refine matrix_linear_iff_of_submodule_lem_22.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, submodule_eq_lem_326 f g r, (matrix_linear_iff_of_submodule_lem_22.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (h_le_hyp_10038 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.System

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.System

theorem matrix_linear_eq_lem_3734 : MatrixLinearStruct192 := by
  intro K ι _ _ _ f g v h core_arithmetic_eq_lem_15176 hh
  rw [matrix_linear_eq_lem_920, core_arithmetic_eq_lem_15176, hh, map_zero, map_zero, sub_zero, zero_add]

theorem matrix_linear_eq_lem_6236 : IsMatrixLinearEqPred762 := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨h_step_hyp_23680, h_step_hyp_48354⟩ := finrank_card_lt_lem hi₀ hsurj hinj
  set H := IsSubmoduleSubmoduleIffPred W f g
  set R := logSumFinPlaceDef H (matrixLinearDef_312 f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have h_le_hyp_9776 : C ≤ H := Submodule.map_subtype_le H q
  have h_step_hyp_3308 : R ≤ H := matrix_linear_le_of_submodule_lem_12 H _
  have h_le_hyp_8184 : H ≤ W := fun x hx => (submodule_iff_lem_206.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, polynomial_rings_eq_lem_3176, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR polynomial_rings_eq_lem_3176
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨h_step_hyp_55236, h_step_hyp_2978⟩ := finrank_card_le_of_submodule_lem hi₀ hinj h_le_hyp_9776
  obtain ⟨e, h_step_hyp_45142, he⟩ := hsurj (Pi.single i₀ 1)
  have h_step_hyp_54782 : sumDef_378 f g e = 1 := by
    simp only [sumDef_378, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [sumDef_378] at h_step_hyp_54782
  let h_le_hyp_9428 := Module.finBasis K R
  let coreArithmeticDef_2754 := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => h_le_hyp_9428 a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => coreArithmeticDef_2754 a
  have hu : Submodule.span K (Set.range u) = R := submodule_eq_lem_198 h_le_hyp_9428
  have hw : Submodule.span K (Set.range w) = C := submodule_eq_lem_198 coreArithmeticDef_2754
  have h_step_hyp_9060 : ∀ a, u a ∈ R := fun a => (h_le_hyp_9428 a).2
  have h_step_hyp_25626 : ∀ a, w a ∈ C := fun a => (coreArithmeticDef_2754 a).2
  have h_mem_hyp_2690 : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [h_step_hyp_3308 (h_step_hyp_9060 a), h_le_hyp_9776 (h_step_hyp_25626 a)]
  have h_lin_indep_hyp_52 : LinearIndependent K u := h_le_hyp_9428.linearIndependent.map' R.subtype R.ker_subtype
  have h_lin_indep_hyp_42 : LinearIndependent K w := coreArithmeticDef_2754.linearIndependent.map' C.subtype C.ker_subtype
  have h_submodule_hyp_22 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have h_disjoint_hyp_52 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (submodule_iff_lem_206.1 (sup_le h_step_hyp_3308 h_le_hyp_9776 hx)).2
    rw [← matrix_linear_eq_lem_6870, map_smul, matrix_linear_eq_lem_6870, h_step_hyp_54782, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, h_step_hyp_48354, h_step_hyp_2978, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h_lin_indep_hyp_52.sum_type h_lin_indep_hyp_42 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [h_submodule_hyp_22, Set.range_const]
    exact h_disjoint_hyp_52
  · rw [Set.Sum.elim_range, Submodule.span_union, h_submodule_hyp_22, Set.range_const]
    refine le_antisymm (sup_le (sup_le (h_step_hyp_3308.trans h_le_hyp_8184) (h_le_hyp_9776.trans h_le_hyp_8184))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 h_step_hyp_45142))) fun x hx => ?_
    have hxH : x - sumDef_378 f g x • e ∈ H := submodule_iff_lem_206.2 ⟨W.sub_mem hx (W.smul_mem _ h_step_hyp_45142), by
      rw [← matrix_linear_eq_lem_6870, map_sub, map_smul, matrix_linear_eq_lem_6870, matrix_linear_eq_lem_6870, h_step_hyp_54782, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨sumDef_378 f g x, rfl⟩ : sumDef_378 f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show IsSubmoduleMemPred (Submodule.span K (Set.range u))
    rw [hu]
    exact matrix_linear_prop_lem_2524 bracket hW
  · intro x
    exact (submodule_iff_lem_206.1 (h_mem_hyp_2690 x)).2
  · show sumDef_378 f g e ≠ 0
    rw [h_step_hyp_54782]
    exact one_ne_zero
  · intro a x
    exact (matrix_linear_eq_lem_13696 bracket (h_step_hyp_3308 (h_step_hyp_9060 a)) (h_mem_hyp_2690 x)).trans ((matrix_linear_iff_of_submodule_lem_22.1 (h_step_hyp_9060 a)).2 _ (h_mem_hyp_2690 x))
  · exact det_ne_zero_of_fin_place_matrix_lem bracket h_le_hyp_9776 hdisj hsup h_lin_indep_hyp_42 hw

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
