import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq200
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem mvpoly_poly_iff_lem_178 {𝔩 : Lie g} {Y : AbelianHeightsNs14 g ℂ} : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := matrix_linear_mem_of_submodule_matrix_lem_38 (U := 𝔩.toSubmodule)
theorem linear_recurrence_iff_lem_90 {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : AbelianHeightsNs14 g ℂ} (y : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔨 := mvpoly_poly_iff_lem_178.2 fun l => h (mvpoly_poly_iff_lem_178.1 y l)
theorem submodule_le_lem_112 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : OptimalSubvarieties.toC A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem matrix_linear_mem_of_submodule_lem_40 {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : AbelianHeightsNs14 g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (OptimalSubvarieties.toC A) ∈ V) {Y : AbelianHeightsNs14 g ℂ} (y : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩) : φ Y ∈ V := matrix_linear_mem_of_submodule_matrix_lem_44 (U := 𝔩.toSubmodule) φ V h Y y
theorem submodule_mem_lem_272 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem matrix_linear_eq_lem_6954 (A : AbelianHeightsNs14 g₀ ℚ) : OptimalSubvarieties.toC (up f A) = up f (OptimalSubvarieties.toC A) := matrix_eq_lem_1210 (Rat.castHom ℂ) A
theorem inj_iff_lem_12 (l : ℂ →ₗ[ℚ] ℚ) (Y : AbelianHeightsNs14 g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← matrix_inj_abs_le_lem (Rat.castHom ℂ), ← transpose_map]
  exact (MatrixLinearNs1842.G.matrix_eq_lem_2876 l _ _).trans (congrArg (· * _) (MatrixLinearNs1842.G.matrix_eq_lem_2970 l _ _))
theorem matrix_linear_iff_of_inj_lem_6 (hf : Function.Injective f) {𝔩 : Lie g₀} {A : AbelianHeightsNs14 g ℚ} : A ∈ matrixLinearDef_1424 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := matrixLinearDef_438 (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, tensor_liouville_eq_lem_944.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (matrix_linear_lt_lem_356 a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (matrix_lt_lem_112 c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, matrix_linear_mem_of_submodule_lem_232 x y, by rw [matrix_eq_lem_1118 hf, matrix_eq_lem_1118 hf, matrix_eq_lem_1712]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem matrix_linear_iff_of_inj_lem_8 (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : AbelianHeightsNs14 g ℂ} :
    Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixLinearDef_1424 f 𝔩) ↔ ∃ Y₀ ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => mvpoly_poly_iff_lem_178.2 fun l => (matrix_linear_iff_of_inj_lem_6 hf).2 ⟨_, mvpoly_poly_iff_lem_178.1 x l, by rw [e, inj_iff_lem_12]⟩⟩
  obtain ⟨a, x, e⟩ := matrix_linear_mem_of_submodule_lem_40 .id ((OptimalSubvarieties.core_arithmetic_le_lem 𝔩).map (coreArithmeticDef_2356 ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 hf).1 hA
    exact ⟨_, submodule_le_lem_112 x, (matrix_linear_eq_lem_6954 a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem matrix_linear_iff_lem_274 : TensorLiouvilleNs96 := fun g₀ g r f hf => ⟨inj_lt_lem_26 hf, fun R _ => ⟨core_arithmetic_eq_of_inj_lem_44 hf, matrix_eq_lem_804 f, fun j => by
    ext a; simp [low, convexMeasureDef_4, ih, one_apply, Pi.single_apply]⟩, fun R _ => core_arithmetic_eq_lem_22468 f,
  fun _ => ⟨fun _ => matrix_linear_iff_of_inj_lem_6 hf, fun _ => matrix_linear_iff_of_inj_lem_8 hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem submodule_matrix_iff_lem {A : AbelianHeightsNs14 g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := matrixLinearDef_438 (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, matrix_linear_mem_of_submodule_lem_232 x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (matrix_linear_mem_of_submodule_lem_232 y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem witt_subspace_eq_lem_3280 {Y : AbelianHeightsNs14 g ℂ} : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞, Y - a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (linear_recurrence_iff_lem_90 le_sup_left x) (linear_recurrence_iff_lem_90 le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (matrix_linear_mem_of_submodule_lem_40 .id (OptimalSubvarieties.core_arithmetic_le_lem 𝔞 ⊔ OptimalSubvarieties.core_arithmetic_le_lem 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (submodule_matrix_iff_lem h).1 hA
    exact Submodule.mem_sup.2 ⟨_, submodule_le_lem_112 x, _, submodule_le_lem_112 y, (MatrixLinearNs1842.G.matrix_eq_lem_2126 _ _).symm.trans (by simp [OptimalSubvarieties.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def coreArithmeticDef_1672 (f : Fin g₀ → Fin g) (A : AbelianHeightsNs14 g₀ R) : AbelianHeightsNs14 g R := up f A + (1 - up f 1)
theorem matrix_linear_eq_lem_9714 : coreArithmeticDef_1672 f (1 : AbelianHeightsNs14 g₀ R) = 1 := by simp [coreArithmeticDef_1672]
theorem matrix_linear_eq_of_matrix_lem_748 {S : Type} [CommRing S] (φ : R →+* S) (A : AbelianHeightsNs14 g₀ R) : (coreArithmeticDef_1672 f A).map φ = coreArithmeticDef_1672 f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [coreArithmeticDef_1672, map_add, map_sub, map_one]
  exact congrArg₂ _ (matrix_eq_lem_1210 φ A) (congrArg _ ((matrix_eq_lem_1210 φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem matrix_linear_eq_lem_6464 (A B : AbelianHeightsNs14 g₀ R) : coreArithmeticDef_1672 f A * up f B = up f (A * B) := by simp [coreArithmeticDef_1672, add_mul, sub_mul, matrix_eq_lem_1118 hf]
theorem matrix_linear_eq_lem_3388 (A B : AbelianHeightsNs14 g₀ R) : up f A * coreArithmeticDef_1672 f B = up f (A * B) := by simp [coreArithmeticDef_1672, mul_add, mul_sub, matrix_eq_lem_1118 hf]
theorem matrix_linear_mem_lem_2018 (A B : AbelianHeightsNs14 g₀ R) : coreArithmeticDef_1672 f A * coreArithmeticDef_1672 f B = coreArithmeticDef_1672 f (A * B) := by
  rw [coreArithmeticDef_1672, add_mul, sub_mul, matrix_linear_eq_lem_3388 hf, matrix_linear_eq_lem_3388 hf]; simp [coreArithmeticDef_1672]
theorem submodule_abs_mem_lem_4 {A : AbelianHeightsNs14 g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : coreArithmeticDef_1672 f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (coreArithmeticDef_1672 f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [coreArithmeticDef_1672, core_arithmetic_eq_lem_2012, add_mul, sub_mul, core_arithmetic_eq_lem_14792 (core_arithmetic_eq_lem_17628 f)]
  rw [e, add_mul, sub_mul, matrix_linear_eq_lem_3388 hf, matrix_linear_eq_lem_3388 hf, h, coreArithmeticDef_1672, mul_add, mul_sub, tensor_liouville_le_lem_250 (matrix_eq_lem_804 f), tensor_liouville_le_lem_250 (matrix_eq_lem_804 f)]
  simp
theorem matrix_linear_eq_lem_6284 : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (primeDef g₀ r R + pp g₀ r R) = primeDef g r R + pp g r R := by rw [matrix_eq_lem_330, matrix_eq_lem_330, core_arithmetic_eq_lem_5634, core_arithmetic_eq_lem_11500]
  rwa [matrix_linear_lt_lem_356, core_arithmetic_eq_of_inj_lem_60 hf, add_right_inj] at a
variable {n : AbelianHeightsNs14 (g + r) R} {A : AbelianHeightsNs14 (g₀ + r) R} {c : R} (k : MatrixLinearSpanNs2 0 n)
include k
theorem matrix_linear_eq_lem_13582 (o : (convexMeasureDef_4 R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * primeDef g₀ r R = c • primeDef g₀ r R) :
    up (ih r f) A * n = c • (primeDef g r R * n) := by
  have e : up (ih r f) 1 * n = primeDef g r R * n := by
    rw [submodule_eq_lem_2, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← matrix_eq_lem_1118 (inj_lt_lem_26 hf), mul_assoc, e, ← mul_assoc, submodule_eq_lem_266 (core_arithmetic_lt_of_inj_lem hf), hA, matrix_lt_lem_112, core_arithmetic_eq_of_inj_lem_60 hf, smul_mul_assoc]
theorem matrix_linear_eq_lem_6876 (o : n * convexMeasureDef_4 R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [submodule_eq_lem_2, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← matrix_eq_lem_1118 (inj_lt_lem_26 hf), ← mul_assoc, e, mul_assoc, core_arithmetic_eq_lem_25020 (core_arithmetic_lt_of_inj_lem hf), hA, matrix_lt_lem_112, matrix_linear_eq_lem_6284 hf, mul_smul_comm]
end

def IsInjEqZeroPred (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, MatrixLinearSpanNs2 0 n ∧ primeDef g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (convexMeasureDef_4 ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * convexMeasureDef_4 ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_step_hyp_35684 : Lie (g + r)}
include hf
theorem matrix_linear_exists_lem_826 (h : IsInjEqZeroPred f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, IsTensorLiouvilleExistsPred10 A) :
    ∀ a ∈ matrixLinearDef_1424 (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hf)).1 x
  obtain ⟨c, k⟩ := MatrixLinearNs1842.G.polynomial_rings_ne_zero_lem_164.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [matrix_linear_eq_lem_13582 hf h1 h3 k.2, matrix_linear_eq_lem_6876 hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem submodule_eq_lem_298 {𝔩 : Lie g₀} {N : ℕ} (h : MatrixLinearNs1724 𝔩.toSubmodule N) : MatrixLinearNs1724 (matrixLinearDef_1424 f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 hf).1 hA
  change coreArithmeticDef_2356 ℚ f a ∈ _
  refine submodule_mem_lem_272 _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(matrix_linear_iff_of_inj_lem_6 hf).2 ⟨_, y, rfl⟩, up f B, polynomial_rings_le_lem_1166 hf b, matrix_eq_lem_1210 (Int.castRingHom ℚ) B⟩
theorem norm_ne_zero_of_deriv_inj_lem (h : IsInjEqZeroPred f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, IsTensorLiouvilleExistsPred10 A) {N : ℕ} (s : MatrixLinearNs466 𝔞 N) (s' : MatrixLinearNs1724 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) ∧ MatrixLinearNs466 𝔮 N ∧ ∀ Y, Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔮 ↔ ∃ A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞, Y - up (ih r f) A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 := by
  have b := matrix_linear_exists_lem_826 hf h ha
  have hi := inj_lt_lem_26 (r := r) hf
  refine ⟨matrixLinearDef_1424 (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (witt_subspace_eq_lem_3280 b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (matrix_linear_iff_of_inj_lem_8 hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (submodule_matrix_iff_lem b).1 hA
    obtain ⟨a, x, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 hi).1 x'
    obtain ⟨c, k⟩ := MatrixLinearNs1842.G.polynomial_rings_ne_zero_lem_164.1 (ha a x)
    exact MatrixLinearNs1842.G.polynomial_rings_ne_zero_lem_164.2 ⟨_, by simpa using (core_arithmetic_eq_of_inj_lem_34 hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨coreArithmeticDef_1672 (ih r f) δ.1, submodule_abs_mem_lem_4 hi δ.2⟩ : IsMultiplicativeSpectrumPoint (g + r))⁻¹ = ⟨coreArithmeticDef_1672 (ih r f) δ⁻¹.1, submodule_abs_mem_lem_4 hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((matrix_linear_mem_lem_2018 hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans matrix_linear_eq_lem_9714)))
    have artin_galois_eq_lem_1714 : ∀ A : AbelianHeightsNs14 (g₀ + r) ℤ, combinatoricsGraphDef_32 (coreArithmeticDef_1672 (ih r f) A) = coreArithmeticDef_1672 (ih r f) (combinatoricsGraphDef_32 A) := matrix_linear_eq_of_matrix_lem_748 (Int.castRingHom ℚ)
    refine ⟨⟨coreArithmeticDef_1672 (ih r f) δ.1, submodule_abs_mem_lem_4 hi δ.2⟩, MatrixLinearNs1842.G.matrix_linear_iff_lem_364.2 ?_, fun A hA => ?_⟩
    · rw [← core_arithmetic_eq_of_inj_lem_60 hf]; exact (matrix_linear_eq_lem_6464 hi _ _).trans (congrArg _ (MatrixLinearNs1842.G.matrix_linear_iff_lem_364.1 hδ))
    simp only [inv, artin_galois_eq_lem_1714]
    obtain ⟨_, x', y⟩ := (submodule_matrix_iff_lem b).1 hA
    obtain ⟨a, x, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 hi).1 x'
    rw [← add_sub_cancel (coreArithmeticDef_2356 ℚ (ih r f) a) A]
    refine add_mem (submodule_mem_lem_272 _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((matrix_linear_iff_of_inj_lem_6 hi).2 ⟨_, x, rfl⟩), up _ B, polynomial_rings_le_lem_1166 hi b, ?_⟩
      exact (matrix_eq_lem_1210 (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← matrix_linear_eq_lem_3388 hi, ← matrix_linear_eq_lem_6464 hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := matrixLinearDef_1424 (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : coreArithmeticDef_1672 (ih r f) (combinatoricsGraphDef_32 δ.1) * n = n := by
        rw [coreArithmeticDef_1672, add_mul, sub_mul, matrix_linear_eq_lem_13582 (A := combinatoricsGraphDef_32 δ.1) hf h1 h3 ((MatrixLinearNs1842.G.matrix_linear_eq_lem_12212 hδ).trans (one_smul _ _).symm),
          matrix_linear_eq_lem_13582 hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, coreArithmeticDef_1672, mul_add, mul_sub, matrix_linear_eq_lem_6876 (A := combinatoricsGraphDef_32 δ⁻¹.1) hf h1 h4 ((MatrixLinearNs1842.G.matrix_linear_eq_lem_8662 (MatrixLinearNs1842.G.matrix_linear_eq_lem_3084 hδ)).trans (one_smul _ _).symm),
        matrix_linear_eq_lem_6876 hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (matrix_linear_iff_of_inj_lem_8 hi).1 x
    exact ⟨a', x', y⟩
end

def linear_recurrence_eq_lem_10 (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem inj_lt_lem_24 {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (linear_recurrence_eq_lem_10 f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [linear_recurrence_eq_lem_10, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem matrix_linear_prop_lem_2516 (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (linear_recurrence_eq_lem_10 f) ∘ MatrixLinearNs1842.primeDef_258 (g := g₀) (r := r) b = MatrixLinearNs1842.primeDef_258 b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, linear_recurrence_eq_lem_10, MatrixLinearNs1842.primeDef_258, convex_measure_eq_lem_4402, -Fin.natAdd_eq_addNat]
theorem matrix_linear_eq_lem_8446 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : AbelianHeightsNs14 (g₀ + r) R) :
    up (ih (r + r) (linear_recurrence_eq_lem_10 f)) (matrixLinearDef_806 A B) = matrixLinearDef_806 (up (ih r f) A) (up (ih r f) B) := by
  simp only [core_arithmetic_eq_lem_7274, matrix_linear_lt_lem_356, core_arithmetic_eq_lem_5634, matrix_linear_prop_lem_2516]
theorem matrix_linear_eq_lem_11958 {R : Type} [CommRing R] {A B A' B' : AbelianHeightsNs14 (g + r) R} (e : matrixLinearDef_806 A B = matrixLinearDef_806 A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem matrix_linear_eq_zero_lem_938 {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : AbelianHeightsNs14 G ℚ} (a : X * convexMeasureDef_4 ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * convexMeasureDef_4 ℚ (F ∘ Fin.natAdd g₀) = 0) : X * convexMeasureDef_4 ℚ F = 0 := by
  rw [← abs_lt_lem_528, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← core_arithmetic_eq_lem_9026 g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem matrix_linear_prop_lem_1118 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : IsInjEqZeroPred f 𝔫) (b : Bool) :
    IsInjEqZeroPred (r := r + r) (linear_recurrence_eq_lem_10 f) (matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_36 b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : AbelianHeightsNs14 (g + r) ℚ, n * convexMeasureDef_4 ℚ (Fin.castAdd r ∘ f) = 0 →
      up (MatrixLinearNs1842.primeDef_258 b) n * convexMeasureDef_4 ℚ (Fin.castAdd (r + r) ∘ linear_recurrence_eq_lem_10 f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ linear_recurrence_eq_lem_10 f) ∘ Fin.castAdd g₀ = MatrixLinearNs1842.primeDef_258 false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [linear_recurrence_eq_lem_10, MatrixLinearNs1842.primeDef_258, convex_measure_eq_lem_4402, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ linear_recurrence_eq_lem_10 f) ∘ Fin.natAdd g₀ = MatrixLinearNs1842.primeDef_258 true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [linear_recurrence_eq_lem_10, MatrixLinearNs1842.primeDef_258, convex_measure_eq_lem_4402, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (MatrixLinearNs1842.primeDef_258 b) n * convexMeasureDef_4 ℚ (MatrixLinearNs1842.primeDef_258 b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← abs_lt_lem_528, up, Matrix.mul_assoc, ← Matrix.mul_assoc (convexMeasureDef_4 ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [core_arithmetic_eq_of_inj_lem_44 (inj_lt_lem_36 _), abs_eq_zero_lem_196 core_arithmetic_ne_lem_94, abs_eq_zero_lem_196 fun x y => (core_arithmetic_ne_lem_94 y x).symm, Matrix.mul_assoc, e]
    exact matrix_linear_eq_zero_lem_938 (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨polynomial_rings_eq_lem_2570 h1.1, by rw [submodule_eq_lem_266 (core_arithmetic_lt_lem_68 b), h1.2, zero_smul, zero_smul, tensor_liouville_eq_lem_944]⟩, (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_36 b)).2 ⟨_, h2, by
    rw [core_arithmetic_eq_lem_25096 (core_arithmetic_lt_lem_68 b), core_arithmetic_eq_lem_13406 (core_arithmetic_lt_lem_68 b), matrix_linear_lt_lem_356]⟩, ?_, key n h4⟩
  simpa [core_arithmetic_eq_lem_2012] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem matrix_linear_eq_zero_of_diff_lem {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_step_hyp_35684 : Lie (g + r)} (h : IsInjEqZeroPred f 𝔫) (h' : IsInjEqZeroPred f h_step_hyp_35684)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, IsTensorLiouvilleExistsPred10 A) {N : ℕ} (s : MatrixLinearNs466 𝔞 N) (t : MatrixLinearNs1724 𝔫.toSubmodule N)
    (t' : MatrixLinearNs1724 h_step_hyp_35684.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) ∧ MatrixLinearNs466 𝔮 N ∧
      ∀ Y' Y : AbelianHeightsNs14 (g + r) ℂ, matrixLinearDef_806 Y' Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔮 ↔ ∃ A' A : AbelianHeightsNs14 (g₀ + r) ℂ, matrixLinearDef_806 A' A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞 ∧
        Y' - up (ih r f) A' ∈ OptimalSubvarieties.core_arithmetic_le_lem h_step_hyp_35684 ∧ Y - up (ih r f) A ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 := by
  have b : ∀ a ∈ matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 false) h_step_hyp_35684, ∀ n ∈ matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 true) 𝔫, a * n - n * a ∈ matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_36 _)).1 x
    obtain ⟨n, -, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_36 _)).1 y
    rw [matrix_eq_zero_lem_82 core_arithmetic_ne_lem_94, matrix_eq_zero_lem_82 fun x y => (core_arithmetic_ne_lem_94 y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := norm_ne_zero_of_deriv_inj_lem (r := r + r) (𝔫 := matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 false) h_step_hyp_35684 ⊔ matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 true) 𝔫) (inj_lt_lem_24 hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (submodule_matrix_iff_lem b).1 y
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := matrix_linear_prop_lem_1118 h' false a x
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := matrix_linear_prop_lem_1118 h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add mvpoly_poly_eq_lem_1986, (submodule_matrix_iff_lem b).2 ⟨_, a2, by convert polynomial_rings_eq_lem_4406 using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, polynomial_rings_eq_lem_3516, add_zero], by rw [Matrix.add_mul, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (submodule_matrix_iff_lem b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (submodule_eq_lem_298 (inj_lt_lem_36 _) t' x)) (Submodule.span_mono ?_ (submodule_eq_lem_298 (inj_lt_lem_36 _) t y))
    · exact fun _ w => ⟨le_sup_left (b := matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := matrixLinearDef_1424 (MatrixLinearNs1842.primeDef_258 false) h_step_hyp_35684) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (witt_subspace_eq_lem_3280 b).2
    ⟨_, (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_36 _)).2 ⟨_, y', rfl⟩, (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_36 _)).2 ⟨_, y, by
      simp only [matrix_linear_eq_lem_8446]; simp only [core_arithmetic_eq_lem_7274, matrix_eq_lem_1712]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, core_arithmetic_le_lem_1694, y2⟩ := (witt_subspace_eq_lem_3280 b).1 y
  obtain ⟨n', y', rfl⟩ := (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_36 _)).1 core_arithmetic_le_lem_1694
  obtain ⟨n, y, w⟩ := (matrix_linear_iff_of_inj_lem_8 (inj_lt_lem_36 _)).1 y2
  have hi := inj_lt_lem_26 (r := r + r) (inj_lt_lem_24 hf)
  have abelianHeightsDef_260 : up (ih (r + r) (linear_recurrence_eq_lem_10 f)) A = matrixLinearDef_806 (Y' - n') (Y - n) := by
    simp only [core_arithmetic_eq_lem_7274, matrix_eq_lem_1712] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (linear_recurrence_eq_lem_10 f)) (1 : AbelianHeightsNs14 _ ℂ) = matrixLinearDef_806 (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← matrix_linear_eq_lem_8446, matrixLinearDef_806, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have complexAnalyticDef_38 : up (ih (r + r) (linear_recurrence_eq_lem_10 f)) A = matrixLinearDef_806 (up (ih r f) ((convexMeasureDef_4 ℂ (ih r f))ᵀ * (Y' - n') * convexMeasureDef_4 ℂ (ih r f)))
      (up (ih r f) ((convexMeasureDef_4 ℂ (ih r f))ᵀ * (Y - n) * convexMeasureDef_4 ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← matrix_eq_lem_1118 hi, ← matrix_eq_lem_1118 hi, abelianHeightsDef_260, o]
    simp only [core_arithmetic_eq_lem_7274, add_mul, mul_add, matrix_eq_lem_1118 (inj_lt_lem_36 _), matrix_eq_zero_lem_82 core_arithmetic_ne_lem_94, matrix_eq_zero_lem_82 fun x y => (core_arithmetic_ne_lem_94 y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := matrix_linear_eq_lem_11958 (abelianHeightsDef_260.symm.trans complexAnalyticDef_38)
  rw [← matrix_linear_eq_lem_8446] at complexAnalyticDef_38
  exact ⟨_, _, polynomial_rings_eq_lem_1100 hi complexAnalyticDef_38 ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end OptimalSubvarieties.MatrixLinearNs1698
