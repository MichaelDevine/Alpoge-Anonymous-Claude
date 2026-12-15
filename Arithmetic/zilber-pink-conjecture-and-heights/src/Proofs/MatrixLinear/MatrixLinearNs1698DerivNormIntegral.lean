import Proofs.MatrixLinear.MatrixLinearNs1698MvpolyPolyIff
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def deriv_norm_integral_le_lem_2 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : AbelianHeightsNs14 g R →ₗ[R] AbelianHeightsNs14 g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem poly_prod_mem_lem_4 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : AbelianHeightsNs14 g R) : deriv_norm_integral_le_lem_2 f A = (convexMeasureDef_4 R f)ᵀ * A * convexMeasureDef_4 R f := by
  rw [inj_eq_of_matrix_lem, matrix_eq_lem_200]; rfl
theorem matrix_linear_eq_of_inj_lem_14 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : AbelianHeightsNs14 g₀ R) :
    deriv_norm_integral_le_lem_2 f (up f A) = A := (poly_prod_mem_lem_4 _ _).trans (matrix_inj_eq_lem_46 hf A)
theorem matrix_linear_eq_lem_10294 {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : AbelianHeightsNs14 g R) (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) :
    deriv_norm_integral_le_lem_2 (ih r f) (linearRecurrenceDef c a v S) = linearRecurrenceDef c (deriv_norm_integral_le_lem_2 f a) ((convexMeasureDef_4 R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (matrix_linear_eq_lem_9940 g₀ r x) = matrix_linear_eq_lem_9940 g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [matrix_linear_eq_lem_9940, ih]
  have w : ((convexMeasureDef_4 R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← inj_eq_of_matrix_lem, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, matrix_eq_lem_804]
  ext x y
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g₀ r).surjective y
  change linearRecurrenceDef c a v S _ _ = _
  rw [e, e, linearRecurrenceDef, linearRecurrenceDef, diff_deriv_eq_lem_2, diff_deriv_eq_lem_2, w, matrix_eq_lem_200]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem matrix_linear_eq_lem_764 {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : AbelianHeightsNs14 g₁ R) (v : OptimalSubvarieties.MatrixLinearNs2262 g₁ r R) (S : MatrixLinearNs1734 r R) : deriv_norm_integral_le_lem_2 (ih r f) (up (ih r h) (linearRecurrenceDef c a v S)) = linearRecurrenceDef c 0 0 S := by
  rw [core_arithmetic_eq_lem_22468, matrix_linear_eq_lem_10294, poly_prod_mem_lem_4, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, abs_eq_zero_lem_196 d]
  simp
theorem matrix_linear_eq_lem_11172 (f : Fin g₀ → Fin g) (A : AbelianHeightsNs14 g ℚ) : deriv_norm_integral_le_lem_2 f (OptimalSubvarieties.toC A) = OptimalSubvarieties.toC (deriv_norm_integral_le_lem_2 f A) := rfl
theorem matrix_linear_eq_lem_2984 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AbelianHeightsNs14 g ℂ) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ) :
    (linearRecurrenceDef c a v S).map l = linearRecurrenceDef (l c) (a.map l) (v.map l) (S.map l) := matrix_linear_eq_lem_10452 c a v S l.toAddMonoidHom
theorem matrix_linear_eq_lem_10068 (c : ℚ) (a : AbelianHeightsNs14 g ℚ) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    OptimalSubvarieties.toC (linearRecurrenceDef c a v S) = linearRecurrenceDef (c : ℂ) (coreArithmeticDef_926 ℂ a) (coreArithmeticDef_926 ℂ v) (coreArithmeticDef_926 ℂ S) := matrix_linear_eq_lem_10452 c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem submodule_abs_eq_lem_4 {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : PolynomialRingsNs2078 𝔲) {S : MatrixLinearNs1734 r K} (x : S ∈ submoduleMatrixSubmoduleDef K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem submodule_ne_of_matrix_lem {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : submoduleMatrixSubmoduleDef K U ≤ submoduleMatrixSubmoduleDef K V :=
  Submodule.span_mono (Set.image_mono h)
theorem zmod_ne_lem_10 (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem matrix_linear_ne_lem_64 {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using zmod_ne_lem_10 _ _

section
variable (E : Ext)
include E
theorem core_arithmetic_iff_lem_988 {𝔲 : Sub r} {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ subsetEqualIndicator g 𝔲 ↔ ∃ S ∈ 𝔲, A = linearRecurrenceDef 0 0 0 S := (E.artin_galois_le_lem_818.1 g r).2.2.1 𝔲 A
theorem matrix_linear_iff_lem_1254 {𝔲 : Sub r} {Y : AbelianHeightsNs14 (g + r) ℂ} : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g 𝔲) ↔ ∃ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, Y = linearRecurrenceDef 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => mvpoly_poly_iff_lem_178.2 fun l => (core_arithmetic_iff_lem_988 E).2 ⟨_, matrix_linear_mem_of_submodule_matrix_lem_38.1 x l, by rw [e, matrix_linear_eq_lem_2984]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 a
    exact ⟨_, submodule_matrix_mem_lem_40 s, by rw [matrix_linear_eq_lem_10068]; simp⟩
  | zero => exact ⟨0, zero_mem _, (matrix_linear_eq_zero_lem_534 E.artin_galois_le_lem_818.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [matrix_linear_eq_lem_9388 _ _ _ _ _ E.artin_galois_le_lem_818.1]⟩
theorem shift {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) : T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r ∧
    tau_2 (T + IsMatrixCoeffMatrixEqZeroPred g S) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (T + IsMatrixCoeffMatrixEqZeroPred g S) = polynomial_rings_eq_lem_2610 T ∧ matrixLinearDef_1370 (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrixLinearDef_1370 T + S ∧
    matrixLinearDef_1292 (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrixLinearDef_1292 T + linearRecurrenceDef 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, abelian_heights_eq_lem_2914, val_fld_1812, -⟩ := E.artin_galois_le_lem_818
  obtain ⟨-, a, -, b⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(val_fld_1812 g r _ c).2.2.1, (val_fld_1812 g r T hT).2.2.1, matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem artin_galois_eq_of_prime_lem_122 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) :
    ∃ X ∈ absDef_574 g r, matrixLinearDef_1292 X = matrixLinearDef_1292 T + linearRecurrenceDef 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem matrix_linear_exists_lem_1000 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : ∃ v S, S.IsSymm ∧ matrixLinearDef_1292 T = linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) v S ∧
    matrixLinearDef_1292 T - I • OptimalSubvarieties.toC (IsConvexMeasureLtPred g r) = linearRecurrenceDef 0 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) v S := by
  obtain ⟨m1, -, abelian_heights_eq_lem_2914, val_fld_1812, -⟩ := E.artin_galois_le_lem_818
  refine ⟨_, _, ?_, (val_fld_1812 g r T hT).2.2.1, ?_⟩
  · exact (((abelian_heights_eq_lem_2914 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(val_fld_1812 g r T hT).2.2.1, IsConvexMeasureLtPred, matrix_linear_eq_lem_10068, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} {L : Sub r} (t : CoreArithmeticNs1322 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef c a v S := ((E.artin_galois_le_lem_818.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem matrix_linear_iff_lem_86 {A : AbelianHeightsNs14 (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem matrix_linear_mem_lem_2434 {T : ArtinGaloisNs1088 (g + r)} (h : OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T) :
    matrixLinearDef_1292 T - I • OptimalSubvarieties.toC (IsConvexMeasureLtPred g r) ∈ OptimalSubvarieties.core_arithmetic_le_lem (mk false 𝔨 B L) := mvpoly_poly_iff_lem_178.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := matrix_linear_exists_lem_1000 E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (mvpoly_poly_iff_lem_178.1 h.2.2 l)
  rw [a, matrix_linear_eq_lem_2984, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1] at e
  rw [b, matrix_linear_eq_lem_2984, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (matrix_linear_iff_lem_86 E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem matrix_linear_prop_of_inj_lem_20 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    IsInjEqZeroPred f (matrixLinearDef_1424 (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, core_arithmetic_le_lem_1694, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (matrix_linear_iff_lem_86 E t).1 core_arithmetic_le_lem_1694
  have k : MatrixLinearSpanNs2 0 (linearRecurrenceDef 0 a v S) := by simpa using core_arithmetic_eq_lem_860 0 a v S E.artin_galois_le_lem_818.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.artin_galois_le_lem_818.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) MatrixLinearNs1842.G.tendsto_sum_mem_lem_12
  rw [sum_iff_lem_14, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨core_arithmetic_eq_of_inj_lem_34 hh k, (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hh)).2 ⟨_, (matrix_linear_iff_lem_86 E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, abs_eq_zero_lem_196 (matrix_linear_ne_lem_64 d)],
    by simp [up, Matrix.mul_assoc, abs_eq_zero_lem_196 fun x y => (matrix_linear_ne_lem_64 d y x).symm]⟩
  rw [core_arithmetic_eq_lem_25096 (core_arithmetic_lt_of_inj_lem hh), core_arithmetic_eq_lem_13406 (core_arithmetic_lt_of_inj_lem hh), ← matrix_linear_lt_lem_356, add_comm (primeDef g r ℚ * _)]
  simpa [matrixLinearDef_962] using congrArg (up (ih r h)) b
theorem matrix_linear_mem_of_inj_lem_2 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : AbelianHeightsNs14 (G + r) ℂ} (y : n ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrixLinearDef_1424 (ih r h) (mk false 𝔨 B L))) : deriv_norm_integral_le_lem_2 (ih r f) n ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g₀ L) :=
  matrix_linear_mem_of_submodule_lem_40 (deriv_norm_integral_le_lem_2 (ih r f)) (OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (matrix_linear_iff_lem_86 E t).1 y
    rw [matrix_linear_eq_lem_11172, matrix_linear_eq_lem_764 d]
    exact submodule_le_lem_112 ((core_arithmetic_iff_lem_988 E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem submodule_eq_lem_36 {N : ℕ} (t : IsSubmoduleSubmoduleEqPred N 𝔨 B L) : MatrixLinearNs1724 (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (matrix_linear_iff_lem_86 E t.1).1 x0
  let φ : (AbelianHeightsNs14 g ℚ × OptimalSubvarieties.MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ) →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ := ⟨⟨fun p => linearRecurrenceDef 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ E.artin_galois_le_lem_818.1]⟩, fun c p => by simp [matrix_linear_eq_lem_9388 _ _ _ _ _ E.artin_galois_le_lem_818.1]⟩
  have key : ∀ (a : AbelianHeightsNs14 g ℤ) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : AbelianHeightsNs14 (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        linearRecurrenceDef 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha core_arithmetic_eq_lem_15176 hS => by
    refine ⟨reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
      obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
      simp only [linearRecurrenceDef, diff_deriv_eq_lem_2, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, core_arithmetic_eq_lem_15176, hS]
  have e : linearRecurrenceDef 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (submodule_mem_lem_272 (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (submodule_mem_lem_272 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (submodule_mem_lem_272 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(matrix_linear_iff_lem_86 E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(matrix_linear_iff_lem_86 E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(matrix_linear_iff_lem_86 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end OptimalSubvarieties.MatrixLinearNs1698
