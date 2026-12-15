import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232
import Proofs.MatrixLinear.ConvexMeasureNs386CoreArithmetic62

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs992
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_mem_of_submodule_matrix_lem_38 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ submoduleMatrixSubmoduleDef ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := ConvexMeasureNs386.supp_iff_lem_4
theorem mvpoly_poly_iff_lem_178 {G : ℕ} {𝔩 : Lie G} {Y : AbelianHeightsNs14 G ℂ} : Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  matrix_linear_mem_of_submodule_matrix_lem_38 (U := 𝔩.toSubmodule)
theorem matrix_eq_lem_2970 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AbelianHeightsNs14 G ℚ) (Y : AbelianHeightsNs14 G ℂ) : (OptimalSubvarieties.toC A * Y).map l = A * Y.map l :=
  ConvexMeasureNs386.matrix_linear_eq_of_matrix_lem_1062 l A Y
theorem matrix_eq_lem_2876 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AbelianHeightsNs14 G ℚ) (Y : AbelianHeightsNs14 G ℂ) : (Y * OptimalSubvarieties.toC A).map l = Y.map l * A :=
  ConvexMeasureNs386.matrix_linear_eq_of_matrix_lem_810 l Y A
theorem matrix_linear_eq_lem_6362 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AbelianHeightsNs14 G ℚ) (Y : AbelianHeightsNs14 G ℂ) :
    (Y * OptimalSubvarieties.toC A - OptimalSubvarieties.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← matrix_eq_lem_2970, ← matrix_eq_lem_2876]
  ext; simp
theorem abs_lt_lem_276 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem mvpoly_poly_coeff_lt_lem_20 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : AbelianHeightsNs14 G R} (h : PolynomialRingsNs660 A) :
    PolynomialRingsNs660 (A.map f) := by
  have := congrArg (fun B : AbelianHeightsNs14 G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, abs_lt_lem_276, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem matrix_linear_eq_lem_11670 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : AbelianHeightsNs14 G ℂ} (h : PolynomialRingsNs660 Y) : PolynomialRingsNs660 (Y.map l) := by
  have e : J (Fin G) ℂ = OptimalSubvarieties.toC (J (Fin G) ℚ) := (abs_lt_lem_276 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : AbelianHeightsNs14 G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, matrix_eq_lem_2970, matrix_eq_lem_2876, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def matrix_linear_eq_of_matrix_lem_4 (g r : ℕ) : Lie (g + r) where
  carrier := {A | IsTensorLiouvilleExistsPred10 A}
  zero_mem' := ⟨by simp [PolynomialRingsNs660], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold PolynomialRingsNs660 at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold PolynomialRingsNs660 at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold PolynomialRingsNs660 at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem core_arithmetic_eq_lem_3338 {R : Type} [Field R] (S : MatrixLinearNs1734 r R) : linearRecurrenceDef (0 : R) 0 (0 : MatrixLinearNs2262 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j
  simp only [linearRecurrenceDef, core_arithmetic_eq_lem_17920, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [matrix_linear_eq_lem_9940]
theorem matrix_linear_eq_lem_10452 {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : MatrixLinearNs1734 r R) :
    (linearRecurrenceDef (0 : R) 0 (0 : MatrixLinearNs2262 g r R) S).map f = linearRecurrenceDef (0 : R') 0 (0 : MatrixLinearNs2262 g r R') (S.map f) := by
  rw [core_arithmetic_eq_lem_3338, core_arithmetic_eq_lem_3338]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_64 {G : ℕ} (T S : ArtinGaloisNs1088 G) : matrixDef_792 T * (fromBlocks 0 S 0 0 : AbelianHeightsNs14 G ℂ) * matrixDef_106 T = S := by
  simp [matrixDef_792, matrixDef_106, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem matrix_linear_eq_lem_11170 {G : ℕ} {T : ArtinGaloisNs1088 G} (hT : T.IsSymm) {A : AbelianHeightsNs14 G ℂ} (h : PolynomialRingsNs660 A) : (matrixDef_792 T * A * matrixDef_106 T).IsSymm := by
  have e : matrixDef_792 T = (matrixDef_106 T)ᵀ * J (Fin G) ℂ := by
    simp [matrixDef_792, matrixDef_106, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def submoduleMatrixDef_6 (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def matrixLinearDef_1476 (g r : ℕ) : ArtinGaloisNs1088 r →ₗ[ℂ] ArtinGaloisNs1088 (g + r) where
  toFun := IsMatrixCoeffMatrixEqZeroPred g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [IsMatrixCoeffMatrixEqZeroPred]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [IsMatrixCoeffMatrixEqZeroPred]

theorem submodule_abs_eq_lem_30 {T : ArtinGaloisNs1088 (g + r)} (hT : T.IsSymm) : finrankDef_12 (matrix_linear_eq_of_matrix_lem_4 g r) T = (g + r) * (g + r + 1) / 2 := by
  refine ConvexMeasureNs386.finrank_eq_of_submodule_matrix_lem _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact matrix_linear_eq_lem_11170 hT (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ submoduleMatrixSubmoduleDef ℂ (submoduleMatrixDef_6 (g + r)) := matrix_linear_mem_of_submodule_matrix_lem_38.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [PolynomialRingsNs660, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [OptimalSubvarieties.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), polynomial_rings_eq_of_mvpoly_poly_lem_64]

theorem finrank_matrix_eq_lem_8 (m1 : IsMatrixLinearIffPred110) (𝔲 : Sub r) (T : ArtinGaloisNs1088 (g + r)) : finrankDef_12 (subsetEqualIndicator g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : MatrixLinearNs1734 r ℚ, (matrixDef_792 T * (OptimalSubvarieties.toC (linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℚ) S) : AbelianHeightsNs14 (g + r) ℂ) : Matrix (Fin (g + r)) (artinGaloisDef_1040 (g + r)) ℂ) * matrixDef_106 T =
      matrixLinearDef_1476 g r (S.map Rat.cast) := fun S => by
    rw [OptimalSubvarieties.toC, matrix_linear_eq_lem_10452 _ Rat.cast_zero, core_arithmetic_eq_lem_3338, polynomial_rings_eq_of_mvpoly_poly_lem_64]; rfl
  have e : (fun A : AbelianHeightsNs14 (g + r) ℚ => (matrixDef_792 T * OptimalSubvarieties.toC A : Matrix (Fin (g + r)) (artinGaloisDef_1040 (g + r)) ℂ) * matrixDef_106 T) '' (subsetEqualIndicator g 𝔲 : Set (AbelianHeightsNs14 (g + r) ℚ)) =
      matrixLinearDef_1476 g r '' ((fun A : MatrixLinearNs1734 r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (MatrixLinearNs1734 r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (matrixLinearDef_1476 g r) := fun S S' h => by
    ext i j
    simpa [matrixLinearDef_1476, IsMatrixCoeffMatrixEqZeroPred] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [finrankDef_12, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact ConvexMeasureNs386.finrank_card_supp_exists_lem 𝔲
theorem matrix_linear_iff_lem_1254 (m1 : IsMatrixLinearIffPred110) (𝔲 : Sub r) (Y : AbelianHeightsNs14 (g + r) ℂ) :
    Y ∈ OptimalSubvarieties.core_arithmetic_le_lem (subsetEqualIndicator g 𝔲) ↔ ∃ S ∈ submoduleMatrixSubmoduleDef ℂ 𝔲, Y = linearRecurrenceDef 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : MatrixLinearNs1734 r ℂ), linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) S + t • linearRecurrenceDef 0 0 0 S' = linearRecurrenceDef 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : linearRecurrenceDef (0 : ℂ) 0 (0 : MatrixLinearNs2262 g r ℂ) 0 = 0 := by rw [core_arithmetic_eq_lem_3338]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, matrix_linear_eq_lem_10452 _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact mvpoly_poly_iff_lem_178.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, matrix_linear_mem_of_submodule_matrix_lem_38.1 hS l, matrix_linear_eq_lem_10452 _ (map_zero l) S⟩

theorem matrix_linear_iff_lem_292 {G : ℕ} {𝒮 : Set (Lie G)} {A : AbelianHeightsNs14 G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem matrix_linear_mem_lem_2258 (l1 : coefficientNorm) (m1 : IsMatrixLinearIffPred110) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) : IsMatrixLinearIffPred6 := by
  intro g r
  have abs_prod_exists_lem_2 : ∀ T ∈ absDef_574 g r, PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) := fun T hT => mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ absDef_574 g r, matrixLinearDef_1292 T ∈ OptimalSubvarieties.core_arithmetic_le_lem (matrix_linear_eq_of_matrix_lem_4 g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (matrixLinearDef_1292 T) I).2 ⟨_, _, _, abs_prod_exists_lem_2 T hT,
      ((((abelian_heights_eq_lem_2914 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (val_fld_1812 g r T hT).2.2.1⟩
    refine mvpoly_poly_iff_lem_178.2 fun l => ⟨matrix_linear_eq_lem_11670 l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ IsSubmoduleAbsExistsPred22 𝔥 ↔ T ∈ absDef_574 g r ∧ matrixLinearDef_1292 T ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((val_fld_1812 g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((val_fld_1812 g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩 → Y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔨 := fun h _ y =>
    mvpoly_poly_iff_lem_178.2 fun l => h (mvpoly_poly_iff_lem_178.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨matrix_linear_eq_of_matrix_lem_4 g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, submodule_abs_eq_lem_30 hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, mvpoly_poly_iff_lem_178, matrix_linear_iff_lem_292]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, matrixLinearDef_1292 T ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 → OptimalSubvarieties.submoduleDef_14 T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have artinGaloisDef_1108 : matrixLinearDef_1292 T ∈ OptimalSubvarieties.core_arithmetic_le_lem (OptimalSubvarieties.submoduleDef_14 T) := mvpoly_poly_iff_lem_178.2 fun l => matrix_linear_iff_lem_292.2 fun 𝔥 h => mvpoly_poly_iff_lem_178.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, artinGaloisDef_1108⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => mvpoly_poly_iff_lem_178.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (mvpoly_poly_iff_lem_178.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => mvpoly_poly_iff_lem_178.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ matrix_linear_eq_of_matrix_lem_4 g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [matrix_linear_eq_lem_6362]; exact 𝔥.lie_mem (mvpoly_poly_iff_lem_178.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => matrix_linear_eq_lem_6362 l A _ ▸ mvpoly_poly_iff_lem_178.1 (n.2.2 A hA) l
  · rw [matrix_linear_eq_lem_6362]; exact (𝔩.mem_normalizer_iff _).1 (n (mvpoly_poly_iff_lem_178.1 artinGaloisDef_1108 l)) A hA
  · exact mvpoly_poly_iff_lem_178.2 fun l => ⟨mvpoly_poly_iff_lem_178.1 ((md' _ _).1 h).2 l, mvpoly_poly_iff_lem_178.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => mvpoly_poly_iff_lem_178.2 fun l => ⟨mvpoly_poly_iff_lem_178.1 a l, mvpoly_poly_iff_lem_178.1 (gp T' h') l⟩⟩
  have up : subsetEqualIndicator g 𝔲 ≤ matrix_linear_eq_of_matrix_lem_4 g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [PolynomialRingsNs660], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : AbelianHeightsNs14 g ℂ) (v v' : MatrixLinearNs2262 g r ℂ) (S S' : MatrixLinearNs1734 r ℂ),
      linearRecurrenceDef I a v S - linearRecurrenceDef I a' v' S' = linearRecurrenceDef 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, matrix_linear_le_lem_512⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left artinGaloisDef_1108⟩, ⟨hT, up, fun A hA => ?_⟩,
    finrank_matrix_eq_lem_8 m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [OptimalSubvarieties.toC, matrix_linear_eq_lem_10452 _ Rat.cast_zero, (val_fld_1812 g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (abs_prod_exists_lem_2 T hT) (by simp [PolynomialRingsNs660])]
    exact (matrix_linear_iff_lem_1254 m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [matrixLinearDef_962]⟩
  · obtain ⟨S, hS, e⟩ := (matrix_linear_iff_lem_1254 m1 𝔲 _).1 h
    rw [(val_fld_1812 g r T hT).2.2.1, (val_fld_1812 g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, matrix_linear_eq_lem_9940⟩ := e
    have t1 : tau_2 T' = tau_2 T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : polynomial_rings_eq_lem_2610 T' = polynomial_rings_eq_lem_2610 T := by
      ext i j
      simpa [matrixMatrixDef_14] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at matrix_linear_eq_lem_9940
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [matrix_linear_le_lem_512, ← matrix_linear_eq_lem_9940, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((abelian_heights_eq_lem_2914 g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (matrix_linear_mem_of_submodule_matrix_lem_38.1 hS l)).apply i j)
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ (p2.add hs)
    rw [← matrix_linear_le_lem_512] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
    refine ⟨witt_subspace_eq_lem_336, (matrix_linear_iff_lem_1254 m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(val_fld_1812 g r T hT).2.2.1, (val_fld_1812 g r _ witt_subspace_eq_lem_336).2.2.1, sub, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem matrix_linear_eq_lem_13954 : PolynomialRingsStruct232 → OptimalSubvarieties.IsMatrixLinearIffPred110 → OptimalSubvarieties.IsMatrixLinearIffPred122 → OptimalSubvarieties.IsMatrixLinearIffPred138 → OptimalSubvarieties.IsDetIffPred6 → OptimalSubvarieties.IsMatrixLinearIffPred6 :=
  fun G m1 _ abelian_heights_eq_lem_2914 val_fld_1812 => matrix_linear_mem_lem_2258 G.f.val_fld_574 m1 abelian_heights_eq_lem_2914 val_fld_1812

end OptimalSubvarieties.MatrixLinearNs992
