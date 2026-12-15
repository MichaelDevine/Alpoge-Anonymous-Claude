import Proofs.MatrixLinear.MatrixLinearNs1698DerivNormIntegral
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists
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
variable {R : Type} [CommRing R]
def matrixLinearDef_1134 (c : R) (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) : AbelianHeightsNs14 (g + r) R := reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)
  (fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0) (fromBlocks (-c • 1) S 0 (c • 1)))
def matrixLinearDef_1464 (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) : MatrixLinearNs1734 r R := qᵀ * J (Fin g) R * p - pᵀ * J (Fin g) R * q
def coreArithmeticDef_2466 (A : AbelianHeightsNs14 (g + r) R) : OptimalSubvarieties.MatrixLinearNs2262 g r R := A.submatrix (matrix_linear_eq_lem_9940 g r ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr)
def artinGaloisDef_1286 (A : AbelianHeightsNs14 (g + r) R) : MatrixLinearNs1734 r R := A.submatrix (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr)
def MatrixLinearNs98 (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) : OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R where
  toFun w := of fun i j => (P *ᵥ polynomialRingsDef_562 w) (i, j)
  map_add' a b := Matrix.ext fun i j => congrFun (mulVec_add P (polynomialRingsDef_562 a) (polynomialRingsDef_562 b)) (i, j)
  map_smul' c a := Matrix.ext fun i j => congrFun (mulVec_smul P c (polynomialRingsDef_562 a)) (i, j)
theorem matrix_eq_lem_1302 (P Q : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : MatrixLinearNs98 (P * Q) w = MatrixLinearNs98 P (MatrixLinearNs98 Q w) :=
  Matrix.ext fun i j => congrFun (mulVec_mulVec (polynomialRingsDef_562 w) P Q).symm (i, j)
theorem artin_galois_eq_of_mvpoly_poly_lem_38 (c : R) (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : MatrixLinearNs98 (c • P) w = c • MatrixLinearNs98 P w :=
  Matrix.ext fun i j => congrFun (smul_mulVec c P (polynomialRingsDef_562 w)) (i, j)
theorem matrix_eq_lem_2064 (u : AbelianHeightsNs14 g R) (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : MatrixLinearNs98 (IsMvpolyPolyCardExistsPred10 (Fin r) u) w = u * w := by
  ext i j
  simp [-Fintype.sum_sum_type, MatrixLinearNs98, IsMvpolyPolyCardExistsPred10, mulVec, dotProduct, polynomialRingsDef_562, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
variable {S : Type} [CommRing S] (f : R →+* S)
theorem core_arithmetic_eq_of_matrix_lem_574 (P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) R) (w : OptimalSubvarieties.MatrixLinearNs2262 g r R) : (MatrixLinearNs98 P w).map f = MatrixLinearNs98 (P.map f) (w.map f) :=
  Matrix.ext fun i j => RingHom.map_mulVec f P (polynomialRingsDef_562 w) (i, j)
theorem matrix_eq_lem_1816 (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) : (matrixLinearDef_1464 p q).map f = matrixLinearDef_1464 (p.map f) (q.map f) := by
  rw [matrixLinearDef_1464, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J]; rfl
theorem matrix_linear_eq_lem_1612 (χ X : MatrixLinearNs1734 r R) : f (χ * X).trace = (χ.map f * X.map f).trace := by
  simp [trace, mul_apply]
theorem matrix_eq_lem_2308 {m n : Type} (c : R) (X : Matrix m n R) : (c • X).map f = f c • X.map f := by ext; simp
theorem matrix_linear_eq_lem_8568 (c : R) (v : OptimalSubvarieties.MatrixLinearNs2262 g r R) (X : MatrixLinearNs1734 r R) : (matrixLinearDef_1134 c v X).map f = matrixLinearDef_1134 (f c) (v.map f) (X.map f) := by
  ext x y
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
  simp only [matrixLinearDef_1134, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite f, J, mul_apply]
theorem matrix_linear_eq_lem_12038 {u : AbelianHeightsNs14 g R} {k : R} (h : uᵀ * J (Fin g) R * u = k • J (Fin g) R) (p q : OptimalSubvarieties.MatrixLinearNs2262 g r R) :
    matrixLinearDef_1464 (u * p) (u * q) = k • matrixLinearDef_1464 p q := by
  have : ∀ p q : OptimalSubvarieties.MatrixLinearNs2262 g r R, (u * q)ᵀ * J (Fin g) R * (u * p) = k • (qᵀ * J (Fin g) R * p) := fun p q => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← h]; simp only [transpose_mul, Matrix.mul_assoc]
  rw [matrixLinearDef_1464, this, this, matrixLinearDef_1464, smul_sub]

theorem polynomial_rings_eq_lem_78 {u u' : AbelianHeightsNs14 (g + r) R} {k : R} (i : u' * u = 1)
    (row : ∀ j, u (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (m : uᵀ * J (Fin (g + r)) R * u = k • J (Fin (g + r)) R) : (artin_galois_mem_lem_1100 u)ᵀ * J (Fin g) R * artin_galois_mem_lem_1100 u = k • J (Fin g) R ∧
      (∃ u₁, artin_galois_mem_lem_1100 u * u₁ = 1) ∧ ∀ A c v X, u' * matrixLinearDef_1134 c v X = A * u' →
        v - c • coreArithmeticDef_2466 u = artin_galois_mem_lem_1100 u * coreArithmeticDef_2466 A ∧ X + matrixLinearDef_1464 v (coreArithmeticDef_2466 u) - c • (artinGaloisDef_1286 u + (artinGaloisDef_1286 u)ᵀ) = k • artinGaloisDef_1286 A := by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨n, h_step_hyp_23610⟩ : ∃ n, u.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ .inl) = fromRows (artin_galois_mem_lem_1100 u) (fromRows n 0) :=
    ⟨u.submatrix (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inl) (matrix_linear_eq_lem_9940 g r ∘ .inl), by
      ext ((x | x) | x | x) (y | y) <;> try rfl
      all_goals exact (congrFun (row x) _).trans (Pi.single_eq_of_ne (by simp [matrix_linear_eq_lem_9940, zmod_ne_lem_10]) _)⟩
  have u0 : u.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) = fromRows (coreArithmeticDef_2466 u) (fromRows (artinGaloisDef_1286 u) 1) := by
    ext (x | x | x) y <;> try rfl
    exact (congrFun (row x) _).trans (by simp [matrix_linear_eq_lem_9940, Pi.single_apply, one_apply, eq_comm])
  have j : (J (Fin (g + r)) R).submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) = fromBlocks (J (Fin g) R) 0 0 (fromBlocks 0 (-1) 1 0) := by
    ext ((x | x) | x | x) ((y | y) | y | y) <;> simp [matrix_linear_eq_lem_9940, J, one_apply, zmod_ne_lem_10, fun a b => (zmod_ne_lem_10 (g₀ := g) (g₁ := r) a b).symm]
  have artin_galois_le_lem_2234 : ∀ {p q : Type} (a : p → artinGaloisDef_1040 g ⊕ Fin r ⊕ Fin r) (b : q → artinGaloisDef_1040 g ⊕ Fin r ⊕ Fin r) (A' A : AbelianHeightsNs14 (g + r) R),
      A' * u = u * A → (u.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ a))ᵀ * ((J (Fin (g + r)) R).submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) *
        (A'.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) * u.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ b))) =
      k • ((J (Fin (g + r)) R).submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) * A.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ b)).submatrix a id :=
    fun a b A' A e => by
      rw [submatrix_mul_equiv A' u _ (matrix_linear_eq_lem_9940 g r), submatrix_mul_equiv (J _ R) _ _ (matrix_linear_eq_lem_9940 g r),
        submatrix_mul_equiv (J _ R) A _ (matrix_linear_eq_lem_9940 g r), transpose_submatrix, submatrix_mul_equiv uᵀ _ _ (matrix_linear_eq_lem_9940 g r), e,
        ← mul_assoc, ← mul_assoc, m, smul_mul_assoc]
      rfl
  rw [j] at artin_galois_le_lem_2234
  have c0 : ∀ A : AbelianHeightsNs14 (g + r) R, ∃ x, A.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) = fromRows (coreArithmeticDef_2466 A) (fromRows (artinGaloisDef_1286 A) x) :=
    fun A => ⟨A.submatrix (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr), by ext (x | x | x) y <;> rfl⟩
  have s1 : ∀ {q : Type} (a : Matrix (artinGaloisDef_1040 g) q R) (b : Matrix (Fin r ⊕ Fin r) q R), (fromRows a b).submatrix .inl id = a :=
    fun _ _ => rfl
  have s2 : ∀ {q : Type} (a : Matrix (artinGaloisDef_1040 g) q R) (b c : Matrix (Fin r) q R),
    (fromRows a (fromRows b c)).submatrix (.inr ∘ .inr) id = c := fun _ _ _ => rfl
  have h1 := artin_galois_le_lem_2234 .inl .inl 1 1 (by simp)
  have h2 := artin_galois_le_lem_2234 .inl (.inr ∘ .inr) 1 1 (by simp)
  rw [h_step_hyp_23610, submatrix_one_equiv, show (1 : AbelianHeightsNs14 (g + r) R).submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ .inl) = fromRows 1 0 by
    ext (x | x) y <;> simp [one_apply]] at h1
  rw [h_step_hyp_23610, u0, submatrix_one_equiv, show (1 : AbelianHeightsNs14 (g + r) R).submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r ∘ .inr ∘ .inr) =
    fromRows 0 (fromRows 0 1) by ext (x | x | x) y <;> simp [one_apply]] at h2
  simp only [fromBlocks_mul_fromRows, s1, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, smul_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc] at h1 h2
  obtain ⟨k', hk⟩ : ∃ k' : R, artin_galois_mem_lem_1100 u * (k' • (-J (Fin g) R * ((artin_galois_mem_lem_1100 u)ᵀ * J (Fin g) R))) = 1 := by
    rcases isEmpty_or_nonempty (artinGaloisDef_1040 g) with _ | ⟨⟨x⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    have a : k • (J (Fin (g + r)) R * (u' * (-J (Fin (g + r)) R * u'ᵀ))) = 1 := by
      rw [← smul_mul_assoc, ← m, mul_assoc, ← mul_assoc u, i', one_mul, mul_assoc, ← mul_assoc (J _ R), mul_neg, J_squared,
        neg_neg, one_mul, ← transpose_mul, i, transpose_one]
    have b := congrFun (congrFun a (matrix_linear_eq_lem_9940 g r (.inl x))) (matrix_linear_eq_lem_9940 g r (.inl x))
    rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_comm] at b
    exact ⟨_, mul_eq_one_comm.1 (by
      rw [smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, b, one_smul, neg_mul, J_squared, neg_neg])⟩
  refine ⟨h1, ⟨_, hk⟩, fun A c v X e => ?_⟩
  have e' : matrixLinearDef_1134 c v X * u = u * A := by
    rw [← one_mul (matrixLinearDef_1134 c v X), ← i', mul_assoc u, e, mul_assoc, mul_assoc, i, mul_one]
  have h3 := artin_galois_le_lem_2234 .inl (.inr ∘ .inr) _ _ e'
  have h4 := artin_galois_le_lem_2234 (.inr ∘ .inr) (.inr ∘ .inr) _ _ e'
  obtain ⟨x, hx⟩ := c0 A
  rw [u0, hx, matrixLinearDef_1134, reindex_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] at h3 h4
  rw [h_step_hyp_23610] at h3
  have fa : ∀ a b c d : MatrixLinearNs1734 r R, fromRows a b + fromRows c d = fromRows (a + c) (b + d) := fun _ _ _ _ => by
    ext (x | x) y <;> rfl
  simp only [fromBlocks_mul_fromRows, s1, s2, transpose_fromRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, transpose_zero, Matrix.mul_neg, Matrix.neg_mul, fromRows_mul, fa,
    transpose_one, Matrix.mul_smul, Matrix.smul_mul, neg_smul, ← Matrix.mul_assoc] at h3 h4
  refine ⟨sub_eq_zero.1 ?_, by clear * - h4; rw [← h4, matrixLinearDef_1464, smul_add]; module⟩
  clear * - h1 h2 h3 hk
  have z : (artin_galois_mem_lem_1100 u)ᵀ * J (Fin g) R * (v - c • coreArithmeticDef_2466 u - artin_galois_mem_lem_1100 u * coreArithmeticDef_2466 A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, ← h3,
      eq_of_sub_eq_zero ((sub_eq_add_neg _ _).trans h2)]
    module
  rw [← Matrix.one_mul (_ - _), ← hk, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc, z]
  simp
end

theorem matrix_linear_eq_zero_lem_630 {x : ℚ} (h : ∀ N : ℕ, 0 < N → ∃ z : ℤ, x = N * z) : x = 0 := by
  obtain ⟨a, rfl⟩ := h 1 one_pos
  obtain ⟨z, e⟩ := h (a.natAbs + 1) (Nat.succ_pos _)
  have : a = ((a.natAbs + 1 : ℕ) : ℤ) * z := by
    rw [Nat.cast_one, one_mul] at e
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, Int.cast_natCast, ← e])
  simp [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z, this⟩ (by omega)]
theorem matrix_linear_iff_of_matrix_lem_26 {D : ℕ} {P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} {w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} :
    SchemesCurvesNs450 D P w ↔ MatrixLinearNs98 (P.map (Int.castRingHom ℚ)) w = (D : ℚ) • w :=
  ⟨fun h => Matrix.ext fun i j => congrFun h (i, j), fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩
theorem matrix_linear_prop_of_matrix_lem_136 {D : ℕ} {P : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} (h : P * P = (D : ℤ) • P) (w : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) :
    SchemesCurvesNs450 D P (MatrixLinearNs98 (P.map (Int.castRingHom ℚ)) w) := matrix_linear_iff_of_matrix_lem_26.2 (by
  rw [← matrix_eq_lem_1302, ← Matrix.map_mul, h, matrix_eq_lem_2308, artin_galois_eq_of_mvpoly_poly_lem_38, map_natCast])
theorem lift {m n : Type} (N : ℕ) (x : Matrix m n (ZMod N)) : ∃ y : Matrix m n ℤ, y.map (Int.castRingHom (ZMod N)) = x := by
  choose y h using fun i j => ZMod.intCast_surjective (x i j)
  exact ⟨of y, Matrix.ext h⟩
theorem submodule_eq_lem_260 (E : Ext) (T : ArtinGaloisNs1088 (g + r)) : tensorLiouvilleDef_70 ⊥ T ≤ OptimalSubvarieties.submoduleDef_14 T := sup_le le_rfl fun A h => by
  obtain ⟨S, y, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 h
  rw [(Submodule.mem_bot ℚ).1 y, matrix_linear_eq_zero_lem_534 E.artin_galois_le_lem_818.1]
  exact zero_mem _

theorem matrix_linear_mem_lem_300 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mm : TensorLiouvilleStruct16 σ T T' u) {𝔨 B L} (t : CoreArithmeticNs1322 𝔨 B L)
    (ad : OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ SchemesCurvesNs450 D P w) (hP : ∀ N : ℕ, 0 < N → ComplexAnalyticNs108.CoreArithmeticNs1746 N (IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N)) * P - P' * IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N))))
    (N : ℕ) (MatrixLinearNs996 : 0 < N) : (∀ χ : MatrixLinearNs1734 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y,
      (N : ℤ) ∣ (χ * matrixLinearDef_1464 (MatrixLinearNs98 P' x) (MatrixLinearNs98 P' y)).trace) ∧ ∃ b n, ∀ c v X, combinatoricsGraphDef_32 (matrixLinearDef_1134 c v X) ∈ tensorLiouvilleDef_70 ⊥ T' →
      ComplexAnalyticNs108.CoreArithmeticNs1746 N ((D : ℤ) • (v - c • b) - MatrixLinearNs98 P' (v - c • b)) ∧ ∀ χ : MatrixLinearNs1734 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → (N : ℤ) ∣ (χ * (X + matrixLinearDef_1464 v b - c • n)).trace := by
  obtain ⟨u', h_step_hyp_16568, val_eq_of_prime_lem_22⟩ := ((E.galois_mem_lem_4.2.1 g r).1 σ T T' u mm).1
  obtain ⟨k, -, hk⟩ := mm.mul N MatrixLinearNs996
  let φ := Int.castRingHom (ZMod N)
  have val_iff_lem_160 : ∀ z : ℤ, (N : ℤ) ∣ z ↔ φ z = 0 := fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z N).symm
  obtain ⟨h1, ⟨u₁, h2⟩, h3⟩ := polynomial_rings_eq_lem_78 (u := (u N).map φ) (u' := (u' N).map φ) (k := φ k)
    (by
      have : (_ : AbelianHeightsNs14 _ ℤ).map φ = (_ : AbelianHeightsNs14 _ ℤ).map φ := PolynomialRingsNs244.matrix_eq_lem_1104.1 (val_eq_of_prime_lem_22 N MatrixLinearNs996)
      rwa [Matrix.map_mul, Matrix.map_one _ (map_zero φ) (map_one φ)] at this)
    (fun j => funext fun x => by simp [mm.row, Pi.single_apply]) (by
      have : (_ : AbelianHeightsNs14 _ ℤ).map φ = (_ : AbelianHeightsNs14 _ ℤ).map φ := PolynomialRingsNs244.matrix_eq_lem_1104.1 hk
      rwa [Matrix.map_mul, Matrix.map_mul, matrix_eq_lem_2308, map_J] at this)
  have cm : ∀ w, MatrixLinearNs98 (P'.map φ) (artin_galois_mem_lem_1100 ((u N).map φ) * w) = artin_galois_mem_lem_1100 ((u N).map φ) * MatrixLinearNs98 (P.map φ) w := fun w => by
    have : (IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N)) * P).map φ = (P' * IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N))).map φ := Matrix.ext fun i j =>
      sub_eq_zero.1 ((map_sub φ _ _).symm.trans ((val_iff_lem_160 _).1 (hP N MatrixLinearNs996 i j)))
    rw [Matrix.map_mul, Matrix.map_mul, IsMvpolyPolyCardExistsPred10, blockDiagonal_map _ _ (map_zero φ)] at this
    rw [← matrix_eq_lem_2064, ← matrix_eq_lem_2064, ← matrix_eq_lem_1302, ← matrix_eq_lem_1302]
    exact congrArg (MatrixLinearNs98 · w) this.symm
  have submoduleDef_176 : ∀ χ X : MatrixLinearNs1734 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → X.map (Int.castRingHom ℚ) ∈ L →
      (χ.map φ * (φ k • X.map φ)).trace = 0 := fun χ X h x => by
    rw [Matrix.mul_smul, trace_smul, ← matrix_linear_eq_lem_1612, show (χ * X).trace = 0 from
      (Int.cast_eq_zero (α := ℚ) (n := (χ * X).trace)).1 ((matrix_linear_eq_lem_1612 (Int.castRingHom ℚ) χ X).trans (h _ x)),
      map_zero, smul_zero]
  refine ⟨fun χ h x y => (val_iff_lem_160 _).2 ?_, coreArithmeticDef_2466 (u N), artinGaloisDef_1286 (u N) + (artinGaloisDef_1286 (u N))ᵀ, fun c v X h => ?_⟩
  · obtain ⟨x', ex⟩ := lift N (u₁ * x.map φ)
    obtain ⟨y', mvpolyPolyMvpolyDef_202⟩ := lift N (u₁ * y.map φ)
    rw [matrix_linear_eq_lem_1612, matrix_eq_lem_1816, core_arithmetic_eq_of_matrix_lem_574, core_arithmetic_eq_of_matrix_lem_574, ← Matrix.one_mul (x.map φ), ← Matrix.one_mul (y.map φ), ← h2, Matrix.mul_assoc,
      Matrix.mul_assoc, ← ex, ← mvpolyPolyMvpolyDef_202, cm, cm, matrix_linear_eq_lem_12038 h1, ← core_arithmetic_eq_of_matrix_lem_574, ← core_arithmetic_eq_of_matrix_lem_574, ← matrix_eq_lem_1816]
    refine submoduleDef_176 χ _ h ?_
    rw [matrix_eq_lem_1816, core_arithmetic_eq_of_matrix_lem_574, core_arithmetic_eq_of_matrix_lem_574]
    exact t.2.2.2 _ ((hB _).2 (matrix_linear_prop_of_matrix_lem_136 pp _)) _ ((hB _).2 (matrix_linear_prop_of_matrix_lem_136 pp _))
  obtain ⟨A, ⟨hA, -⟩, e⟩ := (E.galois_mem_lem_4.2.2 g r _ _ _ _ ⊥ h_step_hyp_16568 fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).2 N MatrixLinearNs996
    (matrixLinearDef_1134 c v X) ⟨h, by
      rw [show combinatoricsGraphDef_32 (matrixLinearDef_1134 c v X) = linearRecurrenceDef _ 0 _ _ from matrix_linear_eq_lem_8568 (Int.castRingHom ℚ) c v X,
        ((E.artin_galois_le_lem_818.1 g r).1 ℚ _ 0 0 0 0 _ 0 _ 0).2.2.1]
      exact zero_mem _⟩
  obtain ⟨c', -, a, -, w, hw, S, hS, eA⟩ := (mk_iff E t).1
    (((E.artin_galois_le_lem_818.2.2.2.2.1 g r).2.2 T mm.src).2.1 _ ad.2.2 (submodule_eq_lem_260 E T hA))
  have e1 : (coreArithmeticDef_2466 A).map (Int.castRingHom ℚ) = w := (congrArg coreArithmeticDef_2466 eA).trans (Matrix.ext fun _ _ => diff_deriv_eq_lem_2 ..)
  have e2 : (artinGaloisDef_1286 A).map (Int.castRingHom ℚ) = S := (congrArg artinGaloisDef_1286 eA).trans (Matrix.ext fun _ _ => diff_deriv_eq_lem_2 ..)
  have matrix_linear_eq_lem_9940 : MatrixLinearNs98 P (coreArithmeticDef_2466 A) = (D : ℤ) • coreArithmeticDef_2466 A := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (by
    beta_reduce
    rw [core_arithmetic_eq_of_matrix_lem_574, matrix_eq_lem_2308, e1, map_natCast]; exact matrix_linear_iff_of_matrix_lem_26.1 ((hB w).1 hw))
  obtain ⟨r1, r2⟩ := h3 (A.map φ) (φ c) (v.map φ) (X.map φ) (by
    have : (_ : AbelianHeightsNs14 _ ℤ).map φ = (_ : AbelianHeightsNs14 _ ℤ).map φ := PolynomialRingsNs244.matrix_eq_lem_1104.1 e
    rwa [Matrix.map_mul, Matrix.map_mul, matrix_linear_eq_lem_8568] at this)
  have matrix_linear_le_lem_238 : (v - c • coreArithmeticDef_2466 (u N)).map φ = artin_galois_mem_lem_1100 ((u N).map φ) * (coreArithmeticDef_2466 A).map φ := by
    rw [Matrix.map_sub _ (map_sub φ), matrix_eq_lem_2308]; exact r1
  refine ⟨fun i j => (val_iff_lem_160 _).2 (congrFun (congrFun (show Matrix.map _ φ = 0 from ?_) i) j), fun χ h => (val_iff_lem_160 _).2 ?_⟩
  · rw [Matrix.map_sub _ (map_sub φ), matrix_eq_lem_2308, core_arithmetic_eq_of_matrix_lem_574, matrix_linear_le_lem_238, cm, ← core_arithmetic_eq_of_matrix_lem_574, matrix_linear_eq_lem_9940, matrix_eq_lem_2308, Matrix.mul_smul, sub_self]
  · rw [matrix_linear_eq_lem_1612, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), matrix_eq_lem_2308, matrix_eq_lem_1816,
      Matrix.map_add _ (map_add φ)]
    exact (congrArg (fun x => (χ.map φ * x).trace) r2).trans (submoduleDef_176 χ _ h (e2 ▸ hS))
end OptimalSubvarieties.MatrixLinearNs1698
