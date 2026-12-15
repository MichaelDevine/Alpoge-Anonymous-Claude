import Proofs.MatrixLinear.MatrixLinearNs1698Mul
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
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem matrix_eq_lem_202 : CoreArithmeticNs3878 D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem CoreArithmeticNs3878.mvpoly_poly_eq_lem_14 (h : CoreArithmeticNs3878 D α) : CoreArithmeticNs3878 D (-α) := matrix_eq_lem_202.2 ⟨h.1, fun i j => ((matrix_eq_lem_202.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem CoreArithmeticNs3878.mvpoly_poly_eq_lem_4 (h : CoreArithmeticNs3878 D α) : CoreArithmeticNs3878 D αᵀ := matrix_eq_lem_202.2 ⟨h.1, fun i j => (matrix_eq_lem_202.1 h).2 j i⟩
theorem CoreArithmeticNs3878.core_arithmetic_prop_lem_12 (h : CoreArithmeticNs3878 D α) (h' : CoreArithmeticNs3878 D β) : CoreArithmeticNs3878 D (α - β) := matrix_eq_lem_202.2 ⟨h.1, fun i j => ((matrix_eq_lem_202.1 h).2 i j).elim fun z e =>
  ((matrix_eq_lem_202.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem CoreArithmeticNs3878.core_arithmetic_eq_lem_300 (h : CoreArithmeticNs3878 D α) {q : ℕ} (q0 : 0 < q) : CoreArithmeticNs3878 (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem CoreArithmeticNs3878.discr_finrank_dvd_lem (h : CoreArithmeticNs3878 D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : CoreArithmeticNs3878 D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem matrix_lt_lem_132 (h : 0 < D) : CoreArithmeticNs3878 D (0 : Matrix m n ℚ) := matrix_eq_lem_202.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem matrix_eq_lem_2446 [DecidableEq n] (h : 0 < D) : CoreArithmeticNs3878 D (1 : Matrix n n ℚ) :=
  matrix_eq_lem_202.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem core_arithmetic_eq_lem_13916 : CoreArithmeticNs3878 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ CoreArithmeticNs3878.int _
theorem core_arithmetic_prop_lem_1646 {D : ℕ} {γ : AbelianHeightsNs14 g ℚ} {b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {c : MatrixLinearNs1734 r ℚ} (h1 : CoreArithmeticNs3878 D γ) (h2 : CoreArithmeticNs3878 D b) (h3 : CoreArithmeticNs3878 D c) :
    CoreArithmeticNs3878 (2 * D * D) (combinatorics_graph_eq_lem_20 γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (matrix_eq_lem_202.1 (h1.discr_finrank_dvd_lem p (dvd_mul_left _ _))).2
  have a2 := (matrix_eq_lem_202.1 (h2.discr_finrank_dvd_lem p (dvd_mul_left _ _))).2
  have a3 := (matrix_eq_lem_202.1 (((h2.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_13916).mul h1).mvpoly_poly_eq_lem_14.discr_finrank_dvd_lem p ⟨2, by ring⟩)).2
  have polynomial_rings_le_lem_1128 := (matrix_eq_lem_202.1 ((h3.discr_finrank_dvd_lem p (dvd_mul_left _ _)).core_arithmetic_prop_lem_12 ((((h2.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_13916).mul h2).core_arithmetic_eq_lem_300 two_pos).discr_finrank_dvd_lem p ⟨1, by ring⟩))).2
  have polynomial_rings_le_lem_1056 := (matrix_eq_lem_202.1 (matrix_eq_lem_2446 (n := Fin r) p)).2
  refine matrix_eq_lem_202.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective x
  obtain ⟨y, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective y
  rw [combinatorics_graph_eq_lem_20, diff_deriv_eq_lem_2]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, polynomial_rings_le_lem_1056 x y, polynomial_rings_le_lem_1128 x y, ⟨0, by simp⟩, ⟨0, by simp⟩, polynomial_rings_le_lem_1056 x y]

section
variable (E : Ext) {γ : AbelianHeightsNs14 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem matrix_linear_mem_lem_1944 : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 γ b c) := (((E.artin_galois_le_lem_818.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem matrix_linear_eq_lem_11750 {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T ∈ absDef_574 g r ∧
    tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = artinGaloisDef_1512 γ (tau_2 T) ∧ polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b ∧
    matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b c) T) = matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) := by
  obtain ⟨m1, -, abelian_heights_eq_lem_2914, -⟩ := E.artin_galois_le_lem_818
  obtain ⟨e, s, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have x := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (tau_2 T) hT.2).1 (toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩
theorem core_arithmetic_eq_lem_15342 (t : ℚ) {a : AbelianHeightsNs14 g ℚ} (ha : PolynomialRingsNs660 a) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    combinatorics_graph_eq_lem_20 γ b c * linearRecurrenceDef t a v S * (combinatorics_graph_eq_lem_20 γ b c)⁻¹ = linearRecurrenceDef t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + matrixLinearDef_962 b (γ * v) - (2 : ℚ)⁻¹ • matrixLinearDef_962 b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.artin_galois_le_lem_818.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (matrix_linear_mem_lem_1944 E hγ b hc).1)]
end
end OptimalSubvarieties.MatrixLinearNs1698
