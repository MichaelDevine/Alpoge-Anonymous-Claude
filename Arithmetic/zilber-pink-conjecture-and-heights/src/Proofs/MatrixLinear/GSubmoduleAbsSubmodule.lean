import Proofs.MatrixLinear.GIdealSubmoduleLe
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def IsSubmoduleAbsSubmoduleExistsPred10 (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = matrixLinearDef_962 b b'}
def matrixDef_206 (R : Type) [Field R] : OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] OptimalSubvarieties.MatrixLinearNs2262 g r R →ₗ[R] MatrixLinearNs1734 r R := LinearMap.mk₂ R matrixLinearDef_962
  (fun _ _ _ => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [matrixLinearDef_962, smul_sub]) (fun _ _ _ => by simp only [matrixLinearDef_962, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [matrixLinearDef_962, smul_sub]
theorem matrix_linear_eq_lem_2270 (c : ℚ) (p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : matrixLinearDef_962 (c • p) q = c • matrixLinearDef_962 p q := by simp [matrixLinearDef_962, smul_sub]
theorem matrix_linear_eq_zero_lem_366 (c : ℚ) (p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : matrixLinearDef_962 p (c • q) = c • matrixLinearDef_962 p q := by simp [matrixLinearDef_962, smul_sub]
theorem matrix_eq_zero_lem_242 (p : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : matrixLinearDef_962 p 0 = 0 := by simp [matrixLinearDef_962]
theorem MatrixLinearNs1146.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : MatrixLinearNs1146 (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    MatrixLinearNs1146 (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem matrix_linear_mem_of_submodule_matrix_lem_16 {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : MatrixLinearNs1724 U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, MatrixLinearNs1146 N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem MatrixLinearNs718.submodule_abs_mem_lem_56 (F : MatrixLinearNs718) {𝔨 : Lie g} {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} (det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) {V : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ}
    {N P : ℕ} (MatrixLinearNs996 : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (artinGaloisDef_1040 g) ≤ P) (hN : 2 * N * N ≤ P) (hV : MatrixLinearNs1146 (P ^ 1) V)
    (s1 : MatrixLinearNs1724 𝔨.toSubmodule N) (s2 : MatrixLinearNs1724 B N) {𝔫 : Lie (g + r)}
    (c : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((N : ℚ)⁻¹ • V) 0) (OptimalSubvarieties.mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) 𝔫) : MatrixLinearNs1724 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, PolynomialRingsNs498, -⟩ := F.matrixLinearDef_936 ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize combinatorics_graph_eq_lem_20 1 ((N : ℚ)⁻¹ • V) 0 = α at c d PolynomialRingsNs498
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (AbelianHeightsNs14 g ℚ × OptimalSubvarieties.MatrixLinearNs2262 g r ℚ × MatrixLinearNs1734 r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * linearRecurrenceDef 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ MatrixLinearNs1146 (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.matrixLinearDef_1478 g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have WittSubspaceWeightNs10 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ MatrixLinearNs996).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have sum_eq_lem_1098 : ∀ (t : ℚ) a (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S, t • linearRecurrenceDef 0 a v S = linearRecurrenceDef 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.matrixLinearDef_1478 g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ IsSubmoduleAbsSubmoduleExistsPred10 B, ∀ t : ℚ, t ≠ 0 → MatrixLinearNs1146 (P ^ 9) (t • a) →
      MatrixLinearNs1146 (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) → MatrixLinearNs1146 (P ^ 9) (t • (S + matrixLinearDef_962 ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • matrixLinearDef_962 ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v core_arithmetic_eq_lem_15176 S hS t t0 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff det_eq_lem_342 _).2 ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)),
        (MatrixLinearNs1146.linearRecurrenceDef hP hn core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670).eq hP (by omega) (by rw [PolynomialRingsNs498 a v S (det_eq_lem_342.1 a ha), sum_eq_lem_1098])⟩))
  have linear_recurrence_eq_lem_486 : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := matrix_linear_mem_of_submodule_matrix_lem_16 s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).mvpoly_poly_eq_lem_14.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).matrixLinearDef_962 hP hn (i.mul hn hV)).mvpoly_poly_eq_lem_14.eq hP (by omega) (by
        rw [Matrix.mul_smul, matrix_eq_zero_lem_242, matrix_linear_eq_lem_2270, matrix_linear_eq_zero_lem_366]; match_scalars; field_simp))
  have linear_recurrence_eq_lem_500 : ∀ v ∈ B, (0, v, 0) ∈ K := matrix_linear_mem_of_submodule_matrix_lem_16 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v core_arithmetic_eq_lem_15176 i =>
    have i := i.up h1
    gen 0 (zero_mem _) v core_arithmetic_eq_lem_15176 0 (zero_mem _) N WittSubspaceWeightNs10 (by rw [smul_zero]; exact matrix_eq_lem_1320)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.matrixLinearDef_962 hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, matrix_eq_zero_lem_242, matrix_linear_eq_lem_2270]; match_scalars; field_simp))
  have linear_recurrence_eq_lem_320 : ∀ S ∈ IsSubmoduleAbsSubmoduleExistsPred10 B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact matrix_linear_mem_of_submodule_matrix_lem_16 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (matrixDef_206 ℚ).flip b') K (fun b hb i =>
        matrix_linear_mem_of_submodule_matrix_lem_16 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ matrixDef_206 ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (matrixLinearDef_962 b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact matrix_eq_lem_1320) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact matrix_eq_lem_1320)
            (((i.up h1).matrixLinearDef_962 hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, matrix_eq_zero_lem_242]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (F.mk_iff det_eq_lem_342 _).1 ((matrix_linear_eq_of_det_lem_90 d c A).1 hA)
  have k := add_mem (add_mem (linear_recurrence_eq_lem_486 a ha) (linear_recurrence_eq_lem_500 v core_arithmetic_eq_lem_15176)) (linear_recurrence_eq_lem_320 S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem MatrixLinearNs718.matrix_linear_prop_of_submodule_lem_68 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_4138 : IsMatrixLinearIffPred74) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) {𝔲 : Sub r} (u : PolynomialRingsNs2078 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)} (det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) {ε : AbelianHeightsNs14 g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (linear_recurrence_eq_lem_486 : ∀ Y ∈ matrixLinearDef_666 𝔨, ε * Y = Y) (linear_recurrence_eq_lem_500 : ∀ b ∈ submoduleMatrixSubmoduleDef ℝ B, ε * b = b) (linear_recurrence_eq_lem_320 : ∀ b ∈ B, linearRecurrenceDef 0 0 b 0 ∈ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T)
    (det_deriv_eq_lem_6 : ε * artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔨) (core_arithmetic_eq_lem_15176 : ε * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B) (abelianHeightsDef_260 : MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T) ⊆ MatrixLinearNs2372.submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) (tau_2 T))
    (complexAnalyticDef_38 : ∃ τ' ∈ MatrixLinearNs2372.submoduleAbsDef 𝔨 (tau_2 T), τ' ≠ tau_2 T) : IsMatrixLinearSubsetPred2 𝔲 (OptimalSubvarieties.mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) T := by
  have cm : ∀ Y, PolynomialRingsNs660 Y → PolynomialRingsNs660 (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold PolynomialRingsNs660 at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have linearRecurrenceDef_38 := cm _ ((F.l1 g).1 (tau_2 T) h.2).2.1 (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 det_eq_lem_342.1 det_deriv_eq_lem_6)
  have linear_recurrence_eq_lem_844 : ∀ Y ∈ matrixLinearDef_666 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 det_eq_lem_342.1 hY) ((linear_recurrence_eq_lem_486 Y hY).symm ▸ submodule_abs_mem_lem_8 core_arithmetic_le_lem_2090 det_eq_lem_342.1 hY)).trans (linear_recurrence_eq_lem_486 Y hY)
  have m := matrix_linear_mem_of_submodule_matrix_lem_18 (K := ℝ) (U := 𝔨.toSubmodule) det_eq_lem_342.2.2.1
  have matrix_linear_prop_lem_2132 : OptimalSubvarieties.ArtinGaloisNs1668 (OptimalSubvarieties.mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) T := ((val_fld_4138 g r T h).2.1 _ _ _ det_eq_lem_342).2.2 ⟨⟨h.2, det_eq_lem_342.1, fun A hA => by
    convert matrix_linear_mem_lem_32 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ det_deriv_eq_lem_6 _ (submodule_mem_lem_302 hA) using 1
    linear_combination (norm := noncomm_ring) linearRecurrenceDef_38 * toR A - artinGaloisDef_132 (tau_2 T) * linear_recurrence_eq_lem_486 _ (submodule_mem_lem_302 hA)
      + linear_recurrence_eq_lem_844 _ (submodule_mem_lem_302 hA) * artinGaloisDef_132 (tau_2 T)⟩, fun b hb => ⟨by
    have := m _ det_deriv_eq_lem_6 _ (submodule_matrix_mem_lem_40 hb)
    rwa [← linearRecurrenceDef_38, Matrix.mul_assoc, linear_recurrence_eq_lem_500 _ (submodule_matrix_mem_lem_40 hb)] at this, by
    have e := linear_recurrence_eq_lem_500 _ (submodule_matrix_mem_lem_40 hb)
    have : matrixLinearDef_962 (ε * polynomial_rings_eq_lem_2610 T) (coreArithmeticDef_926 ℝ b) ∈ submoduleMatrixSubmoduleDef ℝ (IsSubmoduleAbsSubmoduleExistsPred10 B) := matrix_linear_mem_of_submodule_matrix_lem_44 ((matrixDef_206 ℝ).flip (coreArithmeticDef_926 ℝ b)) _ (fun b' hb' => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (U := IsSubmoduleAbsSubmoduleExistsPred10 B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [matrixLinearDef_962, matrix_eq_lem_770, matrix_eq_lem_2582, matrix_eq_lem_2582, matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436] at this) _ core_arithmetic_eq_lem_15176
    rwa [matrixLinearDef_962, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (polynomial_rings_eq_lem_2610 T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (polynomial_rings_eq_lem_2610 T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (submodule_mem_lem_302 ha) _ core_arithmetic_eq_lem_15176
    rwa [← Matrix.mul_assoc, linear_recurrence_eq_lem_844 _ (submodule_mem_lem_302 ha)] at this⟩
  refine ⟨matrix_linear_prop_lem_2132, fun x hx => ⟨hx.1, submodule_le_lem_38 le_sup_left (artin_galois_eq_lem_4548 F core_arithmetic_le_lem_2090 g r T _ _ _ det_eq_lem_342 matrix_linear_prop_lem_2132 le_rfl linear_recurrence_eq_lem_320 abelianHeightsDef_260 hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := complexAnalyticDef_38
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, -⟩ := (F.abelian_heights_eq_lem_2914 g r).2.1 τ' t1.1 (polynomial_rings_eq_lem_2610 T) _ ((F.abelian_heights_eq_lem_2914 g r).1 T h).2.1
  have := (((val_fld_4138 g r T h).2.2.1 _ matrix_linear_prop_lem_2132.2.1 (matrix_linear_iff_lem_1230.2 fun A hA => by
    obtain ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (F.mk_iff det_eq_lem_342 _).1 hA
    refine (F.mk_iff det_eq_lem_342 _).2 ⟨0, zero_mem _, -v, neg_mem core_arithmetic_eq_lem_15176, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [IsConvexMeasureLtPred, F.matrix_linear_eq_lem_6970 _ _ _ _ _ _ tendsto_sum_mem_lem_12 (det_eq_lem_342.1 a ha)]
    simp [matrixLinearDef_962])).2.2.2 matrix_linear_prop_lem_2132).2.1.ge ⟨core_arithmetic_le_lem_1694, by rwa [((F.m1 g r).2.2.2 false _ _ _ det_eq_lem_342).2.1, y2],
      by rw [h_val_hyp_172, sub_self]; exact zero_mem _, by rw [IsWittSubspaceLtPred50, sub_self]; exact zero_mem _⟩
  have z : artin_galois_mem_lem_1100 (matrixLinearDef_1292 (IsConvexMeasureExistsPred2 τ' (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T)) - matrixLinearDef_1292 T) = 0 := matrix_linear_mem_of_submodule_matrix_lem_44 (U := (subsetEqualIndicator g 𝔲).toSubmodule) (matrixLinearDef_526 ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 (linearRecurrenceDef 0 0 (0 : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) S)) = 0
    rw [F.matrix_linear_eq_lem_12902, matrix_eq_zero_lem_274]) _ (k this).2
  rw [matrix_linear_eq_lem_5698, F.matrix_linear_eq_lem_10328 core_arithmetic_le_lem_1694, F.matrix_linear_eq_lem_10328 h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem matrix_linear_eq_lem_3182 (F : MatrixLinearNs718) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_4138 : IsMatrixLinearIffPred74) : IsAbelianHeightsExistsPred290 := fun g r => by
  obtain ⟨c, hc⟩ := matrix_linear_le_lem_2216 ((Fintype.card (artinGaloisDef_1040 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, MatrixLinearNs996, e1, e2, _, bv, sk, s1, s2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, det_deriv_eq_lem_6, core_arithmetic_eq_lem_15176, abelianHeightsDef_260, complexAnalyticDef_38⟩ => ?_⟩
  have m := (F.matrix_linear_mem_lem_830 h hγ).1
  have ii := F.matrix_linear_eq_lem_3418 h hγ
  generalize arithmeticAction γ.1 T = T₁ at linear_recurrence_eq_lem_500 det_deriv_eq_lem_6 core_arithmetic_eq_lem_15176 abelianHeightsDef_260 complexAnalyticDef_38 m ii
  have det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B) := ⟨sk, fun S hS => submodule_abs_mem_lem_10 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (linear_recurrence_eq_lem_486 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, PolynomialRingsNs498, MatrixLinearNs2180⟩ := F.matrixLinearDef_936 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs2180 T₁ m
  obtain ⟨𝔫, c1⟩ := matrix_linear_exists_of_det_lem_2 d (OptimalSubvarieties.mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B))
  obtain ⟨h_step_hyp_35684, c2⟩ := matrix_linear_exists_lem_996 γ⁻¹ 𝔫
  have WittSubspaceWeightNs10 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have un : ∀ {κ : Type} (b : Matrix (artinGaloisDef_1040 g) κ ℚ), combinatoricsGraphDef_32 e * b = N • b → ((N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) * coreArithmeticDef_926 ℝ b - coreArithmeticDef_926 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← matrix_eq_lem_2582, k, ← Nat.cast_smul_eq_nsmul ℚ, matrix_eq_lem_1316, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ WittSubspaceWeightNs10, one_smul, sub_self]
  have core_arithmetic_eq_lem_20322 : ∀ b ∈ submoduleMatrixSubmoduleDef ℝ B, ((N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_444 _ - LinearMap.id) ⊥ (fun b hb => un b (linear_recurrence_eq_lem_500 b hb).1) b hb)
  have i0 := F.matrix_linear_prop_of_submodule_lem_68 core_arithmetic_le_lem_2090 val_fld_4138 t1 u det_eq_lem_342 (ε := (N : ℝ)⁻¹ • coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e)) (by
      have := congrArg (fun M => coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 M)) e2
      simp only [ComplexAnalyticNs108.G.matrix_eq_lem_772, matrix_eq_lem_2582, show combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply], abs_lt_lem_436] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_44 (matrixLinearDef_444 _ - LinearMap.id) ⊥ (fun b hb => un b (linear_recurrence_eq_lem_486 b hb).1) Y hY)) core_arithmetic_eq_lem_20322
    (fun b hb => by
      rw [(F.val_fld_2816 g r _ p).2.2.1 _ _ t1, t2, PolynomialRingsNs498 _ _ _ tendsto_sum_mem_lem_12]
      have := add_mem (linear_recurrence_eq_lem_500 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.subsetEqualIndicator g _ ≤ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.matrix_linear_eq_lem_3628] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show matrixLinearDef_962 b₀ 0 = 0 by simp [matrixLinearDef_962]] using this)
    (by rw [matrix_linear_le_lem_2088, smul_mul_assoc]; exact Submodule.smul_mem _ _ det_deriv_eq_lem_6) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ core_arithmetic_eq_lem_15176
      have k' := sub_eq_zero.1 (un (combinatoricsGraphDef_32 e) (by
        rw [← ComplexAnalyticNs108.G.matrix_eq_lem_772, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← core_arithmetic_eq_lem_20322 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (combinatoricsGraphDef_32 e) = coreArithmeticDef_926 ℝ (combinatoricsGraphDef_32 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [matrix_linear_lt_lem_352]
      convert k using 3
      ext; simp [submoduleMatrixMatrixDef_2]) (matrix_linear_le_lem_2088 ▸ abelianHeightsDef_260) (matrix_linear_le_lem_2088 ▸ complexAnalyticDef_38)
  have core_arithmetic_le_lem_4728 := F.matrix_linear_prop_lem_2406 (F.polynomialRingsDef_1072 (matrix_linear_eq_lem_3084 hγ)) c2 (F.matrix_linear_prop_lem_2406 p c1 i0)
  rw [t2, ← F.matrix_linear_eq_lem_6006, ii] at core_arithmetic_le_lem_4728
  have sp := F.submodule_abs_mem_lem_56 det_eq_lem_342 (P := (Fintype.card (artinGaloisDef_1040 g) + 2) * (N + 2) ^ 2) MatrixLinearNs996 (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])
    (MatrixLinearNs1146.up (a := N ^ 2) ⟨v₀, val_abs_le_lem_4.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (artinGaloisDef_1040 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_step_hyp_35684, core_arithmetic_le_lem_4728.1, core_arithmetic_le_lem_4728.2.1, core_arithmetic_le_lem_4728.2.2, (F.mvpoly_poly_eq_lem_4 (matrix_linear_eq_lem_3084 hγ) c2).1 _ (combinatorics_graph_le_lem_2542 ⟨1, matrix_linear_eq_lem_12654, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ => ⟨a, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38.trans (core_arithmetic_eq_lem_23376 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end OptimalSubvarieties.MatrixLinearNs1842.G
