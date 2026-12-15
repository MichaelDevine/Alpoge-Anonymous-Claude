import Proofs.CombinatoricsGraph.CoreArithmeticInjNsConvexMeasureSites
import Proofs.CoreArithmetic.CoreArithmeticInjNsRingConvexMeasure42

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs748 OptimalSubvarieties.MatrixLinearNs748.I
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open MatrixLinearNs790 (matrix_linear_exists_lem artinGaloisDef_98 SchemesCurvesNs116)
variable {g r : ℕ}

lemma combinatorics_graph_eq_lem_1438 (E : Ext) (M : ℕ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (k : tensorLiouvilleDef_74 g r M) :
    co M T k = polynomial_rings_eq_lem_1228 T (matrix_linear_exists_lem M fun i => ((k.2 i : ℕ) : ℤ)) (coeffDef_70 k.1) := by
  rw [(((E.b.2.1 g r).1 T hT).2.2.2 M k).1, polynomial_rings_eq_lem_1228, convex_measure_eq_lem_120]
  simp only [← abs_exists_lem_424, Rat.cast_intCast]
  congr 2
lemma abs_lt_lem_70 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
lemma abs_lt_lem_258 : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [combinatoricsGraphDef_32, J, one_apply]
lemma sum_mem_lem_1646 (τ : ArtinGaloisNs1088 g) (x y z : artinGaloisDef_1040 g → ℝ) {γ : AbelianHeightsNs14 g ℝ} (hγ : γᵀ * J (Fin g) ℝ * γ = J (Fin g) ℝ) :
    ex ((-matrixMatrixDef_114 (γ *ᵥ z) (γ *ᵥ y) / 2 : ℝ) : ℂ) * SchemesCurvesNs116 (-J (Fin g) ℤ) x (MatrixLinearNs1854.IsArtinGaloisLePred46 τ) (z + y) =
      ex ((-matrixMatrixDef_114 x z / 2 : ℝ) : ℂ) * core_arithmetic_le_lem_36 τ (x + z) y := by
  have : matrixMatrixDef_114 (γ *ᵥ z) (γ *ᵥ y) = matrixMatrixDef_114 z y := by
    rw [matrixMatrixDef_114, matrixMatrixDef_114, ← vecMul_transpose γ z, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hγ]
  rw [this, card_le_of_mvpoly_poly_lem_46, convex_measure_eq_lem_46, convex_measure_eq_lem_46, combinatorics_graph_eq_lem_1520, combinatorics_graph_eq_lem_3522, ← add_assoc, ← mul_assoc, ← mul_assoc, ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166,
    ← MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166]
  congr 2; push_cast; ring
lemma combinatorics_graph_eq_lem_2958 {N q : ℕ} (h : q ∣ N) (MatrixLinearNs996 : N ≠ 0) (n : ℤ) : ex (n / q) ^ N = 1 := by
  obtain ⟨t, rfl⟩ := h
  rw [div_eq_mul_one_div, MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_ne_zero_lem_124, pow_mul, deriv_coeff_abs_mem_lem n (MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_9808 (left_ne_zero_of_mul MatrixLinearNs996)).pow_eq_one, one_pow]

theorem complexAnalyticDef : MatrixLinearNs1698.IsMatrixLinearEqPred588 := by
  intro E h0 h1 matrix_linear_eventually_of_submodule_lem_4 polynomial_rings_le_lem_1756 matrix_linear_le_lem_2338 dg g
  refine MatrixLinearNs1698.supp_le_lem_24 (val_prod_le_lem E h0 h1 polynomial_rings_le_lem_1756 matrix_linear_le_lem_2338 dg g) fun M M0 ⟨_, V⟩ r => ?_
  obtain ⟨ne, c, C, V⟩ := V r
  obtain ⟨c₁, b₁⟩ := ((((MatrixLinearNs1698.CoreArithmeticInjNs2.const (2 * M)).mul (MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.pow 2)).add MatrixLinearNs1698.CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow c).add
    (((MatrixLinearNs1698.CoreArithmeticInjNs2.const (c * (r ^ 2 + 1))).mul (MatrixLinearNs1698.CoreArithmeticInjNs2.const (C + 1 + Fintype.card (tensorLiouvilleDef_74 g r M)))).add
      ((MatrixLinearNs1698.CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul MatrixLinearNs1698.CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).pow (Fintype.card (artinGaloisDef_1040 g))))
  refine ⟨c₁, fun T k α D core_arithmetic_ne_zero_lem_632 polynomialRingsDef_1072 ⟨CoreArithmeticNs646, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.artin_galois_le_lem_818.2.1 g r).1 ℚ).1 α).1 polynomialRingsDef_1072
  have hT := core_arithmetic_ne_zero_lem_632.1
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  obtain ⟨eT, h_step_hyp_38604, -⟩ := (E.artin_galois_le_lem_818.2.2.1 g r).1 T hT
  have e' := ((E.artin_galois_le_lem_818.2.2.1 g r).2.1 _ hτ (polynomial_rings_eq_lem_2610 T) _ h_step_hyp_38604).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', h_step_hyp_8732, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, matrix_linear_le_lem_2088, -⟩ := (E.artin_galois_le_lem_818.2.2.1 g r).2.1 _ hτ' (toR γ * polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 b)
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T))) (h_step_hyp_38604.add (IsSymm.map
    ((hs.map _).add ((((E.artin_galois_le_lem_818.1 g r).1 ℝ 0 0 0 0 0 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have PolynomialRingsStruct336 : (D : ℚ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have h_ne_zero_hyp_1782 : (D : ℝ) ≠ 0 := by exact_mod_cast CoreArithmeticNs646.ne'
  have en : ∀ p q, combinatorics_graph_eq_lem_20 γ b s (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) = A (matrix_linear_eq_lem_9940 g r p) (matrix_linear_eq_lem_9940 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (matrix_linear_eq_lem_9940 g r p)) (matrix_linear_eq_lem_9940 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ PolynomialRingsStruct336]
  let A₀ : AbelianHeightsNs14 g ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j))
  let B : OptimalSubvarieties.MatrixLinearNs2262 g r ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
  let S : MatrixLinearNs1734 r ℤ := of fun i j => A (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))
  have a0 : combinatoricsGraphDef_32 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ PolynomialRingsStruct336]; rfl
  have matrix_linear_eq_lem_4104 : ∀ i j, submoduleMatrixMatrixDef_2 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [submoduleMatrixMatrixDef_2, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, matrixLinearDef_906 (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : submoduleMatrixMatrixDef_2 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((submoduleMatrixMatrixDef_2 b)ᵀ * J (Fin g) ℝ * submoduleMatrixMatrixDef_2 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [combinatorics_graph_eq_lem_20, core_arithmetic_eq_lem_17920, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← abs_lt_lem_70, submoduleMatrixMatrixDef_2, map_apply, this]
      simp only [toR, submoduleMatrixMatrixDef_2, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := combinatorics_graph_eq_lem_5926 (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m)
    rw [combinatorics_graph_eq_lem_4700, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, combinatorics_graph_eq_lem_242,
      show matrixMatrixDef_114 (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) (submoduleMatrixMatrixDef_2 b *ᵥ artinGaloisDef_98 m) = 0 by linarith, smul_zero, add_zero]
    simp only [artinGaloisDef_98, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : AbelianHeightsNs14 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have artin_galois_eq_lem_1714 : ∀ X : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), abs_lt_lem_70] at this
  have coreArithmeticDef_2204 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (combinatoricsGraphDef_32 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have artin_galois_eq_lem_10278 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : AbelianHeightsNs14 g ℤ) i j / D := fun i j => by
    have : toR (combinatoricsGraphDef_32 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [artin_galois_eq_lem_1714, map_neg, map_mul, map_mul, ← artin_galois_eq_lem_1714 (J _ _), abs_lt_lem_258, tr, map_neg, map_mul, map_mul, ← tr (J _ _), abs_lt_lem_70,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, combinatoricsGraphDef_32, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ h_ne_zero_hyp_1782]
  obtain ⟨σ, n, x, h_step_hyp_7516, key⟩ := matrix_linear_eventually_of_submodule_lem_4.1 g A₀ D CoreArithmeticNs646 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change combinatoricsGraphDef_32 _ = combinatoricsGraphDef_32 _
      have : combinatoricsGraphDef_32 A₀ᵀ = (combinatoricsGraphDef_32 A₀)ᵀ := rfl
      rw [artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, map_mul, map_mul, map_zsmul, ← artin_galois_eq_lem_1714, ← artin_galois_eq_lem_1714, ← artin_galois_eq_lem_1714, this, a0, abs_lt_lem_258, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, h_step_hyp_8732, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ coreArithmeticDef_2204))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ h_ne_zero_hyp_1782] at key
  have MatrixLinearNs996 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, h_step_hyp_3136, fd, le, IsHasSumEqPred, abs_mem_lem_412, IsAbsEqZeroPred22, IsConvexMeasureExistsPred82, ok⟩ := V T k core_arithmetic_ne_zero_lem_632 (2 * M * D ^ 2) r (Finset.univ.image coeffDef_70)
    (Nat.pos_of_ne_zero MatrixLinearNs996) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [coeffDef_70]
      · simp only [coeffDef_70, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 matrix_linear_le_lem_2088
  obtain ⟨core_arithmetic_ne_zero_lem_186, ht⟩ := combinatorics_graph_le_lem_2992 (k := k') h1 IsAbsEqZeroPred22 (div_ne_zero h_step_hyp_7516 h_step_hyp_3136) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := combinatorics_graph_exists_lem_152 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := combinatorics_graph_exists_lem_152 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ coeffDef_70 p.1)
    rw [← matrix_linear_eq_lem_5244 B matrix_linear_eq_lem_4104, matrix_linear_ne_zero_lem_858] at e2
    obtain ⟨a₃, matrix_linear_eq_lem_9940⟩ := combinatorics_graph_exists_lem_152 (N := D * (M * D)) ⟨2, by ring⟩ MatrixLinearNs996 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← matrix_linear_eq_lem_5244 _ artin_galois_eq_lem_10278] at matrix_linear_eq_lem_9940
    have matrix_linear_eq_lem_662 : matrix_linear_exists_lem (M * D) a₁ + matrix_linear_exists_lem (M * D) a₂ = toR γ *ᵥ matrix_linear_exists_lem (2 * M * D ^ 2) a₃ := by
      rw [← matrix_linear_eq_lem_9940, mulVec_mulVec, coreArithmeticDef_2204, one_mulVec, artin_galois_lt_lem_932]
    choose x' hx using fun m => combinatorics_graph_exists_lem_152 (N := 2 * D ^ 2) ⟨M, by ring⟩ MatrixLinearNs996 (x m)
    have sh := combinatorics_graph_eq_lem_4416 (artinGaloisDef_1512 γ (tau_2 T)) (matrix_linear_exists_lem (M * D) a₁) (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)) (coeffDef_70 p.1)
    rw [e2, matrix_linear_eq_lem_662, convex_measure_eq_lem_46 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, combinatorics_graph_eq_lem_580 (matrixLinearDef_1370 T) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s)), add_div, s0,
      MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_10166] at sh
    have fin : σ / ϑ * co M (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 γ b s) T) p = ∑ m, ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m)) (matrix_linear_exists_lem (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (polynomial_rings_eq_lem_1228 T (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m + a₃)) (coeffDef_70 p.1) / ϑ)))) := by
      have mvpoly_poly_tot_deg_exists_lem_18 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) =
          matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s) + matrixMatrixDef_14 ((2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (toR γ * polynomial_rings_eq_lem_2610 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [combinatorics_graph_eq_lem_1438 E M m', polynomial_rings_eq_lem_1228, t1, t2, matrix_linear_le_lem_2088, e1, mvpoly_poly_tot_deg_exists_lem_18, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have linear_recurrence_eq_lem_486 := congrArg (· * (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-matrixMatrixDef_114 (toR γ *ᵥ matrix_linear_exists_lem (2 * M * D ^ 2) a₃) (toR γ *ᵥ polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)) / 2 : ℝ) : ℂ) *
        (ex (matrixLinearDef_906 (matrixLinearDef_1370 T) (coeffDef_70 p.1) / 2) * ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (matrix_linear_exists_lem (2 * M * D ^ 2) a₃ + polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)))
      simp only [Finset.sum_mul] at linear_recurrence_eq_lem_486
      refine Eq.trans (by ring) (linear_recurrence_eq_lem_486.trans (Finset.sum_congr rfl fun m _ => ?_))
      have complexAnalyticDef_42 : OptimalSubvarieties.complexAnalyticDef_42 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := sum_mem_lem_1646 (tau_2 T) (matrix_linear_exists_lem (2 * M * D ^ 2) (x' m)) (polynomial_rings_eq_lem_2610 T *ᵥ artinGaloisDef_98 (coeffDef_70 p.1)) (matrix_linear_exists_lem (2 * M * D ^ 2) a₃) g2
      rw [complexAnalyticDef_42, hx, polynomial_rings_eq_lem_1228, artin_galois_lt_lem_932, ← matrixLinearDef_906]
      linear_combination (ex ((-matrixMatrixDef_114 (matrix_linear_exists_lem (M * D) a₁) (matrix_linear_exists_lem (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (matrixLinearDef_906 (matrixLinearDef_1370 T) (coeffDef_70 p.1) / 2) * ex ((coeffDef_70 p.1 ⬝ᵥ S *ᵥ coeffDef_70 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact ConvexMeasureSitesNs2.core_arithmetic_prop_lem_8 _ fun m => ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, combinatorics_graph_eq_lem_3666 (by positivity),
        one_pow]) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_2958 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412
          (combinatorics_graph_eq_lem_2958 ⟨M ^ 2, by ring⟩ N2 _) (ConvexMeasureSitesNs2.matrix_linear_exists_of_poly_lem N2 abs_mem_lem_412 (combinatorics_graph_eq_lem_3666 MatrixLinearNs996 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := core_arithmetic_ne_zero_lem_632.2.1
  obtain ⟨al, h_step_hyp_47316⟩ := artin_galois_prop_lem_1316 h0 (ne T hT) core_arithmetic_ne_zero_lem_632.2.2.2
  have p0 := combinatorics_graph_le_lem_410 h0 al
  have p1 := card_le_lem_510 h0 h1 al h_step_hyp_47316
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have IsMvpolyPolyCardExistsPred10 := (b₁ (D + 2) (by linarith)).2
  have witt_subspace_eq_lem_336 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have core_arithmetic_exists_lem_182 : ((Finset.univ : Finset (artinGaloisDef_1040 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (artinGaloisDef_1040 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht IsMvpolyPolyCardExistsPred10
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at IsMvpolyPolyCardExistsPred10
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Fintype.card (tensorLiouvilleDef_74 g r M) := Nat.cast_nonneg _
  have matrix_linear_ne_zero_lem_334 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (artinGaloisDef_1040 g) := by positivity
  have core_arithmetic_exists_lem_1208 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, IsHasSumEqPred.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le core_arithmetic_ne_zero_lem_632.2.2.1, core_arithmetic_ne_zero_lem_186⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := witt_subspace_eq_lem_336.trans (le_trans (le_add_of_nonneg_right (by positivity)) IsMvpolyPolyCardExistsPred10)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right IsMvpolyPolyCardExistsPred10 (by linarith))
    have := mul_le_mul_of_nonneg_left (IsConvexMeasureExistsPred82.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg matrix_linear_ne_zero_lem_334 p0, mul_nonneg core_arithmetic_exists_lem_1208 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 linear_recurrence_eq_lem_476]

end OptimalSubvarieties.CoreArithmeticInjNs
