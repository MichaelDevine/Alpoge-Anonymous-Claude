import Proofs.MatrixLinear.PolynomialRingsNs606CombinatoricsGraphNs978
import Proofs.MatrixLinear.PolynomialRingsNs1828FinrankSubmoduleLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs2326
open Matrix PureShimura.Z.ConvexMeasureSitesNs PolynomialRingsNs1828
open PureShimura.MatrixLinearNs806 (core_arithmetic_le_lem_6248 matrix_linear_eq_lem_4446)
open PureShimura.CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248)
open PureShimura.H (matrix_linear_eq_lem_120)
open W (coreArithmeticDef_224)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {D D₁ : PolynomialRingsNs280} {ι : MatrixLinearNs898 D D₁} {s M : ℕ} {τ : Fin s → CoreArithmeticNs1920 D₁.n ℚ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
def polynomialRingsDef_2 (ι : MatrixLinearNs898 D D₁) (τ : Fin s → CoreArithmeticNs1920 D₁.n ℚ) : MatrixLinearNs1520 D.n := (polynomialRingsDef_842 τ).comap ι.mulVecLin
theorem matrix_linear_iff_lem_944 : y ∈ matrixLinearDef_666 (polynomialRingsDef_2 ι τ) ↔ ∀ j, matrix_linear_eq_lem_120 D₁ (τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y := by
  rw [← matrix_linear_iff_lem_556, L.matrix_linear_iff_lem_1258, L.matrix_linear_iff_lem_1258]
  refine forall_congr' fun φ => ?_
  rw [show φ ∘ coreArithmeticDef_224 ι y = ι *ᵥ (φ ∘ y) from funext fun i => by simp [coreArithmeticDef_224, mulVec, dotProduct, ← Rat.smul_def]]
  rfl
theorem mvpoly_poly_le_of_submodule_lem (b : ∀ a, ι * ad D.L ℚ a = ad D₁.L ℚ (ι *ᵥ a) * ι) (i : ∀ j, D₁.MatrixLinearNs62 D₁ (τ j)) (m : x ∈ D.X) (m₁ : coreArithmeticDef_224 ι x ∈ D₁.X)
    (h : ∀ j, matrix_linear_eq_lem_120 D₁ (τ j) (coreArithmeticDef_224 ι x) = coreArithmeticDef_224 ι x) :
    D.ConvexMeasureNs1540 (polynomialRingsDef_2 ι τ) x ∧ D.submoduleAbsDef (polynomialRingsDef_2 ι τ) x = {y ∈ D.X | ∀ j, matrix_linear_eq_lem_120 D₁ (τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y} :=
  ⟨⟨m, fun v a v' a' => show ι *ᵥ ad D.L ℚ v *ᵥ v' ∈ polynomialRingsDef_842 τ by
    rw [mulVec_mulVec, b, ← mulVec_mulVec]; exact (matrix_linear_iff_lem_670 i m₁ h).2.1 _ a _ a', matrix_linear_iff_lem_944.2 h⟩,
    Set.ext fun _ => and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (matrix_linear_iff_lem_944.2 h)).trans matrix_linear_iff_lem_944⟩
theorem zmodZmodDef_192 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (al : ArtinGaloisStruct436) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (S : WittSubspaceNs1120) : IsMatrixLinearEqPred1768 S := by
  intro mvpolyPolyDef_720 ta re combinatoricsGraphDef_40 D cr
  have sum_eq_lem_636 : W.IsPolynomialRingsNeZeroPred D := let ⟨_, _, _, _, _, _, _, _, d⟩ := cr; d.cut.matrix_linear_eq_lem_14106.1
  obtain ⟨n, c₁, ta⟩ := ta D sum_eq_lem_636
  obtain ⟨c₂, r, z, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 D cr (n + D.n)
  obtain ⟨w₀, E₀, -⟩ := (mvpolyPolyDef_720 D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) 3 sum_eq_lem_636 (by omega) ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _), fun x => by simp, fun y m => Set.mem_of_eq_of_mem (submodule_eq_lem_66 y) m, by
    push_cast; omega, fun v _ => Submodule.subset_span ⟨1, v, fun _ => by simp, by simp⟩⟩ three_pos dvd_rfl (by omega)).1
  generalize ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3 + 2) ^ c₂ = Δ at E₀
  refine ⟨Δ + (3 + c₁ * 2) * D.n ^ 2 + (2 * n * w₀ + (c₁ + 3) * c₂) * W.deriv_eq_zero_lem D ^ 2, fun y U B M₀ a d IsMatrixLinearLePred76 m0 abelian_heights_eq_lem_2914 => ?_⟩
  obtain ⟨D₁, ι, X, N, s, τ, s₁, n₁, complexAnalyticDef_134, sz, MatrixLinearNs996, ht, hU, ex⟩ := ta y U B a d IsMatrixLinearLePred76
  obtain rfl : U = polynomialRingsDef_2 ι τ := Submodule.ext fun v => (hU v).trans convex_measure_iff_lem_118.symm
  obtain ⟨w, E, -⟩ := (mvpolyPolyDef_720 D₁ ι (X + 3) 3 s₁ (by omega) ⟨complexAnalyticDef_134.1.imp fun _ p => ⟨p.1, by omega, p.2.2⟩, complexAnalyticDef_134.2.1, complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1,
    complexAnalyticDef_134.2.2.2.2.1.trans (by push_cast; omega), complexAnalyticDef_134.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)).1
  obtain ⟨e, j, e0, en, ideal_zmod_eventually_lem, re⟩ := re D D₁ ι X X sum_eq_lem_636 s₁ complexAnalyticDef_134
  obtain ⟨c, -⟩ := ch D₁
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N ^ 2 * M₀ := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have LinearRecurrenceNs110 : 3 ∣ M := hM ▸ abelian_heights_eq_lem_2914.mul_left _
  obtain ⟨_, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M M0 LinearRecurrenceNs110
  obtain ⟨K, G⟩ := polynomial_rings_exists_lem_170 b
  have A := al D M _ θ 𝒯 M0 LinearRecurrenceNs110 b
  have I := fun j => det_card_eq_lem_12 (ht j).2.2.1.isUnit (ht j).1.1 (ht j).1.2
  have l : ∀ j, ∀ γ ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, τ j * submoduleDef_162 γ = submoduleDef_162 β * τ j := fun j γ g => by
    obtain ⟨P, P', p, p'⟩ := (ht j).2.2.2
    obtain ⟨S, s1, s2⟩ := val_exists_lem_92 (I j) ⟨_, p.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩ ⟨_, p'.trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
      ⟨_, hM⟩ (core_arithmetic_mem_lem_1012 g)
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 (I j) (core_arithmetic_mem_lem_410 g)) (det_eq_lem_346 (I j))) s1 s2
    exact ⟨β, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (I j))]⟩
  obtain ⟨T, u, v⟩ := abs_exists_lem_494 I l cn c E LinearRecurrenceNs110
  have im := complexAnalyticDef_134.2.2.2.1
  have up : ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β₁ ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, (∀ x, coreArithmeticDef_224 ι (arithmeticAction β x) = arithmeticAction β₁ (coreArithmeticDef_224 ι x)) ∧ ∀ j, ∃ ε ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x,
      matrix_linear_eq_lem_120 D₁ (τ j) (arithmeticAction β₁ x) = arithmeticAction ε (matrix_linear_eq_lem_120 D₁ (τ j) x) := fun β g => by
    obtain ⟨β₁, p, q⟩ := ex M M0 LinearRecurrenceNs110 β g
    refine ⟨β₁, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 p, fun x => ?_, fun j => (l j β₁ p).imp fun ε t => ⟨t.1, fun x => ?_⟩⟩
    · rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) ((L.matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 q).trans (L.matrix_eq_lem_2850 _ _)))).trans
        (mulVec_mulVec _ _ _).symm)
    · rw [← core_arithmetic_mem_lem_614, ← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418, t.2, submodule_eq_lem_418]
  have h := matrix_linear_iff_lem_944.1 a.2.2
  have ws := (mvpoly_poly_le_of_submodule_lem complexAnalyticDef_134.2.2.1 I a.1 (im y a.1) h).2
  have matrixMatrixDef_208 : ∀ x, x ∈ {x ∈ D.X | ∀ f ∈ (fun f x => j x ^ (w + w) * f (coreArithmeticDef_224 ι x)) '' T, f x = 0} ↔ x ∈ D.X ∧ coreArithmeticDef_224 ι x ∈ PolynomialRingsNs988 τ := fun x =>
    and_congr_right fun m => by
      rw [← v, Set.forall_mem_image]
      exact ⟨fun p => ⟨im x m, fun f q => (mul_eq_zero.1 (p q)).resolve_left (pow_ne_zero _ (ideal_zmod_eventually_lem x m))⟩,
        fun p f q => mul_eq_zero_of_right _ (p.2 f q)⟩
  obtain ⟨t1, t2⟩ := A ⊤ D.y₀ ⟨CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩
  rw [show abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact polynomial_rings_mem_lem_224 g n.1)
    fun y n => artin_galois_mem_lem_1248 ⟨n, L.matrix_linear_mem_lem_2534⟩] at t1 t2
  replace t2 : MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) D.X = W.deriv_eq_zero_lem D := by rw [t2, PolynomialRingsNs280.finrankDef_12, inf_eq_right.2 fun _ _ => L.matrix_linear_mem_lem_2534]; rfl
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, wd⟩ := E.pos
  refine fun k => matrix_linear_le_lem_828 (combinatoricsGraphDef_40 _ _ _ θ 𝒯 _ K G _ _ (e * (w + w)) w₀ (Δ * M ^ D.n ^ 2) _ t1 (fun k f a => by_contra fun n => ?_)
    (Set.image_subset_iff.2 fun f q => re _ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) _ (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (ex M M0 LinearRecurrenceNs110) _ f (u q)) (by positivity) E₀.pos.2.2.2.1
    (fun y n => ?_) k) (polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 ⟨_, hM.trans (mul_comm _ _)⟩)) (fun x m => ⟨_, ⟨(A _ _ (L.abelian_heights_eq_lem_404 a)).2,
      ⟨(A _ _ (L.abelian_heights_eq_lem_404 a)).1, ?_⟩, fun W ⟨core_arithmetic_mem_lem_1062, le⟩ ge => ?_⟩, artin_galois_mem_lem_1248 m⟩) (Nat.mul_le_mul_right _ ?_)
  · refine (E₀.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
      (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
    rw [t2]; exact Nat.lt_succ_self _
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z D 3 y = 0 => (E₀.core_arithmetic_eq_zero_lem_48 y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
    exact ⟨_, polynomial_rings_exists_lem_530 (core_arithmetic_le_lem_6248 LinearRecurrenceNs110) (E₀.polynomial_rings_iff_lem_218 a), a0⟩
  · rintro _ ⟨β, g, x, n, rfl⟩
    obtain ⟨β₁, p, q, t⟩ := up β g
    refine (matrixMatrixDef_208 _).2 ⟨polynomial_rings_mem_lem_224 g n.1, im _ (polynomial_rings_mem_lem_224 g n.1), fun j => ?_⟩
    obtain ⟨ε, t1, t2⟩ := t j
    exact ⟨ε * β₁⁻¹, mul_mem t1 (inv_mem p), by rw [q, t2, (ws.subset n).2, core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
  · haveI : Countable (CoreArithmeticNs1920 D₁.n ℤ) := inferInstanceAs (Countable (Fin D₁.n → Fin D₁.n → ℤ))
    haveI : Countable (matrixLinearDef_768 D₁.n) := Units.val_injective.countable
    obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := card_le_of_mvpoly_poly_lem_20 linear_recurrence_eq_lem_320 p2 b.model core_arithmetic_mem_lem_1062 ((Set.to_countable {γ : Fin s → matrixLinearDef_768 D₁.n | (∀ j, γ j ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 3) ∧
        ∃ y ∈ D.X, ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y}).image fun γ => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M)
          {y ∈ D.X | ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y}) (by
      rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
      obtain ⟨p, q⟩ := mvpoly_poly_le_of_submodule_lem complexAnalyticDef_134.2.2.1 (fun j => det_eq_lem_328 (core_arithmetic_mem_lem_410 (g j)) (I j)) n (im y n) e
      beta_reduce
      rw [← q]
      exact (A _ _ (L.abelian_heights_eq_lem_404 p)).1.1) fun y n => by
      obtain ⟨p, -, q⟩ := (matrixMatrixDef_208 y).1 (le n)
      choose γ g e using q
      have : ∀ j, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j)⁻¹ * τ j) (coreArithmeticDef_224 ι y) = coreArithmeticDef_224 ι y := fun j => by rw [submodule_eq_lem_418, e, core_arithmetic_mem_lem_614, matrix_linear_eq_lem_4446]
      exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, p, this⟩, rfl⟩, artin_galois_mem_lem_1248 ⟨p, this⟩⟩
    obtain ⟨β, u, x', n, e'⟩ := sub (ge (artin_galois_mem_lem_1248 (polynomial_rings_eq_zero_lem_156 a.1)))
    obtain ⟨β₁, p, q, t⟩ := up β u
    refine sub.trans ?_
    rintro _ ⟨β', u', y', n', rfl⟩
    refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, ws.superset ⟨polynomial_rings_mem_lem_224 u n'.1, fun j => ?_⟩, by rw [core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_4446]⟩
    obtain ⟨ε, t1, t2⟩ := t j
    have k : ∀ y, matrix_linear_eq_lem_120 D₁ (submoduleDef_162 (γ j) * τ j) y = y → arithmeticAction (β₁ * γ j) (matrix_linear_eq_lem_120 D₁ (τ j) y) = arithmeticAction β₁ y := fun y a => by
      rw [core_arithmetic_eq_lem_24950, ← core_arithmetic_mem_lem_614 (γ j), ← submodule_eq_lem_418, a]
    rw [q, t2, polynomial_rings_exists_lem_340 t1 (mul_mem p (g j)) (core_arithmetic_mem_lem_602 (I j) (im _ n.1)) (by rw [← t2, k _ (n.2 j), ← q, ← e', h j]), k _ (n'.2 j)]
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = B + M₀ + 2 := ⟨_, rfl⟩
    have p : ∀ k, k + 1 ≤ Y ^ k := fun k => Nat.lt_pow_self (by omega)
    have q : X + N ≤ Y ^ c₁ := sz.trans (Nat.pow_le_pow_left (by omega) _)
    have h_val_hyp_172 : 6 ≤ Y ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ Y by omega) 3)
    have q' : w ≤ Y ^ ((c₁ + 3) * c₂) := by
      rw [pow_mul, pow_add]; exact le_trans (by omega) (wd.trans (Nat.pow_le_pow_left (by nlinarith) _))
    rw [t2, ← hY, pow_add, pow_add, pow_mul, pow_mul Y (_ + _), pow_add, pow_add, pow_mul Y c₁, hM, mul_right_comm 3]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by linarith [p Δ]) (Nat.pow_le_pow_left (Nat.mul_le_mul ?_
      (Nat.pow_le_pow_left (by omega) _)) _)) (Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul (p _) q')) _)
    · rw [pow_succ]; exact Nat.mul_le_mul (p 2) (by omega)
    · nlinarith [Nat.mul_le_mul_right ((w + w) * w₀) (en.trans n₁)]

end PureShimura.PolynomialRingsNs606.MatrixLinearNs2326
