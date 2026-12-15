import Proofs.MatrixLinear.MCoreArithmeticNs42
import Proofs.ArtinGalois.MMatrixLinearEqPart2
import Proofs.MatrixLinear.MMatrixLinearIff
import Proofs.PolynomialRings.PolynomialRingsEqPart7
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix Complex PureShimura.Lie PureShimura.L PureShimura.Top PureShimura.Top.U
variable {n r : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} {E : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrix_sum_eq_lem_130 (F : CoreArithmeticNs2402) [FiniteDimensional ℚ F] : Nonempty (ArtinGaloisNs206 F) := matrix_linear_eq_lem_7804 fun φ =>
  (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem sum_eq_lem_570 (ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_poly_eq_lem_1212 (ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [sum_eq_lem_570 ρ x]; ext; simp [Matrix.sum_apply]
theorem matrix_eq_zero_lem_158 {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem CoreArithmeticNs42.core_arithmetic_exists_lem_904 (R : CoreArithmeticNs42 L J E ι) {c : IsPolynomialRingsEqPred490 n ℚ} (z : R.ρ (polynomialRingsDef_1212 ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem CoreArithmeticNs42.SchemesCurvesNs32 (R : CoreArithmeticNs42 L J E ι) (cm : CombinatoricsGraphNs366 E) : ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := matrix_linear_iff_lem_442 E
  obtain ⟨K⟩ := matrix_sum_eq_lem_130 F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.SchemesCurvesNs32 K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.artinGaloisDef_934
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.mvpolyPolySumDef_28 (Pi.single k 1)) fun σ => by
      simpa only [mvpoly_poly_eq_lem_1212 R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, mvpoly_poly_eq_lem_10] using R.matrix_linear_eq_lem_5466 σ
  obtain ⟨τ, p, q⟩ := matrix_linear_eq_lem_7418 (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.core_arithmetic_exists_lem_904 ((sum_eq_lem_570 _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, sum_eq_lem_570]; simp only [matrix_eq_zero_lem_158, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem core_arithmetic_exists_lem_1186 (h : 0 ∈ matrix_linear_nonempty_lem_12 L) : ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := matrix_exists_lem_58 (Q := -matrix_linear_mem_lem_2370 L ℚ) (by
    have := h.2
    rw [sum_eq_zero_lem_176, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [matrix_linear_mem_lem_2370])
  have s : ∀ x : IsPolynomialRingsEqPred490 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (matrix_linear_eq_zero_lem_210 h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => sum_eq_of_matrix_lem_262 (by rw [← matrix_linear_eq_lem_4996, s]; simp only [matrix_eq_zero_lem_158]), fun i => matrix_sum_eq_zero_lem_18 _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, matrix_eq_zero_lem_202, neg_zero]), fun _ => rfl⟩, c, by simpa [MatrixLinearNs2372.IsSubmoduleEqPred8] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem core_arithmetic_eq_lem_21744 (h : CombinatoricsGraphAlgNs A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : CoreArithmeticNs6 A l μ) : IsAbsLePred64 Aᵀ l := by
  have k := h.con {i | ∃ μ, CoreArithmeticNs6 A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [core_arithmetic_eq_lem_22156]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', AbsVariant Aᵀ (Aᵀ j) m' → ∀ m, AbsVariant A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, core_arithmetic_eq_lem_22156, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem polynomial_rings_exists_lem_736 (P : MatrixLinearNs946 L J E A ⊤) (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (z : J ≠ 0) {g m} (C : MatrixLinearNs642.CombinatoricsGraphNs30 L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : MatrixLinearNs2372.AbelianHeightsNs14 g ℚ →+* MatrixLinearNs2372.AbelianHeightsNs14 g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] MatrixLinearNs2372.AbelianHeightsNs14 g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (sum_eq_of_matrix_lem_116 _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := matrix_sum_eq_lem_130 E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have matrix_linear_iff_lem_120 : ∀ σ : ℂ ≃+* ℂ, MatrixLinearNs100 A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (MatrixLinearNs1132.matrix_linear_iff_lem_120 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.coreArithmeticDef_570 i j d)⟩
  have ne := fun σ i q => U.MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ i (inj _ q)
  obtain ⟨l, convexMeasureDef_642, v, v0, q⟩ := (matrix_linear_iff_lem_120 (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.matrix_linear_le_lem_378.1.two (ne _) ⟨0, P.matrix_linear_le_lem_378.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, artinGaloisDef_132⟩ : ∃ x : MatrixLinearNs2372.AbelianHeightsNs14 g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (mvpoly_poly_eq_lem_10 J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (MatrixLinearNs2372.matrix_linear_eq_lem_7998 g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (MatrixLinearNs2372.artinGaloisDef_132 C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.artinGaloisDef_132]
    ext; simp [hρ, φ, mvpoly_poly_eq_lem_10, Matrix.sum_apply]
  have matrixDef_332 : ∀ (y : IsPolynomialRingsEqPred490 n ℂ) (c : ℂ), ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [artinGaloisDef_132, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.cen _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have absDef_436 : ∀ σ, CoreArithmeticNs6 A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((matrixDef_332 _ _ (P.matrix_linear_eq_lem_5466 σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((matrixDef_332 _ _ (MatrixLinearNs1132.coreArithmeticDef_20 P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := MatrixLinearNs1740.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← matrix_eq_lem_270]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, AbsVariant A l m → MatrixLinearNs1740 (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (matrix_linear_iff_lem_120 σ) P.matrix_linear_le_lem_378.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).IsCoreArithmeticEqPred2 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := matrix_linear_exists_lem_1004 P matrix_eq_zero_lem_168 z
  exact ⟨l, ⟨convexMeasureDef_642, core_arithmetic_eq_lem_21744 P.matrix_linear_le_lem_378.1 u (absDef_436 σ)⟩, Set.forall_mem_range.2 absDef_436⟩

theorem core_arithmetic_eq_lem_582 : IsPolynomialRingsExistsPred364 := fun _ _ _ matrix_eq_zero_lem_168 _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact core_arithmetic_exists_lem_1186 matrix_eq_zero_lem_168) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P matrix_eq_zero_lem_168 cm a; R.SchemesCurvesNs32 cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => polynomial_rings_exists_lem_736 P matrix_eq_zero_lem_168 cm z C⟩
end PureShimura.LT.M
