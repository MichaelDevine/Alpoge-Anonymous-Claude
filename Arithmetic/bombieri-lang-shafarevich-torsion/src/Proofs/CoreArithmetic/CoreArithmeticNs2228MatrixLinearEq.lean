import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.ComplexAnalytic.CoreArithmeticNs4000ArtinGaloisEq
import Proofs.ArtinGalois.MatrixLinearNs1854MatrixLinearEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3620CombinatoricsGraphExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2228
open Matrix PolynomialRingsNs410 CoreArithmeticNs1168.K CoreArithmeticNs3620
open MatrixLinearNs2372 (artinGaloisDef_1040 SchemesCurvesNs244 absDef_314)
open ArtinGaloisNs790 (AlgebraicNumbers)
variable {h : ℕ}

def co : (artinGaloisDef_1040 h → ℚ) ≃ₗ[ℚ] PolynomialRingsStruct384 (Fin h) where
  toFun y := (-(y ∘ .inr), y ∘ .inl)
  invFun a := Sum.elim a.2 (-a.1)
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp
  left_inv y := by ext (i | i) <;> simp
  right_inv a := by ext <;> simp
theorem matrix_linear_eq_lem_13476 (y : artinGaloisDef_1040 h → ℚ) : co y = (-(y ∘ .inr), y ∘ .inl) := rfl

theorem abs_lt_lem_346 {y : artinGaloisDef_1040 h → ℚ} : co y ∈ MatrixLinearNs2444 (Fin h) ↔ ∃ m : artinGaloisDef_1040 h → ℤ, y = fun i => (m i : ℚ) := by
  simp only [MatrixLinearNs2444, AddSubgroup.mem_prod, matrix_linear_eq_lem_13476, neg_mem_iff, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one, Function.comp]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨m, e⟩ => e ▸ ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩⟩
  choose a ha using a
  choose b hb using b
  exact ⟨Sum.elim b a, by ext (i | i) <;> simp [ha, hb]⟩
theorem core_arithmetic_eq_lem_16822 (x y : artinGaloisDef_1040 h → ℚ) : IsMatrixSumEqPred2 (co x) (co y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y) := by
  simp [IsMatrixSumEqPred2, matrix_linear_eq_lem_13476, J, dotProduct, mulVec, one_apply]
theorem core_arithmetic_eq_lem_3100 (W : MatrixLinearNs2372.ArtinGaloisNs1088 h) (y : artinGaloisDef_1040 h → ℚ) : convex_measure_exists_lem_240 W (linear_recurrence_eq_of_computable_lem (co y)) = MatrixLinearNs2372.matrixDef_792 W *ᵥ fun i => (y i : ℂ) := by
  ext i
  simp [convex_measure_exists_lem_240, linear_recurrence_eq_of_computable_lem, matrix_linear_eq_lem_13476, MatrixLinearNs2372.matrixDef_792, CoreArithmeticNs1168.K.artinGaloisDef_132, mulVec, dotProduct, one_apply, add_comm]
theorem core_arithmetic_eq_lem_11982 (z : ℂ) : MatrixLinearNs2372.ex z = CoreArithmeticNs1168.K.ex (2 * z) := by rw [MatrixLinearNs2372.ex, CoreArithmeticNs1168.K.ex]; congr 1; ring
theorem core_arithmetic_eq_lem_22882 {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} (s : W.IsSymm) (y : artinGaloisDef_1040 h → ℚ) : MatrixLinearNs2372.mvpolyPolyDef_720 W y = CoreArithmeticNs1748 W (linear_recurrence_eq_of_computable_lem (co y)) := by
  rw [MatrixLinearNs2372.mvpolyPolyDef_720, CoreArithmeticNs1748, matrixLinearDef_20, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : CoreArithmeticNs1168.K.artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (co y)).1 = fun j => -(y (.inr j) : ℂ) := by ext; simp [CoreArithmeticNs1168.K.artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, matrix_linear_eq_lem_13476]
  have e₂ : CoreArithmeticNs1168.K.artinGaloisDef_132 (linear_recurrence_eq_of_computable_lem (co y)).2 = fun j => (y (.inl j) : ℂ) := by ext; simp [CoreArithmeticNs1168.K.artinGaloisDef_132, linear_recurrence_eq_of_computable_lem, matrix_linear_eq_lem_13476]
  rw [convex_measure_exists_lem_240, e₁, e₂, CoreArithmeticNs1168.K.ex, CoreArithmeticNs1168.K.ex, ← Complex.exp_add]
  generalize (fun j => -(y (.inr j) : ℂ)) = a
  generalize (fun j => (y (.inl j) : ℂ)) = b
  change MatrixLinearNs2372.ex (((fun j => (n j : ℂ)) + a) ⬝ᵥ W *ᵥ ((fun j => (n j : ℂ)) + a) / 2 + ((fun j => (n j : ℂ)) + a) ⬝ᵥ b -
    a ⬝ᵥ b / 2) = _
  generalize (fun j => (n j : ℂ)) = l
  have e : a ⬝ᵥ W *ᵥ l = l ⬝ᵥ W *ᵥ a := by rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  rw [MatrixLinearNs2372.ex]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, two_smul, e]
  ring
theorem core_arithmetic_eq_lem_22880 {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} (s : W ∈ absDef_314 h) :
    MatrixLinearNs2372.matrixDef_792 W * (-MatrixLinearNs2372.artinGaloisDef_132 W).map Complex.ofReal = Complex.I • MatrixLinearNs2372.matrixDef_792 W := by
  obtain ⟨-, a, -, -, b⟩ := (MatrixLinearNs2372.matrix_linear_eq_lem_7998 h).1 W s
  have c : (MatrixLinearNs2372.artinGaloisDef_132 W).map Complex.ofReal * fromRows W (1 : MatrixLinearNs2372.ArtinGaloisNs1088 h) = _ := (b _).2 rfl
  have e : MatrixLinearNs2372.matrixDef_792 W = (fromRows W (1 : MatrixLinearNs2372.ArtinGaloisNs1088 h))ᵀ * J (Fin h) ℂ := by
    ext a (b | b) <;> simp [MatrixLinearNs2372.matrixDef_792, J, Matrix.mul_apply, one_apply, s.1.apply, eq_comm]
  have d : J (Fin h) ℂ * (-MatrixLinearNs2372.artinGaloisDef_132 W).map Complex.ofReal = ((MatrixLinearNs2372.artinGaloisDef_132 W).map Complex.ofReal)ᵀ * J (Fin h) ℂ := by
    have := congrArg Complex.ofRealHom.mapMatrix (eq_neg_of_add_eq_zero_left a)
    have j : Complex.ofRealHom.mapMatrix (J (Fin h) ℝ) = J (Fin h) ℂ := by
      ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite Complex.ofReal]
    rw [← Matrix.mul_neg, map_mul, map_mul, j] at this
    exact this.symm
  rw [e, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← transpose_mul, c, transpose_smul, Matrix.smul_mul]

theorem core_arithmetic_eq_of_matrix_lem_162 {α β : Type} [Fintype β] (u : Matrix α β ℤ) (y : β → ℤ) (N : ℚ) :
    (fun i => ((u *ᵥ y) i : ℚ) / N) = u.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (y i : ℚ) / N := by
  ext i; simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
theorem core_arithmetic_eq_lem_12910 (x y : artinGaloisDef_1040 h → ℤ) (N : ℕ) : -((fun i => (x i : ℚ) / N) ⬝ᵥ J (Fin h) ℚ *ᵥ
    fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)) = 2 * ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := by
  have j : J (Fin h) ℚ = (J (Fin h) ℤ).map Int.cast := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [j, ← core_arithmetic_eq_of_matrix_lem_162, mulVec_smul]
  generalize J (Fin h) ℤ *ᵥ y = w
  simp only [dotProduct, Int.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring
theorem polynomial_rings_prop_of_mvpoly_poly_lem_702 {N : ℕ} (a : 0 < N) {k : ℤ} {u : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ} {i l : artinGaloisDef_1040 h}
    (q : MatrixLinearNs2372.ex ((Pi.single i 1 ⬝ᵥ J (Fin h) ℤ *ᵥ Pi.single l 1 : ℤ) * (k / N)) =
      MatrixLinearNs2372.ex (((u *ᵥ Pi.single i 1) ⬝ᵥ J (Fin h) ℤ *ᵥ u *ᵥ Pi.single l 1 : ℤ) * (1 / N))) :
    (N : ℤ) ∣ (uᵀ * J (Fin h) ℤ * u - k • J (Fin h) ℤ) i l := by
  have n' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.ne'
  obtain ⟨m, hm⟩ := MatrixLinearNs2372.CoreArithmeticNs4000.complex_analytic_eq_lem_660 q.symm
  rw [← vecMul_transpose u (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at hm
  simp only [mulVec_single_one, single_one_dotProduct, col_apply] at hm
  field_simp at hm
  refine ⟨m, ?_⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_iff_eq_add', mul_comm k]
  exact_mod_cast hm
theorem det_eq_lem_278 {a : ℚ} (n : a ≠ 0) (m : ℤ) : (2 * a)⁻¹ * a ≠ m := fun this => by
  field_simp at this
  have : (1 : ℤ) = 2 * m := by exact_mod_cast this
  omega
theorem core_arithmetic_mem_lem_772 {N N' : ℕ} (d : N ∣ N') (n : N' ≠ 0) (y : artinGaloisDef_1040 h → ℤ) : N' • co (fun i => (y i : ℚ) / N) ∈ MatrixLinearNs2444 (Fin h) := by
  obtain ⟨k, rfl⟩ := d
  have : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul n)
  rw [← map_nsmul, abs_lt_lem_346]
  exact ⟨k • y, by ext i; simp; field_simp⟩

theorem core_arithmetic_eq_lem_14220 {e : AlgebraicNumbers →+* ℂ} {ε θ c} {W : MatrixLinearNs2372.ArtinGaloisNs1088 h} (finrankDef_12 : MatrixLinearNs1644 e W c ε θ) {σ : ℂ ≃+* ℂ} {γ : AlgebraicNumbers → AlgebraicNumbers}
    (hσ : ∀ x, e (γ x) = σ (e x)) (U : ℕ → PolynomialRingsStruct384 (Fin h) →ₗ[ℚ] PolynomialRingsStruct384 (Fin h)) (act : ∀ N ≠ 0, SchemesCurvesNs286.IsCoreArithmeticPropPred12 ε θ γ N (U N))
    (core_arithmetic_ne_zero_lem_468 : ∀ N N', N' ≠ 0 → N ∣ N' → ∀ a, N • a ∈ MatrixLinearNs2444 _ → U N a - U N' a ∈ MatrixLinearNs2444 _) :
    ∃ u, SchemesCurvesNs244 σ W W u ∧ ∀ N ≠ 0, ∀ y, co ((u N).map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := by
  have key : ∀ N, ∃ u : MatrixLinearNs2372.AbelianHeightsNs14 h ℤ, N ≠ 0 → ∀ y, co (u.map (Int.cast : ℤ → ℚ) *ᵥ y) = U N (co y) := fun N => by
    by_cases n : N = 0
    · exact ⟨0, fun a => absurd n a⟩
    choose m hm using fun k : artinGaloisDef_1040 h => abs_lt_lem_346.1 (show co (co.symm (U N (co (Pi.single k 1)))) ∈ _ by
      rw [co.apply_symm_apply]
      exact (act N n).1 _ (abs_lt_lem_346.2 ⟨Pi.single k 1, by ext i; simp [Pi.single_apply]⟩))
    refine ⟨(of m)ᵀ, fun _ y => ?_⟩
    have : (of m)ᵀ.map (Int.cast : ℤ → ℚ) = LinearMap.toMatrix' (co.symm.toLinearMap ∘ₗ U N ∘ₗ co.toLinearMap) := by
      ext i k
      simpa [LinearMap.toMatrix'_apply] using (congrFun (hm k) i).symm
    rw [this, LinearMap.toMatrix'_mulVec]
    exact co.apply_symm_apply _
  choose u hu using key
  have c0 : c ≠ 0 := (sum_exists_lem_110 finrankDef_12 0).elim fun _ => left_ne_zero_of_mul
  refine ⟨u, ⟨finrankDef_12.sg, finrankDef_12.sg, fun N N' a b i k => ?_, fun N a => ?_, σ c / c, div_ne_zero ((map_ne_zero σ).2 c0) c0,
    fun N N' a b y => ?_⟩, hu⟩
  · have n := (Nat.pos_of_dvd_of_pos b a).ne'
    have := core_arithmetic_ne_zero_lem_468 N N' a.ne' b _ (core_arithmetic_mem_lem_772 dvd_rfl n (Pi.single k 1))
    rw [← hu N n, ← hu N' a.ne', ← map_sub, ← core_arithmetic_eq_of_matrix_lem_162, ← core_arithmetic_eq_of_matrix_lem_162, abs_lt_lem_346] at this
    obtain ⟨m, hm⟩ := this
    have := congrFun hm i
    simp only [Pi.sub_apply, mulVec_single_one, col_apply] at this
    have n' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n
    field_simp at this
    exact ⟨m i, by exact_mod_cast this⟩
  · have : NeZero N := ⟨a.ne'⟩
    have pr := MatrixLinearNs2372.MatrixLinearNs1854.artin_galois_eq_lem_9808 (n := N) a
    obtain ⟨k, -, hk⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (MatrixLinearNs2372.ex (1 / N))) (by rw [← map_pow, pr.pow_eq_one, map_one])
    have hk' : σ (MatrixLinearNs2372.ex (1 / N)) = MatrixLinearNs2372.ex ((k : ℤ) / N) := by
      rw [← hk, ← zpow_natCast, ← MatrixLinearNs2372.CoreArithmeticNs4000.polynomial_rings_eq_lem_1718, mul_one_div]
    refine ⟨k, hk', fun i l => ?_⟩
    have q := congrArg e (((act N a.ne').2 _ (core_arithmetic_mem_lem_772 dvd_rfl a.ne' (Pi.single i 1))).2 _
      (core_arithmetic_mem_lem_772 (N := 1) (one_dvd N) a.ne' (Pi.single l (-2))))
    have v : ∀ x y : artinGaloisDef_1040 h → ℤ, e (ε (IsMatrixSumEqPred2 (co fun i => (x i : ℚ) / N) (co fun i => (((-2 : ℤ) • y) i : ℚ) / (1 : ℕ)))) =
        MatrixLinearNs2372.ex ((x ⬝ᵥ J (Fin h) ℤ *ᵥ y : ℤ) * (1 / N)) := fun x y => by
      rw [finrankDef_12.ex, core_arithmetic_eq_lem_11982, core_arithmetic_eq_lem_16822, core_arithmetic_eq_lem_12910]
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have s2 : (Pi.single l (-2) : artinGaloisDef_1040 h → ℤ) = (-2 : ℤ) • Pi.single l 1 := by rw [← Pi.single_smul]; simp
    rw [hσ, ← hu N a.ne', ← hu N a.ne', ← core_arithmetic_eq_of_matrix_lem_162, ← core_arithmetic_eq_of_matrix_lem_162, s2, mulVec_smul, v, v, MatrixLinearNs2372.CoreArithmeticNs4000.polynomial_rings_eq_lem_1718, map_zpow₀, hk',
      ← MatrixLinearNs2372.CoreArithmeticNs4000.polynomial_rings_eq_lem_1718] at q
    exact polynomial_rings_prop_of_mvpoly_poly_lem_702 a q
  · rw [core_arithmetic_eq_lem_22882 finrankDef_12.sg.1, core_arithmetic_eq_lem_22882 finrankDef_12.sg.1, core_arithmetic_eq_of_matrix_lem_162, hu N' a.ne', finrankDef_12.mvpolyPolyDef_720, finrankDef_12.mvpolyPolyDef_720, map_mul, ← hσ,
      ((act N' a.ne').2 _ (core_arithmetic_mem_lem_772 (Dvd.dvd.trans ⟨2 * N, by ring⟩ b) a.ne' y)).1]
    field_simp

end TorsionPoints.P.CoreArithmeticNs2228
