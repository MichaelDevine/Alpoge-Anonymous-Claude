import Proofs.MatrixLinear.MatrixLinearNs1698MatrixLinear1134
import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq202
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_linear_mem_of_submodule_matrix_lem_38 matrix_linear_mem_of_submodule_matrix_lem_12 matrix_linear_mem_of_submodule_matrix_lem_30 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 matrix_linear_iff_lem_1230 mvpoly_poly_det_exists_lem_2 primeDef pp MatrixLinearSpanNs2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem prod_exists_of_matrix_lem {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, CoreArithmeticNs3878 q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, matrix_eq_lem_202.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem CoreArithmeticNs3878.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : CoreArithmeticNs3878 D α) (h' : CoreArithmeticNs3878 D β) : CoreArithmeticNs3878 D (α + β) := by
  simpa using h.core_arithmetic_prop_lem_12 h'.mvpoly_poly_eq_lem_14
theorem CoreArithmeticNs3878.matrixLinearDef_962 {a b : ℕ} {p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} (h : CoreArithmeticNs3878 a p) (h' : CoreArithmeticNs3878 b q) : CoreArithmeticNs3878 (a * b) (matrixDef_206 ℚ p q) :=
  (((h'.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_13916).mul h).discr_finrank_dvd_lem (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).core_arithmetic_prop_lem_12
    (((h.mvpoly_poly_eq_lem_4.mul core_arithmetic_eq_lem_13916).mul h').discr_finrank_dvd_lem (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem CoreArithmeticNs3878.trace {a : ℕ} {Y : MatrixLinearNs1734 r ℚ} (h : CoreArithmeticNs3878 a Y) (χ : MatrixLinearNs1734 r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (matrix_linear_eq_lem_1612 (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem matrix_iff_lem_162 {K : Type} [Field K] [CharZero K] (p q : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) : coreArithmeticDef_926 K (matrixDef_206 ℚ p q) = matrixDef_206 K (coreArithmeticDef_926 K p) (coreArithmeticDef_926 K q) :=
  matrix_eq_lem_1816 (Rat.castHom K) p q

theorem matrix_linear_eq_zero_of_matrix_lem_110 (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u} (mm : TensorLiouvilleStruct16 σ T T' u) {𝔨 B L} (t : CoreArithmeticNs1322 𝔨 B L)
    (ad : OptimalSubvarieties.ConvexMeasureNs1540 (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (artinGaloisDef_1040 g × Fin r) (artinGaloisDef_1040 g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ SchemesCurvesNs450 D P w) (hP : ∀ N : ℕ, 0 < N → ComplexAnalyticNs108.CoreArithmeticNs1746 N (IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N)) * P - P' * IsMvpolyPolyCardExistsPred10 (Fin r) (artin_galois_mem_lem_1100 (u N))))
    (CoreArithmeticNs646 : 0 < D) : (∀ χ : MatrixLinearNs1734 r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, SchemesCurvesNs450 D P' x → SchemesCurvesNs450 D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * matrixDef_206 ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, linearRecurrenceDef (c : ℚ) 0 v X ∈ tensorLiouvilleDef_70 ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ) (n : MatrixLinearNs1734 r ℚ), CoreArithmeticNs3878 1 b ∧ CoreArithmeticNs3878 1 z ∧ CoreArithmeticNs3878 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - MatrixLinearNs98 (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : MatrixLinearNs1734 r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + matrixDef_206 ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := matrix_linear_mem_lem_300 E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N MatrixLinearNs996 => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := prod_exists_of_matrix_lem x
    obtain ⟨b, matrix_linear_eq_lem_4104, y', mvpolyPolyMvpolyDef_202⟩ := prod_exists_of_matrix_lem y
    have z : ψ (χ * matrixLinearDef_1464 (MatrixLinearNs98 P' x') (MatrixLinearNs98 P' y')).trace = 0 :=
      matrix_linear_eq_zero_lem_630 fun N MatrixLinearNs996 => ((k N MatrixLinearNs996).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [matrix_linear_eq_lem_1612, matrix_eq_lem_1816, core_arithmetic_eq_of_matrix_lem_574, core_arithmetic_eq_of_matrix_lem_574, show x'.map ψ = _ from ex, show y'.map ψ = _ from mvpolyPolyMvpolyDef_202, map_smul, map_smul,
      matrix_linear_iff_of_matrix_lem_26.1 hx, matrix_linear_iff_of_matrix_lem_26.1 hy] at z
    change (_ * matrixDef_206 ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', matrix_linear_eq_lem_4104.ne',
      CoreArithmeticNs646.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := prod_exists_of_matrix_lem v
  obtain ⟨a', ha'⟩ := prod_exists_of_matrix_lem X
  obtain ⟨q0, V, coreArithmeticDef_2818⟩ := ha.up ha'.1
  obtain ⟨-, X', zmodDef_180⟩ := ha'.discr_finrank_dvd_lem q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 coreArithmeticDef_2818 zmodDef_180
  replace coreArithmeticDef_2818 : V.map ψ = _ := coreArithmeticDef_2818
  replace zmodDef_180 : X'.map ψ = _ := zmodDef_180
  have witt_subspace_eq_lem_336 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 MatrixLinearNs996)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k (q * c) V X' (by
    have := (tensorLiouvilleDef_70 ⊥ T').smul_mem (q : ℚ) h
    rw [matrix_linear_eq_lem_9388 _ _ _ _ _ E.artin_galois_le_lem_818.1, smul_zero] at this
    rwa [show combinatoricsGraphDef_32 (matrixLinearDef_1134 _ V X') = linearRecurrenceDef _ 0 _ _ from matrix_linear_eq_lem_8568 ψ _ V X', coreArithmeticDef_2818, zmodDef_180, qc])
  choose z hz using linear_recurrence_eq_lem_486
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, CoreArithmeticNs3878.int _, CoreArithmeticNs3878.int _, CoreArithmeticNs3878.int _, smul_right_injective _ witt_subspace_eq_lem_336 ?_,
    fun χ h => (linear_recurrence_eq_lem_500 χ h).imp fun s e => mul_left_cancel₀ witt_subspace_eq_lem_336 ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), matrix_eq_lem_2308, coreArithmeticDef_2818, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), matrix_eq_lem_2308, core_arithmetic_eq_of_matrix_lem_574, e1, matrix_eq_lem_2308, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this coreArithmeticDef_2818 zmodDef_180 qc
    rw [matrix_linear_eq_lem_1612, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), matrix_eq_lem_2308, matrix_eq_lem_1816, coreArithmeticDef_2818, zmodDef_180, qc] at this
    change (_ * (_ + matrixDef_206 ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem artin_galois_eq_lem_3740 {b v w z b₁ v₁ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : MatrixLinearNs1734 r ℚ) :
    S + matrixDef_206 ℚ v w = (S + matrixDef_206 ℚ v b - n) + (n + x • matrixDef_206 ℚ (y • v) z - matrixDef_206 ℚ w b₁) - matrixDef_206 ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem artin_galois_eq_lem_7932 {p w v₁ : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ} {s X c : MatrixLinearNs1734 r ℚ} {v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ} (e : -p - v₁ = w)
    (zmodDef_180 : -((2 : ℚ) • s) + matrixDef_206 ℚ (-p) w = X) : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (-c) + (2 : ℝ)⁻¹ • matrixDef_206 ℝ (coreArithmeticDef_926 ℝ (-w)) v) =
      matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 p) v) + matrixMatrixDef_14 (coreArithmeticDef_926 ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • matrixDef_206 ℝ (coreArithmeticDef_926 ℝ v₁) (v + coreArithmeticDef_926 ℝ (-w))) := by
  have matrix_linear_eq_lem_8260 : ∀ {m n : Type} (a : Matrix m n ℚ), coreArithmeticDef_926 ℝ (-a) = -coreArithmeticDef_926 ℝ a := fun a => by ext; simp
  rw [matrixMatrixDef_14, matrixMatrixDef_14, matrixMatrixDef_14, ← Matrix.map_add _ ofReal_add, ← zmodDef_180, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change coreArithmeticDef_926 ℝ _ + _ = coreArithmeticDef_926 ℝ s + _ • matrixDef_206 ℝ (coreArithmeticDef_926 ℝ p) _ + _
  simp only [MatrixLinearNs1842.G.matrix_eq_lem_770, MatrixLinearNs1842.G.matrix_eq_lem_2126, MatrixLinearNs1842.G.matrix_eq_lem_1316, matrix_iff_lem_162, matrix_linear_eq_lem_8260, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, matrix_linear_eq_zero_lem_718, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem matrix_linear_eq_lem_9342 : IsMatrixLinearEqPred482 := by
  intro E hO hR hS hK g r
  obtain ⟨h_mem_hyp_3274, hO⟩ := hO r
  obtain ⟨matrixDef_284, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have mvpoly_poly_eq_lem_1986 := ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow matrixDef_284
  have polynomial_rings_eq_lem_4406 := ((ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 2).mul (ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6.pow h_mem_hyp_3274)).mul (mvpoly_poly_eq_lem_1986.mul mvpoly_poly_eq_lem_1986)
  obtain ⟨c, hc⟩ := ((((ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 2).mul polynomial_rings_eq_lem_4406).mul polynomial_rings_eq_lem_4406).add ((mvpoly_poly_eq_lem_1986.add (ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.const 2)).pow cS)).add ComplexAnalyticNs108.ArtinGaloisNs1548.PolynomialRingsNs1260.polynomial_rings_eq_lem_6
  clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, val_fld_5106, val_fld_2816, val_fld_4138⟩ := E.artin_galois_le_lem_818
  obtain ⟨D₀, χ, h_step_hyp_42042, h_step_hyp_2722, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, PolynomialRingsNs2250, pj, hB⟩ := hR (tau_2 T) mm.src.2 B Y t.2.2.1 fun w h => matrix_linear_mem_of_submodule_matrix_lem_44 (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (submoduleMatrixMatrixDef_2 w)) _ (fun a x => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [MatrixLinearNs1842.G.matrix_eq_lem_2582] at this) _ (((val_fld_4138 g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, h_step_hyp_25170, B', core_arithmetic_le_lem_4580, st, s1, s2, hB'⟩ := hS (tau_2 T') mm.tgt.2 D P' pj'
  obtain ⟨matrix_linear_mem_lem_1776, k⟩ := matrix_linear_eq_zero_of_matrix_lem_110 E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_step_hyp_42042.ne'
  have hq : ∀ X : MatrixLinearNs1734 r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => matrix_linear_mem_of_submodule_matrix_lem_12 (K := ℚ) (ho ℚ X x)
  have prop_fld_1972 : ∀ X : MatrixLinearNs1734 r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have IsMatrixSumEqPred2 : ∀ a b : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, (matrixDef_206 ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, SchemesCurvesNs450 D P' a → SchemesCurvesNs450 D P' b → matrixDef_206 ℚ a b ∈ L := fun a b x y =>
    prop_fld_1972 _ (IsMatrixSumEqPred2 a b) fun i j => matrix_linear_mem_lem_1776 _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, matrix_linear_le_lem_238⟩ : ∃ pr : OptimalSubvarieties.MatrixLinearNs2262 g r ℚ →ₗ[ℚ] OptimalSubvarieties.MatrixLinearNs2262 g r ℚ, (∀ w, SchemesCurvesNs450 D P' (pr w)) ∧
      (∀ w, MatrixLinearNs98 (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, CoreArithmeticNs3878 1 w → CoreArithmeticNs3878 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • MatrixLinearNs98 (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact matrix_linear_prop_of_matrix_lem_136 pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, MatrixLinearNs98 P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact core_arithmetic_eq_of_matrix_lem_574 (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (val_fld_4138 g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, core_arithmetic_exists_lem_154⟩ := matrix_linear_eq_lem_11750 E (one_mem _) p hs mm.tgt
  have val_lt_lem_128 := (val_fld_2816 g r _ (matrix_linear_mem_lem_1944 E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from MatrixLinearNs1842.G.matrix_eq_lem_2794, Matrix.one_mul] at v1 core_arithmetic_exists_lem_154
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 p s) T' = T₁ at hw n₁ v1 core_arithmetic_exists_lem_154 val_lt_lem_128
  have a₁ := ((val_fld_5106 g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (val_fld_4138 g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, core_arithmetic_eq_lem_15176, hss⟩ := ((val_fld_4138 g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, linearRecurrenceDef (c : ℚ) 0 (v + (c : ℚ) • p) (X + matrixDef_206 ℚ p v + (2 * c : ℚ) • s) ∈ OptimalSubvarieties.submoduleDef_14 T₁ →
      linearRecurrenceDef (c : ℚ) 0 v X ∈ tensorLiouvilleDef_70 ⊥ T' := fun c v X h => (val_lt_lem_128 _).2 (by
    rw [core_arithmetic_eq_lem_15342 E (one_mem _) p hs c MatrixLinearNs1842.G.tendsto_sum_mem_lem_12]
    simpa [core_arithmetic_eq_lem_25068, tensorLiouvilleDef_70] using le_sup_left (b := subsetEqualIndicator g ⊥) h)
  have h_eq_hyp_9048 : submoduleAbsDef_2 (OptimalSubvarieties.submoduleDef_14 T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)) := fun v h => (hB' v).2 (matrix_linear_iff_of_matrix_lem_26.2
    (sub_eq_zero.1 (Matrix.ext fun i j => matrix_linear_eq_zero_lem_630 fun N MatrixLinearNs996 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-matrixDef_206 ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((matrix_linear_iff_lem_86 E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N MatrixLinearNs996
      obtain ⟨x, hx⟩ := (matrix_eq_lem_202.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : core_arithmetic_eq_lem_192 (OptimalSubvarieties.submoduleDef_14 T₁) ≤ L := fun S h => prop_fld_1972 S (t₁.2.1 S h) fun i j => matrix_linear_eq_zero_lem_630 fun N MatrixLinearNs996 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((matrix_linear_iff_lem_86 E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N MatrixLinearNs996
    simpa using e _ (hχ i j).2.2.2
  have matrixLinearDef_936 := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [matrix_linear_eq_zero_lem_718, IsConvexMeasureLtPred] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at matrixLinearDef_936
  obtain ⟨w, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have IsFinrankHasSumSumExistsPred : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← primeSpectrumIdealPrimeSpectrumDef_10, map_sub]; abel
  have abs_lt_lem_58 : CoreArithmeticNs3878 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := matrixLinearDef_936 1 one_pos
    have := ((hb.discr_finrank_dvd_lem pj.1 (one_dvd _)).core_arithmetic_prop_lem_12 (matrix_linear_le_lem_238 b hb)).add ((hz.core_arithmetic_eq_lem_300 pj.1).discr_finrank_dvd_lem pj.1 (by simp))
    nth_rewrite 1 [IsFinrankHasSumSumExistsPred b z 1 e] at this
    simpa using this
  have polyDef_4 := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, zmodDef_180⟩ : ∃ X, -((2 : ℚ) • s) + matrixDef_206 ℚ (-p) w = X := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_17984 : X.IsSymm := zmodDef_180 ▸ (hs.smul _).neg.add (IsMatrixSumEqPred2 _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have h_step_hyp_22114 : CoreArithmeticNs3878 (D * D) Ω := eΩ ▸ matrix_eq_lem_202.2 ⟨polyDef_4, fun i j => by
    obtain ⟨q, q0, V, coreArithmeticDef_2818⟩ := prod_exists_of_matrix_lem (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := matrixLinearDef_936 q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.discr_finrank_dvd_lem polyDef_4 (one_dvd _)).add ((((CoreArithmeticNs3878.int V).matrixLinearDef_962 hz).core_arithmetic_eq_lem_300 pj.1).discr_finrank_dvd_lem polyDef_4 (by simp))).core_arithmetic_prop_lem_12
      (abs_lt_lem_58.matrixLinearDef_962 (matrix_linear_le_lem_238 b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + matrixDef_206 ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • matrixDef_206 ℚ (V.map Int.cast) z - matrixDef_206 ℚ w (pr b)) -
        matrixDef_206 ℚ (pr (-p)) (pr b) := by
      rw [← zmodDef_180, coreArithmeticDef_2818]
      exact artin_galois_eq_lem_3740 (IsFinrankHasSumSumExistsPred b z q e) primeSpectrumIdealPrimeSpectrumDef_10 _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, matrix_linear_mem_lem_1776 _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, supp_coeff_eq_lem_16, mvpoly_poly_eq_lem_1066⟩ : ∃ c₀ : MatrixLinearNs1734 r ℚ, c₀.IsSymm ∧ CoreArithmeticNs3878 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      h_step_hyp_22114.core_arithmetic_eq_lem_300 (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X core_arithmetic_eq_lem_17984)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have h_eq_hyp_4692 := ((E.fr.hL2 g).2.1 γ).1
  have h_eq_hyp_4684 := SymplecticGroup.mem_iff'.1 h_eq_hyp_4692
  have det_eq_lem_342 : CoreArithmeticNs1322 h_step_hyp_25170 B' L := ⟨core_arithmetic_le_lem_4580.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det h_eq_hyp_4692)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det h_eq_hyp_4692)] at y ⊢
    change matrixLinearDef_1464 _ _ ∈ L
    rw [matrix_linear_eq_lem_12038 (h_eq_hyp_4684.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, linear_recurrence_exists_lem_6⟩ := matrix_linear_eq_lem_11750 E h_eq_hyp_4692 (combinatoricsGraphDef_32 γ.1 * -w) sc.neg mm.tgt
  have sumDef_200 : polynomial_rings_eq_lem_2610 T' + coreArithmeticDef_926 ℝ (-w) ∈ submoduleMatrixSubmoduleDef ℝ (B'.comap (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1))) := by
    have := add_mem (submodule_ne_of_matrix_lem h_eq_hyp_9048 core_arithmetic_eq_lem_15176) (submodule_matrix_mem_lem_40 (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show submoduleMatrixMatrixDef_2 p = coreArithmeticDef_926 ℝ p from rfl, ← MatrixLinearNs1842.G.matrix_eq_lem_2126, show p + pr (-p) = -w by rw [← primeSpectrumIdealPrimeSpectrumDef_10]; abel] at this
  have witt_subspace_eq_lem_336 : submoduleMatrixMatrixDef_2 (combinatoricsGraphDef_32 γ.1 * -w) = toR (combinatoricsGraphDef_32 γ.1) * coreArithmeticDef_926 ℝ (-w) := MatrixLinearNs1842.G.matrix_eq_lem_2582 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, h_step_hyp_25170, B', matrix_linear_mem_lem_1944 E h_eq_hyp_4692 _ sc.neg, core_arithmetic_prop_lem_1646 ((CoreArithmeticNs3878.int γ.1).discr_finrank_dvd_lem supp_coeff_eq_lem_16.1 (one_dvd _))
    (((CoreArithmeticNs3878.int γ.1).mul abs_lt_lem_58.mvpoly_poly_eq_lem_14).discr_finrank_dvd_lem supp_coeff_eq_lem_16.1 ⟨2 * D₀ * D, by ring⟩) supp_coeff_eq_lem_16.mvpoly_poly_eq_lem_14,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨det_eq_lem_342, matrix_linear_eq_of_matrix_lem_1150 s1 up, matrix_linear_eq_of_matrix_lem_1150 s2 up, matrix_linear_eq_of_matrix_lem_1150 t.2.2.2 (by omega)⟩, ((val_fld_4138 g r _ n₂).2.1 _ _ _ det_eq_lem_342).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact core_arithmetic_le_lem_4580, ?_, ?_⟩⟩
  · rw [v2, witt_subspace_eq_lem_336, ← Matrix.mul_add]
    exact matrix_linear_mem_of_submodule_matrix_lem_44 (mulLeftLinearMap _ ℝ (toR (combinatoricsGraphDef_32 γ.1))) _ (fun a x => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (U := B') (A := combinatoricsGraphDef_32 γ.1 * a) x
      rwa [MatrixLinearNs1842.G.matrix_eq_lem_2582] at this) _ sumDef_200
  · have mvpoly_poly_eq_lem_1986 : matrixDef_206 ℝ (coreArithmeticDef_926 ℝ (pr (-p))) (polynomial_rings_eq_lem_2610 T' + coreArithmeticDef_926 ℝ (-w)) ∈ submoduleMatrixSubmoduleDef ℝ L := matrix_linear_mem_of_submodule_matrix_lem_44 (matrixDef_206 ℝ _) _
      (fun a x => matrix_iff_lem_162 (K := ℝ) _ a ▸ submodule_matrix_mem_lem_40 (bL _ a (r1 _) ((hB' a).1 x))) _ sumDef_200
    have polynomial_rings_eq_lem_4406 := add_mem (submodule_ne_of_matrix_lem lL hss) (MatrixLinearNs1842.G.matrix_linear_iff_of_submodule_matrix_lem.2 (add_mem (submodule_matrix_mem_lem_40 (K := ℝ) mvpoly_poly_eq_lem_1066) (Submodule.smul_mem _ (2 : ℝ)⁻¹ mvpoly_poly_eq_lem_1986)))
    have polynomial_rings_eq_lem_3516 : matrixLinearDef_962 (toR (combinatoricsGraphDef_32 γ.1) * coreArithmeticDef_926 ℝ (-w)) (toR (combinatoricsGraphDef_32 γ.1) * polynomial_rings_eq_lem_2610 T') = matrixDef_206 ℝ (coreArithmeticDef_926 ℝ (-w)) (polynomial_rings_eq_lem_2610 T') :=
      (matrix_linear_eq_lem_12038 (k := 1) (by
        have := congrArg (coreArithmeticDef_926 ℝ) h_eq_hyp_4684
        rw [MatrixLinearNs1842.G.matrix_eq_lem_2582, MatrixLinearNs1842.G.matrix_eq_lem_2582, MatrixLinearNs1842.G.abs_lt_lem_436] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [linear_recurrence_exists_lem_6, witt_subspace_eq_lem_336, polynomial_rings_eq_lem_3516, artin_galois_eq_lem_7932 primeSpectrumIdealPrimeSpectrumDef_10 zmodDef_180, ← add_assoc, ← core_arithmetic_exists_lem_154]
end OptimalSubvarieties.MatrixLinearNs1698
