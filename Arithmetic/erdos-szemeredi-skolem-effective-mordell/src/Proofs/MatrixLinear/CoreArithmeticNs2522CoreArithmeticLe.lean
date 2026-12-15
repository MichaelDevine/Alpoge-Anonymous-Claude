import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExistsPart4
import Proofs.PolynomialRings.CoreArithmeticNs2522MvpolyPolyEq
import Proofs.MatrixLinear.CoreArithmeticNs2522MvpolyPolyMvpoly

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem core_arithmetic_le_lem_490 (hM : polynomialRingsDef_48 g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold coreArithmeticDef_1530; ring) : 4 ∣ coreArithmeticDef_1530 g).mul_right _).trans hM

private theorem matrix_linear_iff_of_mvpoly_poly_lem_14 (i : K →+* ℂ) (θ : (Fin g → ℂ) → CoreArithmeticNs3768 g M → ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem complex_analytic_iff_of_mvpoly_poly_lem_12 (i : K →+* ℂ) (G : MvPolynomial (CoreArithmeticNs3768 g M) K) :
    G ∈ mvpolyPolyIdealDef_176 K i Ω M ↔ ∀ z, eval₂ i (matrixDef_362 M Ω z) G = 0 :=
  matrix_linear_iff_of_mvpoly_poly_lem_14 i _ G

private theorem matrix_linear_prop_lem_602 (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : MatrixLinearNs1282 Ω) {i : K →+* ℂ}
    {y : CoreArithmeticNs3768 g M → K} (hy : IsAbelianHeightsExistsPred10 i (matrixDef_668 M Ω) y) :
    PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine MatrixLinearNs1282.abelian_heights_ne_zero_lem_360 h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : coreArithmeticDef_2526 b * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = 0 :=
    (core_arithmetic_eq_lem_9660 h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem matrix_linear_prop_lem_2198 (z : WittSubspaceNs800 g M K) (M₀ : M ≠ 0) :
    ∃ y : CoreArithmeticNs3768 g M → K, PolynomialRingsRepresentsNs z.i y (matrixDef_668 M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, inf_place_fld_8, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = coreArithmeticDef_2526 b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← matrix_exists_lem_124, coreArithmeticDef_2526]
    congr 1
    simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : CoreArithmeticNs1748 z.Ω (IsConvexMeasureExistsPred2 b) = κ * z.i (z.y b) := congrFun hκ b
  rw [core_arithmetic_eq_lem_9660 z.absDef_314.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem matrix_linear_eq_of_mvpoly_poly_lem_450 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem matrix_linear_iff_of_mvpoly_poly_lem_26 (hg : g ≠ 0) (M₀ : M ≠ 0) (h : MatrixLinearNs1282 Ω) (i : K →+* ℂ)
    (σ : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (G : MvPolynomial (CoreArithmeticNs3768 g M) K) :
    (∀ z, eval₂ i (fun c => ε c * matrixDef_362 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * matrixDef_362 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, matrix_linear_eq_of_mvpoly_poly_lem_450]
    exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_114 hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem matrix_linear_iff_of_mvpoly_poly_lem_8 [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomialRingsDef_48 g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω')
    {y : CoreArithmeticNs3768 g M → K} (hy : PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω))
    (hy' : PolynomialRingsRepresentsNs s y (matrixDef_600 M n Ω' 0)) (G : MvPolynomial (CoreArithmeticNs3768 g M) K) :
    (∀ z, eval₂ i (matrixDef_362 M Ω z) G = 0) ↔ ∀ z, eval₂ s (matrixDef_600 M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (matrixDef_362 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (polynomial_rings_eq_of_matrix_lem_70 W z)]
    have twist (z) : matrixDef_600 M n Ω' z = matrixDef_362 M Ω' z :=
      (funext fun c => congrArg (matrixDef_318 M Ω' z) (Subsingleton.elim _ _)).trans (polynomial_rings_eq_lem_3042 h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := polynomial_rings_exists_of_coprime_lem_6 (g := g) M₀ (core_arithmetic_le_lem_490 hM) hn
    have e (z) : matrixDef_600 M n Ω' z = fun c => ε c * matrixDef_362 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := matrix_linear_iff_of_mvpoly_poly_lem_26 hg M₀ h i id 1 G
    have right := matrix_linear_iff_of_mvpoly_poly_lem_26 hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      polynomial_rings_iff_of_mvpoly_poly_lem_78 M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem ideal_mem_of_mvpoly_poly_lem_18 [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomialRingsDef_48 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : MatrixLinearNs1282 Ω) {y : CoreArithmeticNs3768 g M → K}
    (hy : PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (matrixDef_362 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (mvpolyPolyIdealDef_176 K i Ω M) := by
  obtain ⟨m, hm⟩ := finrank_matrix_exists_lem
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (core_arithmetic_le_lem_490 hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := matrix_linear_prop_lem_2198 z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := mvpoly_poly_iff_of_coprime_lem M₀ (core_arithmetic_le_lem_490 hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← matrix_exists_lem_124, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [polynomial_rings_eq_lem_3042 h]; exact hw)).2
  simp only [polynomial_rings_eq_lem_3042 h] at points
  have comap : mvpolyPolyIdealDef_176 K (z.i.comp (algebraMap K F)) z.Ω M =
      (mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, complex_analytic_iff_of_mvpoly_poly_lem_12, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (submodule_abs_eq_zero_of_mvpoly_poly_lem z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, polynomial_rings_le_lem_78⟩, rfl⟩
  rw [comap]
  refine ideal_mem_of_mvpoly_poly_lem_40 z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, polynomial_rings_le_lem_78, map_zero]
  have conjugate := (polynomial_rings_iff_of_mvpoly_poly_lem_78 (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [polynomial_rings_eq_lem_3042 h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [complex_analytic_iff_of_mvpoly_poly_lem_12, eval₂_id, eval_map, polynomial_rings_eq_lem_3042 h] using conjugate

private theorem ideal_eq_lem_208 [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : polynomialRingsDef_48 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : MatrixLinearNs1282 Ω) {y : CoreArithmeticNs3768 g M → K}
    (hy : PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω)) :
    Ideal.map (map i) (mvpolyPolyIdealDef_176 K i Ω M) = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, complex_analytic_iff_of_mvpoly_poly_lem_12, eval₂_id, eval_map] using hP
  rw [complex_analytic_iff_of_mvpoly_poly_lem_12] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (CoreArithmeticNs3768 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (mvpolyPolyIdealDef_176 K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (mvpolyPolyIdealDef_176 K i Ω M) :=
          Ideal.mem_map_of_mem _ ((complex_analytic_iff_of_mvpoly_poly_lem_12 _ _).2 fun z => by simp [polynomial_rings_eq_of_matrix_lem_70])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (polynomial_rings_eq_of_matrix_lem_70 Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := matrix_linear_iff_of_mvpoly_poly_lem_26 hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact ideal_mem_of_mvpoly_poly_lem_18 M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem matrix_linear_eq_lem_12384 (M₀ : M ≠ 0) (hM : polynomialRingsDef_48 g ∣ M) : IsIdealMatrixNormExistsPred g M := by
  intro τ h L _ _ i y hy root
  have hy' := matrix_linear_prop_lem_602 M₀ (core_arithmetic_le_lem_490 hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := witt_subspace_le_of_abs_lem_4 M₀ i i root
    exact ideal_eq_lem_208 M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := witt_subspace_le_of_abs_lem_4 M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := polynomial_rings_exists_lem_248
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (core_arithmetic_le_lem_490 hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := polynomial_rings_exists_of_coprime_lem_6 (g := g) M₀ (core_arithmetic_le_lem_490 hM) hn
  have e (z) : matrixDef_600 M n W z = fun c => ε c * matrixDef_362 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [complex_analytic_iff_of_mvpoly_poly_lem_12, matrix_linear_iff_of_mvpoly_poly_lem_8 M₀ hM hn hi hs h hW hy' ⟨κ, inf_place_fld_8, hκ⟩]
  simp only [e]
  exact (matrix_linear_iff_of_mvpoly_poly_lem_14 s (fun z c => ε c * matrixDef_362 M W z (σ c)) G).symm

end CoreArithmeticNs2522
