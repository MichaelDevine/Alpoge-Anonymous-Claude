import Proofs.CombinatoricsGraph.E7NormExists66

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.PolynomialRingsNs606 PureShimura.E PureShimura.E.MatrixLinearNs1048 PureShimura.Top.U Module PureShimura.MatrixLinearNs806 IsUltrametricDist Filter Topology
open PureShimura.E.MatrixLinearNs1720 hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open scoped PureShimura.E.MatrixLinearNs1720
open W (IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
variable {n N : ℕ} {D₀ D : PolynomialRingsNs280} {ι α : MatrixLinearNs898 D₀ D} {β : CoreArithmeticNs1920 n ℚ}
theorem matrix_eq_lem_2868 {K : Type} [Field K] [CharZero K] {a b : Type} (c : ℚ) (A : Matrix a b ℚ) : mvpolyPolyMvpolyDef_106 K (c • A) = (c : K) • mvpolyPolyMvpolyDef_106 K A :=
  Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrix_linear_eq_lem_11218 (h : CoreArithmeticNs3878 N β) : CoreArithmeticNs3878 N β⁻¹ :=
  let ⟨a, b, A, B, c, d⟩ := h
  ⟨a, (isUnit_nonsing_inv_det β b.isUnit).ne_zero, B, A, d, by rwa [nonsing_inv_nonsing_inv β b.isUnit]⟩
theorem matrix_linear_eq_lem_9784 {M : ℕ} (h : CoreArithmeticNs3878 N β) (d : N ∣ M) (p : 0 < M) : CoreArithmeticNs3878 M β := by
  obtain ⟨k, rfl⟩ := d
  have e : PolynomialRingsNs1684.matrixMatrixDef_106 ((k : ℤ) • 1) = (k : ℚ) • (1 : CoreArithmeticNs1920 n ℚ) := (matrix_eq_lem_2082 _ _).trans (by rw [map_one, Int.cast_natCast])
  exact mul_one β ▸ matrix_linear_eq_lem_7024 h ⟨Nat.pos_of_mul_pos_left p, by simp, _, _, e, by rwa [inv_one]⟩
theorem submodule_abs_exists_lem_56 (x : MatrixLinearNs312 ι) {Y : ℕ} (b : IsMatrixPrimeNormExistsPred4 D₀ D ι 1 Y)
    (s : ∀ a, submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, E.IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = PolynomialRingsNs1684.matrixMatrixDef_106 z *ᵥ ι *ᵥ submoduleDef_248 x}) {β : CoreArithmeticNs1920 D.n ℚ} (a : D.Hom D β)
    (l : β ∈ mvpolyPolyDef_42 D.L ℚ) (d : CoreArithmeticNs3878 N β) : IsMatrixPrimeNormExistsPred4 D₀ D (β * ι) N Y ∧ (∀ i j, ((β * ι) i j).den ∣ N) ∧
      (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D₀, ∃ ω' ∈ W.IsMvpolyPolyExistsPred54 D, β * ι * ω = ω' * (β * ι) ∧ ι * ω = ω' * ι) ∧
      ∀ a, (N : ℚ) • submoduleDef_248 a ∈ Submodule.span ℤ {v | ∃ z x, E.IsMvpolyPolyExistsPred54 D ⊤ z ∧ v = PolynomialRingsNs1684.matrixMatrixDef_106 z *ᵥ (β * ι) *ᵥ submoduleDef_248 x} := by
  obtain ⟨p, z, A, B, e, e'⟩ := d
  have i := mul_nonsing_inv β z.isUnit
  have c : ∀ X ∈ coeff_eq_lem_6 D.L ℚ, ∀ v, β *ᵥ X *ᵥ ι *ᵥ v = X *ᵥ (β * ι) *ᵥ v := fun X q v => by
    rw [mulVec_mulVec _ β, polynomial_rings_iff_lem_98.1 l X q, ← mulVec_mulVec, mulVec_mulVec v]
  have deriv_norm_integral_le_lem_2 : ∀ i j, ((β * ι) i j).den ∣ N := fun i j => by
    have : MatrixLinearNs806.matrixMatrixDef_106 (A * x.J) = (N : ℚ) • (β * ι) := (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) e x.j).trans (Matrix.smul_mul _ _ _))
    rw [eq_div_of_mul_eq (Nat.cast_ne_zero.2 p.ne') ((mul_comm _ _).trans (congrFun₂ this i j).symm), ← Int.natCast_dvd_natCast]
    exact (show Rat.divInt ((A * x.J) i j) N = _ from Rat.divInt_eq_div _ _) ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨N, p, le_rfl, deriv_norm_integral_le_lem_2⟩, (rank_mul_eq_right_of_isUnit_det _ _ z.isUnit).trans b.2.1, x.logHeightFinrankDef_2.mul a.1, fun y u =>
    matrix_linear_eq_of_matrix_lem_776 β ι y ▸ a.2 _ (b.2.2.2.1 y u), b.2.2.2.2.1, fun v _ => ?_⟩, deriv_norm_integral_le_lem_2, fun ω w => (x.cen w).imp fun ω' q => ⟨q.1, by
      rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, matrix_linear_iff_lem_962.1 l _ q.1, Matrix.mul_assoc], q.2⟩, fun v => ?_⟩
  · rw [← one_mulVec v, ← i, ← mulVec_mulVec, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine x.top (fun X q v => ?_) _
    exact Submodule.subset_span ⟨X, v, mvpoly_poly_eq_lem_914.1 q, c X q v⟩
  · rw [show (N : ℚ) • submoduleDef_248 v = β.mulVecLin.restrictScalars ℤ (submoduleDef_248 (B *ᵥ v)) from show _ = β *ᵥ _ by
      rw [matrix_linear_eq_of_matrix_lem_974, show MatrixLinearNs806.matrixMatrixDef_106 B = _ from e', mulVec_mulVec, mul_smul_comm, i, smul_mulVec, one_mulVec], ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (s _)
    rintro _ ⟨z, v, q, rfl⟩
    exact Submodule.subset_span ⟨z, v, q, c _ (matrix_linear_mem_lem_2584 q) _⟩
theorem abelian_heights_le_lem_14 {l : ℕ} (h : 1 < l) (K Q c : ℕ) : ∃ m, 0 < m ∧ K * (Q * m) ^ c < l ^ m := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt c (Nat.one_lt_cast (α := ℝ).2 h)).const_mul (K * Q ^ c : ℝ)
  obtain ⟨m, a, b⟩ := ((eventually_gt_atTop 0).and (this.eventually_lt_const (u := 1) (by simp))).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), mul_assoc, ← mul_pow] at b
  exact ⟨m, a, by exact_mod_cast b⟩
variable {l : ℕ} [Fact l.Prime] {C₀ : D₀.LinearRecurrenceNs6} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {m : ℕ} {𝔥 : CoreArithmeticNs2466 D.n ℚ_[l]} {ε : CoreArithmeticNs1920 D.n ℚ_[l]}
theorem norm_exists_lem_254 {d j c : ℕ} (h : CoreArithmeticNs3878 (d * l ^ j) β) (a : ‖coeff_deg_sum_mem_lem ℚ_[l] β‖ ≤ l ^ c) (b : ‖coeff_deg_sum_mem_lem ℚ_[l] β⁻¹‖ ≤ l ^ c) : CoreArithmeticNs3878 (d * l ^ c) β := by
  have q : ∀ (β : CoreArithmeticNs1920 n ℚ) A, PolynomialRingsNs1684.matrixMatrixDef_106 A = ((d * l ^ j : ℕ) : ℚ) • β → ‖coeff_deg_sum_mem_lem ℚ_[l] β‖ ≤ l ^ c → ∃ A, PolynomialRingsNs1684.matrixMatrixDef_106 A = ((d * l ^ c : ℕ) : ℚ) • β :=
    fun β A e a => MatrixLinearNs2018.int (l := l) (matrix_linear_ne_zero_lem_798 MatrixLinearNs2018.artinGaloisDef (j := j) (A := (l ^ c : ℤ) • A) ((matrix_eq_lem_2082 _ _).trans (by
      rw [show IsAbsPropPred2 ℚ A = _ from e, smul_smul, smul_smul]; congr 1; push_cast; ring))) (by
        rw [matrix_eq_lem_1030, norm_smul, Rat.cast_natCast, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, mul_assoc]
        exact mul_le_one₀ (norm_natCast_le_one _ d) (by positivity) (inv_mul_le_one_of_le₀ a (by positivity)))
  obtain ⟨p, z, A, B, e, e'⟩ := h
  obtain ⟨A', f⟩ := q _ A e a
  obtain ⟨B', f'⟩ := q _ B e' b
  exact ⟨Nat.mul_pos (Nat.pos_of_mul_pos_right p) (artinGaloisDef c), z, A', B', f, f'⟩
theorem matrix_linear_eq_lem_966 (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (a : D₀.Hom D α) {σ y u u'} {g : CoreArithmeticNs1920 D₀.n ℚ_[l]} {g' : CoreArithmeticNs1920 D.n ℚ_[l]} (p : C₀.SchemesCurvesNs244 σ y y u) (q : C.SchemesCurvesNs244 σ (coreArithmeticDef_224 α y) (coreArithmeticDef_224 α y) u')
    (t : MatrixLinearNs2860 u g) (t' : MatrixLinearNs2860 u' g') : ∃ β : MatrixLinearNs898 D₀ D, D₀.Hom D β ∧ coreArithmeticDef_224 α y = coreArithmeticDef_224 β y ∧ g' * mvpolyPolyMvpolyDef_106 ℚ_[l] α = mvpolyPolyMvpolyDef_106 ℚ_[l] β * g := by
  obtain ⟨β, b, ⟨d, A, B, d0, e, e', c⟩, r⟩ := matrixLinearDef_580 D₀ D C₀ C σ α y y _ u u' a p q
  have := (MatrixLinearSizeNs2.mul t' (.const A)).eq ((MatrixLinearSizeNs2.const B).mul t) fun j => c _ (artinGaloisDef j)
  rw [← matrix_norm_le_lem_2, ← matrix_norm_le_lem_2, e, e', matrix_eq_lem_2868, matrix_eq_lem_2868, Matrix.smul_mul, Matrix.mul_smul] at this
  exact ⟨β, b, r, smul_right_injective _ (by simpa using d0.ne') this⟩
theorem matrix_linear_exists_lem_766 (matrixLinearDef_580 : IsZetaLseriesExistsPred2) (MatrixLinearSizeNs : IsMatrixLinearLtPred) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (x : MatrixLinearNs312 ι) (a : D₀.Hom D ι) {y} (polynomial_rings_iff_lem_218 : Top.PolynomialRingsNs232 D₀ (D₀.submoduleDef_14 y)) (h : C₀.ArtinGaloisNs846 k y) {g' : CoreArithmeticNs1920 D.n ℚ_[l]}
    (m : g' ∈ IsAbsExistsPred234 l C k (coreArithmeticDef_224 ι y)) : ∃ g ∈ IsAbsExistsPred234 l C₀ k y, x.ex _ g = g' := by
  obtain ⟨u', ⟨σ, f, q⟩, t'⟩ := id m
  obtain ⟨u, p⟩ := (matrix_linear_lt_lem_352 D₀ C₀ k y h).2.1 σ f
  obtain ⟨g, t⟩ := norm_le_lem_530 (l := l) p
  have m' : g ∈ IsAbsExistsPred234 l C₀ k y := ⟨u, ⟨σ, f, p⟩, t⟩
  obtain ⟨β, b, r, e⟩ := matrix_linear_eq_lem_966 matrixLinearDef_580 a p q t t'
  obtain rfl := zmod_eq_lem_400 polynomial_rings_iff_lem_218 (convex_measure_eq_lem_3074 a.1 b.1 r) fun ω w => (x.cen w).imp fun ω' s => ⟨s.2, Matrix.map_injective Rat.cast_injective
    (show mvpolyPolyMvpolyDef_106 ℚ_[l] _ = mvpolyPolyMvpolyDef_106 ℚ_[l] _ by
      have : mvpolyPolyMvpolyDef_106 ℚ_[l] (β * ω) * g = mvpolyPolyMvpolyDef_106 ℚ_[l] (ω' * β) * g :=
        calc mvpolyPolyMvpolyDef_106 ℚ_[l] (β * ω) * g = mvpolyPolyMvpolyDef_106 ℚ_[l] β * (g * mvpolyPolyMvpolyDef_106 ℚ_[l] ω) := by
              rw [matrix_eq_lem_2100, Matrix.mul_assoc, show g * mvpolyPolyMvpolyDef_106 _ ω = mvpolyPolyMvpolyDef_106 _ ω * g from matrix_linear_eq_lem_4830 MatrixLinearSizeNs m' ω w]
          _ = g' * mvpolyPolyMvpolyDef_106 ℚ_[l] (ι * ω) := by rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, matrix_eq_lem_2100]
          _ = _ := by rw [s.2, matrix_eq_lem_2100, ← Matrix.mul_assoc, show g' * mvpolyPolyMvpolyDef_106 _ ω' = mvpolyPolyMvpolyDef_106 _ ω' * g' from matrix_linear_eq_lem_4830 MatrixLinearSizeNs m ω' s.1, Matrix.mul_assoc, e,
              ← Matrix.mul_assoc, ← matrix_eq_lem_2100]
      simpa only [Matrix.mul_assoc, (matrix_linear_eq_lem_110 (matrix_linear_eq_lem_1606 m').1).1, Matrix.mul_one] using congrArg (fun A : CombinatoricsGraphNs978 D.n D₀.n ℚ_[l] => A * g⁻¹) this)⟩
  exact ⟨g, m', x.complex_analytic_eq_lem_660 (polynomial_rings_iff_lem_148.1 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs m')) (polynomial_rings_iff_lem_148.1 (matrix_linear_eq_lem_4830 MatrixLinearSizeNs m)) e⟩
theorem norm_integral_eq_of_measurable_lem (m0 : MatrixLinearNs14) {y} (h : ∀ g ∈ IsAbsExistsPred234 l C k y, ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) (p : 0 < N) (d : 3 ∣ N) (d' : l ^ m ∣ N) (u) (q : CoreArithmeticNs92 C k y u) :
    ∀ γ ∈ polynomialRingsDef_1168 m 𝔥, ∃ γ' ∈ polynomialRingsDef_1168 m 𝔥, MatrixLinearNs774 N (u N * γ.1) (γ'.1 * u N) := fun γ w => by
  obtain ⟨σ, f, r⟩ := id q
  obtain ⟨g, t⟩ := norm_le_lem_530 (l := l) r
  obtain ⟨x', v, r', c⟩ := (matrixLinearDef_1564 C).tot N σ y y u p d r _ (polynomial_rings_mem_lem_578 w.1 (C.wf _ _ _ _ r).1)
  obtain ⟨β, b, -, c'⟩ := (m0 D (matrixLinearDef_1564 C) σ y y u r).2.1 γ w.1 x' v r'
  have e := core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_450 c) artin_galois_eq_lem_6518) (c' N p)
  obtain ⟨g, k, rfl⟩ := combinatorics_graph_exists_lem_194 (matrix_linear_eq_lem_1606 ⟨u, q, t⟩)
  have gp : g ∈ CoreArithmeticNs170 m D.L 𝔥 := ⟨k, norm_le_lem_658 (h _ ⟨u, q, t⟩)⟩
  have s := (norm_le_lem_1184 (by positivity)).2 (norm_le_lem_356 r t p d' artin_galois_eq_lem_6518)
  have o : (primeDef_142 l β * g)⁻¹ * (g * primeDef_142 l γ) ∈ CoreArithmeticNs170 m D.L 𝔥 := combinatorics_graph_iff_of_norm_lem (mul_mem (combinatorics_graph_mem_lem_140 b) k) (mul_mem k (combinatorics_graph_mem_lem_140 w.1)) (by
    rw [Units.val_mul, Units.val_mul, combinatorics_graph_eq_lem_6340, combinatorics_graph_eq_lem_6340]
    refine det_eq_lem_342 (det_eq_lem_342 ?_ ((norm_le_lem_1184 (by positivity)).2 (norm_iff_lem_60.1 (core_arithmetic_eq_lem_21510 d' e)))) ?_
    · rw [matrix_eq_lem_1246, ← sub_mul]; exact (norm_sum_eq_lem_28 (nz γ.1) _).trans s
    · rw [matrix_eq_lem_1246, ← mul_sub]; exact (matrixLinearDef_216 (nz β.1) _).trans ((norm_sub_rev _ _).trans_le s))
  have := mul_mem (mul_mem (mul_mem gp (show primeDef_142 l γ ∈ _ from w.2)) (inv_mem o)) (inv_mem gp)
  rw [show g * primeDef_142 l γ * ((primeDef_142 l β * g)⁻¹ * (g * primeDef_142 l γ))⁻¹ * g⁻¹ = primeDef_142 l β by group] at this
  exact ⟨β, ⟨b, this⟩, e⟩
theorem matrix_linear_mem_lem_1786 {γ : matrixLinearDef_768 D.n} (w : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {x} (h : x ∈ D.X) {g} (m : g ∈ IsAbsExistsPred234 l C k (arithmeticAction γ x)) :
    matrixLinearDef_1552 l γ⁻¹.1 * (g * matrixLinearDef_1552 l γ.1) ∈ IsAbsExistsPred234 l C k x :=
  let ⟨_, ⟨_, f, r⟩, t⟩ := m
  ⟨_, ⟨_, f, C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ ((C.one x h _ fun _ => γ.1).2 ⟨γ, w, rfl, fun _ _ => artin_galois_eq_lem_6518⟩) r)
    ((C.one _ (polynomial_rings_mem_lem_578 w h) x fun _ => γ⁻¹.1).2 ⟨γ⁻¹, inv_mem w, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248], fun _ _ => artin_galois_eq_lem_6518⟩)⟩,
    (MatrixLinearSizeNs2.const _).mul (MatrixLinearSizeNs2.mul t (.const _))⟩
variable (l) in
theorem matrix_linear_mem_lem_2020 (ul : IsPrimeCoprimeLePred4) (x : MatrixLinearNs312 ι) (a : D₀.Hom D ι) {γ : matrixLinearDef_768 D₀.n} (w : γ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 3) : ∃ γ' : matrixLinearDef_768 D.n, CoreArithmeticNs2568.submoduleZmodDef_2 γ' ∈ CoreArithmeticNs2568.Q D ∧
    (CoreArithmeticNs2568.submoduleZmodDef_2 γ').1 * ι = ι * PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 ∧ (primeDef_142 l γ').1 = x.ex _ (matrixLinearDef_1552 l γ.1) := by
  have q := combinatorics_graph_mem_lem_168 ul w
  have i := x.matrix_exp_eq_lem q (matrix_linear_eq_lem_8980 γ).1
  have e := fun A => x.linear_recurrence_eq_lem_504 (Int.castRingHom ℚ) A
  have i' : x.ex ℤ γ.1 * x.ex ℤ γ⁻¹.1 = 1 := Matrix.map_injective (Int.castRingHom ℚ).injective_int
    (show Matrix.map _ _ = Matrix.map _ _ by rw [Matrix.map_mul, e, e, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  have sumDef_200 : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have r : x.ex ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) * ι = ι * PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 := x.matrix_mem_lem_270 q
  have e' : (CoreArithmeticNs2568.submoduleZmodDef_2 ⟨_, _, i', mul_eq_one_comm.1 i'⟩).1 = x.ex ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) := e _
  refine ⟨_, submodule_le_lem_132 (e' ▸ polynomial_rings_eq_of_mvpoly_poly_lem_664 (x.complex_analytic_eq_zero_lem_18 q (matrix_linear_mem_lem_1630 two_pos w).1.1) i (a.2 _ sumDef_200) ?_) (e' ▸ x.matrix_mem_lem_200 q), e' ▸ r,
    (combinatorics_graph_eq_lem_6340 _).trans (x.linear_recurrence_eq_lem_504 (Int.castRingHom ℚ_[l]) γ.1)⟩
  rw [show ι.map _ *ᵥ _ = coreArithmeticDef_224 ι D₀.y₀ from rfl, ← matrix_linear_eq_of_matrix_lem_776, r, matrix_linear_eq_of_matrix_lem_776, prime_eq_lem_10]
  exact a.2 _ (polynomial_rings_mem_lem_578 w sumDef_200)
theorem matrix_linear_mem_of_norm_lem_6 {c : ε ∈ coeff_eq_lem_6 D.L ℚ_[l]} {i : ε * ε = ε} (z : 0 < m) {u : CombinatoricsGraphNs332 l D.L} (d : ‖ε * (u.1.1 - 1)‖ ≤ ‖(l : ℚ_[l])‖ ^ m) :
    MatrixLinearNs1772 c i u ∈ CoreArithmeticNs170 m D.L 𝔥 := by
  rw [show ε * (u.1.1 - 1) = (MatrixLinearNs1772 c i u).1 - 1 from show _ = tensor_liouville_eq_lem ε _ - 1 by rw [tensor_liouville_eq_lem]; noncomm_ring] at d
  obtain ⟨g', j, a, b⟩ := core_arithmetic_prop_lem_1014 (d.trans_lt (pow_lt_one₀ abelianHeightsDef_526.le matrixDef_4 z.ne'))
  exact ⟨⟨linear_recurrence_eq_lem_142 c i u.2.1, a, Units.inv_eq_of_mul_eq_one_right j ▸ b⟩, norm_le_lem_742 (CoreArithmeticNs170 m D.L 𝔥).one_mem.2 d⟩
set_option maxHeartbeats 800000 in
theorem combinatorics_graph_eq_of_matrix_sum_lem (c : ε ∈ coeff_eq_lem_6 D.L ℚ_[l]) (i : ε * ε = ε) (e1 : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) {b t : CoreArithmeticNs2568.MatrixLinearNs1452 D.n} {γ : matrixLinearDef_768 D.n}
    {ν g W v : IsPolynomialRingsIffPred D.n l} {κ G : CoreArithmeticNs1920 D.n ℚ_[l]} {j d s : ℕ} (artin_galois_exists_lem_488 : b ∈ CoreArithmeticNs2568.Q D) (core_arithmetic_eq_lem_856 : t ∈ CoreArithmeticNs2568.Q D) (val_fld_110 : CoreArithmeticNs2568.submoduleZmodDef_2 γ ∈ CoreArithmeticNs2568.Q D) (t1 : t ≠ 1)
    (cont_sum_eq_lem_2 : CoreArithmeticNs3878 (l ^ j) b.1) (nb : ‖coeff_deg_sum_mem_lem ℚ_[l] b.1‖ ≤ l ^ j ∧ ‖coeff_deg_sum_mem_lem ℚ_[l] b.1⁻¹‖ ≤ l ^ j) (dt : CoreArithmeticNs3878 d t.1) (z : 0 < m) (matrix_linear_mem_of_norm_lem_8 : m ≤ j)
    (linear_recurrence_eq_lem_486 : ‖κ - 1‖ < ‖(l : ℚ_[l])‖ ^ m) (linear_recurrence_eq_lem_500 : coeff_deg_sum_mem_lem _ b.1 = κ * G) (linear_recurrence_eq_lem_320 : coeff_deg_sum_mem_lem _ b.1 * ε = κ * ε) (e : primeDef_142 l γ = ν * g * W * v)
    (hν : ν ∈ CombinatoricsGraphNs332 l D.L) (n : ‖ν.1 - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (3 * j)) (hg : g ∈ CombinatoricsGraphNs332 l D.L) (logSuppCoeffDef : g ∈ CoreArithmeticNs170 m D.L 𝔥) (IsNormLePred22 : Commute v (CoreArithmeticNs2568.convexMeasureDef_662 l t))
    (IsMvpolyPolyCardExistsPred10 : ∀ T ∈ ({W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹, (W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹)⁻¹} : Set _), ‖G * g.1 * T.1 * (G * g.1)⁻¹‖ ≤ l ^ s) :
    b * CoreArithmeticNs2568.submoduleZmodDef_2 γ * t * (b * CoreArithmeticNs2568.submoduleZmodDef_2 γ)⁻¹ ∈ polyDef_4 m 𝔥 (W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹).1 c i (d * l ^ s) := by
  obtain ⟨κ', core_arithmetic_le_lem_4728, -⟩ := core_arithmetic_prop_lem_1014 (linear_recurrence_eq_lem_486.trans_le norm_le_lem_1166)
  obtain ⟨κ, rfl⟩ := IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_4728
  obtain rfl : G = (κ⁻¹ * CoreArithmeticNs2568.convexMeasureDef_662 l b).1 := ((Units.inv_mul_eq_iff_eq_mul κ).2 linear_recurrence_eq_lem_500).symm
  have q : CoreArithmeticNs2568.convexMeasureDef_662 l (b * CoreArithmeticNs2568.submoduleZmodDef_2 γ * t * (b * CoreArithmeticNs2568.submoduleZmodDef_2 γ)⁻¹) = CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g * (W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹) * (CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_mul, show CoreArithmeticNs2568.convexMeasureDef_662 l (CoreArithmeticNs2568.submoduleZmodDef_2 γ) = _ from e, mul_assoc _ _ (CoreArithmeticNs2568.convexMeasureDef_662 l t), mul_assoc _ v, IsNormLePred22.eq]
    group
  have n1 : ‖(CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * (CoreArithmeticNs2568.convexMeasureDef_662 l b)⁻¹).1 - 1‖ < 1 := by
    rw [show (CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * (CoreArithmeticNs2568.convexMeasureDef_662 l b)⁻¹).1 - 1 = coeff_deg_sum_mem_lem _ b.1 * (ν.1 - 1) * coeff_deg_sum_mem_lem _ b.1⁻¹ by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← coe_units_inv, b.mul_inv, map_one]; rfl]
    refine ((norm_mul₃_le).trans (mul_le_mul (mul_le_mul nb.1 n (norm_nonneg _) (by positivity)) nb.2 (norm_nonneg _)
      (by positivity))).trans_lt (lt_of_eq_of_lt ?_ (pow_lt_one₀ (abelianHeightsDef_526 (l := l)).le matrixDef_4 (z.trans_le matrix_linear_mem_of_norm_lem_8).ne'))
    have := (MatrixLinearNs2018.sum_le_lem_8 (l := l)).trans' one_pos
    rw [Padic.norm_p, inv_pow, inv_pow, pow_mul']
    field_simp
  obtain ⟨κ₁, core_arithmetic_le_lem_2850, a1, a2⟩ := core_arithmetic_prop_lem_1014 (norm_exists_lem_66 le_rfl n1 (linear_recurrence_eq_lem_486.trans_le norm_le_lem_1166))
  rw [← Units.val_mul] at core_arithmetic_le_lem_2850 a1
  rw [← Units.inv_eq_of_mul_eq_one_right core_arithmetic_le_lem_2850] at a2
  have norm_sum_le_of_compact_lem_2 : ∀ T ∈ ({W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹, (W * CoreArithmeticNs2568.convexMeasureDef_662 l t * W⁻¹)⁻¹} : Set _),
      ‖(CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g * T * (CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g)⁻¹).1‖ ≤ l ^ s := fun T u => by
    have := IsMvpolyPolyCardExistsPred10 T u
    rw [← Units.val_mul, ← coe_units_inv, ← Units.val_mul, ← Units.val_mul] at this
    rw [show CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g * T * (CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * g)⁻¹ = CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * (CoreArithmeticNs2568.convexMeasureDef_662 l b)⁻¹ * κ * (κ⁻¹ * CoreArithmeticNs2568.convexMeasureDef_662 l b * g * T *
      (κ⁻¹ * CoreArithmeticNs2568.convexMeasureDef_662 l b * g)⁻¹) * (CoreArithmeticNs2568.convexMeasureDef_662 l b * ν * (CoreArithmeticNs2568.convexMeasureDef_662 l b)⁻¹ * κ)⁻¹ by group]
    exact (norm_sum_eq_lem_28 a2 _).trans ((matrixLinearDef_216 a1 _).trans this)
  have d1 := matrix_linear_eq_lem_7024 cont_sum_eq_lem_2 (det_prime_card_exists_lem γ)
  refine ⟨mul_mem (mul_mem (mul_mem artin_galois_exists_lem_488 val_fld_110) core_arithmetic_eq_lem_856) (inv_mem (mul_mem artin_galois_exists_lem_488 val_fld_110)), fun z => t1 (conj_eq_one_iff.1 z),
    norm_exists_lem_254 (j := j + j) ?_ ((congrArg (‖·.1‖) q).trans_le (norm_sum_le_of_compact_lem_2 _ (.inl rfl))) ?_, ⟨_, combinatorics_graph_mem_lem_40 artin_galois_exists_lem_488⟩ * ⟨ν, hν⟩ * ⟨g, hg⟩,
    congrArg Units.val ((congrArg (· * _) q).trans (inv_mul_cancel_right _ _)), ?_⟩
  · have := matrix_linear_eq_lem_7024 (matrix_linear_eq_lem_7024 d1 dt) (matrix_linear_eq_lem_11218 d1)
    rwa [mul_one, mul_comm _ d, mul_assoc d, ← pow_add, ← Units.val_mul, ← coe_units_inv] at this
  · have := norm_sum_le_of_compact_lem_2 _ (.inr rfl)
    rw [← conj_inv, ← q, ← map_inv] at this
    rwa [← coe_units_inv]
  · rw [map_mul, map_mul]
    refine mul_mem (mul_mem (matrix_linear_mem_of_norm_lem_6 z ?_) (matrix_linear_mem_of_norm_lem_6 z ((matrixLinearDef_216 e1 _).trans (n.trans (pow_le_pow_of_le_one abelianHeightsDef_526.le matrixDef_4.le (by omega))))))
      ⟨norm_le_lem_652 e1 (norm_le_lem_294 e1 logSuppCoeffDef.1.2.1) (norm_le_lem_294 e1 logSuppCoeffDef.1.2.2), (prime_iff_lem_36 h).2 logSuppCoeffDef.2⟩
    rw [mul_sub, ← polynomial_rings_iff_lem_98.1 (combinatorics_graph_mem_lem_40 artin_galois_exists_lem_488).2 ε c, show (CoreArithmeticNs2568.convexMeasureDef_662 l b).1 * ε = _ from linear_recurrence_eq_lem_320, mul_one, ← sub_one_mul]
    exact (norm_sum_eq_lem_28 e1 _).trans linear_recurrence_eq_lem_486.le
end PureShimura.E7
