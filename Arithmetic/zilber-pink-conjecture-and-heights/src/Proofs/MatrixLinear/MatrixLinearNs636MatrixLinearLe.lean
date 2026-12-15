import Proofs.MatrixLinear.MatrixLinearNs636MatrixMatrix222
import Proofs.MatrixLinear.LMatrixLinearMemPart3
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs636
open Matrix Filter Topology PureShimura.L Polynomial
variable {D : PolynomialRingsNs280} {K : Type} [CommRing K] {g h p r r' η : CoreArithmeticNs1920 D.n K}

theorem matrix_linear_le_of_cont_lem_4 {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 matrix_linear_le_lem_2040, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (polynomial_rings_le_lem_1078 w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem IsMatrixLinearExistsPred212 (a : CoreArithmeticNs1920 D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem det_eq_lem_154 (a : N.MatrixLinearNs34 D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem core_arithmetic_eq_lem_12912 (a : N.MatrixLinearNs34 D g) (b : N.MatrixLinearNs34 D h) : N.MatrixLinearNs34 D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, MatrixLinearNs2814.mul a.2 b.2⟩
theorem det_eq_lem_222 (a : N.MatrixLinearNs34 D g) : N.MatrixLinearNs34 D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (det_eq_lem_154 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem matrix_eq_lem_1208 (a : N.MatrixLinearNs34 D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (det_eq_lem_154 a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem matrix_det_eq_lem_208 {S : Type} [CommRing S] (f : K →+* S) (a : N.MatrixLinearNs34 D g) : N.MatrixLinearNs34 D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((det_eq_lem_154 a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ matrixDef_478 D.L S)
    (LinearMap.mulRight S _ ∘ₗ matrixDef_478 D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [sum_eq_lem_322, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_132, ← map_mul, a.2, map_mul]⟩
theorem det_eq_lem_84 (el : IsAbsExistsPred82) {g : CoreArithmeticNs1920 D.n ℚ} (a : PolynomialRingsNs2040 D g) : N.MatrixLinearNs34 D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : CoreArithmeticNs1920 D.n ℚ} {x : IsPolynomialRingsEqPred490 D.n ℚ} {x' : IsPolynomialRingsEqPred490 D.n K}
theorem matrix_linear_eq_lem_8906 (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := matrix_linear_eq_of_mvpoly_poly_lem_274 (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : CoreArithmeticNs1920 D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def ConvexMeasureGenNs (p : CoreArithmeticNs1920 D.n K) (α : CoreArithmeticNs1920 D.n ℚ) (x : IsPolynomialRingsEqPred490 D.n ℚ) (r : CoreArithmeticNs1920 D.n K) (x' : IsPolynomialRingsEqPred490 D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem ConvexMeasureGenNs.conj (ce : LinearRecurrenceNs142 p) (a : N.MatrixLinearNs34 D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : ConvexMeasureGenNs p α x r x') : ConvexMeasureGenNs p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (det_eq_lem_154 a).mul_right_cancel (by
    rw [e, (h P).1 q, matrix_linear_eq_lem_8906 h0 ce.id (ce.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _)) (ce.polynomialRingsDef_124 (matrix_linear_mem_lem_1954 _)) k]), fun q => (det_eq_lem_154 a).mul_right_cancel (by
    rw [← k, (h P).2 q, matrix_linear_eq_lem_8906 h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem ConvexMeasureGenNs.self (ce : LinearRecurrenceNs142 p) (c : p * mvpolyPolyMvpolyDef_106 K α = mvpolyPolyMvpolyDef_106 K α * p) : ConvexMeasureGenNs p α x (p * mvpolyPolyMvpolyDef_106 K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← matrix_linear_mem_lem_1034, aeval_algHom_apply, ← q], fun q => by
    have := matrix_linear_eq_lem_8906 (η := 1) (r' := p * mvpolyPolyMvpolyDef_106 K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, matrix_linear_mem_lem_1034] at this⟩

theorem artin_galois_exists_of_det_lem_2 (el : IsAbsExistsPred82) (absDef_436 : IsFinrankInjEqZeroPred) (fx : ArtinGaloisStruct484) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : CoreArithmeticNs1920 D.n F} {V c U}
    (t : D.CoreArithmeticNs236 V D.y₀) (s : D.submoduleAbsDef V D.y₀ = D.X) (ce : LinearRecurrenceNs142 π)
    (polynomial_rings_eq_lem_3886 : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (IsPolynomialRingsEqPred490 D.n ℚ)))) (cm : D.CombinatoricsGraphNs366 c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, PolynomialRingsNs2040 D g → mvpolyPolyMvpolyDef_106 K g * p = p * mvpolyPolyMvpolyDef_106 K g) (ℰ : Set (CoreArithmeticNs1920 D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : CoreArithmeticNs1920 D.n ℚ → CoreArithmeticNs1920 D.n K)
    (h : ∀ g, PolynomialRingsNs2040 D g → submoduleMatrixMatrixDef_2 g *ᵥ c ∈ U → N.MatrixLinearNs34 D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', PolynomialRingsNs2040 D g' → submoduleMatrixMatrixDef_2 g' *ᵥ c ∈ U → submoduleMatrixMatrixDef_2 (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, submoduleMatrixMatrixDef_2 g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * mvpolyPolyMvpolyDef_106 F g).trace) ∧
        ∀ x, MatrixLinearNs2678 D g q x → ∃ x', ConvexMeasureGenNs p g x (p * ρ g) x') :
    ∃ u, N.MatrixLinearNs34 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, PolynomialRingsNs2040 D g → U ∈ 𝓝[D.X] (submoduleMatrixMatrixDef_2 g *ᵥ c) → ρ g * u * p = u * mvpolyPolyMvpolyDef_106 K g * p := by
  subst hp
  have T := absDef_436 D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, polynomial_rings_eq_lem_3886 x⟩) c cm.1
  have IsTensorLiouvilleLePred := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := IsTensorLiouvilleLePred.id
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ g, PolynomialRingsNs2040 D g → CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 g) := fun g a => ((el D).2.1 g a).2.1
  have artinGaloisDef_1108 : ∀ {g g'}, PolynomialRingsNs2040 D g → PolynomialRingsNs2040 D g' → PolynomialRingsNs2040 D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : PolynomialRingsNs2040 D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from matrix_eq_lem_1670] at this
  have nb : ∀ a : CoreArithmeticNs1920 D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, core_arithmetic_le_lem_3474⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := matrix_linear_le_of_cont_lem_4 (3 * D.n ^ 2 + 1) _ (((IsMatrixLinearExistsPred212 (submoduleMatrixMatrixDef_2 δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have h_le_hyp_6934 : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, MatrixLinearNs2678 D α y x) ∧ submoduleMatrixMatrixDef_2 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → PolynomialRingsNs2040 D w.prod ∧
      submoduleMatrixMatrixDef_2 w.prod *ᵥ c ∈ U ∧ submoduleMatrixMatrixDef_2 (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, submoduleMatrixMatrixDef_2 (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : PolynomialRingsNs2040 D w.prod := List.prod_induction (PolynomialRingsNs2040 D) (fun _ _ => artinGaloisDef_1108) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := polynomial_rings_le_lem_1078 (w.map submoduleMatrixMatrixDef_2) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map submoduleMatrixMatrixDef_2).prod = submoduleMatrixMatrixDef_2 w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← matrix_eq_lem_2850] at this
    exact ⟨b, this.2 ((mvpoly_poly_tot_deg_exists_lem_18 _ b).2 c cm.1), this.1.2 ((mvpoly_poly_tot_deg_exists_lem_18 _ (artinGaloisDef_1108 d2 b)).2 c cm.1),
      (this.1.1 (mvpoly_poly_tot_deg_exists_lem_18 _ (artinGaloisDef_1108 d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have CoreArithmeticNs1616 : ∀ α, (∃ y ∈ U, ∃ x, MatrixLinearNs2678 D α y x) ∧ submoduleMatrixMatrixDef_2 α ∈ O → PolynomialRingsNs2040 D α ∧ submoduleMatrixMatrixDef_2 α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have CoreArithmeticNs3740 : ∀ w : List (CoreArithmeticNs1920 D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, MatrixLinearNs2678 D α y x) ∧ submoduleMatrixMatrixDef_2 α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : CoreArithmeticNs1920 D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((det_eq_lem_154 (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := CoreArithmeticNs1616 α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := (T U hU O matrix_linear_le_lem_2040).2 ℰ δ (ρ δ) (fun α => p * ρ α) (det_eq_lem_154 (det_eq_lem_84 el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) core_arithmetic_le_lem_3474) nd
    (fun α a y hy x e => ((h α (CoreArithmeticNs1616 α a).1 (CoreArithmeticNs1616 α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, q, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, CoreArithmeticNs3740 w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ h_le_hyp_6934)).2.2.1 _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516]
      exact ((h _ (artinGaloisDef_1108 d2 mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_3516).2.2.2 q polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402).1 ε m
  refine ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, fun g a m => ?_⟩
  have h_step_hyp_25160 := mem_of_mem_nhdsWithin ((mvpoly_poly_tot_deg_exists_lem_18 g a).2 c cm.1) m
  obtain ⟨r1, r2, matrix_linear_le_lem_238, -⟩ := h g a h_step_hyp_25160
  have complex_analytic_eq_lem_432 := det_eq_lem_84 el a
  have v := core_arithmetic_eq_lem_12912 u1 (matrix_det_eq_lem_208 (algebraMap ℚ K) complex_analytic_eq_lem_432)
  change N.MatrixLinearNs34 D (u * mvpolyPolyMvpolyDef_106 K g) at v
  have vp : u * mvpolyPolyMvpolyDef_106 K g * p = p * (u * mvpolyPolyMvpolyDef_106 K g) := by rw [mul_assoc, gp g a, ← mul_assoc, core_arithmetic_eq_lem_20322, mul_assoc]
  have := (T (U ∩ (submoduleMatrixMatrixDef_2 g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (mvpoly_poly_tot_deg_exists_lem_18 g a).2) m)) _ (inter_mem matrix_linear_le_lem_2040 ((((IsMatrixLinearExistsPred212 (submoduleMatrixMatrixDef_2 g)).mul_const (submoduleMatrixMatrixDef_2 g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← matrix_eq_lem_2850, mul_nonsing_inv _ complex_analytic_eq_lem_432.1, matrix_eq_lem_870])).and ((IsMatrixLinearExistsPred212 (submoduleMatrixMatrixDef_2 g)).eventually (nb _ m))))).1 ((u * mvpolyPolyMvpolyDef_106 K g)⁻¹ * (ρ g * u))
    (core_arithmetic_eq_lem_12912 (det_eq_lem_222 v) (core_arithmetic_eq_lem_12912 r1 u1)) (fun α ⟨⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, x, e⟩, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => (det_eq_lem_154 v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, MatrixLinearNs2678 D α y x) ∧ submoduleMatrixMatrixDef_2 α ∈ O := ⟨⟨y, core_arithmetic_le_lem_1694, x, e⟩, linear_recurrence_eq_lem_486⟩
      have log_sum_prod_exists_lem : (∃ y ∈ U, ∃ x, MatrixLinearNs2678 D (g * α * g⁻¹) y x) ∧ submoduleMatrixMatrixDef_2 (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [matrix_eq_lem_2850, matrix_eq_lem_2850]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) complex_analytic_eq_lem_432.1
      rw [← matrix_eq_lem_2850] at linear_recurrence_eq_lem_320
      replace linear_recurrence_eq_lem_320 := linear_recurrence_eq_lem_320 ((mvpoly_poly_tot_deg_exists_lem_18 _ (artinGaloisDef_1108 a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * mvpolyPolyMvpolyDef_106 K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * mvpolyPolyMvpolyDef_106 K (g * α * g⁻¹) := u4 _ log_sum_prod_exists_lem
      obtain ⟨-, s2, witt_subspace_eq_lem_2272, -⟩ := h _ (CoreArithmeticNs1616 _ log_sum_prod_exists_lem).1 (CoreArithmeticNs1616 _ log_sum_prod_exists_lem).2
      have matrix_linear_eq_lem_9940 := witt_subspace_eq_lem_2272 g a h_step_hyp_25160 (e0.symm ▸ linear_recurrence_eq_lem_320)
      rw [e0, matrix_linear_le_lem_238 α e.1 (CoreArithmeticNs1616 α m1).2 linear_recurrence_eq_lem_320] at matrix_linear_eq_lem_9940
      have matrix_linear_eq_lem_662 : u * mvpolyPolyMvpolyDef_106 K g * (p * mvpolyPolyMvpolyDef_106 K α) = p * ρ (g * α * g⁻¹) * (u * mvpolyPolyMvpolyDef_106 K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * mvpolyPolyMvpolyDef_106 K α)) = _ * (p * mvpolyPolyMvpolyDef_106 K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * mvpolyPolyMvpolyDef_106 K g), matrix_linear_eq_lem_662, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (CoreArithmeticNs1616 α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, matrix_linear_eq_lem_9940, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, core_arithmetic_eq_lem_20322, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, matrix_eq_lem_1208 v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * mvpolyPolyMvpolyDef_106 K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end PureShimura.MatrixLinearNs826.MatrixLinearNs636
