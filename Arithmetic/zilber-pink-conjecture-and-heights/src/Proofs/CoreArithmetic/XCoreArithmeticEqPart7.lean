import Proofs.CoreArithmetic.XCoreArithmeticEqPart9

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
theorem core_arithmetic_eq_lem_90 {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (abelianHeightsDef_526 : 0 ≤ r) (r1 : r < 1) (h : MatrixLinearNs1586 r (B - 1)) : ∃ B', B * B' = 1 ∧ MatrixLinearNs1586 1 B' := by
  have h' : MatrixLinearNs1586 r (1 - B) := by simpa using mvpoly_poly_eq_lem_14 h
  have tensorPower : ∀ n : ℕ, MatrixLinearNs1586 (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using mvpoly_poly_eq_lem
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) abelianHeightsDef_526 ih h'
  obtain ⟨L, t⟩ := convexMeasureDef_2 (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact tensorPower n
  refine ⟨L, (sub_eq_zero.1 (det_deriv_eq_zero_lem fun ε e => mono (core_arithmetic_prop_of_matrix_tendsto_lem ((t.const_mul B).const_sub 1) (polynomial_rings_eq_lem_2166 (C := 1) abelianHeightsDef_526 r1)
    (.of_forall fun n => ?_)) e.le)).symm, core_arithmetic_prop_of_matrix_tendsto_lem t tendsto_const_nhds (.of_forall fun n => core_arithmetic_prop_lem_8 _ _ zero_le_one fun i _ =>
      mono (tensorPower i) (by simpa using pow_le_one₀ abelianHeightsDef_526 r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact tensorPower n
theorem PolynomialRingsStruct354 : IsMatrixLinearEqPred1476 := by
  intro h_step_hyp_14826 HH HD CombinatoricsGraphNs332 p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := h_step_hyp_14826 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, matrix_linear_le_lem_2338⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have h_eq_hyp_1484 := l' hγ
  have nN := (T.matrix_linear_prop_lem_2132 N hN).1
  have val_lt_lem_128 : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := combinatorics_graph_lt_lem (p := p)
  have witt_subspace_eq_lem_336 := core_arithmetic_lt_lem_764 (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le witt_subspace_eq_lem_336 n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.SchemesCurvesNs450 (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (val_lt_lem_128 γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have matrix_linear_eq_lem_662 : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have h_step_hyp_51122 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (h_step_hyp_51122 ▸ ql 18) hr
  rw [h_step_hyp_51122] at mvpoly_poly_eq_lem_1986
  have IsAbsPropPred42 : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [core_arithmetic_eq_lem_12912, matrix_eq_lem_1210, matrix_eq_lem_2958, hm.2 g hg g' hg', matrix_eq_lem_1118, Matrix.mul_assoc]
  have norm_sum_eq_lem_28 : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → MatrixLinearNs1586 1 B → MatrixLinearNs1586 1 B' → MatrixLinearNs1586 ε (ρ g - 1) →
      MatrixLinearNs1586 ε (B.map (S.a g) - B) → MatrixLinearNs1586 ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := matrix_le_lem_22 e y (add (matrix_le_lem_126 e (sum_eq_lem_1508 S u) (core_arithmetic_exists_of_matrix_lem_28 T g x)) v)
    rwa [matrix_eq_lem_1712, matrix_eq_lem_6, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := core_arithmetic_eq_lem_90 (by positivity) (ql 18) mvpoly_poly_eq_lem_1986
  have IsMvpolyPolyMatrixExistsPred80 : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [polynomial_rings_eq_lem_4406 g hg, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← core_arithmetic_eq_lem_12912, core_arithmetic_le_lem_4728, matrix_eq_lem_2066, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [core_arithmetic_eq_lem_12912, a, Matrix.mul_assoc, ← IsAbsPropPred42 B₁ g hg.1 γ h_eq_hyp_1484, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        IsAbsPropPred42 B₁ γ h_eq_hyp_1484 _ (val_lt_lem_128 γ g hg).1, polynomial_rings_eq_lem_4406 _ (val_lt_lem_128 γ g hg)]
    exact congrFun (congrFun this i) j
  have wittSubspaceDef_592 : MatrixLinearNs1586 ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    norm_sum_eq_lem_28 _ _ _ _ (by positivity) core_arithmetic_le_lem_4728 (sum_ne_zero_of_abs_lem (ql 18).le mvpoly_poly_eq_lem_1986) core_arithmetic_le_lem_2850 (mono (hr γ h_eq_hyp_1484) (pow_le_pow_of_le_one q0.le witt_subspace_eq_lem_336.le (by norm_num))) (by
      have := core_arithmetic_prop_lem_12 (core_arithmetic_exists_of_matrix_lem_28 T γ mvpoly_poly_eq_lem_1986) mvpoly_poly_eq_lem_1986
      rwa [core_arithmetic_eq_lem_11906, matrix_eq_lem_2066, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, core_arithmetic_le_lem_3474⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt matrix_linear_eq_lem_662 (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, IsMvpolyPolyMatrixExistsPred80 i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, IsMvpolyPolyMatrixExistsPred80 i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (wittSubspaceDef_592 i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have h_deriv_hyp_4 : MatrixLinearNs1586 ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have h_le_hyp_5908 : MatrixLinearNs1586 ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have h_step_hyp_59362 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) core_arithmetic_le_lem_3474
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have schemesCurvesDef_832 : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := core_arithmetic_eq_lem_90 (by positivity) (ql 13) h_deriv_hyp_4
  have matrix_linear_le_lem_1332 : MatrixLinearNs1586 1 (B₁ * D) := matrix_le_lem_22 zero_le_one (sum_ne_zero_of_abs_lem (ql 18).le mvpoly_poly_eq_lem_1986) (sum_ne_zero_of_abs_lem (ql 13).le h_deriv_hyp_4)
  have h_norm_hyp_62 : MatrixLinearNs1586 1 (D' * B₁') := matrix_le_lem_22 zero_le_one core_arithmetic_eq_lem_9840 core_arithmetic_le_lem_2850
  have abs_mem_lem_250 : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, mvpolyPolyDef_950, Matrix.one_mul, core_arithmetic_le_lem_4728]
  have abelianHeightsDef_260 : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [core_arithmetic_eq_lem_12912, schemesCurvesDef_832 g hg, ← Matrix.mul_assoc, polynomial_rings_eq_lem_4406 g hg]
  have complexAnalyticDef_38 : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← h_step_hyp_59362, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul, core_arithmetic_eq_lem_12912, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 abs_mem_lem_250
  have sum_le_lem_864 : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, matrix_eq_lem_2066]
    | succ k ih => rw [pow_succ, core_arithmetic_eq_lem_12912, ih, fU g hg l]
  have complexAnalyticDef_128 : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ MatrixLinearNs1586 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, matrix_eq_lem_6, core_arithmetic_eq_lem_8380, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, mvpoly_poly_eq_lem⟩
    | succ k ih =>
      rw [pow_succ', IsAbsPropPred42 B γ h_eq_hyp_1484 _ (N.pow_mem h_eq_hyp_1484 k), ih.1, core_arithmetic_eq_lem_12912, sum_le_lem_864 γ h_eq_hyp_1484 le_rfl, ← Matrix.mul_assoc, complexAnalyticDef_38, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, matrix_le_lem_22 zero_le_one (sum_ne_zero_of_abs_lem (ql 13).le h_le_hyp_5908) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, matrix_linear_le_lem_2088⟩ := CombinatoricsGraphNs332 p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono h_le_hyp_5908 (by simpa using pow_le_pow_of_le_one q0.le witt_subspace_eq_lem_336.le (by norm_num : 1 ≤ 14))) (matrix_linear_le_lem_2338.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, MatrixLinearNs1586 ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨cont_eq_lem_28, ha, ha'⟩ := hc ε e
    obtain ⟨CoreArithmeticNs1070, hb, hb'⟩ := (T.matrix_linear_prop_lem_2132 N hN).2.2.1 cont_eq_lem_28 ha
    obtain ⟨M, hM, hM1, hM2⟩ := matrix_linear_prop_lem_10 T B e hb
    obtain ⟨η, val_fld_3528, hη⟩ := (T.matrix_linear_prop_lem_2132 M hM).2.2.2
    obtain ⟨k, hk⟩ := matrix_linear_le_lem_2088 _ (min ε η) l (lt_min e val_fld_3528)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have h_eq_hyp_9038 := (hb' (hM1 h1)).1
    have h_step_hyp_47786 := N.pow_mem h_eq_hyp_1484 k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem h_step_hyp_47786) hg) (N.inv_mem h_eq_hyp_9038), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := norm_sum_eq_lem_28 B B' g₁ ε e.le abs_mem_lem_250 matrix_linear_le_lem_1332 h_norm_hyp_62 (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, abs_mem_lem_250, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := matrix_le_lem_22 e.le (complexAnalyticDef_128 k).2 (core_arithmetic_exists_of_matrix_lem_28 T (γ ^ k) (core_arithmetic_exists_of_matrix_lem_28 T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, IsAbsPropPred42 B _ h_step_hyp_47786 _ (N.mul_mem hh.1 h_eq_hyp_9038), IsAbsPropPred42 B _ hh.1 _ h_eq_hyp_9038, y, core_arithmetic_eq_lem_12912 S h, ← Matrix.mul_assoc _ (B.map _), abelianHeightsDef_260 h hh, core_arithmetic_eq_lem_12912,
      ← Matrix.mul_assoc _ (B.map _), (complexAnalyticDef_128 k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [core_arithmetic_eq_lem_11906, core_arithmetic_eq_lem_11906, matrix_eq_lem_2066, matrix_eq_lem_2066, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨ArtinGaloisNs452, hc', lc⟩ := T.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ z0
  obtain ⟨M, hM, MvpolyPolyCardStruct14⟩ := (T.matrix_linear_prop_lem_2132 N hN).2.2.1 ArtinGaloisNs452 hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, abs_mem_lem_250, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    matrix_le_lem_126 (by positivity) (matrix_le_lem_22 (by positivity) matrix_linear_le_lem_1332 t1) h_norm_hyp_62⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (det_deriv_eq_zero_lem fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (MvpolyPolyCardStruct14 hg).1 (lc g (MvpolyPolyCardStruct14 hg).2) ε e
    have := core_arithmetic_prop_lem_12 (core_arithmetic_exists_of_matrix_lem_28 T k a) a
    rwa [core_arithmetic_eq_lem_11906, sum_le_lem_864 k (MvpolyPolyCardStruct14 hk).1 (lc k (MvpolyPolyCardStruct14 hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, abs_mem_lem_250, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine matrix_le_lem_126 (by positivity) (matrix_le_lem_22 (by positivity) matrix_linear_le_lem_1332 ?_) h_norm_hyp_62
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [abelianHeightsDef_260 g ⟨(MvpolyPolyCardStruct14 hg).1, this⟩, iB', z']
      simpa using mvpoly_poly_eq_lem_20 (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (MvpolyPolyCardStruct14 hg).1 (lc g (MvpolyPolyCardStruct14 hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have matrix_linear_mem_lem_1776 := (norm_le_of_prime_lem_40 S g).2
    have core_arithmetic_le_lem_4728 : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (norm_le_of_prime_lem_40 S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ core_arithmetic_le_lem_4728)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (convex_measure_eq_zero_lem_20 b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ core_arithmetic_le_lem_4728 two_ne_zero) (by positivity)))
    convert this using 1
    simp only [ConvexMeasureNs860.z, sub_smul]; abel
end PureShimura.MatrixLinearNs1454.X
