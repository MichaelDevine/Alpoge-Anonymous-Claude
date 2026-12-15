import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Proofs.SchemesCurves.AbelianVarietyPointsSchemesCurvesPoints
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784
import Proofs.MatrixLinear.ConvexMeasureNs1662MatrixLinearEq

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.ConvexMeasureNs1662

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X} {σ : RingAut ℂ}

open Metric Polynomial in
theorem diff_on_diff_mem_lem_2 {W : Set (Fin g → ℂ)} (hW : IsOpen W) {x} (hx : x ∈ W)
    {p b : (Fin g → ℂ) → ℂ}
    (hp : DifferentiableOn ℂ p W) (hb : DifferentiableOn ℂ b W) (h₀ : ∃ᶠ z in 𝓝 x, b z ≠ 0) :
    ∃ (W₁ : Set _) (q p' : (Fin g → ℂ) → ℂ), IsOpen W₁ ∧ x ∈ W₁ ∧ W₁ ⊆ W ∧ DifferentiableOn ℂ q W₁ ∧
      DifferentiableOn ℂ p' W₁ ∧ (∀ z ∈ W₁, p z * q z = p' z * b z) ∧ ∀ W₂ ⊆ W₁, IsOpen W₂ →
        ∀ a a' : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ a W₂ → DifferentiableOn ℂ a' W₂ →
          (∀ z ∈ W₂, p z * a z = a' z * b z) →
            ∃ c, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z * q z := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_ne_zero_of_diff_on_diff_lem hW hx hb h₀
  have artinGaloisDef_1328 : Continuous fun q : (Fin g → ℂ) × ℂ => q.1 + q.2 • v := by fun_prop
  have coreArithmeticDef_426 := hW.preimage artinGaloisDef_1328
  have dp : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => p (q.1 + q.2 • v)) _ :=
    hp.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  have cont_sum_eq_lem_2 : DifferentiableOn ℂ (fun q : (Fin g → ℂ) × ℂ => b (q.1 + q.2 • v)) _ :=
    hb.comp (by fun_prop) (Set.mapsTo_preimage _ W)
  obtain ⟨r, η, abelianHeightsDef_526, -, val_fld_3528, hη⟩ := matrix_linear_exists_of_diff_on_diff_lem coreArithmeticDef_426 cont_sum_eq_lem_2 (w := x) (by simpa) core_arithmetic_eq_lem_15176 one_pos
  have core_arithmetic_mem_lem_1062 : ball x η ⊆ W := fun z hz => by simpa using (hη z hz).1 0 (mem_closedBall_self abelianHeightsDef_526.le)
  have matrix_linear_eq_lem_6810 : ∀ {f : (Fin g → ℂ) → ℂ}, DifferentiableOn ℂ f W → ∀ z ∈ ball x η,
      AnalyticOnNhd ℂ (fun ζ : ℂ => f (z + ζ • v)) (closedBall 0 r) := fun hf z hz ζ k =>
    (analytic_prop_of_diff_on_diff_lem_4 hW hf _ ((hη z hz).1 ζ k)).fun_comp_of_eq (by
      fun_prop) rfl
  let φ := fun z => (fun ζ : ℂ => p (z + ζ • v)) / fun ζ : ℂ => b (z + ζ • v)
  have core := fun z hz => deg_norm_exists_of_analytic_lem abelianHeightsDef_526 (matrix_linear_eq_lem_6810 hp z hz) (matrix_linear_eq_lem_6810 hb z hz)
    (hη z hz).2
  have matrixLinearDef_724 : ∀ S, DifferentiableOn ℂ (fun z => matrixLinearDef_1432 (φ z) r S) (ball x η) :=
    fun S z hz => by
    simp only [matrixLinearDef_1432, lsum_apply, Polynomial.sum, LinearMap.smulRight_apply]
    refine (DifferentiableAt.fun_sum fun k _ =>
      DifferentiableAt.fun_const_smul (diff_eq_of_diff_on_lem_4
      (cont_sum_eq_lem_2.continuousOn.isOpen_inter_preimage coreArithmeticDef_426 isOpen_compl_singleton)
      (F := fun q => q.2 ^ k * (p (q.1 + q.2 • v) * (b (q.1 + q.2 • v))⁻¹))
      (DifferentiableOn.mul (by fun_prop) ((dp.mono fun _ k => k.1).mul
        ((cont_sum_eq_lem_2.mono fun _ k => k.1).inv fun _ k => k.2))) abelianHeightsDef_526.le fun ζ k =>
      ⟨(hη z hz).1 ζ (sphere_subset_closedBall k), (hη z hz).2 ζ k⟩) _).differentiableWithinAt
  have mvpoly_poly_det_exists_lem_2 : ∀ {d : ℕ} (A : (Fin g → ℂ) → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, DifferentiableOn ℂ (A · i j) (ball x η)) →
        DifferentiableOn ℂ (fun z => (A z).det) (ball x η) := fun A hA => by
    simp only [det_apply']
    refine .fun_sum fun σ _ => .const_mul ?_ _
    induction (Finset.univ : Finset (Fin _)) using Finset.induction_on with
    | empty => simp
    | insert i s k ih => simpa only [Finset.prod_insert k] using (hA _ _).fun_mul ih
  have ex : ∃ d : ℕ, ∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < d ∧ IsPolynomialRingsEqZeroPred8 (φ z) r S := by
    by_contra! k
    choose y core_arithmetic_le_lem_1694 y2 using k
    choose T hT using fun d => matrix_det_ne_zero_of_deg_lem_2 fun S a b => by_contra fun c => y2 d S c a b
    have := (isOpen_ball (x := x) (ε := η)).baireSpace
    obtain ⟨z, hz⟩ := @Dense.nonempty _ _ _ ⟨⟨x, mem_ball_self val_fld_3528⟩⟩ (dense_iInter_of_isOpen_nat
      (f := fun d => {z : ball x η | (of fun a (i : Fin d) =>
        matrixLinearDef_1432 (φ z) r (X ^ i.1 * T d a)).det ≠ 0})
      (fun d => isOpen_ne_fun (mvpoly_poly_det_exists_lem_2 _ fun _ _ => matrixLinearDef_724 _).continuousOn.domRestrict continuous_const)
      fun d z => mem_closure_iff_frequently.2 (by
        have := matrix_linear_frequently_of_diff_on_diff_lem (mvpoly_poly_det_exists_lem_2 _ fun _ _ =>
          matrixLinearDef_724 _) (core_arithmetic_le_lem_1694 d) (hT d) z z.2
        rwa [← isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq, frequently_map] at this))
    obtain ⟨Q, q0, witt_subspace_eq_lem_336⟩ := (core z z.2).1
    exact q0 (matrix_linear_eq_zero_of_matrix_det_lem_14 (Set.mem_iInter.1 hz (Q.natDegree + 1)) Q
      (degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)) witt_subspace_eq_lem_336)
  obtain ⟨d, hd, y, core_arithmetic_le_lem_1694, y2⟩ : ∃ d : ℕ,
      (∀ z ∈ ball x η, ∃ S : ℂ[X], S ≠ 0 ∧ S.degree < (d + 1 : ℕ) ∧ IsPolynomialRingsEqZeroPred8 (φ z) r S) ∧
      ∃ z ∈ ball x η, ∀ S : ℂ[X], S ≠ 0 → S.degree < d → ¬ IsPolynomialRingsEqZeroPred8 (φ z) r S := by
    classical
    obtain ⟨d, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun e => by
      obtain ⟨S, a, b, -⟩ := Nat.find_spec ex x (mem_ball_self val_fld_3528)
      exact a (coeff_prop_of_deg_sum_lem_2 (e ▸ b))
    exact ⟨d, (show Nat.find ex = d + 1 from e) ▸ Nat.find_spec ex, by
      simpa using Nat.find_min ex (e ▸ d.lt_succ_self)⟩
  obtain ⟨T, hT⟩ := matrix_det_ne_zero_of_deg_lem_2 fun S a b => by_contra fun c => y2 S c a b
  let A := fun z => of fun a (i : Fin d) => matrixLinearDef_1432 (φ z) r (X ^ i.1 * T a)
  have matrix_fld_24 := mvpoly_poly_det_exists_lem_2 A fun _ _ => matrixLinearDef_724 _
  have val_fld_3768 := matrix_linear_frequently_of_diff_on_diff_lem matrix_fld_24 core_arithmetic_le_lem_1694 hT
  have mvpolyPolyDef_182 : ∀ c : Fin d → ℂ, (X ^ d + ∑ i, C (c i) * X ^ i.1).Monic ∧
      (X ^ d + ∑ i, C (c i) * X ^ i.1).degree = d :=
        fun c => ⟨monic_X_pow_add (degree_sum_fin_lt c),
    by rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      degree_X_pow]⟩
  have key := fun z hz (h : (A z).det ≠ 0) c hc => ((core z hz).2 _ (by
    obtain ⟨S, a, b, e⟩ := hd z hz
    exact sum_prop_of_matrix_det_lem_2 h a b e (c := c) hc)).imp_right fun k => k (mvpolyPolyDef_182 c).1 fun S a =>
      matrix_linear_eq_zero_of_matrix_det_lem_14 h S ((mvpolyPolyDef_182 c).2 ▸ a)
  choose c c1 c2 using fun i => diff_on_diff_exists_lem_16 isOpen_ball
    (C := max r 1 ^ d * d.choose (d / 2))
    (f := fun z => (A z).cramer (fun a => -matrixLinearDef_1432 (φ z) r (X ^ d * T a)) i)
    (mvpoly_poly_det_exists_lem_2 _ fun a j => by
      simp only [updateCol_apply]
      split_ifs
      exacts [(matrixLinearDef_724 _).neg, matrixLinearDef_724 _]) matrix_fld_24 val_fld_3768 fun z hz h => by
      have e := fun i =>
        (div_mul_cancel₀ ((A z).cramer (fun a => -matrixLinearDef_1432 (φ z) r (X ^ d * T a)) i) h).symm
      have := coeff_bdd_of_roots_le (RingHom.id ℂ) (mvpolyPolyDef_182 _).1 (IsAlgClosed.splits _)
        (natDegree_eq_of_degree_eq_some (mvpolyPolyDef_182 _).2).le
        (fun ζ k => ((key z hz h _ e).2.1 ζ (by simpa using (mem_roots'.1 k).2)).1) i
      rw [e i, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [coeff_X_pow, Fin.val_inj, i.2.ne] using this
  replace key := fun z hz h => key z hz h (c · z) fun i => c2 i z hz
  let G := fun q : (Fin g → ℂ) × ℂ => (X ^ d + ∑ i, C (c i q.1) * X ^ i.1).eval q.2
  have derivSumDef_2 : DifferentiableOn ℂ G (Prod.fst ⁻¹' ball x η) := by
    simp only [G, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    exact .add (by fun_prop) (.fun_sum fun i _ =>
      ((c1 i).comp (f := Prod.fst) differentiableOn_fst fun _ k => k).mul (by fun_prop))
  have h_step_hyp_17594 := (isOpen_ball (x := x) (ε := η)).preimage (continuous_fst (Y := ℂ))
  have dq : DifferentiableOn ℂ (fun z => G (z, 0)) (ball x η) := derivSumDef_2.comp (by fun_prop) fun _ k => k
  have h_diff_on_diff_hyp_42 : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ * ∮ ζ in C(0, r),
      (ζ - 0)⁻¹ * (G (z, ζ) * p (z + ζ • v) / b (z + ζ • v))) (ball x η) := fun z hz =>
    ((diff_eq_of_diff_on_lem (h_step_hyp_17594.inter coreArithmeticDef_426) ((derivSumDef_2.mono Set.inter_subset_left).mul
      (dp.mono Set.inter_subset_right))
      (cont_sum_eq_lem_2.mono Set.inter_subset_right) abelianHeightsDef_526 fun ζ k => ⟨⟨hz, (hη z hz).1 ζ
        (sphere_subset_closedBall k)⟩, (hη z hz).2 ζ k⟩).const_mul _).differentiableWithinAt
  refine ⟨_, _, _, isOpen_ball, mem_ball_self val_fld_3528, core_arithmetic_mem_lem_1062, dq, h_diff_on_diff_hyp_42, fun z hz => ?_,
    fun V sV matrix_linear_le_lem_84 a a' ha ha' e => diff_on_diff_exists_lem_14 matrix_linear_le_lem_84 (fun w hw =>
      ?_) fun w hw => ?_⟩
  · have o := isOpen_ball.mem_nhds hz
    exact matrix_linear_eq_of_cont_lem_12 (((hp.mono core_arithmetic_mem_lem_1062).mul dq).continuousOn.continuousAt o)
      ((h_diff_on_diff_hyp_42.mul (hb.mono core_arithmetic_mem_lem_1062)).continuousOn.continuousAt o)
      (((val_fld_3768 z hz).and_eventually o).mono fun y k => by
        simpa only [zero_smul, add_zero, Pi.mul_apply, G] using (key y k.2 k.1).1)
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := (h₀.and_eventually (ball_mem_nhds x val_fld_3528)).exists
    refine frequently_frequently_nhds.1 (((val_fld_3768 w (sV hw)).and_eventually
      (isOpen_ball.mem_nhds (sV hw))).mono fun z k => ?_)
    have o := isOpen_ball.mem_nhds k.2
    exact ((matrix_linear_frequently_of_diff_on_diff_lem (hb.mono core_arithmetic_mem_lem_1062) y2 core_arithmetic_le_lem_1694 z k.2).and_eventually
      (((matrix_fld_24.continuousOn.continuousAt o).eventually_ne k.1).and o)).mono fun u t t' =>
        t.1 (by simpa using ((key u t.2.2 t.2.1).2.1 0 t').2)
  · simpa using diff_eventually_of_diff_on_lem_2 ((h_step_hyp_17594.inter (matrix_linear_le_lem_84.preimage artinGaloisDef_1328)).inter
      (isOpen_lt continuous_snd.norm
        (continuous_const (y := r)))) (F := fun q => a (q.1 + q.2 • v))
      (ha.comp (by fun_prop) fun _ k => k.1.2) (derivSumDef_2.mono fun _ k => k.1.1) (w := w)
      ⟨⟨sV hw, by simpa⟩, by simpa⟩
      ((Filter.Eventually.frequently (mem_of_superset (nhdsNE_le_cofinite 0
        (finite_setOfPred_isRoot (mvpolyPolyDef_182 (c · w)).1.ne_zero).compl_mem_cofinite) fun _ k =>
          k)).filter_mono
          nhdsWithin_le_nhds)
      fun s s0 => mem_of_superset (matrix_linear_le_lem_84.mem_nhds hw) fun y hy => (val_fld_3768 y (sV hy)).mono fun z hz k =>
        (key z (k 0 (mem_ball_self s0)).1.1 hz).2.2 s
          (le_of_forall_lt_imp_le_of_dense fun t core_arithmetic_eq_lem_17954 => by
          rcases le_total t 0 with c | c
          · exact c.trans abelianHeightsDef_526.le
          · simpa [abs_of_nonneg c] using
              le_of_lt (show ‖(t : ℂ)‖ < r from (k t (by simpa [abs_of_nonneg c])).2))
          _ (fun ζ => a' (z + ζ • v)) (ha.comp (by fun_prop) fun ζ m => (k ζ m).1.2)
          (ha'.comp (by fun_prop) fun ζ m => (k ζ m).1.2) fun ζ m => e _ (k ζ m).1.2

end ExplicitBounds.ConvexMeasureNs1662
