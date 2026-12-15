import Proofs.CombinatoricsGraph.MatrixLinearNs1452CombinatoricsGraphNs1094

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 MatrixLinearNs2294
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open MatrixLinearNs1452.MatrixLinearNs2 (complex_analytic_eq_lem_4 artin_galois_eq_lem_1714)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
open LT.A (LinearRecurrenceNs94)
open PureShimuraBounds.MatrixLinearNs1452 (combinatorics_graph_le_lem_2872 core_arithmetic_exists_lem_1140 core_arithmetic_exists_lem_1098 matrix_eq_lem_1140 det_sum_exists_lem_2 combinatorics_graph_ne_zero_of_sum_lem_8 prime_exists_lem_34 combinatorics_graph_eq_lem_5126 combinatorics_graph_eq_of_matrix_lem_40 combinatorics_graph_eq_zero_lem_636)
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.artin_galois_exists_lem_670 (w : IsNcardAbsExistsPred22) : PureShimuraBounds.MatrixLinearNs1452.MatrixLinearNs2224 (PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 · 31) CoreArithmeticNs1770 rfl := fun D C g _ R₀ h_step_hyp_12872 => by
  have hT := combinatorics_graph_le_lem_2872 h_step_hyp_12872.1
  have core_arithmetic_eq_lem_20546 := prime_exists_lem_60 w
  classical
  obtain ⟨-, u, al, -⟩ := g.artin_galois_exists_lem_806
  replace u := (isUnit_iff_isUnit_det _).1 u
  obtain ⟨⟨c, _, hc⟩, c₀, _, h₀⟩ := det_sum_exists_lem_2 w h_step_hyp_12872.2.2.1.1 (by omega) h_step_hyp_12872.2.2.2
  refine ⟨∑ s, c s + c₀ + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_hyp_12872
  refine And.right (a := True) ⟨trivial, fun p _ e eg o => ?_⟩
  subst eg
  obtain ⟨P, hP⟩ : ∃ P : CoreArithmeticNs1920 D.n e.W, P.map (core_arithmetic_eq_lem_13294 e.toLoc) = e.P₀ := by
    choose P hP using fun i j => hc (i, j) p e.toLoc (by
      have := Finset.single_le_sum (fun s _ => Nat.zero_le (c s)) (Finset.mem_univ (i, j)); omega)
    exact ⟨of P, Matrix.ext hP⟩
  obtain ⟨d, hd⟩ := h₀ p e.toLoc (by omega)
  have v : IsUnit P.det := .of_mul_eq_one d (inj_eq_lem_362 _ (by
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply, hP]
    exact (congrArg _ hd).trans (mul_inv_cancel₀ u.ne_zero)))
  have hP' := (sum_iff_lem_76 v (core_arithmetic_eq_lem_13294 e.toLoc)).trans (congrArg _ hP)
  have f : P.map e.artinGaloisDef_1360 = P := Matrix.ext fun i j => inj_eq_lem_362 _ ((e.hK.1 _).trans
    ((congrArg e.v.σ (congrFun₂ hP i j)).trans ((e.fix.2.2 i j).trans (congrFun₂ hP i j).symm)))
  refine ⟨⟨P, P⁻¹, hP, hP'⟩, fun J x k matrix_eq_zero_lem_168 hx => ?_⟩
  choose z hz using fun i => (core_arithmetic_eq_lem_20546.2 p e.toLoc (by omega)).1 _ k (core_arithmetic_eq_lem_17742 f (fun i => (hx i).1) i)
  obtain ⟨θ, hθ⟩ := linear_recurrence_le_lem polynomial_rings_le_lem_2 (g := e.P₀ * diagonal (fun i => if i ∈ J then 1 else 0) * e.P₀⁻¹) fun σ => matrix_linear_ne_zero_lem_582 u σ.toRingHom (by
    rw [diagonal_map (map_zero _)]
    exact matrix_linear_eq_lem_10736.2 fun i j h => by simp [matrix_eq_zero_lem_168 σ i j h, apply_ite σ])
  refine ⟨θ *ᵥ fun i => z i, fun i => if i ∈ J then (P⁻¹ *ᵥ fun i => z i) i else 0, ?_, fun i => ?_⟩
  · rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (θ *ᵥ fun i => z i)) = coeff_deg_sum_mem_lem θ *ᵥ fun i => z i from funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct], hθ,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hP']
    refine congrArg _ (funext fun i => ?_)
    rw [mulVec_diagonal, show (fun i => (z i : ℂ)) = core_arithmetic_eq_lem_13294 e.toLoc ∘ fun i => z i from funext fun i => (map_intCast _ _).symm, linear_recurrence_eq_lem_50]
    by_cases h : i ∈ J <;> simp [h, core_arithmetic_eq_lem_13294]
  by_cases h : i ∈ J
  · simp only [if_pos h]
    refine ⟨core_arithmetic_eq_lem_17742 ((sum_iff_lem_76 v _).trans (congrArg _ f)) (fun _ => map_intCast _ _) i, fun b => (b h).elim, ?_⟩
    rw [← one_mulVec x, ← nonsing_inv_mul _ v, ← mulVec_mulVec, ← Pi.sub_apply, ← mulVec_sub, mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (dvd_sub_comm.1 (hz j)).mul_left _
  · simp [h, (hx i).2 h]
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.norm_integral_eq_of_measurable_lem (w : IsNcardAbsExistsPred22) : PureShimuraBounds.MatrixLinearNs1452.MatrixLinearNs2224 (PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 · 32) MatrixLinearNs2598 rfl := fun D C g s R₀ h_step_hyp_12872 => by
  have hT := combinatorics_graph_le_lem_2872 h_step_hyp_12872.1
  have finrankDef_12 := matrix_linear_eq_lem_8002
  have pp := core_arithmetic_eq_lem_5364 polynomial_rings_le_lem_2
  obtain ⟨c, _ : c ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 31, c0, ap⟩ := PureShimuraBounds.MatrixLinearNs1452.artin_galois_exists_lem_670 w D C g s R₀ h_step_hyp_12872
  have m := finrankDef_12 D C g
  obtain ⟨c', _, -, submoduleZmodDef_2⟩ := core_arithmetic_exists_lem_1098 m.σ h_step_hyp_12872.2.2.1 hT.1
  refine ⟨c + c' + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_hyp_12872
  refine And.right (a := True) ⟨trivial, fun p _ e eg o ν z k abelianHeightsDef_16 => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, artin_galois_le_lem_2152⟩ := ap p e eg (by omega)
  subst eg
  change MatrixLinearNs1644 D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, IsMvpolyPolyLtPred22, r⟩ := galois_mem_lem_4 m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := matrixLinearDef_38 w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.tensor_liouville_prop_lem_2 fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, core_arithmetic_le_lem_1694, y2, -, h_val_hyp_172⟩ := MatrixLinearNs1452.MatrixLinearNs2206.matrixDef_8 (H := e.H₀)
    (submoduleZmodDef_2 c' le_rfl _ (core_arithmetic_eq_of_prime_lem_112 h.hp (by omega) (matrix_linear_eq_lem_128 (schemes_curves_dvd_lem_20 e.artinGaloisDef_1360 (w.2 p e.toLoc).2.1.1 h.tendsto_eq_lem_400).1))).1
  obtain ⟨a, x, matrixDef_332, hx⟩ := artin_galois_le_lem_2152 {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).sqrt_norm_le_lem_4 q, (m.sj σ).matrix_linear_ne_zero_lem_306 q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have matrix_deriv_coeff_eq_lem : ∀ f : e.W →+* ℂ, f ∘ x ∈ IsMatrixLinearExistsPred476 e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, MatrixLinearNs2294.polynomial_rings_exists_lem_10 e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (matrix_sum_eq_lem_132 f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = MatrixLinearNs2294.polynomial_rings_exists_lem_10 e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := tensor_liouville_eq_of_abs_lem_2 m.σ (matrix_deriv_coeff_eq_lem f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := matrix_linear_eq_lem_3472 (Set.finite_range _) ρ r e.artinGaloisDef_1360 (core_arithmetic_eq_lem_13294 e.toLoc) (fun x => ((prime_exists_lem_60 w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (matrix_sum_eq_lem_132 e.artinGaloisDef_1360 x) _ _).symm.trans (by
      rw [show e.artinGaloisDef_1360 ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (core_arithmetic_eq_lem_13294 e.toLoc)) j).trans ((m.sj σ).artinGaloisDef_934 (matrix_deriv_coeff_eq_lem _) q)
      rw [IsMvpolyPolyLtPred22 σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (core_arithmetic_eq_lem_13294 e.toLoc) ∘ x) =
        e.P₀ *ᵥ (core_arithmetic_eq_lem_13294 e.toLoc ∘ x) from
        (linear_recurrence_eq_lem_50 σ.toRingHom e.P₀ (core_arithmetic_eq_lem_13294 e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) matrixDef_332.symm).trans (.trans (funext fun i => by
          simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]) matrixDef_332)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (matrix_sum_eq_lem_132 (H := e.H₀) (Subring.subtype _) y) i i
        rw [core_arithmetic_le_lem_1694, map_apply, diagonal_apply_eq] at this
        rw [inj_eq_lem_362 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.matrix_linear_eq_lem_7996, matrix_sum_eq_lem_22]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((h_val_hyp_172 i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν abelianHeightsDef_16
  have h_step_hyp_52058 : ∀ v, (P * artin_galois_eq_lem_1714 e.H₀ v * P').map (core_arithmetic_eq_lem_13294 e.toLoc) = e.P₀ * (artin_galois_eq_lem_1714 e.H₀ v).map (core_arithmetic_eq_lem_13294 e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, matrix_linear_le_lem_2088⟩ := pp D p e.w ((P * artin_galois_eq_lem_1714 e.H₀ v * P').map (core_arithmetic_eq_lem_13294 e.toLoc)) ((P * artin_galois_eq_lem_1714 e.H₀ v⁻¹ * P').map (core_arithmetic_eq_lem_13294 e.toLoc)) D.y₀
    m.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [h_step_hyp_52058, matrix_linear_eq_lem_7734, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_ne_zero_lem_616, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [h_step_hyp_52058, h_step_hyp_52058, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_11394, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [h_step_hyp_52058]
      refine matrix_linear_ne_zero_lem_582 u σ.toRingHom ?_
      rw [artin_galois_eq_lem_1714, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact matrix_linear_eq_lem_10736.2 fun i j q => by rw [IsMvpolyPolyLtPred22 σ i j q]; exact v2 σ _)
    (by
      have := (m.matrix_linear_le_lem_378 (e.P₀⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀)).1 (by
        rw [pi]; exact L.convex_measure_iff_lem_52.2 fun φ => L.matrix_linear_iff_lem_1258.1 m.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [h_step_hyp_52058, matrix_linear_eq_lem_7734, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [artin_galois_eq_lem_1714, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_5506, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, matrix_linear_le_lem_2088, by rw [t1, h_step_hyp_52058, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1168 v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (IsMvpolyPolyLtPred22 σ)⟩⟩
theorem _root_.PureShimuraBounds.MatrixLinearNs1452.matrix_linear_eq_lem_2494 (w : IsNcardAbsExistsPred22) : PureShimuraBounds.MatrixLinearNs1452.MatrixLinearNs2224 (PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 · 33) IsMatrixLinearExistsPred372 rfl := fun D C g s R₀ h_step_hyp_12872 => by
  have hT := combinatorics_graph_le_lem_2872 h_step_hyp_12872.1
  have finrankDef_12 := matrix_linear_eq_lem_8002
  obtain ⟨c, _ : c ≤ PureShimuraBounds.MatrixLinearNs1452.PolynomialRingsNs922 R₀ 32, c0, norm_sum_eq_lem_28⟩ := PureShimuraBounds.MatrixLinearNs1452.norm_integral_eq_of_measurable_lem w D C g s R₀ h_step_hyp_12872
  have m := finrankDef_12 D C g
  obtain ⟨ν₁, _, h₁⟩ := combinatorics_graph_ne_zero_of_sum_lem_8 h_step_hyp_12872.matrix_linear_le_lem_4 hT.1 g.hH.1
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by beta_reduce; omega, by omega, ?_⟩
  clear hT h_step_hyp_12872
  refine And.right (a := True) ⟨trivial, fun p _ e eg o F measurableDef_2 => ?_⟩
  replace norm_sum_eq_lem_28 := norm_sum_eq_lem_28 p e eg (by omega)
  subst eg
  change MatrixLinearNs1644 D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := matrixLinearDef_38 w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), mvpolyPolyDef_574 e (a * b) = mvpolyPolyDef_574 e a * mvpolyPolyDef_574 e b :=
    fun a b => Matrix.map_mul (f := core_arithmetic_eq_lem_13294 e.toLoc)
  have q : MatrixLinearNs492 e.H e.H₀ (mvpolyPolyDef_574 e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, measurableDef_2.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := measurableDef_2.sec
      exact ⟨(e.P₀⁻¹ * mvpolyPolyDef_574 e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (core_arithmetic_eq_lem_13294 e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (IsMatrixLinearExistsPred476 e.H).comap (mvpolyPolyDef_574 e F).mulVecLin)).2 ?_
        (L.matrix_linear_mem_of_submodule_lem_112.2 (L.convex_measure_iff_lem_52.1 ((m.matrix_linear_le_lem_378 x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) (measurableDef_2.fr.2.2 a b)⟩
  obtain ⟨V, IsMvpolyPolyLtPred22⟩ := q.IsMvpolyPolyLtPred22
  have one : ∀ k ν (z : e.Wˣ), e.artinGaloisDef_1360 z = z → ∃ θ v, (∀ k, e.artinGaloisDef_1360 (v k).1 = v k) ∧ CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ D.y₀ = D.y₀ ∧
      mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (complex_analytic_eq_lem_4 v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift IsMvpolyPolyLtPred22 ν
    obtain ⟨θ, v, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := norm_sum_eq_lem_28 ν z k f
    refine ⟨θ, fun k => complex_analytic_eq_lem_4 v (V k), fun k => matrix_linear_eq_lem_8674 polynomial_rings_le_lem_1128 _, a1, a2, ?_, fun i => by rw [matrix_linear_eq_of_matrix_lem_1292, dotProduct_mulVec]; exact (polynomial_rings_le_lem_1056 _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (coeff_deg_sum_mem_lem θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H₀ v) = _ from matrix_linear_eq_lem_7734 (core_arithmetic_eq_lem_13294 e.toLoc) v, show mvpolyPolyDef_574 e (artin_galois_eq_lem_1714 e.H fun k => complex_analytic_eq_lem_4 v (V k)) = _ from matrix_linear_eq_lem_7734 (core_arithmetic_eq_lem_13294 e.toLoc) _,
      IsMvpolyPolyLtPred22.artin_galois_eq_lem_1714, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [complex_analytic_eq_lem_4, map_prod, map_zpow]
  have MatrixLinearSizeNs : ∀ v, (∀ k, e.artinGaloisDef_1360 (v k).1 = v k) → artin_galois_eq_lem_1714 e.H v ∈ IsMeasurableAbsEqZeroPred2 e := fun v f => ⟨MatrixLinearNs1452.MatrixLinearNs2.coeff_iff_lem_50.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (matrix_linear_eq_lem_7734 _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := MatrixLinearNs1452.MatrixLinearNs2.coeff_iff_lem_50.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ IsMeasurableAbsEqZeroPred2 e, CoreArithmeticNs170 D p θ ∧ mvpoly_poly_eq_lem_4 θ D.y₀ = D.y₀ ∧ mvpolyPolyDef_574 e F * coeff_deg_sum_mem_lem θ = mvpolyPolyDef_574 e (t' * F) ∧
      LinearRecurrenceNatNs8 p k t' (artin_galois_eq_lem_1714 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ ⟨θ', t', mvpoly_poly_eq_lem_1986, ⟨d', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 mvpoly_poly_eq_lem_1986.1, by rw [Matrix.map_mul, a1.2, mvpoly_poly_eq_lem_1986.2]⟩, ⟨_, a2.mul_left polynomial_rings_eq_lem_4406, K.complex_analytic_prop_lem_10 a3 polynomial_rings_eq_lem_3516⟩,
          by rw [core_arithmetic_eq_lem_9512, polynomial_rings_exists_lem_690, polynomial_rings_le_lem_1128], by rw [K.matrix_eq_lem_2252, ← Matrix.mul_assoc, polynomial_rings_le_lem_1056, cm, Matrix.mul_assoc, core_arithmetic_le_lem_4402, ← cm, Matrix.mul_assoc],
          MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_1886 v v' ▸ matrix_linear_eq_lem_13306 polynomial_rings_exists_lem_148 val_fld_2500⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, MatrixLinearSizeNs v a1, a2, a3, polynomial_rings_le_lem_1128, fun i j => by
        rw [artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [complex_analytic_eq_lem_4] using polynomial_rings_le_lem_1056 i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := one k (Pi.single r 1) (v r) (by
      simpa [artin_galois_eq_lem_1714, hi, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1168] using congrFun₂ b i i)
    exact ⟨θ, _, MatrixLinearSizeNs v' a1, a2, a3, polynomial_rings_le_lem_1128, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], artin_galois_eq_lem_1714, artin_galois_eq_lem_1714, diagonal_sub, diagonal_apply, MatrixLinearNs1452.MatrixLinearNs2.sum_prod_mem_lem_58]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (polynomial_rings_le_lem_1056 i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => complex_analytic_eq_lem_4 v (e.H.wt i), ⟨a2, a3, measurableDef_2.fr.1, polynomial_rings_le_lem_1128.trans (cm _ _), fun i j b => h.tensor_liouville_prop_lem_2 fun t => (h.mem _).1 ?_
    ((matrix_linear_prop_lem_1466 h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_eq_lem_5506],
    fun i => ⟨i, matrix_linear_eq_lem_8674 a1 _, rfl⟩⟩, fun i => matrix_linear_eq_lem_8674 a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (polynomial_rings_le_lem_1056 i).sub (polynomial_rings_le_lem_1056 j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs592
