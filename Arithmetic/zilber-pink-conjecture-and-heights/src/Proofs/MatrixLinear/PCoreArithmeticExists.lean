import Proofs.CoreArithmetic.PCoreArithmeticIffPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset Complex Filter Topology PureShimura.L
open MatrixLinearNs826 (CoreArithmeticNs812)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem WittSubspaceNs8)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300)
open ComplexAnalyticNs6.WittSubspaceNs1056 (core_arithmetic_mem_lem_1270)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {μ : MatrixLinearNs186 K} {n N : ℕ} {c : MatrixLinearNs44 μ n} {y : IsPolynomialRingsEqPred490 D.n ℝ}
local notation "AlgClosureLoc2" => algebraMap ℂ (MatrixLinearNs186.M μ)

theorem IsCoreArithmeticExistsPred22 (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (r : c.MatrixLinearNs2330 y) {E₀ : Matrix (Fin N) (Fin D.n) ℂ} (rk : E₀.rank = N) (k : ∀ x, E₀ *ᵥ x = 0 ↔ MatrixLinearNs650 D x) :
    ∃ (w : Fin N → List (Fin n)) (b : Fin N → Fin n), (of fun i => μ.val y ∘ c.row (w i) (b i)).rank = N ∧
      ∀ x, (∀ i, (w i).length ≤ 1 → (μ.val y ∘ c.row (w i) (b i)) ⬝ᵥ x = 0) → c.ArtinGaloisNs2974 y 1 x := by
  let v := fun p : List (Fin n) × Fin n => μ.val y ∘ c.row p.1 p.2
  obtain ⟨s₁, a1, -, a2, a3⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ v) (Set.empty_subset {p | p.1.length ≤ 1})
  obtain ⟨s, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := exists_linearIndepOn_extension a3 (t := {p | p.1.length ≤ 2}) fun p h => le_trans (a1 h) one_le_two
  have sp : ∀ (s : Set _) x, (∀ p ∈ s, v p ⬝ᵥ x = 0) → ∀ u ∈ Submodule.span ℂ (v '' s), u ⬝ᵥ x = 0 := fun s x h u m =>
    Submodule.span_induction (by rintro _ ⟨p, a, rfl⟩; exact h p a) (zero_dotProduct x)
      (fun _ _ _ _ a b => by rw [add_dotProduct, a, b, add_zero]) (fun _ _ _ a => by rw [smul_dotProduct, a, smul_zero]) m
  have := LinearIndependent.finite polynomial_rings_exists_lem_690
  have := Fintype.ofFinite s
  have IsCoreArithmeticLePred110 := fun x => (((idealSubmoduleDef D K μ n c).2 y r).1 x).2.2
  have e : Fintype.card s = N := by
    have a := (of fun p : s => v p).mulVecLin.finrank_range_add_finrank_ker
    rw [show LinearMap.ker (of fun p : s => v p).mulVecLin = LinearMap.ker E₀.mulVecLin from Submodule.ext fun x =>
      ⟨fun h => (k x).2 ((IsCoreArithmeticLePred110 x).1 fun w b l => sp s x (fun p m => congrFun h ⟨p, m⟩) _ (polynomial_rings_eq_lem_3516 ⟨(w, b), l, rfl⟩)),
        fun h => funext fun p => (IsCoreArithmeticLePred110 x).2 ((k x).1 h) _ _ (mvpoly_poly_eq_lem_1986 p.2)⟩, ← E₀.mulVecLin.finrank_range_add_finrank_ker] at a
    exact (LinearIndependent.rank_matrix (M := of fun p : s => v p) polynomial_rings_exists_lem_690).symm.trans ((add_right_cancel a).trans rk)
  let q := (Fintype.equivFinOfCardEq e).symm
  exact ⟨fun i => (q i).1.1, fun i => (q i).1.2, (LinearIndependent.rank_matrix (M := of fun i => v (q i))
    (LinearIndependent.comp polynomial_rings_exists_lem_690 q q.injective)).trans (Fintype.card_fin N), fun x h w b l => sp s₁ x (fun p m => by
      simpa using h (q.symm ⟨p, polynomial_rings_eq_lem_4406 m⟩) (by simpa using a1 m)) _ (a2 ⟨(w, b), l, rfl⟩)⟩

theorem matrix_linear_prop_of_matrix_lem_184 {F : Type} [Field F] {s : Fin N → CoreArithmeticNs1920 N F} {E : Matrix (Fin N) (Fin D.n) F} {Y : Matrix (Fin D.n) (Fin N) F}
    (e : E * Y = 1)
    (h : ∀ x, E * ad D.L F x = cont_eq_lem_14 s (E *ᵥ x) * E) : Lie s := by
  have a : ∀ j, E * ad D.L F (Y *ᵥ Pi.single j 1) = s j * E := fun j => by rw [h, mulVec_mulVec, e, one_mulVec, core_arithmetic_eq_lem_3796]
  have b : ∀ i j, E *ᵥ ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1 = (s i)ᵀ j := fun i j => by
    rw [mulVec_mulVec, a, mulVec_mulVec, Matrix.mul_assoc, e, mul_one, mulVec_single_one]; rfl
  refine ⟨fun i j k => congrFun ((b i j).symm.trans (show _ = -(s j)ᵀ i by rw [matrix_eq_lem_1910, mulVec_neg, b])) k, fun i j => ?_⟩
  have := congrArg (· * Y) (h (ad D.L F (Y *ᵥ Pi.single i 1) *ᵥ Y *ᵥ Pi.single j 1))
  simp only [b, matrix_linear_eq_lem_4996, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc E, a, Matrix.mul_assoc (s _), Matrix.mul_assoc (cont_eq_lem_14 _ _),
    e, mul_one] at this
  exact this

theorem gen (ch : PureShimura.N.PolynomialRingsMapsNs) (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (va : IsFinrankLogAbsExistsPred) (idealSubmoduleDef : IsMvpolyPolyAbsExistsPred4) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyAnalyticStruct4) : PolynomialRingsNs1888 :=
    fun T D o m K μ ψ n a c x L abs_exists_lem_148 hc polynomial_rings_eq_lem_3886 matrixDef_332 hL s E₀ ⟨_, ⟨rk, _, k, _⟩, _⟩ => by
  have r := polynomial_rings_eq_lem_3886 x matrixDef_332
  have hy := r.1
  have ideal_zmod_eventually_lem := (idealSubmoduleDef D K μ n c).1
  have det_deriv_eq_lem_6 := fun y r => ((idealSubmoduleDef D K μ n c).2 y r).1
  obtain ⟨w, b, v1, v2⟩ := IsCoreArithmeticExistsPred22 idealSubmoduleDef r rk k
  obtain ⟨X, hX⟩ := matrix_eq_lem_28 rk
  obtain ⟨𝓔, h_step_hyp_38796⟩ : ∃ 𝓔, 𝓔 = of fun i => c.row (w i) (b i) := ⟨_, rfl⟩
  have ev : ∀ y, c.MatrixLinearNs2330 y → MatrixLinearNs1360 μ y 𝓔 (of fun i => μ.val y ∘ c.row (w i) (b i)) := fun y r i j => h_step_hyp_38796 ▸ ⟨coeff_le_lem_120 r _ _ j, rfl⟩
  have card_le_lem_444 : ∀ j, MatrixLinearNs650 D ((1 - X * E₀ : CoreArithmeticNs1920 D.n ℂ)ᵀ j) := fun j => (k _).1 (funext fun i => congrFun (congrFun
    (show E₀ * (1 - X * E₀ : CoreArithmeticNs1920 D.n ℂ) = 0 by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.mul_one, sub_self]) i) j)
  have convexMeasureDef_866 : ∀ u e, c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = c.row u e := fun u e => by
    have : c.row u e ᵥ* (algebraMap ℂ μ.M).mapMatrix (1 - X * E₀) = 0 := funext fun j => ideal_zmod_eventually_lem _ (card_le_lem_444 j) u e
    rwa [map_sub, map_one, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm, RingHom.mapMatrix_apply, Matrix.map_mul] at this
  have ex : 𝓔 * (X.map (algebraMap ℂ μ.M) * E₀.map (algebraMap ℂ μ.M)) = 𝓔 := h_step_hyp_38796 ▸ Matrix.ext fun i => congrFun (convexMeasureDef_866 _ _)
  have e0 := ev _ r
  generalize hV : (of fun i => μ.val (o.pr x) ∘ c.row (w i) (b i)) = V at v1 e0
  have d : (V * X).det ≠ 0 := by
    obtain ⟨X', e⟩ := matrix_eq_lem_28 v1
    have := e0.mul hy ((MatrixLinearNs1360.const hy X).mul hy (MatrixLinearNs1360.const hy E₀))
    rw [ex] at this
    rw [Matrix.ext fun i j => (e0 i j).2.symm.trans (this i j).2, ← Matrix.mul_assoc, Matrix.mul_assoc] at e
    exact (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨u, gi⟩ := (e0.mul hy (MatrixLinearNs1360.const hy X)).core_arithmetic_eq_lem_90 hy d
  have zmodDef_270 := (MatrixLinearNs1360.const hy X).mul hy gi
  have core_arithmetic_le_lem_1694 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have sumDef_200 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ d.isUnit)
  have y2 : ∀ u e, (c.row u e ᵥ* (X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹)) ᵥ* 𝓔 = c.row u e := fun _ e => by
    rw [vecMul_vecMul, Matrix.mul_assoc, show (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) from
      (congrArg ((𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * ·) ex.symm).trans (by
      rw [← Matrix.mul_assoc 𝓔, Matrix.nonsing_inv_mul_cancel_left _ _ u]), convexMeasureDef_866]
  generalize X.map (algebraMap ℂ μ.M) * (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = Y at zmodDef_270 core_arithmetic_le_lem_1694 y2
  generalize X * (V * X)⁻¹ = Y₀ at zmodDef_270 sumDef_200
  have un : ∀ {p q : IsPolynomialRingsEqPred490 s.N μ.M}, p ᵥ* 𝓔 = q ᵥ* 𝓔 → p = q := fun h => by
    simpa only [vecMul_vecMul, core_arithmetic_le_lem_1694, vecMul_one] using congrArg (· ᵥ* Y) h
  have matrix_linear_exists_of_matrix_lem_28 : ∀ {ι : Type} {p q : Matrix ι (Fin s.N) μ.M}, p * 𝓔 = q * 𝓔 → p = q := fun h => Matrix.ext fun i => congrFun (un (congrFun h i))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ.comp L.subtype := ⟨_, rfl⟩
  have prop_fld_1972 : ∀ u e, ∃ ρ : IsPolynomialRingsEqPred490 s.N L, (φ ∘ ρ) ᵥ* 𝓔 = c.row u e := fun u e => by
    obtain ⟨l, z, g, f, li, ⟨i, matrixLinearDef_936⟩, h⟩ := sum_exists_lem_8 abs_exists_lem_148 hL (c.row u e ᵥ* Y) fun j =>
      ⟨(PolynomialRingsNs1928.sum_eq_lem_42 hy (fun k => ⟨coeff_le_lem_120 r u e k, rfl⟩) fun k => zmodDef_270 k j).1, fun γ p π q => congrFun (un (p := π ∘ _) (by
        have fx := matrix_linear_eq_of_det_lem_34 (c := c) (matrix_det_eq_lem_236 γ) q fun b => (hc b).1 ▸ matrix_linear_eq_lem_2766 abs_exists_lem_148 va p q (matrix_linear_exists_lem_218 a matrixDef_332 b).choose_spec
        have h_step_hyp_22630 : 𝓔.map π * (coeff_deg_sum_mem_lem (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := h_step_hyp_38796 ▸ Matrix.ext fun i => congrFun (fx _ _)
        rw [y2]
        refine ((congrArg _ h_step_hyp_22630.symm).trans (vecMul_vecMul _ _ _).symm).trans (Eq.trans (congrArg (· ᵥ* _) ?_) (fx u e))
        exact funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm.trans (congrArg π (congrFun (y2 u e) k)))) j⟩
    have := mvpoly_poly_tot_deg_exists_lem_18 T D o m K μ ψ n a c x L abs_exists_lem_148 hc polynomial_rings_eq_lem_3886 matrixDef_332 hL _ (Option (Fin s.N)) z (fun i j => j.elim (-g i) (f i))
      (fun j => j.elim u w) (fun j => j.elim e b) li (by
        simp only [Fintype.sum_option, Option.elim, smul_add, sum_add_distrib, smul_sum, ← smul_assoc, Subring.coe_neg, map_neg,
          smul_neg, neg_smul, sum_neg_distrib, ← sum_smul]
        rw [sum_comm, neg_add_eq_zero]
        simp only [← sum_smul, ← h, mul_comm _ (∑ _, _), mul_smul, ← smul_sum]
        exact congrArg _ ((y2 u e).symm.trans (h_step_hyp_38796 ▸ vecMul_eq_sum _ _))) i
    simp only [Fintype.sum_option, Option.elim, Subring.coe_neg, map_neg, neg_smul, neg_add_eq_zero] at this
    refine ⟨fun j => ⟨_, matrix_linear_eq_lem_14102 abs_exists_lem_148 hL va _ matrixLinearDef_936⟩ * f i j, ?_⟩
    rw [vecMul_eq_sum, ← inv_smul_smul₀ (fun z => matrixLinearDef_936 (z ▸ (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2) : ψ (g i) ≠ 0) (c.row u e), this, smul_sum, h_step_hyp_38796, hφ]
    exact sum_congr rfl fun j _ => by simp [mul_smul]; rfl
  choose ρ hρ using prop_fld_1972
  obtain ⟨S, hS⟩ := IsCoreArithmeticEqPred (μ := μ) hy
  have nb := matrix_linear_eventually_lem_54 r
  have abs_ne_zero_lem_140 : ∀ y, c.MatrixLinearNs2330 y → ∀ x, D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x → c.ArtinGaloisNs2974 y 1 x := fun y r x e =>
    (det_deriv_eq_lem_6 y r x).2.1.2 fun _ _ => by rw [e, sub_self, mulVec_zero]
  have h_eq_hyp_1158 : ∀ u e i, u.length ≤ 1 → ¬(w i).length ≤ 1 → φ (ρ u e i) = 0 := fun u e i l l' => by
    classical
    have core_arithmetic_eq_lem_15772 := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy
    have polynomialRingsDef_150 : ∀ u e i, u.length ≤ 1 → c.row u e ⬝ᵥ (S * ((CombinatoricsGraphNs1064.P.E D (o.pr x))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem (o.pr x) * Y₀).map (algebraMap ℂ μ.M))ᵀ i = 0 :=
      fun u e i l => polynomial_rings_ne_zero_lem_304 hy (nb.mono fun y r => ⟨_, PolynomialRingsNs1928.sum_eq_lem_42 r.1 (fun k => ⟨coeff_le_lem_120 r u e k, rfl⟩) fun k =>
        (hS y r.1).mul r.1 (.const r.1 _) k i, (congrArg (PolynomialRingsNs1928 μ y 0) (abs_ne_zero_lem_140 y r _ (funext fun k => congrFun (congrFun (show D.mvpoly_poly_coeff_ne_zero_lem y *
          (CombinatoricsGraphNs1064.P.E D y * ((CombinatoricsGraphNs1064.P.E D (o.pr x))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem (o.pr x) * Y₀)) = CombinatoricsGraphNs1064.P.E D y * ((CombinatoricsGraphNs1064.P.E D (o.pr x))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem (o.pr x) * Y₀) by
            rw [← core_arithmetic_eq_lem_15772.b, Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem D.y₀), ← Matrix.mul_assoc (CombinatoricsGraphNs1064.P.E D y), ← Matrix.mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem y),
              (CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 r.1).a]) k) i) u e l)).mpr (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1)⟩)
    have h_mem_hyp_4162 := e0.mul hy ((hS _ hy).mul hy (.const hy ((CombinatoricsGraphNs1064.P.E D (o.pr x))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem (o.pr x) * Y₀)))
    rw [Matrix.mul_assoc _⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ core_arithmetic_eq_lem_15772.u, ← Matrix.mul_assoc _⁻¹] at h_mem_hyp_4162
    generalize S * ((CombinatoricsGraphNs1064.P.E D (o.pr x))⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem (o.pr x) * Y₀).map (algebraMap ℂ μ.M) = H at polynomialRingsDef_150 h_mem_hyp_4162
    have q : MatrixLinearNs1360 μ (o.pr x) (of fun j i => if (w i).length ≤ 1 then (1 : CoreArithmeticNs1920 s.N μ.M) j i else (𝓔 * H) j i) 1 := fun j i => by
      rw [of_apply]
      split_ifs with t
      · exact MatrixLinearNs1360.mvpoly_poly_eq_lem hy j i
      have := (det_deriv_eq_lem_6 _ r (Y₀ᵀ i)).2.1.1 (v2 _ fun j p => (congrFun (congrFun (hV ▸ sumDef_200 :) j) i).trans (one_apply_ne fun e => t (e ▸ p)))
      have := (matrix_linear_prop_lem_1022 r (w j) (b j) _).2.symm.trans ((congrArg _ ((coeff_sum_eq_lem_40 c _ _ _).symm.trans (ideal_zmod_eventually_lem _ this _ _))).trans (PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 hy).2)
      rw [dotProduct_sub, sub_eq_zero] at this
      rw [← sumDef_200]
      subst hV
      exact (congrArg (PolynomialRingsNs1928 μ _ _) this).mpr (h_mem_hyp_4162 j i)
    have := congrFun (eq_zero_of_vecMul_eq_zero (q.core_arithmetic_eq_lem_90 hy (by simp)).1.ne_zero
      (v := fun j => if (w j).length ≤ 1 then 0 else φ (ρ u e j)) (funext fun i => by
        by_cases t : (w i).length ≤ 1
        · simp [vecMul, dotProduct, t, one_apply]
        · refine Eq.trans ?_ ((congrFun (vecMul_vecMul (φ ∘ ρ u e) 𝓔 H) i).symm.trans
            (hρ u e ▸ polynomialRingsDef_150 u e i l))
          simp only [vecMul, dotProduct, of_apply, if_neg t]
          refine sum_congr rfl fun j _ => ?_
          split_ifs with t'
          · rw [zero_mul, show (𝓔 * H) j i = 0 from h_step_hyp_38796 ▸ polynomialRingsDef_150 _ _ i t', mul_zero]
          · rfl)) i
    rwa [if_neg l'] at this
  have η : ∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ S *ᵥ (algebraMap ℂ μ.M ∘ (-I • mvpoly_poly_eq_lem_10 D.y₀)) = if u = [e] then -1 else 0 := fun u e l =>
    polynomial_rings_ne_zero_lem_304 hy (nb.mono fun y r => ⟨_, PolynomialRingsNs1928.sum_eq_lem_42 r.1 (fun k => ⟨coeff_le_lem_120 r u e k, rfl⟩) fun k =>
      PolynomialRingsNs1928.sum_eq_lem_42 r.1 (hS y r.1 k) fun j => PolynomialRingsNs1928.const r.1 _, by
        have t := abs_ne_zero_lem_140 y r _ (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 ch artinGaloisDef_260 r.1).2.1.2 u e l
        rw [dotProduct_sub, sub_eq_zero] at t
        change PolynomialRingsNs1928 μ y _ ((μ.val y ∘ c.row u e) ⬝ᵥ CombinatoricsGraphNs1064.P.E D y *ᵥ (-I • mvpoly_poly_eq_lem_10 D.y₀))
        rw [mulVec_smul, dotProduct_smul, ← t]
        match u, l with
        | [], _ =>
          rw [(det_deriv_eq_lem_6 y r _).1.2 (by simp [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818, show D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 y = 0 from funext fun k =>
                       CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y)) k)]) [] e le_rfl]
          simpa using PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1
        | [i], _ =>
          rw [((idealSubmoduleDef D K μ n c).2 y r).2]
          by_cases t : i = e
          · simpa [t] using (PolynomialRingsNs1928.mvpoly_poly_eq_lem r.1).mvpoly_poly_eq_lem_14 r.1
          · simpa [t] using PolynomialRingsNs1928.mvpoly_poly_eq_lem_20 r.1⟩)
  obtain ⟨h, hh⟩ : ∃ h : IsPolynomialRingsEqPred490 s.N L, ∀ u e, u.length ≤ 1 → (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) = if u = [e] then -1 else 0 :=
    ⟨fun i => if w i = [b i] then -1 else 0, fun u e l => by
      rw [← η u e l, ← hρ, ← dotProduct_mulVec]
      refine sum_congr rfl fun i _ => ?_
      by_cases t : (w i).length ≤ 1
      · exact congrArg _ ((apply_ite φ _ _ _).trans (by rw [map_neg, map_one, map_zero, ← η _ _ t, h_step_hyp_38796]; rfl))
      · simp [h_eq_hyp_1158 u e i l t]⟩
  have st : ∀ i (f : L), a.d i f ∈ L := fun i f => (hL _).2 ((((va T).2.2 m n).2 a).2 x matrixDef_332 i _ _ ((hL _).1 f.2).choose_spec)
  let matrixLinearDef_724 : Fin n → Derivation ℤ L L := fun i => .mk' (AddMonoidHom.mk' (fun f : L => (⟨_, st i f⟩ : L)) fun f g =>
    Subtype.ext (map_add (a.d i) f.1 g.1)).toIntLinearMap fun f g => by ext; exact (a.d i).leibniz f.1 g.1
  have h_diff_hyp_18 : ∀ i f, φ (matrixLinearDef_724 i f) = c.δ i (φ f) := fun i f => hφ ▸ (hc i).2 f
  let δ := fun i => (c.δ i).restrictScalars ℤ
  let Γ := fun i => of fun j => ρ (i :: w j) (b j)
  have IsConvexMeasureEqPred148 : ∀ i, 𝓔.map (δ i) = (Γ i).map φ * 𝓔 := fun i => Matrix.ext fun j k =>
    (congrArg (fun M => c.δ i (M j k)) h_step_hyp_38796).trans (congrFun (hρ (i :: w j) (b j)) k).symm
  have matrix_linear_le_of_matrix_lem_2 : ∀ u e, ∃ t : CoreArithmeticNs1920 s.N L, (of fun p q => c.row u e ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (t.map φ * 𝓔) := fun u e => by
    induction u with
    | nil =>
      refine ⟨(of fun i => ρ [i] e)ᵀ * of (ρ []) - (of (ρ []))ᵀ * of fun i => ρ [i] e, ?_⟩
      have a1 : (of fun i => ρ [i] e).map φ * 𝓔 = of fun i => c.row [i] e := Matrix.ext fun i => congrFun (hρ _ _)
      have a0 : (of (ρ [])).map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (hρ _ _)
      simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
      ext p q
      have := μ.matrix_linear_le_of_matrix_lem_2 (Pi.single p 1) (Pi.single q 1) (c.t e)
      rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
      simp only [of_apply, coeff_sum_eq_lem_40, Matrix.sub_apply, mul_apply, transpose_apply, MatrixLinearNs44.row, List.foldr, mul_comm (c.δ _ _)]
      linear_combination this
    | cons i u ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨(Γ i)ᵀ * t + (t.map (matrixLinearDef_724 i) + t * Γ i), ?_⟩
      have := congrArg (·.map (δ i)) ht
      simp only [matrix_eq_lem_466, transpose_map, IsConvexMeasureEqPred148] at this
      simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul, transpose_map, Matrix.add_mul, Matrix.mul_add 𝓔ᵀ (_ * _ * _),
        show (t.map (matrixLinearDef_724 i)).map φ = (t.map φ).map (δ i) from Matrix.ext fun _ _ => h_diff_hyp_18 _ _]
      refine Eq.trans (Matrix.ext fun p q => by simp only [of_apply, map_apply, coeff_sum_eq_lem_40]; rfl) (this.trans ?_)
      simp only [transpose_mul, Matrix.mul_assoc]
  choose t ht using fun i => matrix_linear_le_of_matrix_lem_2 (w i) (b i)
  let P : MatrixLinearNs1610 L s.N n := ⟨fun b => ⟨_, (hL _).2 (matrix_linear_exists_lem_218 a matrixDef_332 b)⟩, matrixLinearDef_724, fun j => of fun i => t i j, h, Γ, of (ρ []), 0⟩
  have lm : ∀ z, 𝓔 * ad D.L μ.M z = P.ad φ (𝓔 *ᵥ z) * 𝓔 := core_arithmetic_eq_of_matrix_lem_736 fun p => Matrix.ext fun i q => by
    refine Eq.trans ?_ ((congrFun (congrFun (ht i) p) q).trans ?_)
    · rw [h_step_hyp_38796]
      change ∑ k, c.row (w i) (b i) k * _ = ∑ k, c.row (w i) (b i) k * _
      simp [ad, Pi.single_apply]
    · simp only [mul_apply, cont_eq_lem_14, Matrix.sum_apply, sum_mul, mul_sum, mulVec_single_one]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
  have re : Real c P φ 𝓔 := ⟨fun i => ⟨hφ ▸ (hc i).1, h_diff_hyp_18 i, hρ [] i, IsConvexMeasureEqPred148 i⟩, card_exists_of_matrix_lem_2 core_arithmetic_le_lem_1694, lm⟩
  have h_step_hyp_25148 : ∀ u e, φ ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 u e = φ ∘ ρ u e := fun u e => un ((matrix_linear_eq_lem_6964 re u e).trans (hρ u e).symm)
  have inj : Function.Injective φ := hφ ▸ ψ.injective.comp Subtype.val_injective
  have one : ∀ i, φ ∘ P.mvpoly_poly_ideal_eq_zero_lem_10 (w i) (b i) = Pi.single i 1 := fun i => un (by rw [matrix_linear_eq_lem_6964 re, single_one_vecMul, h_step_hyp_38796]; rfl)
  let P' : MatrixLinearNs1610 μ.M s.N n := ⟨c.t, δ, fun i => (P.c i).map φ, φ ∘ h, fun i => (Γ i).map φ, P.l.map φ, 0⟩
  have up : P.CoreArithmeticNs3786 φ ∅ P' := ⟨rfl, rfl, fun _ => rfl, by simp, fun i => ⟨(re.co i).1.symm, rfl, fun f => (h_diff_hyp_18 i f).symm⟩⟩
  refine ⟨P, 𝓔, matrix_linear_prop_of_submodule_inj_lem_2 up inj ⟨fun i j => ⟨c.dt i j, sum_eq_lem_1086 c i j⟩, matrix_linear_prop_of_matrix_lem_184 core_arithmetic_le_lem_1694 lm, ?_, fun i j => matrix_linear_exists_of_matrix_lem_28 ?_, fun i j => matrix_linear_exists_of_matrix_lem_28 ?_,
    fun i e => by rw [← matrix_linear_eq_lem_602 up, h_step_hyp_25148]; simpa using hh [i] e le_rfl, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, (one i).symm.trans (matrix_linear_eq_lem_602 up _ _)⟩)⟩ fun i => Submodule.subset_span
        ⟨_, _, funext fun k => inj (Eq.trans (by simp [Pi.single_apply, apply_ite φ]) (congrFun (one i) k).symm)⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, hφ ▸ re⟩
  · have z : ∀ u e, c.row u e ⬝ᵥ Y *ᵥ (φ ∘ h) = (φ ∘ ρ u e) ⬝ᵥ (φ ∘ h) := fun u e => by
      rw [← hρ, ← dotProduct_mulVec, mulVec_mulVec, core_arithmetic_le_lem_1694, one_mulVec]
    obtain ⟨g1, g2, -⟩ := det_prop_of_matrix_card_lem_6 c artinGaloisDef_260 idealSubmoduleDef (ζ := Y *ᵥ (φ ∘ h)) (fun e => by rw [z]; simpa using hh [] e zero_le_one)
      fun i e => by rw [z]; simpa using hh [i] e le_rfl
    have e : cont_eq_lem_14 P'.c P'.h * 𝓔 = 𝓔 * ad D.L μ.M (Y *ᵥ (φ ∘ h)) := by rw [lm, mulVec_mulVec, core_arithmetic_le_lem_1694, one_mulVec]; rfl
    refine ⟨matrix_linear_exists_of_matrix_lem_28 ?_, matrix_linear_exists_of_matrix_lem_28 (Matrix.ext fun i => congrFun ?_)⟩
    · rw [pow_three, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc _ 𝓔, e, Matrix.mul_assoc 𝓔, ← Matrix.mul_assoc _ 𝓔, e,
        Matrix.mul_assoc, ← pow_three, h_step_hyp_38796]
      exact Matrix.ext fun i => congrFun (g1 _ _)
    · rw [Matrix.mul_assoc, e, Matrix.neg_mul]
      exact (vecMul_vecMul _ _ _).symm.trans (((congrArg (· ᵥ* _) (hρ [] i)).trans (g2 i)).trans (congrArg _ (hρ [] i).symm))
  · have e : ∀ p, P'.Γ i * cont_eq_lem_14 P'.c (𝓔 *ᵥ Pi.single p 1) - cont_eq_lem_14 P'.c (𝓔 *ᵥ Pi.single p 1) * P'.Γ i = cont_eq_lem_14 (fun j => (P'.c j).map (δ i))
        (𝓔 *ᵥ Pi.single p 1) + cont_eq_lem_14 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ Pi.single p 1) := fun p => matrix_linear_exists_of_matrix_lem_28 (by
      have := congrArg (·.map (δ i)) (lm (Pi.single p 1))
      simp only [matrix_eq_lem_466, matrix_eq_zero_lem_262, MatrixLinearNs1610.ad, cont_eq_lem_14, sum_eq_of_matrix_lem_78, IsConvexMeasureEqPred148] at this
      rw [show δ i ∘ Pi.single p (1 : μ.M) = 0 from funext fun k => by simp [Pi.single_apply, apply_ite (δ i)], sum_eq_zero_lem_176,
        Matrix.mul_zero, add_zero, Matrix.mul_assoc, lm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at this
      rw [Matrix.sub_mul, sub_eq_iff_eq_add, add_comm (cont_eq_lem_14 _ _), mulVec_mulVec, ← IsConvexMeasureEqPred148, mulVec_single_one (𝓔.map _)]
      simp only [mulVec_single_one] at this ⊢
      exact this)
    have f : ∀ z, P'.Γ i * cont_eq_lem_14 P'.c (𝓔 *ᵥ z) - cont_eq_lem_14 P'.c (𝓔 *ᵥ z) * P'.Γ i =
        cont_eq_lem_14 (fun j => (P'.c j).map (δ i)) (𝓔 *ᵥ z) + cont_eq_lem_14 P'.c (P'.Γ i *ᵥ 𝓔 *ᵥ z) := fun z => by
      rw [pi_eq_sum_univ' z]
      simp only [core_arithmetic_eq_lem_11254, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, ← sum_sub_distrib, ← sum_add_distrib, ← smul_sub, ← smul_add]
      exact sum_congr rfl fun p _ => congrArg _ (e p)
    have := f (Y *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, core_arithmetic_le_lem_1694, one_mulVec, core_arithmetic_eq_lem_3796, core_arithmetic_eq_lem_3796, mulVec_single_one] at this
    exact congrArg (· * 𝓔) this
  · have e : (𝓔.map (δ j)).map (δ i) = (𝓔.map (δ i)).map (δ j) := Matrix.ext fun _ _ => sum_eq_lem_1086 c i j _
    simp only [IsConvexMeasureEqPred148, matrix_eq_lem_466, ← Matrix.mul_assoc] at e
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_eq_sub_iff_add_eq_add]
    exact e.trans (add_comm _ _)

end PureShimura.MatrixLinearNs2048.P
