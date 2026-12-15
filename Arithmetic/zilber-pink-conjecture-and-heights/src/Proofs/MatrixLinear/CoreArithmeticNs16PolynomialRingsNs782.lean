import Proofs.PolynomialRings.CoreArithmeticNs16PolynomialRingsNs2228

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs826 PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 Matrix Complex Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open ComplexAnalyticNs6.WittSubspaceNs1056 (combinatorics_graph_le_lem_676)

section
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} (H : PolynomialRingsNs2228) {k w r M : ℕ} {θ θ' θ₂ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : IsPolynomialRingsEqPred490 D.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ} {J J₂ f f' : IsMatrixDetPrimeExistsPred2 D}
  {x y : IsPolynomialRingsEqPred490 D.n ℝ} {z z' : ℂ × IsPolynomialRingsEqPred490 D.n ℂ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {d d₂ : CoreArithmeticNs3204 D} {g e : CoreArithmeticNs1920 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : matrixLinearDef_768 D.n}
variable (K k θ θ' ψ J x z ξ) in
def PolynomialRingsNs782 : Prop := ∀ i, idealDerivDef_2 K k (θ' · i) z =ᶠ[𝓝[D.X] x] matrix_det_eq_lem k ψ J (idealDerivDef_2 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def CoreArithmeticNs170 : Prop := ∃ (d : CoreArithmeticNs3204 D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.CombinatoricsGraphNs80 d k θ θ' ∧ PolynomialRingsNs2010 K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ PolynomialRingsNs782 K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : IsPolynomialRingsEqPred490 D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.det_ne_zero_lem_14 (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, matrix_linear_eq_of_mvpoly_poly_lem a, map_sum, ← matrix_linear_eq_of_mvpoly_poly_lem a]; simp [dotProduct, mul_comm]⟩
theorem polynomial_rings_dvd_of_mvpoly_poly_lem {w : IsPolynomialRingsEqPred490 D.n R} (h : ∀ a, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem abs_eq_lem_542 (l : IsPolynomialRingsEqPred490 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : IsPolynomialRingsEqPred490 D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.matrix_linear_eq_lem_12614, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.matrix_eq_lem_1910, polynomial_rings_dvd_of_mvpoly_poly_lem (w := ad D.L R u *ᵥ w) fun v => by rw [L.matrix_eq_lem_1636, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem deriv_sum_eq_zero_lem {V : Submodule ℝ (IsPolynomialRingsEqPred490 r ℝ)} {A : CoreArithmeticNs1920 r ℝ} {x : IsPolynomialRingsEqPred490 r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (MatrixLinearNs1796.derivDef_58 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem sum_iff_lem (A B : CoreArithmeticNs1920 r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_1990 (γ : matrixLinearDef_768 D.n) : IsAbsPropPred2 D γ = (L.artinGaloisDef_1108 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem matrix_linear_eventually_lem_2 {A B : CoreArithmeticNs1920 D.n ℂ} (h : Aᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * B) (u v : IsPolynomialRingsEqPred490 D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem complexAnalyticDef_42 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (v : IsPolynomialRingsEqPred490 D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← sum_iff_lem, MatrixLinearNs1796.cont_measurable_norm_eq_lem matrix_linear_eq_lem_2184, sub_self]
theorem matrix_linear_eq_zero_lem_172 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := MatrixLinearNs1796.IsSumEqPred54 matrix_linear_eq_lem_2184
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [matrix_linear_eq_of_zmod_lem_94]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [abelianHeightsDef_700 K (by rw [ComplexAnalyticNs6.WittSubspaceNs1056.matrix_eq_lem_818, show D.artinGaloisDef_152 D.y₀ *ᵥ u = 0 by rw [PolynomialRingsNs280.artinGaloisDef_152, ← MatrixLinearNs1796.matrix_linear_mem_lem_260 matrix_linear_eq_lem_2184 mvpoly_poly_coeff_le_lem_62, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show tau_2 D u = (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * ad D.L ℂ u).trace from rfl, ← MatrixLinearNs1796.matrix_linear_eq_lem_6418 matrix_linear_eq_lem_2184 mvpoly_poly_coeff_le_lem_62, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.sum_eq_zero_lem_176]
  simp
include H
theorem convexMeasureDef_24 (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (hy : y ∈ D.X) {W : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ)} (a : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ v ∈ W, IsAbsPropPred2 D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : IsPolynomialRingsEqPred490 D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.IsMvpolyPolyCardExistsPred10 D 3 three_pos dvd_rfl
  let S : Submodule ℝ (CoreArithmeticNs1920 D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : matrixLinearDef_666 U ≤ S.comap (L.matrixDef_478 D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.matrix_eq_lem_2154 x)).mpr (Submodule.span_induction (p := fun A _ => submoduleMatrixMatrixDef_2 A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ - 1)).map ofReal = IsAbsPropPred2 D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [submoduleMatrixMatrixDef_2, submoduleDef_162, IsAbsPropPred2, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.matrixDef_478 D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    abs_eq_lem_542 l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (matrixLinearDef_666 U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => deriv_sum_eq_zero_lem (V := matrixLinearDef_666 U) fun t => ?_) (matrix_linear_eq_lem_2184.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.matrix_linear_eq_zero_lem_1314, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.cont_mem_lem_18 _ m)).2 (u.ge m).2
      · erw [← L.matrix_eq_lem_400, mulVec_mulVec, ← (MatrixLinearNs1796.IsSumEqPred54 matrix_linear_eq_lem_2184).ad, ← L.matrix_linear_eq_of_matrix_lem_1158, MatrixLinearNs1796.val matrix_linear_eq_lem_2184 (zero_mem _) (by rw [sub_zero]; exact MatrixLinearNs1796.MatrixLinearNs942.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_2184.2 v).2 Z)]
        rw [L.matrix_eq_lem_400, L.sum_eq_zero_lem_176]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := MatrixLinearNs1796.polyIdealPrimeDef matrix_linear_eq_lem_2184 hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.matrix_eq_lem_1636, p _ (L.matrix_eq_lem_400 (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := polynomial_rings_dvd_of_mvpoly_poly_lem fun a => (matrix_linear_eventually_lem_2 (core_arithmetic_eq_lem_15802 y) w a).trans (p _ (b a))
      simpa [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, add_mulVec, sq, PolynomialRingsNs280.artinGaloisDef_152, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (complexAnalyticDef_42 matrix_linear_eq_lem_2184 v)), ← matrix_linear_eventually_lem_2 (MatrixLinearNs1796.IsSumEqPred54 matrix_linear_eq_lem_2184).matrix_linear_mem_lem_2370, this]
  simp
variable (B : ComplexAnalyticNs18 3 k θ)
include B
theorem matrix_linear_exists_lem_6 (hx : x ∈ D.X) (i : Fin r) : IsMatrixLinearEventuallyPred26 D (θ · i) x := artin_galois_prop_lem_1672 H (B.2.2.1 i).1 hx
theorem mvpoly_poly_val_le_lem (j : K.CombinatoricsGraphNs80 d k θ θ') (l : PolynomialRingsNs2010 K k θ θ' ψ J d.y') (j₂ : K.CombinatoricsGraphNs80 d₂ k θ θ₂) (l₂ : PolynomialRingsNs2010 K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (e : ψ₂ d₂.y' = arithmeticAction γ (ψ d.y')) (p : PolynomialRingsNs782 K k θ θ₂ ψ₂ J₂ d₂.y' z (IsAbsPropPred2 D γ *ᵥ ξ)) : ∃ z', PolynomialRingsNs782 K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have mvpoly_poly_tot_deg_exists_lem_18 := MatrixLinearNs826.K.det_eq_lem_310 H.cn m
  have fγ : ∀ u ∈ D.X, D.detDef_26 (IsAbsPropPred2 D γ) u ^ k ≠ 0 ∧ θ (arithmeticAction γ u) = D.detDef_26 (IsAbsPropPred2 D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 H.cn (combinatorics_graph_le_lem_676 m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (prod_ne_zero_lem_52 d.σ (core_arithmetic_exists_lem_256 (core_arithmetic_eq_lem_320 (core_arithmetic_exists_lem_256 l.matrix_linear_eq_of_matrix_lem_4 (MatrixLinearNs1220.mvpoly_poly_eq_zero_lem_236 H.det_deriv_eq_lem_6 j)))
    (core_arithmetic_exists_lem_256 ⟨_, fγ _ l.convex_measure_mem_lem_12⟩ (core_arithmetic_exists_lem_256 (e ▸ l₂.matrix_linear_eq_of_matrix_lem_4) (s ▸ MatrixLinearNs1220.mvpoly_poly_eq_zero_lem_236 H.det_deriv_eq_lem_6 j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, polynomial_rings_le_lem_1128⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := MatrixLinearNs1220.polynomial_rings_eq_lem_5700 (K := K) H.artinGaloisDef_132 H.det_deriv_eq_lem_6 d o d.ok.1
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -, -, -, u4⟩ := (H.det_deriv_eq_lem_6 D K a).2.2.2.2.2.2.2.1 n (polynomial_rings_not_lem_24.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, matrix_linear_le_lem_1238⟩ := (H.det_deriv_eq_lem_6 D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (wittMvpolyPolyDef_84.trans convexMeasureDef_106).symm)
  have j₃ : K.CombinatoricsGraphNs80 v k θ' θ₂ := fun i => matrix_linear_le_lem_1238 _ _ _ _ (u4 _ _ _ _ ((polynomial_rings_le_lem_1128 _ _ _).1 (j i)) (MatrixLinearNs1220.matrix_linear_eq_lem_4650 H.det_deriv_eq_lem_6 (polynomial_rings_le_lem_1608 k _ (matrix_linear_exists_lem_6 H B (e' ▸ d₂.ok.1) i))
    (fun _ => MatrixLinearNs1220.core_arithmetic_exists_lem_526 H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.det_deriv_eq_lem_6 D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.det_deriv_eq_lem_6 D K v).2.1.2 z
  rw [v2, core_arithmetic_eq_lem_20322, a2, v3] at t q
  have T : Tendsto (matrix_linear_eq_lem_120 D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.artinGaloisDef_132 D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (H.mvpolyPolyIdealDef_138 D K 3 k r θ three_pos dvd_rfl B _ l₂.convex_measure_mem_lem_12).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.sum_ne_zero_of_abs_lem H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (polynomial_rings_mem_lem_498 H (j₃ i))).2, T (l₂.convexMeasureDef_2 H matrix_linear_le_lem_2040), l.convexMeasureDef_2 H (tendsto_eq_lem_388 mvpoly_poly_tot_deg_exists_lem_18 l.convex_measure_mem_lem_12 (e ▸ matrix_linear_le_lem_2040 :))] with y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96 h_eq_hyp_5448 h_step_hyp_39538
  have c : θ' y = (K.lam v ^ k * J₂ (matrix_linear_eq_lem_120 D v.h y) ^ k / D.detDef_26 v.h y ^ k) • θ (ψ₂ (matrix_linear_eq_lem_120 D v.h y)) := funext fun i => (IsWittSubspaceLtPred50 i).trans (by
    simp only [diff_on_diff_eq_lem_22, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12
  have h := (core_arithmetic_le_lem_1694.e.self_of_nhdsWithin core_arithmetic_le_lem_1694.m).2
  have r : ψ₂ (matrix_linear_eq_lem_120 D v.h y) = arithmeticAction γ (ψ y) :=
    polynomial_rings_le_lem_1078 _ h_eq_hyp_5448 _ h_step_hyp_39538 (core_arithmetic_exists_lem_256 (polynomial_rings_eq_lem_4668 (h ▸ smul_ne_zero (pow_ne_zero k core_arithmetic_le_lem_1694.n) n) c) (core_arithmetic_exists_lem_256 (core_arithmetic_eq_lem_320 core_arithmetic_le_lem_1694.matrix_linear_eq_of_matrix_lem_4) ⟨_, fγ _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12⟩))
  rw [r, (fγ _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12).2, h, smul_smul] at c
  have w := ((tendsto_mem_lem_14 (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (MatrixLinearNs826.K.matrix_eq_lem_332 γ) _).symm.trans
    (MatrixLinearNs1220.core_arithmetic_exists_lem_526 H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin core_arithmetic_le_lem_1694.convex_measure_mem_lem_12).symm.trans (polynomial_rings_eq_lem_4318 H mvpoly_poly_tot_deg_exists_lem_18 core_arithmetic_le_lem_1694.convex_measure_mem_lem_12 (matrix_linear_exists_lem_6 H B (mvpoly_poly_tot_deg_exists_lem_18.2 _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12) i))
  rw [← matrix_eq_lem_1990, ← MatrixLinearNs826.K.matrix_eq_lem_332] at w
  rw [h_eventually_hyp_96, matrix_det_eq_lem, smul_left_injective ℂ n c, w]
  simp only [diff_on_diff_eq_lem_22, Pi.smul_apply, smul_eq_mul, h_val_hyp_172, matrix_det_eq_lem, r, CombinatoricsGraphNs1064.idealIdealDef]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ core_arithmetic_le_lem_1694.convex_measure_mem_lem_12).1]
  ring
theorem CoreArithmeticNs170.convexMeasureDef_16 (p : CoreArithmeticNs170 K k θ (ψ d.y') ξ d.σ) (j : K.CombinatoricsGraphNs80 d k θ θ') (l : PolynomialRingsNs2010 K k θ θ' ψ J d.y') : ∃ z, PolynomialRingsNs782 K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  mvpoly_poly_val_le_lem H B j l b c a (one_mem _) (e.trans (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm) (by rwa [show IsAbsPropPred2 D 1 = 1 from L.matrix_eq_lem_1670, one_mulVec])
variable (S : IsArtinGaloisExistsPred446 d.σ θ)
include S
theorem tot_deg_le_lem_164 (hx : x ∈ D.X) : ∃ (c : CoreArithmeticNs3204 D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.CombinatoricsGraphNs80 c k θ θ' ∧ PolynomialRingsNs2010 K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 _ ((H.artinGaloisDef_260 D).1 _ (((H.artinGaloisDef_260 D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.det_deriv_eq_lem_6 D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := IsSumPrimeExistsPred2 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem mvpoly_poly_ideal_mem_lem_2 (hx : x ∈ D.X) (hy : y ∈ D.X) : CoreArithmeticNs170 K k θ x ξ d.σ → CoreArithmeticNs170 K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => CoreArithmeticNs170 K k θ x ξ d.σ → CoreArithmeticNs170 K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := tot_deg_le_lem_164 (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, coreArithmeticDef_2204⟩, -⟩ := H.IsMatrixSumEqPred2 D K _ _ _ B
  obtain ⟨G, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := coreArithmeticDef_2204 _ c.ok.1
  choose G' artin_galois_eq_lem_4184 using fun a b => (H.polynomial_rings_prop_lem_664 D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G artin_galois_eq_lem_10278) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (artinGaloisDef_1574 H (artin_galois_eq_lem_4184 a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => artin_galois_eq_lem_1364 ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.det_deriv_eq_lem_6 D K c).2.2.2.1 _ _ _ (artin_galois_eq_lem_4184 a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := absDef H l.m (((l.sum_ne_zero_of_abs_lem H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (artinGaloisDef_1574 H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, PolynomialRingsNs782 K k θ θ' ψ J x z ξ → PolynomialRingsNs782 K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (matrix_linear_le_lem_2040 y m').2 ((H.it D _).2.2 _ _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 (fun u v => ⟨polynomial_rings_iff_lem_12 H (matrix_linear_le_lem_2040 u v).1 ((o v).2.1 i),
      (o v).1.1.artin_galois_prop_lem_1672 (polynomial_rings_iff_lem_12 H (o v).1.1.convex_measure_mem_lem_12 (matrix_linear_exists_lem_6 H B (o v).1.1.convex_measure_mem_lem_12 i))⟩) x m (p i))
  filter_upwards [l.val_lt_lem_294 (l.inj (matrix_linear_exists_lem_6 H B hx) ((core_arithmetic_ne_zero_lem_536 H three_pos dvd_rfl B c.ok.1).val_lt_lem_128 H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((artin_galois_prop_lem_2418 l.m 1).eventually (matrix_linear_le_lem_2040 _ core_arithmetic_le_lem_1400).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.convex_measure_mem_lem_12).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G artin_galois_eq_lem_10278) j artin_galois_eq_lem_4184 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (core_arithmetic_eq_lem_320 (core_arithmetic_exists_lem_256 p (o m).1.1.matrix_linear_eq_of_matrix_lem_4))
  exact ⟨fun q => (q.convexMeasureDef_16 H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ core_arithmetic_le_lem_1400 _ m z q⟩,
    fun q => (CoreArithmeticNs170.convexMeasureDef_16 H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ core_arithmetic_le_lem_1400 z q⟩⟩
theorem all (matrix_linear_eq_lem_2184 : IsSubmoduleEqZeroPred6 D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, CoreArithmeticNs170 K k θ x (D.pm y *ᵥ v) d.σ) (j : K.CombinatoricsGraphNs80 d k θ θ')
    (l : PolynomialRingsNs2010 K k θ θ' ψ J d.y') (ξ : IsPolynomialRingsEqPred490 D.n ℂ) : ∃ z, PolynomialRingsNs782 K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, PolynomialRingsNs782 K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [matrix_det_eq_lem, idealDerivDef_2, val_iff_lem_160, matrix_linear_eq_zero_lem_172 matrix_linear_eq_lem_2184 u, map_zero, mul_zero]⟩
  refine convexMeasureDef_24 H matrix_linear_eq_lem_2184 hy (W := .ofLinearComb {ξ | ∃ z, PolynomialRingsNs782 K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (mvpoly_poly_ideal_mem_lem_2 H B S hx l.convex_measure_mem_lem_12 (h v)).convexMeasureDef_16 H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (polynomial_rings_mem_lem_340 (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (polynomial_rings_mem_lem_340 H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, matrix_det_eq_lem, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [matrix_det_eq_lem, idealDerivDef_2, val_iff_lem_160, show ∀ p, K.V 0 p = 0 from matrix_linear_eq_zero_lem_172 matrix_linear_eq_lem_2184 (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := mvpoly_poly_ideal_mem_lem_2 H B S l.convex_measure_mem_lem_12 (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 (inv_mem m)) l.convex_measure_mem_lem_12) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact mvpoly_poly_val_le_lem H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show IsAbsPropPred2 D _ * IsAbsPropPred2 D _ = 1 from (L.matrix_linear_eq_lem_8980 γ).2, one_mulVec])
end

end PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs16
