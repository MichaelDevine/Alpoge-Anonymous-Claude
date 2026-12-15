import Proofs.MatrixLinear.MatrixLinearNs826MatrixDetPrime
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.MatrixLinearNs1796
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {e : CoreArithmeticNs1920 D.n ℝ} {u v : IsPolynomialRingsEqPred490 D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem mvpoly_poly_tot_deg_le_lem_236 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem derivDef_58 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) (x : IsPolynomialRingsEqPred490 n ℝ) (l : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := mvpoly_poly_tot_deg_le_lem_236 A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev mvpolyPolySumDef : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def MatrixLinearNs942 (v : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem matrix_linear_mem_lem_1022 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem core_arithmetic_prop_of_tendsto_lem_2 {g g' : CoreArithmeticNs1920 D.n ℝ} (a : MatrixLinearNs2814 D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (core_arithmetic_eq_lem_15176 : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (matrix_linear_iff_lem_1008 k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.matrix_linear_nonempty_lem_12 i (matrix_linear_mem_lem_2604 m)) ⟨v, core_arithmetic_eq_lem_15176, rfl⟩)
theorem mvpolyPolyIdealDef_2 (Z : IsPolynomialRingsEqPred490 D.n ℝ) (h : v ∈ mvpolyPolySumDef D) : ad D.L ℝ Z *ᵥ v ∈ mvpolyPolySumDef D :=
  (Submodule.span_le (p := (mvpolyPolySumDef D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (mvpolyPolySumDef D) _).1 fun l hl => (derivDef_58 _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← matrix_linear_eq_zero_lem_1314]; exact cont_mem_lem_18 _ hy))))) h
theorem matrix_linear_eq_zero_lem_24 (Z : IsPolynomialRingsEqPred490 D.n ℝ) (h : v ∈ mvpolyPolySumDef D) : ad D.L ℝ v *ᵥ Z ∈ mvpolyPolySumDef D := by rw [matrix_eq_lem_1910]; exact neg_mem (mvpolyPolyIdealDef_2 Z h)
theorem MatrixLinearNs942.mvpolyPolySumDef (h : MatrixLinearNs942 D v) (hu : u ∈ mvpolyPolySumDef D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [matrix_eq_lem_1910, h y hy, neg_zero]) hu
theorem MatrixLinearNs942.matrix_linear_le_of_matrix_lem_2 (h : MatrixLinearNs942 D v) (Z : IsPolynomialRingsEqPred490 D.n ℝ) : MatrixLinearNs942 D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [matrix_linear_eq_lem_128, h y hy, mulVec_zero, add_zero, matrix_eq_lem_1910, h.mvpolyPolySumDef (matrix_linear_eq_zero_lem_24 Z (Submodule.subset_span hy)), neg_zero]
theorem MatrixLinearNs942.mvpoly_poly_eq_lem_20 (h : MatrixLinearNs942 D v) (k : v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((matrix_linear_eq_lem_5762 D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ matrix_linear_mem_lem_1022,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem norm_exists_of_closed_lem (h : MatrixLinearNs942 D v) (k : v ∈ mvpolyPolySumDef D) : v = 0 := h.mvpoly_poly_eq_lem_20 (by
  rw [matrix_linear_eq_lem_12614, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.mvpolyPolySumDef (matrix_linear_eq_zero_lem_24 z k), zero_mulVec]), trace_zero])
theorem ex (D : PolynomialRingsNs280) : ∃ e, IsSubmoduleEqZeroPred6 D e := by
  have o : ∀ w ∈ (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).orthogonal (mvpolyPolySumDef D), MatrixLinearNs942 D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← matrix_eq_lem_1636, ← toBilin'_apply']
      exact h _ (matrix_linear_eq_zero_lem_24 z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)) (W := mvpolyPolySumDef D) fun a b h => by
    rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => norm_exists_of_closed_lem (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (mvpolyPolySumDef D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : CoreArithmeticNs1920 D.n R}
variable (D) in
def LinearRecurrenceNs142 (T : CoreArithmeticNs1920 D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem LinearRecurrenceNs142.ad (b : LinearRecurrenceNs142 D T) (x : IsPolynomialRingsEqPred490 D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [matrix_eq_lem_1910, mulVec_mulVec, b, ← mulVec_mulVec, matrix_eq_lem_1910 z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem LinearRecurrenceNs142.matrix_linear_mem_lem_14 (a : LinearRecurrenceNs142 D S) (b : LinearRecurrenceNs142 D T) : S * T = T * S := mulVec_injective (funext fun x => matrix_inj_exists_lem D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem LinearRecurrenceNs142.matrix_linear_mem_lem_2370 (b : LinearRecurrenceNs142 D T) : Tᵀ * matrix_linear_mem_lem_2370 D.L R = matrix_linear_mem_lem_2370 D.L R * T := mvpoly_poly_coeff_eq_lem_76 fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, b.ad, b.ad, ← mul_assoc, b]
theorem LinearRecurrenceNs142.map (b : LinearRecurrenceNs142 D T) {R' : Type} [Field R'] (φ : R →+* R') : LinearRecurrenceNs142 D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (PureShimura.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [PureShimura.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [PureShimura.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem matrix_linear_dvd_lem_14 {n : ℕ} {Q m m' : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := matrix_exists_lem_154 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : IsSubmoduleEqZeroPred6 D e)
include h
theorem val (a : u ∈ mvpolyPolySumDef D) (b : MatrixLinearNs942 D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (norm_exists_of_closed_lem (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem matrix_linear_mem_lem_14 {T : CoreArithmeticNs1920 D.n ℝ} (a : ∀ u ∈ mvpolyPolySumDef D, T *ᵥ u ∈ mvpolyPolySumDef D) (b : ∀ v, MatrixLinearNs942 D v → MatrixLinearNs942 D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem combinatoricsGraphDef_12 : LinearRecurrenceNs142 D e := fun Z => matrix_linear_mem_lem_14 h (fun _ => mvpolyPolyIdealDef_2 Z) fun _ k => k.matrix_linear_le_of_matrix_lem_2 Z
theorem cont_measurable_norm_eq_lem : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem mvpoly_poly_exists_of_ideal_prime_lem (h_step_hyp_13108 : IsMvpolyPolyExistsPred150) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) norm_sum_eq_lem_28 (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (h_step_hyp_13108 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, cont_measurable_norm_eq_lem h]
  have c := ((combinatoricsGraphDef_12 h).map (σ.toRingHom.comp ofRealHom)).matrix_linear_mem_lem_14 ((combinatoricsGraphDef_12 h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem mvpoly_poly_tot_deg_exists_lem_18 {g : CoreArithmeticNs1920 D.n ℝ} (a : CombinatoricsGraphNs1064.CoreArithmeticNs1730 D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine matrix_linear_mem_lem_14 h (fun u k => (Submodule.span_le (p := (mvpolyPolySumDef D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (core_arithmetic_prop_of_tendsto_lem_2 (MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem matrix_linear_eq_zero_lem_1696 {U : MatrixLinearNs1520 D.n} (t : D.CoreArithmeticNs236 U D.y₀) {x : IsPolynomialRingsEqPred490 D.n ℚ} (m : x ∈ U) (z : e *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0) : x = 0 := by
  have k : ∀ c, matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 c = matrix_linear_prop_of_prime_lem_26 (matrix_linear_mem_lem_2370 D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, mulVec, dotProduct]
  have artinGaloisDef_132 : MatrixLinearNs942 D (matrix_linear_prop_of_prime_lem_26 x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (matrix_linear_prop_of_prime_lem_26 x)).2 y hy
  let V : MatrixLinearNs1520 D.n :=
    { carrier := {a | ∀ c, MatrixLinearNs942 D (matrix_linear_prop_of_prime_lem_26 c) → a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [matrix_eq_lem_1636, q _ (by rw [← matrix_linear_eq_lem_6016]; exact p.matrix_linear_le_of_matrix_lem_2 _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine matrix_linear_iff_lem_1258.2 fun φ c p => ?_
    have := congrArg φ (matrix_eq_lem_1636 (L := D.L) D.y₀ w (matrix_linear_prop_of_prime_lem_26 c))
    rw [p _ matrix_linear_mem_lem_1022, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [matrix_linear_prop_of_prime_lem_26, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x artinGaloisDef_132
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (artinGaloisDef_132.mvpoly_poly_eq_lem_20 (by
    rw [k]; simpa [matrix_linear_prop_of_prime_lem_26, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem polynomial_rings_dvd_of_mvpoly_poly_lem {a : CoreArithmeticNs1920 D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * matrixMatrixDef_250 D.L D.y₀ = matrixMatrixDef_250 D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (matrixDef_210 D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrixDef_478 D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_24 _ (Submodule.subset_span matrix_linear_mem_lem_1022)))
      · rw [matrixMatrixDef_250, neg_mul_neg, mul_assoc, matrix_linear_eq_lem_8440 D.mem.1, coeff_abs_eq_zero_lem D.mem, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine matrix_linear_dvd_lem_14 (m' := b * e) (matrix_linear_eq_lem_5762 D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, matrixMatrixDef_250, mul_neg, ← mul_assoc eᵀ, (combinatoricsGraphDef_12 h).matrix_linear_mem_lem_2370, neg_mul, mul_assoc,
      mul_assoc, matrixDef_210, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (combinatoricsGraphDef_12 h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, cont_measurable_norm_eq_lem h, t b p]
omit h
theorem tensor_liouville_eq_lem (h_step_hyp_13108 : IsMvpolyPolyExistsPred150) : MatrixLinearNs1772 := fun D => (ex D).imp fun _ h =>
  ⟨h, mvpoly_poly_exists_of_ideal_prime_lem h h_step_hyp_13108, fun _ => mvpoly_poly_tot_deg_exists_lem_18 h, fun _ t _ => ⟨fun _ => matrix_linear_eq_zero_lem_1696 h t, fun _ => polynomial_rings_dvd_of_mvpoly_poly_lem h⟩⟩

end PureShimura.MatrixLinearNs826.MatrixLinearNs1796
