import Proofs.CoreArithmetic.MatrixLinearNs2048PolynomialRingsNs2228
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
namespace PureShimura.MatrixLinearNs2048.CoreArithmeticNs3060
open Matrix Filter Topology Complex CoreArithmeticNs830
open MatrixLinearNs826 (CoreArithmeticNs812 IsMatrixLinearEventuallyPred26 diff_on_diff_eq_lem_22)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open CombinatoricsGraphNs1064.P (core_arithmetic_mem_lem_1202)
variable {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (h : PolynomialRingsNs2228) {g : CoreArithmeticNs1920 D.n ℝ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem det_eq_lem_268 (a : CoreArithmeticNs1730 D g) : N.MatrixLinearNs34 D (g.map ofReal) := ⟨ofRealHom.map_det g ▸ a.1.1.map ofRealHom, fun y => by
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sum_mem_lem_2116, L.sum_mem_lem_2116, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg ofRealHom.mapMatrix (a.1.2 (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [mulVec_smul, L.matrix_linear_eq_zero_lem_1314, L.matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from
    funext fun k => by by_cases c : k = i <;> simp [mvpoly_poly_eq_lem_10, c], ← L.matrix_linear_eq_of_matrix_lem_1158, L.matrix_eq_lem_400, L.matrix_eq_lem_400]
  exact congrArg _ this⟩
section
include K h
theorem core_arithmetic_mem_lem_1166 (a : CoreArithmeticNs1730 D g) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (hy : y ∈ D.X) : diff_on_diff_eq_lem_22 D (g.map ofReal) 0 f y = f (g *ᵥ y) := by
  rw [diff_on_diff_eq_lem_22, pow_zero, div_one, (h.artinGaloisDef_132 D K _ (det_eq_lem_268 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).1]
theorem artinGaloisDef_132 (a : CoreArithmeticNs1730 D g) (m : f ∈ D.IsNormAbsExistsPred8) (hy : y ∈ D.X) : IsMatrixLinearEventuallyPred26 D (diff_on_diff_eq_lem_22 D (g.map ofReal) 0 f) y ∧
    ∀ x, K.IsHasSumEqPred 0 x (diff_on_diff_eq_lem_22 D (g.map ofReal) 0 f) y = diff_on_diff_eq_lem_22 D (g.map ofReal) 0 (K.IsHasSumEqPred 0 (g.map ofReal *ᵥ x) f) y :=
  (h.artinGaloisDef_132 D K _ (det_eq_lem_268 a) y hy _ (((h.cn D).2.1 g a).2 y hy)).2.2.2 0 f (artin_galois_prop_lem_1672 h m (a.2 y hy))
theorem core_arithmetic_mem_lem_1222 (a : CoreArithmeticNs1730 D g) (m : f ∈ D.IsNormAbsExistsPred8) : diff_on_diff_eq_lem_22 D (g.map ofReal) 0 f ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨C, k, b⟩ := m.2
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨(h.it D _).1.2 fun y hy => (artinGaloisDef_132 K h a m hy).1, |C| * (1 + A) ^ k, k, fun y hy => ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [core_arithmetic_mem_lem_1166 K h a f hy, mul_assoc, ← mul_pow]
  exact (b _ (a.2 _ hy)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k)
    (by positivity) (abs_nonneg C))
theorem core_arithmetic_eq_lem_3174 (a : CoreArithmeticNs1730 D g) (F : R D) (p : D.X) : diff_on_diff_eq_lem_22 D (g.map ofReal) 0 (lift F) p.1 = F.1 ⟨_, a.2 _ p.2⟩ :=
  (core_arithmetic_mem_lem_1166 K h a _ p.2).trans (combinatorics_graph_iff_lem_4 F ⟨_, a.2 _ p.2⟩)
end
def matrix_det_eq_lem (a : CoreArithmeticNs1730 D g) : R D →ₐ[ℂ] R D where
  toFun F := ⟨fun p => F.1 ⟨_, a.2 _ p.2⟩, (artin_galois_iff_lem_136 D).2 ⟨_, core_arithmetic_mem_lem_1222 K h a (ideal_submodule_le_lem F), funext (core_arithmetic_eq_lem_3174 K h a F)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def combinatorics_graph_eq_lem_5482 (a : CoreArithmeticNs1730 D g) : R D ≃ₐ[ℂ] R D := .ofAlgHom (matrix_det_eq_lem K h a) (matrix_det_eq_lem K h ((h.cn D).2.1 g a).1)
  (AlgHom.ext fun F => matrix_linear_eq_lem_12806 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [nonsing_inv_mul _ a.1.1, one_mulVec]))))
  (AlgHom.ext fun F => matrix_linear_eq_lem_12806 fun p => congrArg F.1 (Subtype.ext ((mulVec_mulVec _ _ _).trans (by
    rw [mul_nonsing_inv _ a.1.1, one_mulVec]))))
theorem core_arithmetic_eq_lem_19250 (a : CoreArithmeticNs1730 D g) (x : IsPolynomialRingsEqPred490 D.n ℂ) (F : R D) : core_arithmetic_lt_lem_528 K h x (combinatorics_graph_eq_lem_5482 K h a F) = combinatorics_graph_eq_lem_5482 K h a (core_arithmetic_lt_lem_528 K h (g.map ofReal *ᵥ x) F) :=
  matrix_linear_eq_lem_12806 fun p => (deriv_eq_lem_750 h x _ (core_arithmetic_mem_lem_1222 K h a (ideal_submodule_le_lem F)) (core_arithmetic_eq_lem_3174 K h a F) p).trans ((deriv_eq_of_diff_lem_42 (core_arithmetic_mem_lem_1222 K h a (ideal_submodule_le_lem F)) x p.2).symm.trans
    (((artinGaloisDef_132 K h a (ideal_submodule_le_lem F) p.2).2 x).trans (core_arithmetic_mem_lem_1166 K h a _ p.2)))
include h in
theorem core_arithmetic_eq_lem_10844 (w : Fin K.N → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : W K (K.B *ᵥ w) y = w := congrArg Prod.snd (((h.val_le_lem_110 D K).2.1 (1, K.cd y)).2 w)
def zmodDef_102 {A : Type} [CommRing A] [Algebra ℂ A] (x : IsPolynomialRingsEqPred490 D.n ℂ) (v : Fin K.N → A) : Fin K.N → A :=
  K.A.map (algebraMap ℂ A) *ᵥ ((1 - ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) +
    algebraMap ℂ A 2⁻¹ • ad D.L A (K.B.map (algebraMap ℂ A) *ᵥ v) ^ 2) *ᵥ (algebraMap ℂ A ∘ x))
theorem core_arithmetic_eq_lem_8248 {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (x : IsPolynomialRingsEqPred490 D.n ℂ) (v : Fin K.N → A) (q) :
    φ (zmodDef_102 K x v q) = zmodDef_102 K x (φ ∘ v) q := by
  simp only [zmodDef_102, ad, mulVec, dotProduct, pow_two, mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    map_apply, one_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, map_add, map_sub, AlgHom.commutes, map_intCast,
    apply_ite φ, map_one, map_zero]
variable [IsDomain (R D)]
theorem core_arithmetic_eq_lem_21434 (x : IsPolynomialRingsEqPred490 D.n ℂ) (q : Fin K.N) (p : D.X) : (core_arithmetic_lt_lem_528 K h x (coreArithmeticDef_2690 K q)).1 p = W K x p.1 q := by
  have e : IsMatrixLinearExistsPred212 K (fun y => K.cd y q) =ᶠ[𝓝 (K.cd p.1)] fun u => u q :=
    mem_of_superset (K.op.1.mem_nhds (core_arithmetic_mem_lem_566 p.2)) fun u hu => congrFun (K.bij.1 u hu).2 q
  exact (deriv_eq_lem_750 h x _ (core_arithmetic_mem_lem_526 K q) (fun _ => rfl) p).trans (by rw [e.fderiv_eq, (hasFDerivAt_apply q _).fderiv]; rfl)
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {u v : M D → M D} (π : M D →+* M D) (hu : ∀ a b, u (a * b) = π a * u b + π b * u a)
    (core_arithmetic_eq_lem_15176 : ∀ a b, v (a * b) = π a * v b + π b * v a) (e : ∀ F, u (ι F) = v (ι F)) (a : M D) : u a = v a := by
  obtain ⟨F, G, n, w⟩ := core_arithmetic_ne_zero_lem_260 a
  have p := hu a (ι G)
  have q := core_arithmetic_eq_lem_15176 a (ι G)
  rw [w] at p q
  rw [e, e, q] at p
  exact mul_left_cancel₀ ((map_ne_zero π).2 (core_arithmetic_ne_zero_lem_582 n)) (add_left_cancel p).symm
theorem pull (a : CoreArithmeticNs1730 D g) : ∃ π : M D ≃ₐ[ℂ] M D, ∀ b, (∀ x, polynomialRingsDef_44 K h x (π b) = π (polynomialRingsDef_44 K h (g.map ofReal *ᵥ x) b)) ∧
    ∀ y ∈ D.X, (π b ∈ CoreArithmeticNs16 D y ↔ b ∈ CoreArithmeticNs16 D (g *ᵥ y)) ∧ (π b ∈ CoreArithmeticNs16 D y → val y (π b) = val (g *ᵥ y) b) := by
  obtain ⟨π, e⟩ : ∃ π : M D ≃ₐ[ℂ] M D, ∀ F, π (ι F) = ι (combinatorics_graph_eq_lem_5482 K h a F) :=
    ⟨IsFractionRing.algEquivOfAlgEquiv (combinatorics_graph_eq_lem_5482 K h a), IsFractionRing.algEquivOfAlgEquiv_algebraMap _⟩
  refine ⟨π, fun b => ⟨fun x => matrix_linear_eq_of_mvpoly_poly_lem_8 (u := fun b => polynomialRingsDef_44 K h x (π b)) (v := fun b => π (polynomialRingsDef_44 K h _ b)) (π : M D →+* M D)
    (fun a b => by rw [map_mul, Derivation.leibniz]; rfl) (fun a b => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; rfl)
    (fun F => by rw [e, core_arithmetic_mem_lem_954, core_arithmetic_mem_lem_954, e, core_arithmetic_eq_lem_19250]) b, fun y hy => ?_⟩⟩
  have r : ∀ F G, CoreArithmeticNs42 y (π b) (combinatorics_graph_eq_lem_5482 K h a F) (combinatorics_graph_eq_lem_5482 K h a G) ↔ CoreArithmeticNs42 (g *ᵥ y) b F G := fun F G =>
    ⟨fun ⟨_, n, w⟩ => ⟨a.2 y hy, n, π.injective (by rw [map_mul, e, e, w])⟩, fun ⟨_, n, w⟩ => ⟨hy, n, by rw [← e, ← e, ← map_mul, w]⟩⟩
  have r' : π b ∈ CoreArithmeticNs16 D y → ∃ F G, CoreArithmeticNs42 (g *ᵥ y) b F G := fun m => by
    obtain ⟨F, G, w⟩ := m hy
    obtain ⟨F, rfl⟩ := (combinatorics_graph_eq_lem_5482 K h a).surjective F
    obtain ⟨G, rfl⟩ := (combinatorics_graph_eq_lem_5482 K h a).surjective G
    exact ⟨F, G, (r F G).1 w⟩
  exact ⟨⟨fun m _ => r' m, fun m => let ⟨F, G, w⟩ := m (a.2 y hy); core_arithmetic_iff_lem_306 ((r F G).2 w)⟩,
    fun m => let ⟨F, G, w⟩ := r' m; (matrix_linear_eq_lem_226 ((r F G).2 w)).trans (matrix_linear_eq_lem_226 w).symm⟩
include K h in
theorem matrixLinearDef_1116 (N k : ℕ) (MatrixLinearNs996 : 0 < N) (MatrixLinearNs1366 : 3 ∣ N) (linear_recurrence_eq_lem_476 : 0 < k) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) (a : M D) (m : a ∈ CoreArithmeticNs16 D y)
    (i : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, ∀ x ∈ D.X, a ∈ CoreArithmeticNs16 D x → a ∈ CoreArithmeticNs16 D (arithmeticAction γ x) → val (arithmeticAction γ x) a = val x a) : ∃ j f g, D.ArtinGaloisNs1316 N (k * j) f ∧
      D.ArtinGaloisNs1316 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ CoreArithmeticNs16 D x → val x a * g x = f x := by
  obtain ⟨F, G, r⟩ := m hy
  have MatrixLinearNs1222 := polynomial_rings_exists_of_mvpoly_poly_lem_62 r.2.1
  have inv : ∀ (γ : D.core_arithmetic_eq_of_matrix_lem_476 N) x (hx : x ∈ D.X), lift F (arithmeticAction γ.1 x) * G.1 ⟨x, hx⟩ = F.1 ⟨x, hx⟩ * lift G (arithmeticAction γ.1 x) := fun γ x hx => by
    have c := (h.cn D).2.2.1 γ.1 (((L.card_abs_eq_lem_4 D N).1 _).1 γ.2).1
    have := mul_right_cancel₀ (mul_ne_zero MatrixLinearNs1222 ((map_ne_zero_iff _ (combinatorics_graph_eq_lem_5482 K h c).injective).2 MatrixLinearNs1222)) (a := combinatorics_graph_eq_lem_5482 K h c F * G)
      (c := F * combinatorics_graph_eq_lem_5482 K h c G) (matrix_linear_eq_lem_12806 fun p => by
        show F.1 ⟨_, c.2 _ p.2⟩ * G.1 p * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩) = F.1 p * G.1 ⟨_, c.2 _ p.2⟩ * (G.1 p * G.1 ⟨_, c.2 _ p.2⟩)
        by_cases z : G.1 p * G.1 ⟨_, c.2 _ p.2⟩ = 0
        · rw [z, mul_zero, mul_zero]
        have r₁ : CoreArithmeticNs42 p.1 a F G := ⟨p.2, left_ne_zero_of_mul z, r.2.2⟩
        have r₂ : CoreArithmeticNs42 (arithmeticAction γ.1 p.1) a F G := ⟨c.2 _ p.2, right_ne_zero_of_mul z, r.2.2⟩
        exact congrArg (· * _) ((div_eq_div_iff r₂.2.1 r₁.2.1).1 ((matrix_linear_eq_lem_226 r₂).symm.trans
          ((i γ.1 γ.2 _ p.2 (core_arithmetic_iff_lem_306 r₁) (core_arithmetic_iff_lem_306 r₂)).trans (matrix_linear_eq_lem_226 r₁)))))
    rw [combinatorics_graph_iff_lem_4 F ⟨arithmeticAction γ.1 x, c.2 _ hx⟩, combinatorics_graph_iff_lem_4 G ⟨arithmeticAction γ.1 x, c.2 _ hx⟩]
    exact congrArg (·.1 ⟨x, hx⟩) this
  obtain ⟨u, U, hU, -, mvpolyPolyIdealDef_138⟩ := h.mvpolyPolyIdealDef_138 D N MatrixLinearNs996 MatrixLinearNs1366 y hy
  obtain ⟨E, e, -⟩ := mvpolyPolyIdealDef_138 _ (ideal_submodule_le_lem F)
  obtain ⟨E', e', t, -⟩ := mvpolyPolyIdealDef_138 _ (ideal_submodule_le_lem G)
  obtain ⟨j, ⟨p, -, s⟩, ⟨p', -, s'⟩, n⟩ := ((tendsto_id.const_mul_atTop' linear_recurrence_eq_lem_476).eventually (e.and (e'.and
    ((t.tendsto_at (mem_of_mem_nhdsWithin hy hU)).eventually_ne ((combinatorics_graph_iff_lem_4 G ⟨y, hy⟩).trans_ne r.2.1))))).exists
  refine ⟨j, _, _, p, p', left_ne_zero_of_mul n, fun x hx m => ?_⟩
  have c : mk _ p.1 * G = F * mk _ p'.1 := matrix_linear_eq_lem_12806 fun q => ((s q.1 q.2).mul_right (G.1 q)).unique ((congrArg (HasSum · _)
    (funext fun γ => (div_mul_eq_mul_div _ _ _).trans ((congrArg (· / _) (inv γ q.1 q.2)).trans (mul_div_assoc _ _ _)))).mpr
      ((s' q.1 q.2).mul_left (F.1 q)))
  obtain ⟨F', G', r'⟩ := m hx
  have := congrArg (witt_subspace_eq_of_mvpoly_poly_lem_484 D ⟨x, hx⟩) (tensorLiouvilleDef_8 r'.2.2 (F' := mk _ p.1) (G' := mk _ p'.1) (mul_right_cancel₀ (core_arithmetic_ne_zero_lem_582 MatrixLinearNs1222) (by
    rw [mul_right_comm, r.2.2, ← map_mul, ← map_mul, c])))
  rw [matrix_linear_eq_lem_226 r', div_mul_eq_mul_div, div_eq_iff r'.2.1]
  exact this
theorem deriv_sum_eq_of_coeff_lem {a : M D} {F G : R D} (r : CoreArithmeticNs42 y a F G) (w : Fin K.N → ℂ) :
    fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (polynomialRingsDef_44 K h (K.B *ᵥ w) a) := by
  have polynomial_rings_eq_lem_3844 := diff_prop_lem_14 (K := K) (ideal_submodule_le_lem F) r.1
  have derivSumDef_2 := diff_prop_lem_14 (K := K) (ideal_submodule_le_lem G) r.1
  have e : ∀ F : R D, IsMatrixLinearExistsPred212 K (lift F) (K.cd y) = F.1 ⟨y, r.1⟩ := fun F => (diff_mem_lem_2 r.1).trans (combinatorics_graph_iff_lem_4 F ⟨y, r.1⟩)
  have n := (e G).trans_ne r.2.1
  have : (fun u => val (K.pt u) a) =ᶠ[𝓝 (K.cd y)] IsMatrixLinearExistsPred212 K (lift F) * (·⁻¹) ∘ IsMatrixLinearExistsPred212 K (lift G) := by
    filter_upwards [derivSumDef_2.continuousAt.eventually_ne n, K.op.1.mem_nhds (core_arithmetic_mem_lem_566 r.1)] with u z hu
    have l := fun F : R D => combinatorics_graph_iff_lem_4 F ⟨_, (K.bij.1 u hu).1⟩
    exact (matrix_linear_eq_lem_226 ⟨(K.bij.1 u hu).1, (l G).symm.trans_ne z, r.2.2⟩).trans (congrArg₂ (· / ·) (l F).symm (l G).symm)
  rw [this.fderiv_eq, (polynomial_rings_eq_lem_3844.hasFDerivAt.mul ((hasDerivAt_inv n).comp_hasFDerivAt _ derivSumDef_2.hasFDerivAt)).fderiv, matrix_linear_eq_lem_226 (core_arithmetic_prop_lem_3656 h _ r)]
  simp only [map_sub, map_mul, core_arithmetic_eq_lem_11534, deriv_eq_lem_114, core_arithmetic_eq_lem_10844 K h, ← e F, ← e G, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring
theorem complex_analytic_eq_lem_4 (x : IsPolynomialRingsEqPred490 D.n ℂ) (a : M D) : polynomialRingsDef_44 K h x a = ∑ q, polynomialRingsDef_44 K h x (ι (coreArithmeticDef_2690 K q)) * polynomialRingsDef_44 K h (K.Bᵀ q) a :=
  matrix_linear_eq_of_mvpoly_poly_lem_8 (u := polynomialRingsDef_44 K h x) (v := fun a => ∑ q, polynomialRingsDef_44 K h x (ι (coreArithmeticDef_2690 K q)) * polynomialRingsDef_44 K h (K.Bᵀ q) a) (.id _)
    (fun a b => by rw [Derivation.leibniz]; rfl) (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) (fun F => by
    simp only [core_arithmetic_mem_lem_954, ← map_mul, ← map_sum]
    refine congrArg _ (matrix_linear_eq_lem_12806 fun p => ?_)
    rw [← core_arithmetic_eq_lem_11534 p (∑ _, _), map_sum, deriv_eq_lem_114, pi_eq_sum_univ' (W K x p.1), map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, core_arithmetic_eq_lem_11534, core_arithmetic_eq_lem_11534, core_arithmetic_eq_lem_21434, deriv_eq_lem_114, show K.Bᵀ q = K.B *ᵥ Pi.single q 1 from (mulVec_single_one _ q).symm, core_arithmetic_eq_lem_10844 K h,
      map_smul, smul_eq_mul]) a
theorem convexMeasureDef_152 (x : IsPolynomialRingsEqPred490 D.n ℂ) (q : Fin K.N) : polynomialRingsDef_44 K h x (ι (coreArithmeticDef_2690 K q)) = zmodDef_102 K x (fun q => ι (coreArithmeticDef_2690 K q)) q := by
  rw [core_arithmetic_mem_lem_954, show core_arithmetic_lt_lem_528 K h x (coreArithmeticDef_2690 K q) = zmodDef_102 K x (coreArithmeticDef_2690 K) q from matrix_linear_eq_lem_12806 fun p => (core_arithmetic_eq_lem_21434 K h x q p).trans (Eq.trans (by
    rw [W, PolynomialRingsNs280.e2, L.matrix_linear_eq_lem_11984, neg_sq, ← sub_eq_add_neg]; rfl) (core_arithmetic_eq_lem_8248 K (witt_subspace_eq_of_mvpoly_poly_lem_484 D p) x (coreArithmeticDef_2690 K) q).symm)]
  exact core_arithmetic_eq_lem_8248 K (IsScalarTower.toAlgHom ℂ (R D) (M D)) x (coreArithmeticDef_2690 K) q
omit [IsDomain (R D)]
theorem core_arithmetic_eq_lem_17164 (it : MatrixLinearNs826.IsDiffAnalyticSubmoduleNeZeroPred) (val_le_lem_110 : MatrixLinearNs826.IsLogHeightSeparableExistsPred) (artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (mvpolyPolyIdealDef_138 : CombinatoricsGraphNs1064.MatrixLinearNs1270) : MatrixLinearNs2048.CoreArithmeticNs830 := fun D K =>
  have h : PolynomialRingsNs2228 := ⟨it, val_le_lem_110, artinGaloisDef_132, cn, mvpolyPolyIdealDef_138⟩
  have : IsDomain (R D) := CoreArithmeticNs830.matrix_linear_prop_of_mvpoly_poly_lem_2 h
  ⟨{ M := M D, O := CoreArithmeticNs16 D, val := val, ξ := polynomialRingsDef_44 K h, v := fun q => ι (coreArithmeticDef_2690 K q), matrix_linear_le_of_matrix_lem_2 := core_arithmetic_eq_lem_3546 h, ch := complex_analytic_eq_lem_4 K h
     convexMeasureDef_152 := fun x => funext fun q => (convexMeasureDef_152 K h x q).trans (by rw [zmodDef_102, map_inv₀, map_ofNat])
     hom := fun y hy => ⟨⟨ε hy, fun _ => rfl⟩, core_arithmetic_exists_lem_944 hy, core_arithmetic_exists_lem_866 hy, fun a m => let ⟨_, _, r⟩ := m hy
       ⟨core_arithmetic_eq_of_det_lem_16 r, fun x => core_arithmetic_iff_lem_306 (core_arithmetic_prop_lem_3656 h x r), (polynomial_rings_eq_of_mvpoly_poly_lem_1266 K r).mono fun _ ⟨_, e, _⟩ => core_arithmetic_iff_lem_306 e, core_arithmetic_eq_lem_406 h K r, abs_eq_zero_lem h K r, deriv_sum_eq_of_coeff_lem K h r⟩⟩
     pull := fun _ => pull K h, mvpoly_poly_ne_zero_lem_320 := fun f a g b => core_arithmetic_ne_zero_lem_812 f g a b, matrixLinearDef_1116 := matrixLinearDef_1116 K h }⟩
end PureShimura.MatrixLinearNs2048.CoreArithmeticNs3060
