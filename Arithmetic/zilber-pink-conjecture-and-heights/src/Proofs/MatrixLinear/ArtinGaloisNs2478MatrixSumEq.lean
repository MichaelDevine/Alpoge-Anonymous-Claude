import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm
import Proofs.ArtinGalois.ArtinGaloisNs2478ArtinGaloisEq
import Proofs.MatrixLinear.LMatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs1062ContEq314

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.MatrixLinearNs826.ArtinGaloisNs2478
open Matrix Complex Filter Topology PureShimura.L
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem matrix_sum_eq_lem_132 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  refine Matrix.ext fun i j => ?_
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast,
    Function.comp_apply]
theorem matrix_linear_eq_lem_120 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : CoreArithmeticNs1920 n R) (x : IsPolynomialRingsEqPred490 n R) :
    φ ∘ (M *ᵥ x) = M.map φ *ᵥ (φ ∘ x) := by
  exact funext fun i => φ.map_mulVec M x i
theorem convexMeasureDef_696 (φ : ℂ →+* ℂ) {w : IsPolynomialRingsEqPred490 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) : ad L ℂ (φ ∘ w) ^ 3 = -ad L ℂ (φ ∘ w) := by
  have := congrArg φ.mapMatrix h
  rwa [map_pow, map_neg, RingHom.mapMatrix_apply, matrix_sum_eq_lem_132] at this
theorem matrix_eq_lem_520 : Function.Injective (submoduleMatrixMatrixDef_2 : CoreArithmeticNs1920 n ℚ → CoreArithmeticNs1920 n ℝ) := by
  exact map_injective Rat.cast_injective
theorem polynomialRingsDef_124 {w w' : IsPolynomialRingsEqPred490 n ℝ} (h : ad L ℝ w *ᵥ w' = 0) :
    ad L ℂ (mvpoly_poly_eq_lem_10 w) * ad L ℂ (mvpoly_poly_eq_lem_10 w') = ad L ℂ (mvpoly_poly_eq_lem_10 w') * ad L ℂ (mvpoly_poly_eq_lem_10 w) := by
  rw [← sub_eq_zero, ← matrix_linear_eq_lem_4996, matrix_eq_lem_400 w, ← matrix_linear_eq_of_matrix_lem_1158, h]
  exact sum_eq_zero_lem_176
theorem log_le_lem {y : IsPolynomialRingsEqPred490 n ℝ} (p : y ∈ matrix_linear_nonempty_lem_12 L) {w : IsPolynomialRingsEqPred490 n ℂ} (h : ad L ℂ w ^ 3 = -ad L ℂ w) (c : ad L ℝ (re ∘ w) *ᵥ (im ∘ w) = 0)
    (k : ad L ℝ y *ᵥ (im ∘ w) = 0) : w = mvpoly_poly_eq_lem_10 (re ∘ w) := by
  have h' := convexMeasureDef_696 (starRingEnd ℂ) h
  have e : w = mvpoly_poly_eq_lem_10 (re ∘ w) + I • mvpoly_poly_eq_lem_10 (im ∘ w) := funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]
  have e' : starRingEnd ℂ ∘ w = mvpoly_poly_eq_lem_10 (re ∘ w) - I • mvpoly_poly_eq_lem_10 (im ∘ w) := funext fun i => Complex.ext (by simp [mvpoly_poly_eq_lem_10]) (by simp [mvpoly_poly_eq_lem_10])
  replace c := polynomialRingsDef_124 c
  generalize re ∘ w = a at *
  generalize im ∘ w = q at *
  have s : (ad L ℝ q)ᵀ * matrixMatrixDef_250 L y = -(matrixMatrixDef_250 L y * ad L ℝ q) := by
    have c := matrix_linear_eq_lem_4996 (L := L) y q
    rw [k, sum_eq_zero_lem_176] at c
    simp only [matrixMatrixDef_250, matrixDef_210, two_smul]
    linear_combination (norm := noncomm_ring) 2 * (matrix_linear_mem_lem_2370 L ℝ * (c * ad L ℝ y + ad L ℝ y * c)) -
      matrix_linear_eq_lem_290 (L := L) q * (1 + 2 * ad L ℝ y ^ 2)
  have z : ∀ (r : ℝ) x, ad L ℝ q *ᵥ x = r • x → r • x = 0 := fun r x a => by_contra fun n => by
    have b := (matrix_linear_eq_lem_5762 p).dotProduct_mulVec_pos (right_ne_zero_of_smul n)
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ x) s
    simp only [← mulVec_mulVec, neg_mulVec, dotProduct_mulVec x (ad L ℝ q)ᵀ, vecMul_transpose, a, mulVec_smul, smul_dotProduct,
      dotProduct_neg, dotProduct_smul, smul_eq_mul] at this
    exact mul_ne_zero (left_ne_zero_of_smul n) b.ne' (by rw [star_trivial]; linarith)
  rw [e', matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314] at h'
  rw [e, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314] at h
  have : ad L ℂ (mvpoly_poly_eq_lem_10 q) = 0 := artin_galois_eq_lem_7830 (h := fun b : Bool => ad L ℂ (mvpoly_poly_eq_lem_10 a) + (if b then I else -I) • ad L ℂ (mvpoly_poly_eq_lem_10 q))
    (fun b => ⟨by cases b <;> simpa only [if_true, if_false, Bool.false_eq_true, neg_smul, ← sub_eq_add_neg], fun b' => by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, c]; module⟩) fun ε v core_arithmetic_eq_lem_15176 => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ε.1 true - ε.1 false = 2 * I * r := ⟨(ε.1 true - ε.1 false).im / 2, by
      rcases det_eq_lem_342 (ε.2 true) with a | a | a <;> rcases det_eq_lem_342 (ε.2 false) with b | b | b <;> rw [a, b] <;>
        apply Complex.ext <;> norm_num⟩
    have t : ad L ℂ (mvpoly_poly_eq_lem_10 q) *ᵥ v = (r : ℂ) • v := smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by
      have a := core_arithmetic_eq_lem_15176 true
      have b := core_arithmetic_eq_lem_15176 false
      simp only [if_true, if_false, Bool.false_eq_true, add_mulVec, smul_mulVec] at a b
      linear_combination (norm := module) a - b + hr • v)
    rw [t, zero_mulVec]
    rw [matrix_eq_lem_400] at t
    have t1 := z r (re ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun t i))
    have t2 := z r (im ∘ v) (funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun t i))
    exact funext fun i => Complex.ext (by simpa using congrFun t1 i) (by simpa using congrFun t2 i)
  rw [e, matrix_linear_eq_zero_lem_210 p this, smul_zero, add_zero]

theorem matrixDef_10 (h : D.CombinatoricsGraphNs366 y) : ∃ (Y : Type) (_ : Fintype Y) (w : Y → IsPolynomialRingsEqPred490 D.n ℝ) (a₀ : Y) (π : ℂ ≃+* ℂ → Y ≃ Y), w a₀ = y ∧
    Function.Injective w ∧ (∀ a, w a ∈ matrixLinearDef_666 (D.submoduleDef_14 y)) ∧ (∀ a, D.artinGaloisDef_152 (w a) ^ 3 = -D.artinGaloisDef_152 (w a) ∧
      ∀ b, D.artinGaloisDef_152 (w a) * D.artinGaloisDef_152 (w b) = D.artinGaloisDef_152 (w b) * D.artinGaloisDef_152 (w a)) ∧ ∀ (σ : ℂ ≃+* ℂ) a i, σ (w a i) = w (π σ a) i := by
  have p : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h.1
  have m := (matrix_linear_eq_lem_13516 h.1).2.2
  have ci : Function.Injective (mvpoly_poly_eq_lem_10 : IsPolynomialRingsEqPred490 D.n ℝ → _) := fun a b e => funext fun i => ofReal_injective (congrFun e i)
  let Y := {w : IsPolynomialRingsEqPred490 D.n ℝ // w ∈ matrixLinearDef_666 (D.submoduleDef_14 y) ∧ D.artinGaloisDef_152 w ^ 3 = -D.artinGaloisDef_152 w}
  have c : ∀ a : Y, D.artinGaloisDef_152 a ^ 3 = -D.artinGaloisDef_152 a ∧ ∀ b : Y, D.artinGaloisDef_152 a * D.artinGaloisDef_152 b = D.artinGaloisDef_152 b * D.artinGaloisDef_152 a :=
    fun a => ⟨a.2.2, fun b => polynomialRingsDef_124 (submodule_iff_lem_168 h.2 _ a.2.1 _ b.2.1)⟩
  have := artin_galois_eq_of_inj_lem_12 c fun a b e => Subtype.ext (ci (matrix_inj_exists_lem p e))
  have k : ∀ (σ : ℂ ≃+* ℂ) (a : Y), ∃ b : Y, ∀ i, σ (a.1 i) = b.1 i := fun σ a => by
    have r : ∀ f : ℂ →+ ℝ, f ∘ (σ : ℂ →+* ℂ) ∘ mvpoly_poly_eq_lem_10 a.1 ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := fun f => matrix_linear_iff_lem_1258.2 fun φ => matrix_linear_iff_lem_1258.1 a.2.1
      (φ ∘ₗ (f.comp ((σ : ℂ →+* ℂ).comp ofRealHom).toAddMonoidHom).toRatLinearMap)
    have c := convexMeasureDef_696 (σ : ℂ →+* ℂ) a.2.2
    have e := log_le_lem p c (submodule_iff_lem_168 h.2 _ (r reAddGroupHom) _ (r imAddGroupHom)) (submodule_iff_lem_168 h.2 _ m _ (r imAddGroupHom))
    exact ⟨⟨_, r reAddGroupHom, by rw [e] at c; exact c⟩, congrFun e⟩
  choose π hπ using k
  exact ⟨Y, .ofFinite Y, (·.1), ⟨y, m, matrix_linear_eq_lem_2648 p⟩, fun σ => .ofBijective (π σ) (Finite.injective_iff_bijective.1
    fun a b e => Subtype.ext (ci (funext fun i => σ.injective ((hπ σ a i).trans (e ▸ (hπ σ b i).symm))))), rfl,
    Subtype.val_injective, fun a => a.2.1, c, hπ⟩

theorem card_eq_lem_12 {x : IsPolynomialRingsEqPred490 D.n ℚ} : D.Sub (LinearMap.ker (ad D.L ℚ x).mulVecLin) ∧ ∀ y, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0 →
    y ∈ matrixLinearDef_666 (LinearMap.ker (ad D.L ℚ x).mulVecLin) := by
  refine ⟨fun a (c : ad D.L ℚ x *ᵥ a = 0) b (d : ad D.L ℚ x *ᵥ b = 0) => show ad D.L ℚ x *ᵥ _ = 0 by
    rw [matrix_linear_eq_lem_128, c, d, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero], fun y k => matrix_linear_iff_lem_1258.2 fun φ => show ad D.L ℚ x *ᵥ _ = 0 from ?_⟩
  rw [matrix_eq_lem_1910, ← submodule_mem_lem_92, k, neg_eq_zero]
  exact funext fun _ => map_zero φ
theorem det_card_iff_lem {α : CoreArithmeticNs1920 D.n ℚ} : D.MatrixLinearNs62 D α ↔ CombinatoricsGraphNs1064.CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 α) := by
  exact ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (bij_subset_lem h).1.2), submodule_abs_mem_lem_16 h.2.2⟩, h.2.2.2⟩,
    fun ⟨⟨u, a⟩, b⟩ => ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => u.ne_zero
      (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))))).trans (Fintype.card_fin _), rfl, fun x => matrix_eq_lem_520 (by
        rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← matrix_eq_lem_2154, ← matrix_eq_lem_2154, a, matrix_eq_lem_1592]), b⟩⟩
theorem matrix_linear_eq_lem_13308 (h : D.CombinatoricsGraphNs366 y) {Z : IsPolynomialRingsEqPred490 D.n ℝ} (m : Z ∈ matrixLinearDef_666 (D.submoduleDef_14 y)) {α : CoreArithmeticNs1920 D.n ℚ} (e : submoduleMatrixMatrixDef_2 α = NormedSpace.exp (ad D.L ℝ Z)) :
    PolynomialRingsNs2040 D α ∧ submoduleMatrixMatrixDef_2 α *ᵥ y = y := by
  have fx : ∀ v, ad D.L ℝ Z *ᵥ v = 0 → submoduleMatrixMatrixDef_2 α *ᵥ v = v := fun v k => by
    rw [e, (N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.1 _ _).1 0 v (k.trans (zero_smul ℝ v).symm), Real.exp_zero, one_smul]
  refine ⟨⟨det_card_iff_lem.2 (e ▸ det_mem_lem_16 D Z), fun x k => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((matrix_eq_lem_1592 α x).symm.trans (fx _ ?_)) i)⟩, fx _ (submodule_iff_lem_168 h.2 _ m _ (matrix_linear_eq_lem_13516 h.1).2.2)⟩
  have : D.submoduleDef_14 y ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := sInf_le ⟨card_eq_lem_12.1, card_eq_lem_12.2 y (k y h.1)⟩
  rw [matrix_eq_lem_1910, neg_eq_zero]
  exact matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun a c => (matrix_linear_eq_lem_6016 x a).trans ((congrArg matrix_linear_prop_of_prime_lem_26 (this c)).trans (funext fun _ => Rat.cast_zero))) Z m

def IsAbsExistsPred256 (σ : ℂ ≃+* ℂ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | σ (Real.cos p.1) = Real.cos p.2 ∧ σ (Real.sin p.1) = Real.sin p.2}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Real.cos_add, Real.sin_add, ofReal_add, ofReal_sub, ofReal_mul,
      map_add, map_sub, map_mul, a.1, a.2, b.1, b.2, and_self]
  zero_mem' := by simp
  neg_mem' a := by
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, Real.cos_neg, Real.sin_neg, ofReal_neg, map_neg, a.1, a.2, and_self]
section
variable {Y : Type} [Fintype Y] {N : Matrix Y Y ℤ} {t : Y → ℝ}
theorem matrix_linear_eq_lem_2088 {σ : ℂ ≃+* ℂ} {π : Y ≃ Y} (n : ∀ a a', N (π a) (π a') = N a a') (c : ∀ a, σ (Real.cos (t a)) = Real.cos (t (π a)))
    (s : ∀ a, σ (Real.sin (t a)) = Real.sin (t (π a))) (a : Y) :
    σ (Real.cos ((N.map Int.cast).mulVecLin t a)) = Real.cos ((N.map Int.cast).mulVecLin t (π a)) ∧
      σ (Real.sin ((N.map Int.cast).mulVecLin t a)) = Real.sin ((N.map Int.cast).mulVecLin t (π a)) := by
  have k : ∀ a, (t a, t (π a)) ∈ IsAbsExistsPred256 σ := fun a => ⟨c a, s a⟩
  have : ∑ a', N a a' • (t a', t (π a')) ∈ IsAbsExistsPred256 σ := sum_mem fun a' _ => (IsAbsExistsPred256 σ).zsmul_mem (k a') _
  rwa [show ∑ a', N a a' • (t a', t (π a')) = ((N.map Int.cast).mulVecLin t a, (N.map Int.cast).mulVecLin t (π a)) from
    Prod.ext (by simp [Prod.fst_sum, mulVec, dotProduct]) (by
      simp only [Prod.snd_sum, Prod.smul_snd, zsmul_eq_mul (t _), ← n a]
      exact π.sum_comp fun a' => (N (π a) a' : ℝ) * t a')] at this
variable (N t) in
theorem sum_eq_lem_1096 (ε ε' : Y → ℂ) : exp (∑ a, (N.map Int.cast).mulVecLin t a * ε a) =
    exp (∑ a', t a' * ∑ a, N a a' * (ε a - ε' a)) * exp (∑ a, (N.map Int.cast).mulVecLin t a * ε' a) := by
  refine (congrArg exp (sub_eq_iff_eq_add.1 ?_)).trans (exp_add _ _)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, mulVecLin_apply, mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul,
    ofReal_intCast]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
theorem tor (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : D.CombinatoricsGraphNs366 y) : (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ (Y : Type) (_ : Fintype Y)
    (Z : (Y → ℝ) →ₗ[ℝ] IsPolynomialRingsEqPred490 D.n ℝ) (Λ : Set (Y → ℝ)), y ∈ LinearMap.range Z ∧ (∀ t, Z t ∈ matrixLinearDef_666 (D.submoduleDef_14 y)) ∧ Dense Λ ∧
    (∀ t ∈ Λ, ∃ α, submoduleMatrixMatrixDef_2 α = NormedSpace.exp (ad D.L ℝ (Z t))) ∧
    (∃ x ∈ D.submoduleDef_14 y, ∀ t α, submoduleMatrixMatrixDef_2 α = NormedSpace.exp (ad D.L ℝ (Z t)) → α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}) ∧ ∀ x ∈ D.submoduleDef_14 y,
      ∃ (N : (Y → ℝ) →ₗ[ℝ] Y → ℝ) (U : Set (Y → ℝ)), IsOpen U ∧ Dense U ∧ (∀ t ∈ Λ, N t ∈ Λ) ∧ ∀ t ∈ U, ∀ α,
        submoduleMatrixMatrixDef_2 α = NormedSpace.exp (ad D.L ℝ (Z (N t))) → Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x} := by
  classical
  obtain ⟨Y, _, w, a₀, π, polynomial_rings_lt_lem_158, wi, matrix_linear_mem_lem_2754, c, hπ⟩ := matrixDef_10 h
  refine ⟨fun i => deriv_eq_lem_502 a2 (Set.countable_range fun a => (w a i : ℂ)) fun σ => ⟨_, polynomial_rings_lt_lem_158 ▸ (hπ σ a₀ i).symm⟩, ?_⟩
  let K : Subring (Y → ℝ) := ⨅ (σ : ℂ ≃+* ℂ) (a : Y), RingHom.eqLocus ((σ : ℂ →+* ℂ).comp (ofRealHom.comp
    (Pi.evalRingHom (fun _ => ℝ) a))) (ofRealHom.comp (Pi.evalRingHom (fun _ => ℝ) (π σ a)))
  have hK : ∀ b, b ∈ K ↔ ∀ (σ : ℂ ≃+* ℂ) a, σ (b a) = b (π σ a) := fun b => by
    simp only [K, Subring.mem_iInf]; rfl
  clear_value K
  have h_step_hyp_31210 : ∀ r : ℚ, (fun _ => (r : ℝ)) ∈ K := fun r => (hK _).2 fun σ _ => by rw [ofReal_ratCast, map_ratCast]
  have abelianHeightsDef_568 := convexMeasureDef_24 K h_step_hyp_31210 fun a b e =>
    (Function.ne_iff.1 (wi.ne e)).elim fun i e => ⟨fun a => w a i, (hK _).2 fun σ a => hπ σ a i, e⟩
  obtain ⟨Λ, h_step_hyp_41794, hΛ⟩ := lam K abelianHeightsDef_568 fun f m => (hK _).2 fun σ a => by
    rw [Pi.inv_apply, Pi.inv_apply, ofReal_inv, ofReal_inv, map_inv₀, (hK _).1 m]
  have := artin_galois_eq_lem_7922 Y
  have IsAbelianHeightsLePred24 : ∀ B : CoreArithmeticNs1920 D.n ℚ, B.map (Rat.cast : ℚ → ℂ) = (submoduleMatrixMatrixDef_2 B).map ofReal := fun B =>
    Matrix.ext fun i j => (ofReal_ratCast _).symm
  have sZ : ∀ (t : Y → ℝ) (ε : ConvexMeasureNs1494 Y) v, (∀ a, D.artinGaloisDef_152 (w a) *ᵥ v = ε.1 a • v) →
      (ad D.L ℝ (Fintype.linearCombination ℝ w t)).map ofReal *ᵥ v = (∑ a, t a * ε.1 a) • v := fun t ε v core_arithmetic_eq_lem_15176 => by
    rw [← matrix_eq_lem_400, show mvpoly_poly_eq_lem_10 (Fintype.linearCombination ℝ w t) = ∑ a, (t a : ℂ) • mvpoly_poly_eq_lem_10 (w a) from funext fun i => by
      simp [mvpoly_poly_eq_lem_10, Fintype.linearCombination_apply], sum_mem_lem_2116, sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, ← smul_smul, ← core_arithmetic_eq_lem_15176]; rfl
  have matrixMatrixDef_208 : ∀ t, Fintype.linearCombination ℝ w t ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := fun t => sum_mem fun a _ => Submodule.smul_mem _ _ (matrix_linear_mem_lem_2754 a)
  have z0 : Fintype.linearCombination ℝ w (Pi.single a₀ 1) = y := by simp [polynomial_rings_lt_lem_158]
  have r2 : ∀ b ∈ K, ∃ x, matrix_linear_prop_of_prime_lem_26 x = Fintype.linearCombination ℝ w b := fun b hb => by
    choose x hx using fun i => artin_galois_eq_lem_2448 a2 (c := (Fintype.linearCombination ℝ w b i : ℝ)) fun σ => by
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul,
        map_sum, map_mul, hπ, (hK _).1 hb]
      exact (π σ).sum_comp fun a => (b a : ℂ) * w a i
    exact ⟨x, funext fun i => ofReal_injective ((ofReal_ratCast _).trans (hx i))⟩
  have s1 := fun t α (e : submoduleMatrixMatrixDef_2 α = _) ε v core_arithmetic_eq_lem_15176 => (congrArg (· *ᵥ v) ((IsAbelianHeightsLePred24 α).trans (congrArg (·.map ofReal) e))).trans
    (artin_galois_eq_lem_9794 _ (sZ t ε v core_arithmetic_eq_lem_15176))
  have s2 := fun b x (e : matrix_linear_prop_of_prime_lem_26 x = _) ε v core_arithmetic_eq_lem_15176 => (congrArg (· *ᵥ v) ((IsAbelianHeightsLePred24 _).trans (congrArg (·.map ofReal)
    ((matrix_eq_lem_2154 x).symm.trans (congrArg (ad D.L ℝ) e))))).trans (sZ b ε v core_arithmetic_eq_lem_15176)
  refine ⟨Y, inferInstance, Fintype.linearCombination ℝ w, Λ, ⟨_, z0⟩, matrixMatrixDef_208, h_step_hyp_41794, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · have k : ∀ σ : ℂ ≃+* ℂ, ((NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal).map (σ : ℂ →+* ℂ) =
        (NormedSpace.exp (ad D.L ℝ (Fintype.linearCombination ℝ w t))).map ofReal := fun σ => artin_galois_eq_lem_7830 c fun ε v core_arithmetic_eq_lem_15176 => by
      obtain ⟨v, rfl⟩ : ∃ u, v = (σ : ℂ →+* ℂ) ∘ u := ⟨σ.symm ∘ v, funext fun i => (σ.apply_symm_apply _).symm⟩
      let ε' : ConvexMeasureNs1494 Y := ⟨fun a => σ.symm (ε.1 (π σ a)), fun a => by rw [← map_pow, ε.2, map_neg]⟩
      rw [artin_galois_eq_lem_9794 _ (sZ t ε _ core_arithmetic_eq_lem_15176), ← matrix_linear_eq_lem_120, artin_galois_eq_lem_9794 _ (sZ t ε' v fun a => funext fun i => σ.injective ?_)]
      · refine funext fun i => (map_mul σ _ _).trans (congrArg (· * σ (v i)) ?_)
        rw [exp_sum, exp_sum, map_prod, ← (π σ).prod_comp fun a => exp (t a * ε.1 a)]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [deriv_eq_zero_of_mvpoly_poly_lem (ε.2 _), deriv_eq_zero_of_mvpoly_poly_lem (ε'.2 a)]
        simp only [ε', map_add, map_mul, map_sub, map_pow, map_one, RingEquiv.apply_symm_apply, (hK _).1 ((hΛ t).1 ht).1 σ a,
          (hK _).1 ((hΛ t).1 ht).2 σ a]
      · refine (congrFun (matrix_linear_eq_lem_120 (σ : ℂ →+* ℂ) _ v) i).trans ?_
        rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_sum_eq_lem_132, show (σ : ℂ →+* ℂ) ∘ mvpoly_poly_eq_lem_10 (w a) = mvpoly_poly_eq_lem_10 (w (π σ a)) from funext (hπ σ a), ← PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_eq_lem_15176]
        simp [ε']
    choose α hα using fun i j => artin_galois_eq_lem_2448 a2 fun σ => congrFun (congrFun (k σ) i) j
    exact ⟨of α, Matrix.ext fun i j => ofReal_injective ((ofReal_ratCast _).trans (hα i j))⟩
  · obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := gen fun p : ConvexMeasureNs1494 Y × ConvexMeasureNs1494 Y => p.1.1 - p.2.1
    obtain ⟨b, k, m⟩ := abelianHeightsDef_568.exists_mem_open u1 core_arithmetic_eq_lem_20322.nonempty
    obtain ⟨x, e⟩ := r2 b k
    refine ⟨x, matrix_linear_iff_lem_854.1 (e ▸ matrixMatrixDef_208 b), fun t α a => matrix_linear_eventually_lem_2 c (fun ε ε' s => ?_) (fun ε v core_arithmetic_eq_lem_15176 => ⟨s2 b x e ε v core_arithmetic_eq_lem_15176, s1 t α a ε v core_arithmetic_eq_lem_15176⟩)
      (Algebra.self_mem_adjoin_singleton ℚ α)⟩
    rw [sub_eq_zero.1 (wittMvpolyPolyDef_84 b m (ε, ε') (by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, s, sub_self, exp_zero]))]
  let V : MatrixLinearNs1520 D.n := ⟨⟨⟨{x | ∃ b ∈ K, matrix_linear_prop_of_prime_lem_26 x = Fintype.linearCombination ℝ w b}, fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', add_mem p p',
    by rw [matrix_linear_eq_lem_13676, map_add, q, q']⟩⟩, 0, zero_mem _, (funext fun _ => Rat.cast_zero).trans (map_zero _).symm⟩,
    fun r x ⟨b, p, q⟩ => ⟨(r : ℝ) • b, mul_mem (h_step_hyp_31210 r) p, by rw [map_smul, ← q]; exact funext fun _ => Rat.cast_mul _ _⟩⟩
  obtain ⟨b, k, e⟩ := (sInf_le ⟨fun a ⟨b, _, q⟩ a' ⟨b', _, q'⟩ => matrix_linear_iff_lem_854.1 (by
    rw [← matrix_linear_eq_lem_6016, q, q', submodule_iff_lem_168 h.2 _ (matrixMatrixDef_208 b) _ (matrixMatrixDef_208 b')]; exact zero_mem _), z0 ▸ (matrixLinearDef_666 V).closed_of_finiteDimensional.closure_subset
      (map_mem_closure (LinearMap.continuous_of_finiteDimensional _) (abelianHeightsDef_568 _) fun b k => (r2 b k).elim fun x e =>
        e ▸ submodule_iff_lem_144 ⟨b, k, e⟩)⟩ : D.submoduleDef_14 y ≤ V) hx
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := sum_iff_of_matrix_lem_2 a2 ((hK b).1 k)
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := gen fun (p : ConvexMeasureNs1494 Y × ConvexMeasureNs1494 Y) a' => ∑ a, N a a' * (p.1.1 a - p.2.1 a)
  refine ⟨(N.map (Int.cast : ℤ → ℝ)).mulVecLin, U, u1, core_arithmetic_eq_lem_20322, fun t ht => ?_, fun t ht α a => ?_⟩
  · have := fun σ => matrix_linear_eq_lem_2088 (n1 σ) ((hK _).1 ((hΛ t).1 ht).1 σ) ((hK _).1 ((hΛ t).1 ht).2 σ)
    exact (hΛ _).2 ⟨(hK _).2 fun σ a => (this σ a).1, (hK _).2 fun σ a => (this σ a).2⟩
  have s := fun ε ε' : ConvexMeasureNs1494 Y => sum_eq_lem_1096 N t ε.1 ε'.1
  refine le_antisymm (matrix_linear_eventually_lem_2 c (fun ε ε' p => ?_) fun ε v core_arithmetic_eq_lem_15176 => ⟨s2 b x e ε v core_arithmetic_eq_lem_15176, s1 _ α a ε v core_arithmetic_eq_lem_15176⟩)
    (matrix_linear_eventually_lem_2 c (fun ε ε' p => (polynomial_rings_not_lem_24 ε ε').2 (congrFun (wittMvpolyPolyDef_84 t ht (ε, ε') ?_))) fun ε v core_arithmetic_eq_lem_15176 => ⟨s1 _ α a ε v core_arithmetic_eq_lem_15176, s2 b x e ε v core_arithmetic_eq_lem_15176⟩)
  · simp only [s ε ε', (polynomial_rings_not_lem_24 ε ε').1 p, mul_zero, Finset.sum_const_zero, exp_zero, one_mul]
  · exact (mul_eq_right₀ (exp_ne_zero _)).1 ((s ε ε').symm.trans p)

theorem matrix_linear_eq_lem_5128 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (h : D.CombinatoricsGraphNs366 y) : (∀ x ∈ D.submoduleDef_14 y, ∀ O ∈ 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), ∃ α, MatrixLinearNs2678 D α y x ∧ submoduleMatrixMatrixDef_2 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (submoduleMatrixMatrixDef_2 '' {α | ∃ x ∈ D.submoduleDef_14 y, EuclideanPlaneR2 D α y x}) := by
  obtain ⟨-, Y, _, Z, Λ, ⟨t₀, z0⟩, matrixMatrixDef_208, h_step_hyp_41794, r1, ⟨x₀, m, r2⟩, matrix_linear_le_lem_238⟩ := tor a2 h
  have cF := (N.CoreArithmeticNs1438.core_arithmetic_eq_lem_16762.2 D).1.comp Z.continuous_of_finiteDimensional
  refine ⟨fun x hx O o => ?_, fun s => ?_⟩
  · obtain ⟨N, U, u1, core_arithmetic_eq_lem_20322, n, k⟩ := matrix_linear_le_lem_238 x hx
    obtain ⟨t, a, c, d⟩ := h_step_hyp_41794.exists_mem_open (isOpen_interior.inter u1) (core_arithmetic_eq_lem_20322.inter_open_nonempty _ isOpen_interior
      ⟨0, mem_interior_iff_mem_nhds.2 ((cF.comp N.continuous_of_finiteDimensional).continuousAt.preimage_mem_nhds (t := O)
        (by simpa [sum_eq_zero_lem_176] using o))⟩)
    obtain ⟨α, e⟩ := r1 _ (n t a)
    exact ⟨α, ⟨(matrix_linear_eq_lem_13308 h (matrixMatrixDef_208 _) e).1, h, (matrix_linear_eq_lem_13308 h (matrixMatrixDef_208 _) e).2, hx, k t d α e⟩, e ▸ (interior_subset c :)⟩
  · rw [show s • y = Z (s • t₀) by rw [map_smul, z0]]
    exact map_mem_closure (f := fun t => NormedSpace.exp (ad D.L ℝ (Z t))) cF (h_step_hyp_41794 _) fun t a => (r1 t a).imp fun α e =>
      ⟨⟨x₀, m, (matrix_linear_eq_lem_13308 h (matrixMatrixDef_208 _) e).1, (matrix_linear_eq_lem_13308 h (matrixMatrixDef_208 _) e).2, r2 t α e⟩, e⟩

section
variable {g g' : CoreArithmeticNs1920 D.n ℚ}
theorem det_eq_lem_44 (h : PolynomialRingsNs2040 D g) : g * g⁻¹ = 1 := by
  exact mul_nonsing_inv g (Ne.isUnit fun z => (det_card_iff_lem.1 h.1).1.1.ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero])))
theorem core_arithmetic_eq_lem_376 (h : PolynomialRingsNs2040 D g) : PolynomialRingsNs2040 D g⁻¹ := by
  have e := det_eq_lem_44 h
  have e' := (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans matrix_eq_lem_870)
  refine ⟨det_card_iff_lem.2 ⟨⟨isUnit_det_of_left_inverse e', MatrixLinearNs2814.core_arithmetic_eq_lem_90 (det_card_iff_lem.1 h.1).1.2 e'⟩, fun y hy => ?_⟩, fun x k => ?_⟩
  · obtain ⟨x, m, rfl⟩ := (bij_subset_lem h.1).2 hy
    rwa [mulVec_mulVec, mul_eq_one_comm.1 e', one_mulVec]
  · conv_lhs => rw [← h.2 x k, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
theorem core_arithmetic_eq_lem_18252 (h : PolynomialRingsNs2040 D g) (h' : PolynomialRingsNs2040 D g') : PolynomialRingsNs2040 D (g * g') := by
  obtain ⟨⟨a, b⟩, c⟩ := det_card_iff_lem.1 h.1
  obtain ⟨⟨a', b'⟩, c'⟩ := det_card_iff_lem.1 h'.1
  exact ⟨det_card_iff_lem.2 (matrix_eq_lem_2850 g g' ▸ ⟨⟨det_mul (submoduleMatrixMatrixDef_2 g) _ ▸ a.mul a', MatrixLinearNs2814.mul b b'⟩, fun y m => mulVec_mulVec y _ (submoduleMatrixMatrixDef_2 g') ▸ c _ (c' y m)⟩),
    fun x k => by rw [← mulVec_mulVec, h'.2 x k, h.2 x k]⟩
theorem matrix_linear_eq_lem_540 (h : PolynomialRingsNs2040 D g) {x : IsPolynomialRingsEqPred490 D.n ℚ} (k : MatrixLinearNs2678 D g' y x) : MatrixLinearNs2678 D (g * g' * g⁻¹) (submoduleMatrixMatrixDef_2 g *ᵥ y) (g *ᵥ x) := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := k
  have e := det_eq_lem_44 h
  have e' := mul_eq_one_comm.1 e
  have m := (matrix_linear_eq_lem_10740 D D g _ y h.1 (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 linear_recurrence_eq_lem_500.1))).2.2.2.1
  refine ⟨core_arithmetic_eq_lem_18252 (core_arithmetic_eq_lem_18252 h linear_recurrence_eq_lem_486) (core_arithmetic_eq_lem_376 h), ⟨h.1.2.2.2 y linear_recurrence_eq_lem_500.1, Submodule.span_eq_bot.2 ?_⟩, by
    rw [mulVec_mulVec, ← matrix_eq_lem_2850, mul_assoc, e', mul_one, matrix_eq_lem_2850, ← mulVec_mulVec, linear_recurrence_eq_lem_320], m ▸ ⟨x, linear_recurrence_eq_lem_844, rfl⟩, ?_⟩
  · rw [m]
    rintro _ ⟨_, ⟨a, p, rfl⟩, _, ⟨b, q, rfl⟩, rfl⟩
    exact (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 h.1.2.2.1 a b).symm.trans (by rw [Submodule.span_eq_bot.1 linear_recurrence_eq_lem_500.2 _ ⟨a, p, b, q, rfl⟩, mulVec_zero])
  · let φ := AlgHom.ofLinearMap (LinearMap.mulLeftRight ℚ (g, g⁻¹)) ((congrArg (· * g⁻¹) (mul_one g)).trans e) fun a b => by
      simp only [LinearMap.mulLeftRight_apply]
      linear_combination (norm := noncomm_ring) -(g * a * e' * b * g⁻¹)
    rw [MatrixLinearNs2814.matrix_linear_eq_lem_11628 h.1.2.2.1 e]
    exact (φ.map_adjoin_singleton _).symm.trans ((congrArg (Subalgebra.map φ) linear_recurrence_eq_lem_372).trans (φ.map_adjoin_singleton _))
end

theorem deriv_sum_eq_zero_lem (h : y ∈ D.X) {W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (e : ∀ᶠ x in 𝓝[D.X] y, x - y ∈ W) : D.pp y ≤ W := by
  rintro _ ⟨w, rfl⟩
  obtain ⟨f, f1, f2⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ) 0 y
  simp only [zero_mulVec, add_zero, zero_add] at f1 f2
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have t : Tendsto (fun v => NormedSpace.exp (matrixDef_478 D.L ℝ v) *ᵥ y) (𝓝 0) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using f2.continuousAt.tendsto, .of_forall fun v => cont_mem_lem_18 v h⟩
  have := (l.toContinuousLinearMap.hasFDerivAt.comp 0 f2.hasFDerivAt).unique ((hasFDerivAt_const (l y) 0).congr_of_eventuallyEq
    ((t.eventually e).mono fun v k => sub_eq_zero.1 ((map_sub l _ _).symm.trans ((Submodule.mem_dualAnnihilator l).1 hl _ k))))
  rw [mulVecLin_apply, matrix_eq_lem_1910, map_neg, matrix_linear_eq_lem_13338, ← f1, neg_eq_zero]
  exact congrArg (· w) this
theorem witt_subspace_mem_lem_512 (h : y ∈ D.X) {U : MatrixLinearNs1520 D.n} (s : D.Sub U) (p : D.pp y ≤ matrixLinearDef_666 U) : y ∈ matrixLinearDef_666 U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  have u := (det_ne_zero_lem_14 (R := ℝ) D.mem).isUnit
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, l v = v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z := ⟨(matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ *ᵥ fun i => l (Pi.single i 1), fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul l _ _⟩
  have k : matrix_linear_mem_lem_2370 D.L ℝ * (ad D.L ℝ y * ad D.L ℝ z * ad D.L ℝ y) = matrix_linear_mem_lem_2370 D.L ℝ * 0 := mvpoly_poly_coeff_eq_lem_76 fun a b => by
    have := (Submodule.mem_dualAnnihilator l).1 hl _ (matrix_linear_iff_lem_510 s _ (p ⟨b, rfl⟩) _ (p ⟨a, rfl⟩))
    change l (ad D.L ℝ (ad D.L ℝ y *ᵥ b) *ᵥ ad D.L ℝ y *ᵥ a) = 0 at this
    rw [hz, matrix_eq_lem_1636, matrix_eq_lem_1910 _ z, matrix_eq_lem_1636] at this
    simpa [← mulVec_mulVec, mulVec_neg] using this
  replace k := congrArg (fun M => (ad D.L ℝ y * M).trace) (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel k)
  simp only [mul_zero, trace_zero] at k
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← pow_three', (matrix_linear_mem_lem_2604 h).1, neg_mul, trace_neg, neg_eq_zero] at k
  rw [hz, matrix_linear_eq_lem_12614, k]

theorem matrix_linear_mem_lem_1340 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (abs_subset_lem : F.IsAbsMemPred16) (c2 : F.ArtinGaloisNs674) : IsAbsExistsPred82 := by
  refine fun D => ⟨fun y h => ⟨(tor a2 h).1, matrix_linear_eq_lem_5128 a2 h⟩, fun g h => ⟨core_arithmetic_eq_lem_376 h, det_card_iff_lem.1 h.1, fun _ => core_arithmetic_eq_lem_18252 h,
    fun _ _ _ => matrix_linear_eq_lem_540 h⟩, fun γ m => ?_, fun c h Z m => ?_, fun U t e c h => ?_⟩
  · have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
    have a := (((lv D 3).1 γ).1 m).1
    obtain ⟨U, -, t, e⟩ := (val_fld_3346 D ⊤ _).1 ⟨sumDef_200, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
    replace e : D.submoduleAbsDef U D.y₀ = D.X := e.trans (Set.sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_lem_2534)
    refine ⟨(lv D 3).2 γ a, fun x k => (c2 D U _ γ m t (e ▸ a.2)).2 x (matrix_linear_iff_lem_1120.2 fun u hu => ?_)⟩
    rw [matrix_eq_lem_1910, neg_eq_zero]
    exact ((val_fld_3346 D U _).2 t).2.2 _ _ (abelian_heights_eq_lem_404 ⟨sumDef_200, card_eq_lem_12.1, card_eq_lem_12.2 _ (k _ sumDef_200)⟩)
      (fun v b => ⟨b.1, sub_mem (card_eq_lem_12.2 _ (k _ b.1)) (card_eq_lem_12.2 _ (k _ sumDef_200))⟩) hu
  · have sp : MatrixLinearNs1062.AnalyticSubmoduleStruct := fun D y h => closure_mono (Set.image_mono fun _ k => k.elim fun _ k => k.2.1) ((matrix_linear_eq_lem_5128 a2 h).2 _)
    have := map_mem_closure₂ (f := fun a b : CoreArithmeticNs1920 D.n ℝ => a * b) (u := submoduleMatrixMatrixDef_2 '' {g | PolynomialRingsNs2040 D g}) continuous_mul (MatrixLinearNs1062.abs_iff_lem_40 h sp)
      (MatrixLinearNs1062.abs_iff_lem_40 (cont_mem_lem_18 ((-2⁻¹ : ℝ) • Z) h) sp) (by
        rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
        exact ⟨_, core_arithmetic_eq_lem_18252 p q, matrix_eq_lem_2850 a b⟩)
    beta_reduce at this
    rwa [(MatrixLinearNs1062.artin_galois_mem_lem_944 ((matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 h)).1 m) _).cont_measurable_norm_eq_lem (matrix_linear_mem_lem_2604 h) rfl, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← matrix_linear_eq_lem_11984,
      ← matrix_linear_eq_lem_7480, ← neg_smul, ← add_smul, show (- -2⁻¹ + - -2⁻¹ : ℝ) = 1 by norm_num, one_smul] at this
  · have w : ∀ x ∈ D.X, x - D.y₀ ∈ matrixLinearDef_666 U := fun x m => (e.ge m).2
    refine ⟨sInf_le ⟨t.1.2.1, witt_subspace_mem_lem_512 h t.1.2.1 (deriv_sum_eq_zero_lem h (eventually_mem_nhdsWithin.mono fun x m =>
      sub_sub_sub_cancel_right x c D.y₀ ▸ sub_mem (w x m) (w c h)))⟩, fun S s V v k => ?_⟩
    obtain ⟨O, o, m, le⟩ := mem_nhdsWithin.1 s
    have r : ∀ x ∈ D.X ∩ O, x ∈ matrixLinearDef_666 V := fun x b => (matrixLinearDef_666 V).closed_of_finiteDimensional.closure_subset_iff.2
      (fun y q => matrix_linear_iff_lem_238.2 (k y (le ⟨q.1, q.2.2.1⟩) q.2.2) (matrix_linear_eq_lem_13516 q.2.2.1).2.2)
      (o.inter_closure ⟨b.2, (abs_subset_lem D).2.2 ⊤ x ⟨b.1, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩⟩)
    exact (((val_fld_3346 D U _).2 t).1 c (e.ge h)).2 V v (inf_le_right.trans (deriv_sum_eq_zero_lem h (mem_of_superset
      (inter_mem_nhdsWithin _ (o.mem_nhds m)) fun x b => sub_mem (r x b) (r c ⟨h, m⟩))))

end PureShimura.MatrixLinearNs826.ArtinGaloisNs2478
