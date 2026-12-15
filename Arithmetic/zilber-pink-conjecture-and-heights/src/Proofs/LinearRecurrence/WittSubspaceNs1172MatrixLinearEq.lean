import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.LinearRecurrence.KCoreArithmeticNs90
import Proofs.MatrixLinear.RMatrixLinearLePart2
import Proofs.CoreArithmetic.LDerivEqCont

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.PolynomialRingsNs606.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open PolynomialRingsNs606 (CoreArithmeticNs2466 matrix_linear_prop_lem_2132 poly_exists_lem_4 coreArithmeticDef_62 MatrixLinearNs120)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {A B M N X e ω : CoreArithmeticNs1920 n ℂ} {S W : CoreArithmeticNs2466 n ℂ} {a b u v w x : IsPolynomialRingsEqPred490 n ℂ} {μ : ℂ}

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_32 (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem linear_recurrence_eq_zero_lem_10 (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := mvpoly_poly_supp_le_lem_98 N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem val_mem_lem_58 (c : Commute A B) (v : IsPolynomialRingsEqPred490 n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem matrix_linear_eq_of_submodule_lem_138 (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := combinatorics_graph_iff_lem_154.1 m
  obtain ⟨w, p, q⟩ := linear_recurrence_eq_lem_468 (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [val_mem_lem_58 c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem mvpoly_poly_eq_lem (c : Commute A B) (h : ∀ z : ℂ, poly_exists_lem_4 (A + z • B) ≤ poly_exists_lem_4 A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨combinatorics_graph_iff_lem_154.2 ⟨v, k.1, k.2.1⟩, combinatorics_graph_iff_lem_154.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => combinatorics_graph_iff_lem_154.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := matrix_linear_eq_of_submodule_lem_138 c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := linear_recurrence_exists_lem_100 A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, matrix_linear_eq_zero_of_mvpoly_poly_lem_32 fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := matrix_linear_eq_of_submodule_lem_138 (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem matrix_linear_eq_of_mvpoly_poly_lem_274 (mvpoly_poly_coeff_le_lem_128 : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : CoreArithmeticNs1920 n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c mvpoly_poly_coeff_le_lem_128)) h
  have matrix_linear_le_lem_2088 := z ((Commute.refl _).sub_right (c' (cN.add_left mvpoly_poly_coeff_le_lem_128))) h'
  have matrix_linear_eq_lem_12402 := z ((c (cN.add_left mvpoly_poly_coeff_le_lem_128)).symm.sub_right d) h'
  have matrix_linear_prop_lem_1706 := z ((c' mvpoly_poly_coeff_le_lem_128).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c mvpoly_poly_coeff_le_lem_128).eq, (c' mvpoly_poly_coeff_le_lem_128).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 matrix_linear_le_lem_2088 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706
  linear_combination (matrix_linear_le_lem_2088 - t1 + matrix_linear_prop_lem_1706 - matrix_linear_eq_lem_12402) / 2
theorem linear_recurrence_eq_zero_lem_92 (d : PolynomialRingsNs64 A) (d' : PolynomialRingsNs64 B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := linear_recurrence_exists_lem_100 A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [val_mem_lem_58 (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem poly_eq_lem_2 (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem val_lt_lem_294 (a : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] CoreArithmeticNs1920 n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : CoreArithmeticNs1920 n ℂ →L[ℂ] IsPolynomialRingsEqPred490 n ℂ →L[ℂ] IsPolynomialRingsEqPred490 n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : CoreArithmeticNs1920 n ℂ →L[ℂ] CoreArithmeticNs1920 n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : IsPolynomialRingsEqPred490 n ℂ →L[ℂ] IsPolynomialRingsEqPred490 n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def ArtinGaloisNs2926 : CoreArithmeticNs2466 n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem submodule_iff_lem_104 : x ∈ ArtinGaloisNs2926 L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [ArtinGaloisNs2926, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem linear_recurrence_eq_zero_of_matrix_lem_6 (s : WittSubspaceNs628 L S) (m : x ∈ ArtinGaloisNs2926 L S) (h : ∀ y ∈ ArtinGaloisNs2926 L S, matrixLinearDef_2 L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := s.inv
  exact matrix_linear_eq_lem_12938 x (h _ (submodule_iff_lem_104.2 fun a k => matrix_linear_eq_lem_12938 _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (submodule_iff_lem_104.1 m _ (c2 a k)), matrixLinearDef_2, mulVec_zero, dotProduct_zero])))
theorem matrix_linear_eq_lem_4540 (d : PolynomialRingsNs64 (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → matrixLinearDef_2 L x y = 0) : ∀ y ∈ W, matrixLinearDef_2 L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.prod_mem_of_submodule_lem_12
  have := h _ (sub_mem m (artin_galois_exists_of_submodule_lem p N _ (N y m))) (q y).1
  rwa [matrixLinearDef_2, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← matrix_eq_lem_1636, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def MatrixLinearNs342 : Prop := e * e = e ∧ (∀ a b, matrixLinearDef_2 L (e *ᵥ a) b = matrixLinearDef_2 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem MatrixLinearNs342.convex_measure_mem_lem_12 (p : MatrixLinearNs342 L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem MatrixLinearNs342.le (p : MatrixLinearNs342 L e S) (x : IsPolynomialRingsEqPred490 n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem MatrixLinearNs342.polynomialRingsDef_124 (p : MatrixLinearNs342 L e W) (s : WittSubspaceNs628 L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.convex_measure_mem_lem_12.1 (N _ (p.le x)), p.2.1, p.2.1, matrixLinearDef_2, matrixLinearDef_2, matrix_eq_lem_1636, matrix_eq_lem_1636]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.convex_measure_mem_lem_12.1 (N _ (p.le y)))))
theorem witt_subspace_eq_of_mvpoly_poly_lem_58 (x : IsPolynomialRingsEqPred490 n ℚ) : ad L ℂ (matrixLinearDef_828 n x) = polynomial_rings_eq_of_matrix_lem_166 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, polynomial_rings_eq_of_matrix_lem_166, Matrix.sum_apply]
theorem val_exists_lem (φ : ℂ →ₗ[ℚ] ℚ) {x : IsPolynomialRingsEqPred490 n ℚ} (h : ad L ℂ (matrixLinearDef_828 n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [witt_subspace_eq_of_mvpoly_poly_lem_58] at h
  exact funext fun i => by simpa [polynomial_rings_eq_of_matrix_lem_166, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem linear_recurrence_mem_lem_116 (s : WittSubspaceNs628 L S) (d : PolynomialRingsNs64 (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ ArtinGaloisNs2926 L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ ArtinGaloisNs2926 L S := by
  obtain ⟨e, combinatorics_graph_eq_lem_5482 : MatrixLinearNs342 L e S⟩ := proj (M := S) fun w => s.matrix_linear_eq_zero_lem_434
  obtain ⟨g, logSuppCoeffDef : MatrixLinearNs342 L g (S ⊔ ArtinGaloisNs2926 L S)⟩ := proj (L := L) (M := S ⊔ ArtinGaloisNs2926 L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.matrix_linear_eq_zero_lem_434 p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [matrixLinearDef_2, add_dotProduct, show c ⬝ᵥ _ = 0 from s.convex_measure_exists_lem_240 c (submodule_iff_lem_104.1 q) z o, add_zero] at this
    exact linear_recurrence_eq_zero_of_matrix_lem_6 s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => logSuppCoeffDef.polynomialRingsDef_124 s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, submodule_iff_lem_104.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_22 s.sub (fun w => s.matrix_linear_eq_zero_lem_434) N
  replace core_arithmetic_eq_lem_20322 : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996, (core_arithmetic_eq_lem_20322 y k).2]
  have wittMvpolyPolyDef_84 := (core_arithmetic_eq_lem_20322 u u1).trans (matrix_linear_eq_zero_lem_986 u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (logSuppCoeffDef.convex_measure_mem_lem_12.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (core_arithmetic_eq_lem_20322 y p).trans ?_⟩ q
    rw [← h u u1 wittMvpolyPolyDef_84, mulVec_add, submodule_iff_lem_104.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.prod_mem_of_submodule_lem_12
  have ce := combinatorics_graph_eq_lem_5482.polynomialRingsDef_124 s N
  have o := val_lt_lem_294 (M := 1 - M * ad L ℂ a * e) (u := u) (matrixDef_478 L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [matrix_eq_lem_1910, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← core_arithmetic_eq_lem_20322 _ (artin_galois_exists_of_submodule_lem p N _ (combinatorics_graph_eq_lem_5482.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, logSuppCoeffDef.1, sub_self]
  obtain ⟨w, polynomial_rings_lt_lem_158, k⟩ := exists_mulVec_eq_zero_iff.2 (poly_eq_lem_2 (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, core_arithmetic_le_lem_1694, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (artin_galois_exists_of_submodule_lem p N _ (combinatorics_graph_eq_lem_5482.le v)), k⟩
      have matrixLinearDef_936 : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← val_mem_lem_58 (cg y core_arithmetic_le_lem_1694).exp_left, mulVec_sub, mulVec_mulVec, logSuppCoeffDef.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (core_arithmetic_eq_lem_19690 (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480, ← combinatorics_graph_eq_lem_5482.convex_measure_mem_lem_12.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← val_mem_lem_58 (combinatorics_graph_eq_lem_5482.polynomialRingsDef_124 s (s.sub y core_arithmetic_le_lem_1694)).exp_left, add_mulVec, matrixLinearDef_936, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, matrixLinearDef_936, sub_zero, one_mulVec,
        ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (core_arithmetic_mem_lem_320 y), mulVec_sub, val_mem_lem_58 (cg _ (combinatorics_graph_eq_lem_5482.le _)), h _ (combinatorics_graph_eq_lem_5482.le _) (by
          rw [mulVec_add, combinatorics_graph_eq_lem_5482.convex_measure_mem_lem_12.1 u1, mulVec_add, wittMvpolyPolyDef_84, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            combinatorics_graph_eq_lem_5482.convex_measure_mem_lem_12.1 (artin_galois_exists_of_submodule_lem p N _ (N _ (combinatorics_graph_eq_lem_5482.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← matrix_linear_eq_lem_7480, add_sub_cancel] at k
  have matrixLinearDef_936 := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, logSuppCoeffDef.1, mulVec_zero] at matrixLinearDef_936
  rw [mul_assoc, gg, mul_zero, add_zero] at matrixLinearDef_936
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, matrixLinearDef_936, zero_add, sub_zero, one_mulVec] at k
  exact polynomial_rings_lt_lem_158 ((logSuppCoeffDef.convex_measure_mem_lem_12.1 (r w k)).symm.trans matrixLinearDef_936)

variable {D : PolynomialRingsNs280} {V : MatrixLinearNs1520 D.n}
theorem linear_recurrence_iff_lem_44 : core_arithmetic_le_lem (D.cen V) = ArtinGaloisNs2926 D.L (core_arithmetic_le_lem V) := by
  refine le_antisymm (fun x m => submodule_iff_lem_104.2 fun a k => (submodule_le_lem_38 (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (matrixLinearDef_828 D.n)))
    (matrix_linear_mem_lem_540 (W' := ⊥) (fun a k b m => matrix_linear_iff_lem_1120.1 m a k) a k x m)) fun x m => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1120.2 fun a k =>
      val_exists_lem φ (submodule_iff_lem_104.1 m _ (submodule_le_lem_132 k))
theorem linear_recurrence_exists_lem_66 {a : IsPolynomialRingsEqPred490 D.n ℂ} {X : CoreArithmeticNs1920 D.n ℂ} (m : X ∈ mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (submodule_le_lem_38 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (polynomial_rings_eq_of_matrix_lem_166 ω) ∘ₗ matrixDef_478 D.L ℂ)
        (LinearMap.mulRight ℂ (polynomial_rings_eq_of_matrix_lem_166 ω) ∘ₗ matrixDef_478 D.L ℂ))).2 (fun x _ => ?_) (convex_measure_iff_lem_52.2 fun _ => trivial), fun _ _ => rfl⟩
      change polynomial_rings_eq_of_matrix_lem_166 ω * ad D.L ℂ _ = ad D.L ℂ _ * polynomial_rings_eq_of_matrix_lem_166 ω
      rw [witt_subspace_eq_of_mvpoly_poly_lem_58]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg polynomial_rings_eq_of_matrix_lem_166 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← val_mem_lem_58 (q.1 a), k, mulVec_zero])]⟩
theorem linear_recurrence_eq_lem_148 (val_fld_3346 : F.PolynomialRingsNs1912) : IsArtinGaloisEqPred928 := by
  intro D U y a convexMeasureDef_126 ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := artin_galois_eq_of_separable_lem convexMeasureDef_126.1 ((val_fld_3346 D _ y).2 convexMeasureDef_126).2.1.ge
  replace d := linear_recurrence_exists_of_separable_lem d
  rw [linear_recurrence_iff_lem_44]
  refine ⟨fun b h t p => ?_, fun b h => linear_recurrence_mem_lem_116 s d (submodule_iff_lem_76.1 N) (submodule_le_lem_132 m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := linear_recurrence_exists_lem_66 (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [matrix_eq_lem_1910, ← val_mem_lem_58 (c v), matrix_eq_lem_1910 v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.polynomial_rings_dvd_of_mvpoly_poly_lem fun v => matrix_linear_eq_lem_4540 (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← val_mem_lem_58 (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((matrix_eq_lem_1636 t b v).trans (congrArg _ ?_))) v trivial
    rw [matrixLinearDef_2, e b h, e v q, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, o, o, ← mul_assoc, (c b).eq]
  · rw [← linear_recurrence_iff_lem_44]
    refine (submodule_le_lem_38 (W := coreArithmeticDef_62 D U ⊔ D.cen (coreArithmeticDef_62 D U))).2 (fun v o => ?_) (convex_measure_iff_lem_52.2 fun φ => r _ (val_exists_lem φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (matrixLinearDef_828 D.n) v c).symm ▸ Submodule.add_mem_sup (submodule_le_lem_132 p) (submodule_le_lem_132 q)
theorem linear_recurrence_eq_lem_20 (val_fld_3346 : F.PolynomialRingsNs1912) (prod_eq_of_matrix_sum_lem : IsSubmoduleSumIffPred4) : IsSeparableLePred2 := by
  refine fun D U y a convexMeasureDef_126 N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := artin_galois_eq_of_separable_lem convexMeasureDef_126.1 ((val_fld_3346 D _ y).2 convexMeasureDef_126).2.1.ge
  have d := linear_recurrence_exists_of_separable_lem sep
  replace N := submodule_iff_lem_76.1 N
  generalize core_arithmetic_le_lem (coreArithmeticDef_62 D U) = S at *
  obtain ⟨-, E, e1, e2, matrix_linear_eq_lem_9940, -⟩ := prod_eq_of_matrix_sum_lem D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (linear_recurrence_eq_zero_lem_24 k))
  have o := fun ε p b (m : b ∈ S) k => mvpoly_poly_eq_lem (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := linear_recurrence_exists_lem_88 D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => linear_recurrence_eq_zero_lem_76 (by
    rw [matrix_linear_eq_lem_7996, sub_mulVec, q, linear_recurrence_exists_lem_12 D.mem t1 q, sub_self])
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_exists_lem_22 (z := b - t) s.sub (fun w => s.matrix_linear_eq_zero_lem_434) fun w q => by
    rw [matrix_linear_eq_lem_7996, sub_mulVec]; exact sub_mem (s.sub b m w q) (artin_galois_exists_of_submodule_lem t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (linear_recurrence_eq_zero_of_matrix_lem_6 s (submodule_iff_lem_104.2 fun w q => linear_recurrence_eq_zero_lem_76 (core_arithmetic_eq_lem_20322 w q).2) fun v q => by
    rw [matrixLinearDef_2, matrix_linear_eq_lem_2948, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((linear_recurrence_eq_zero_lem_96 (z v (submodule_iff_lem_104.1 q b m)) matrix_linear_le_lem_2088).trans (s.convex_measure_exists_lem_240 v (submodule_iff_lem_104.1 q) u u1).symm))
  have k' := z a (linear_recurrence_eq_zero_lem_76 k)
  obtain rfl := sub_eq_zero.1 (s.matrix_linear_eq_zero_lem_434 u1 (matrix_linear_eq_lem_4540 d N k' fun v p q => by
    rw [matrixLinearDef_2, matrix_linear_eq_lem_12614, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (matrix_linear_eq_of_mvpoly_poly_lem_274 (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left matrix_linear_le_lem_2088) (o ε r v p q) (by
        rw [← mul_add, ← matrix_linear_eq_lem_7480]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ a) := (Submodule.span_le (p := (mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (matrix_linear_eq_lem_9940.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := linear_recurrence_exists_lem_110 p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← val_mem_lem_58 (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := linear_recurrence_eq_zero_lem_92 (M := (ε * ad D.L ℂ b - M) * ε) d t2 (linear_recurrence_eq_zero_lem_24 k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact linear_recurrence_eq_zero_lem_10 (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end PureShimura.ArtinGaloisNs896.WittSubspaceNs1172
