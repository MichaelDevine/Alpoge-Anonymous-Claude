import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.WittSubspace.MatrixLinearNs1720Iff160

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix Polynomial Filter Topology PureShimura.L Module
open scoped PureShimura.E.MatrixLinearNs1720

section
variable {n : ℕ}

theorem finrank_matrix_le_lem {K : Type} [Field K] (B : CoreArithmeticNs1920 n K) :
    finrank K (LinearMap.ker (Matrix.toLin' B)) ≤ B.charpoly.natTrailingDegree := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  apply Submodule.finrank_mono
  intro x hx
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by simpa using hx⟩

theorem matrix_eq_zero_lem_252 {K : Type} [Field K] (B : CoreArithmeticNs1920 n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    ∀ (k : ℕ) (x : IsPolynomialRingsEqPred490 n K), (Matrix.toLin' B ^ k) x = 0 → B *ᵥ x = 0 := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ k ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply] at hx
    exact h x (by have := ih _ hx; simpa using this)

theorem finrank_matrix_eq_lem_4 {K : Type} [Field K] (B : CoreArithmeticNs1920 n K) (h : ∀ x, B *ᵥ B *ᵥ x = 0 → B *ᵥ x = 0) :
    B.charpoly.natTrailingDegree = finrank K (LinearMap.ker (Matrix.toLin' B)) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have e : Module.End.maxGenEigenspace (Matrix.toLin' B) 0 = LinearMap.ker (Matrix.toLin' B) := by
    apply le_antisymm
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [zero_smul, sub_zero] at hk
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      exact matrix_eq_zero_lem_252 B h k x hk
    · intro x hx
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simpa using hx⟩
  rw [e]

theorem coeff_ne_zero_of_ideal_deriv_lem (f : ℤ[X]) (d : ℕ) (h0 : f.eval 0 = 0) (hd : 0 < d)
    (hs : (d : ℤ[X]) ∈ Ideal.span {f, derivative f}) :
    ∃ g : ℤ[X], f = X * g ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := (Polynomial.X_dvd_iff (f := f)).2 (by rwa [coeff_zero_eq_eval_zero])
  refine ⟨g, hg, fun matrixLinearDef_936 => ?_⟩
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hs
  have e := congrArg (eval 0) huv
  rw [hg] at e
  simp [derivative_mul, ← coeff_zero_eq_eval_zero, matrixLinearDef_936] at e
  omega

theorem coeff_eq_zero_lem_152 {K : Type} [Field K] [CharZero K] (A : CoreArithmeticNs1920 n K) (f g : ℤ[X]) (hfg : f = X * g)
    (matrixLinearDef_936 : g.coeff 0 ≠ 0) (hA : aeval A f = 0) :
    (∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) ∧ (∀ z, A *ᵥ (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = 0) ∧
      (∀ z, A *ᵥ z = 0 → (((g.coeff 0 : K))⁻¹ • aeval A g) *ᵥ z = z) := by
  have e1 : A * aeval A g = 0 := by
    have := congrArg (aeval A) hfg
    simpa [hA] using this.symm
  have e2 : aeval A g * A = 0 := by
    have := congrArg (aeval A) (hfg.trans (mul_comm _ _))
    simpa [hA] using this.symm
  have c0 : ((g.coeff 0 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 matrixLinearDef_936
  have matrix_linear_eq_lem_9940 : ∀ z, A *ᵥ z = 0 → aeval A g *ᵥ z = ((g.coeff 0 : ℤ) : K) • z := by
    intro z hz
    have key : aeval A g = aeval A g.divX * A + algebraMap ℤ (CoreArithmeticNs1920 n K) (g.coeff 0) := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add g]
      simp
    rw [key]
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add]
    rw [Algebra.algebraMap_eq_smul_one, ← Int.cast_smul_eq_zsmul K, Matrix.smul_mulVec, one_mulVec]
  refine ⟨fun x hx => ?_, fun z => ?_, fun z hz => ?_⟩
  · have k := congrArg (· *ᵥ x) e2
    simp only [← mulVec_mulVec, zero_mulVec] at k
    rw [matrix_linear_eq_lem_9940 _ hx] at k
    exact (smul_eq_zero.1 k).resolve_left c0
  · rw [mulVec_mulVec, Matrix.mul_smul, e1, smul_zero, zero_mulVec]
  · rw [Matrix.smul_mulVec, matrix_linear_eq_lem_9940 z hz, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem linear_recurrence_eq_lem_796 {K : Type} [Field K] (A : CoreArithmeticNs1920 n K) (p : K[X]) (b : IsPolynomialRingsEqPred490 n K) (hb : A *ᵥ b = 0) :
    aeval A p *ᵥ b = p.eval 0 • b := by
  have key : aeval A p = aeval A p.divX * A + algebraMap K (CoreArithmeticNs1920 n K) (p.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add p]
    simp
  rw [key, coeff_zero_eq_eval_zero]
  simp only [add_mulVec, ← mulVec_mulVec, hb, mulVec_zero, zero_add]
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec]

theorem linear_recurrence_eq_lem_856 {L : MatrixMatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem linear_recurrence_eq_lem_604 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (B : CoreArithmeticNs1920 n R) (p : R[X]) :
    aeval (B.map (algebraMap R S)) p = (aeval B p).map (algebraMap R S) := by
  have := Polynomial.aeval_algHom_apply ((Algebra.ofId R S).mapMatrix (m := Fin n)) B p
  exact this

open PureShimura.E.MatrixLinearNs1720 NormedSpace in
theorem linear_recurrence_eventually_of_prime_lem {l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {a : IsPolynomialRingsEqPred490 n ℚ_[l]} (P : CoreArithmeticNs1920 n ℚ_[l])
    (h : ∀ x, ad L ℚ_[l] a *ᵥ ad L ℚ_[l] a *ᵥ x = 0 → ad L ℚ_[l] a *ᵥ x = 0)
    (PolynomialRingsNs244 : ∀ z, ad L ℚ_[l] a *ᵥ P *ᵥ z = 0) (BinaryPolynomial : ∀ z, ad L ℚ_[l] a *ᵥ z = 0 → P *ᵥ z = z) :
    ∀ᶠ t in 𝓝 a, ∃ (v v' : CoreArithmeticNs1920 n ℚ_[l]) (w : IsPolynomialRingsEqPred490 n ℚ_[l]), MatrixLinearNs2814 L v ∧ v * v' = 1 ∧ t = v *ᵥ (a + P *ᵥ w) := by
  have inj : ∀ z, (P - ad L ℚ_[l] a) *ᵥ z = 0 → z = 0 := fun z hz => by
    rw [sub_mulVec, sub_eq_zero] at hz
    have k := h z (hz ▸ PolynomialRingsNs244 z)
    rw [← BinaryPolynomial z k, hz, k]
  obtain ⟨c1, f, f1, f2⟩ := deriv_eq_lem_76 (matrixDef_478 L ℚ_[l]) P a
  have sj : f.toLinearMap.range = ⊤ := LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun z hz => inj z (by
      rw [sub_mulVec, sub_eq_add_neg, ← matrix_eq_lem_1910]; exact (f1 z).symm.trans hz)))
  have m := f2.map_nhds_eq_of_surj sj
  simp only [map_zero, exp_zero, mulVec_zero, add_zero, one_mulVec] at m
  rw [← m, eventually_map]
  have linear_recurrence_eq_lem_486 := Metric.tendsto_nhds.1 c1 1 one_pos
  have linear_recurrence_eq_lem_500 := Metric.tendsto_nhds.1 ((matrixDef_478 L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (abelianHeightsDef_526 (l := l)) 2)
  filter_upwards [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500] with v d1 d2
  simp only [map_zero, exp_zero, dist_eq_norm, sub_zero] at d1 d2
  obtain ⟨v', e, -, -⟩ := core_arithmetic_prop_lem_1014 d1
  exact ⟨_, v', v, matrix_eq_lem_780 (y := v) d2.le, e, rfl⟩

theorem coeff_eventually_of_prime_lem {l : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} (A : CoreArithmeticNs1920 n ℚ_[l]) (a0 : IsPolynomialRingsEqPred490 n ℚ_[l]) (hA : A = ad L ℚ_[l] a0)
    (P : CoreArithmeticNs1920 n ℚ_[l]) (matrixLinearDef_1370 : ∀ x, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) (PolynomialRingsNs244 : ∀ z, A *ᵥ P *ᵥ z = 0)
    (BinaryPolynomial : ∀ z, A *ᵥ z = 0 → P *ᵥ z = z) (m : ℕ) (artinGaloisDef_970 : m ≤ A.charpoly.natTrailingDegree)
    (h_step_hyp_51736 : ∀ w b, A *ᵥ b = 0 → ad L ℚ_[l] (a0 + P *ᵥ w) *ᵥ b = 0) :
    ∀ᶠ t in 𝓝 a0, ∀ k < m, (ad L ℚ_[l] t).charpoly.coeff k = 0 := by
  subst hA
  filter_upwards [linear_recurrence_eventually_of_prime_lem P matrixLinearDef_1370 PolynomialRingsNs244 BinaryPolynomial] with t ⟨v, v', w, core_arithmetic_eq_lem_15176, e, ht⟩ k hk
  have mvpoly_poly_eq_lem_1066 : (ad L ℚ_[l] t).charpoly = (ad L ℚ_[l] (a0 + P *ᵥ w)).charpoly := by
    rw [ht, core_arithmetic_eq_lem_15176.matrix_linear_eq_lem_11628 e]
    have := Matrix.charpoly_units_conj (⟨v, v', e, mul_eq_one_comm.1 e⟩ : (CoreArithmeticNs1920 n ℚ_[l])ˣ) (ad L ℚ_[l] (a0 + P *ᵥ w))
    rw [Units.val_mk, Matrix.inv_eq_right_inv e] at this
    exact this
  rw [mvpoly_poly_eq_lem_1066]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  calc k < m := hk
    _ ≤ (ad L ℚ_[l] a0).charpoly.natTrailingDegree := artinGaloisDef_970
    _ = finrank ℚ_[l] (LinearMap.ker (Matrix.toLin' (ad L ℚ_[l] a0))) := finrank_matrix_eq_lem_4 _ matrixLinearDef_1370
    _ ≤ _ := Submodule.finrank_mono fun b hb => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hb ⊢; exact h_step_hyp_51736 w b hb
    _ ≤ _ := finrank_matrix_le_lem _

theorem linear_recurrence_eq_zero_lem {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {B : ℕ} {a : IsPolynomialRingsEqPred490 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : MatrixLinearNs862 D 𝔱 B a f d)
    (K : Type) [Field K] [CharZero K] : aeval (ad D.L K (fun i => (a i : K))) f = 0 := by
  have e : ad D.L K (fun i => (a i : K)) = (ad D.L ℤ a).map (algebraMap ℤ K) := by rw [linear_recurrence_eq_lem_856]; simp
  rw [e, linear_recurrence_eq_lem_604, T.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.1]
  simp

theorem finrank_eq_lem_158 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {B : ℕ} {a : IsPolynomialRingsEqPred490 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : MatrixLinearNs862 D 𝔱 B a f d) :
    finrank ℚ 𝔱 = (ad D.L ℚ (submoduleDef_248 a)).charpoly.natTrailingDegree := by
  obtain ⟨g, hfg, matrixLinearDef_936⟩ := coeff_ne_zero_of_ideal_deriv_lem f d T.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.1 T.artin_galois_exists_lem_598.1 T.artin_galois_exists_lem_598.2.2
  obtain ⟨matrixLinearDef_1370, -, -⟩ := coeff_eq_zero_lem_152 (ad D.L ℚ (submoduleDef_248 a)) f g hfg matrixLinearDef_936 (linear_recurrence_eq_zero_lem T ℚ)
  rw [finrank_matrix_eq_lem_4 _ matrixLinearDef_1370]
  have e : 𝔱 = LinearMap.ker (Matrix.toLin' (ad D.L ℚ (submoduleDef_248 a))) := by
    ext b
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (T.ker b).1
  exact congrArg (fun V : MatrixLinearNs1520 D.n => finrank ℚ V) e

theorem finrank_coeff_eventually_lem {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {B : ℕ} {a : IsPolynomialRingsEqPred490 D.n ℤ} {f : ℤ[X]} {d : ℕ} (T : MatrixLinearNs862 D 𝔱 B a f d) :
    ∀ᶠ t in 𝓝 (fun i => (a i : ℚ_[2])), ∀ k < finrank ℚ 𝔱, (ad D.L ℚ_[2] t).charpoly.coeff k = 0 := by
  obtain ⟨g, hfg, matrixLinearDef_936⟩ := coeff_ne_zero_of_ideal_deriv_lem f d T.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.1 T.artin_galois_exists_lem_598.1 T.artin_galois_exists_lem_598.2.2
  obtain ⟨A, hA⟩ : ∃ A, A = ad D.L ℚ_[2] (fun i => (a i : ℚ_[2])) := ⟨_, rfl⟩
  obtain ⟨mvpolyPolyDef_588, h_lt_hyp_1438⟩ : ∃ mvpolyPolyDef_588, mvpolyPolyDef_588 = ad D.L ℚ (submoduleDef_248 a) := ⟨_, rfl⟩
  obtain ⟨matrixLinearDef_1370, PolynomialRingsNs244, BinaryPolynomial⟩ := coeff_eq_zero_lem_152 A f g hfg matrixLinearDef_936 (hA ▸ linear_recurrence_eq_zero_lem T ℚ_[2])
  obtain ⟨-, h_step_hyp_55068, -⟩ := coeff_eq_zero_lem_152 mvpolyPolyDef_588 f g hfg matrixLinearDef_936 (h_lt_hyp_1438 ▸ linear_recurrence_eq_zero_lem T ℚ)
  have h_eq_hyp_7572 : A = mvpolyPolyDef_588.map (algebraMap ℚ ℚ_[2]) := by rw [hA, h_lt_hyp_1438, linear_recurrence_eq_lem_856]; simp [submoduleDef_248]
  have artinGaloisDef_970 : finrank ℚ 𝔱 ≤ A.charpoly.natTrailingDegree := by
    rw [finrank_eq_lem_158 T, ← h_lt_hyp_1438, h_eq_hyp_7572, Matrix.charpoly_map]
    exact le_natTrailingDegree ((Matrix.charpoly_monic _).map _).ne_zero fun j hj => by
      rw [coeff_map, coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  have log_height_finrank_le_lem_62 : ∀ k : IsPolynomialRingsEqPred490 D.n ℚ, mvpolyPolyDef_588 *ᵥ k = 0 → ∀ b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) *ᵥ b = 0 := by
    intro k hk b hb
    have hmem := (T.ker k).2 ((T.ker k).1.2 (h_lt_hyp_1438 ▸ hk))
    rw [← h_lt_hyp_1438] at hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, h_le_hyp_9426⟩ := hmem
    have hp : aeval mvpolyPolyDef_588 p = ad D.L ℚ k := h_le_hyp_9426
    by_cases linear_recurrence_eq_lem_476 : k = 0
    · subst linear_recurrence_eq_lem_476; simp [ad]
    have h1 : p.eval 0 • k = 0 := by rw [← linear_recurrence_eq_lem_796 mvpolyPolyDef_588 p k hk]; exact (congrArg (· *ᵥ k) hp).trans (matrix_linear_eq_zero_lem_986 k)
    have hp0 : p.eval 0 = 0 := (smul_eq_zero.1 h1).resolve_right linear_recurrence_eq_lem_476
    have h2 : ad D.L ℚ_[2] (fun i => algebraMap ℚ ℚ_[2] (k i)) = aeval A (p.map (algebraMap ℚ ℚ_[2])) := by
      rw [← linear_recurrence_eq_lem_856, ← hp, aeval_map_algebraMap, h_eq_hyp_7572, linear_recurrence_eq_lem_604]
    rw [h2, linear_recurrence_eq_lem_796 A _ b hb, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, hp0, map_zero, zero_smul]
  obtain ⟨PQ, hPQ⟩ : ∃ PQ : CoreArithmeticNs1920 D.n ℚ, PQ = (((g.coeff 0 : ℤ) : ℚ))⁻¹ • aeval mvpolyPolyDef_588 g := ⟨_, rfl⟩
  have hP : ((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g = PQ.map (algebraMap ℚ ℚ_[2]) := by
    have hM : aeval A g = (aeval mvpolyPolyDef_588 g).map (algebraMap ℚ ℚ_[2]) := by
      rw [← aeval_map_algebraMap ℚ, h_eq_hyp_7572, linear_recurrence_eq_lem_604, aeval_map_algebraMap]
    ext i j
    simp [hPQ, hM]
  have h_step_hyp_51736 : ∀ w b, A *ᵥ b = 0 →
      ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + (((g.coeff 0 : ℚ_[2]))⁻¹ • aeval A g) *ᵥ w) *ᵥ b = 0 := by
    intro w b hb
    rw [matrix_linear_eq_lem_13338, map_add, add_mulVec, ← matrix_linear_eq_lem_13338, ← hA, hb, zero_add, hP]
    let Ψ : IsPolynomialRingsEqPred490 D.n ℚ_[2] →ₗ[ℚ_[2]] IsPolynomialRingsEqPred490 D.n ℚ_[2] :=
      { toFun := fun v => matrixDef_478 D.L ℚ_[2] v *ᵥ b
        map_add' := fun x y => by simp [map_add, add_mulVec]
        map_smul' := fun r x => by simp [map_smul, smul_mulVec] }
    have hr : LinearMap.range (PQ.map (algebraMap ℚ ℚ_[2])).mulVecLin ≤ LinearMap.ker Ψ := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj : mvpolyPolyDef_588 *ᵥ (fun i => PQ i j) = 0 := by
        have := h_step_hyp_55068 (Pi.single j 1)
        rw [← hPQ, mulVec_single_one] at this
        exact this
      have := log_height_finrank_le_lem_62 _ hj b hb
      exact this
    exact hr ⟨w, rfl⟩
  exact coeff_eventually_of_prime_lem A _ hA _ matrixLinearDef_1370 PolynomialRingsNs244 BinaryPolynomial _ artinGaloisDef_970 h_step_hyp_51736

theorem finrank_le_lem_334 {D : PolynomialRingsNs280} {𝔱 val_fld_846 : MatrixLinearNs1520 D.n} {B B' : ℕ} {a a' : IsPolynomialRingsEqPred490 D.n ℤ} {f f' : ℤ[X]} {d d' : ℕ}
    (T : MatrixLinearNs862 D 𝔱 B a f d) (T' : MatrixLinearNs862 D val_fld_846 B' a' f' d') : finrank ℚ 𝔱 ≤ finrank ℚ val_fld_846 := by
  rw [finrank_eq_lem_158 T']
  obtain ⟨u, hu⟩ : ∃ u : IsPolynomialRingsEqPred490 D.n ℚ, u = submoduleDef_248 a' - submoduleDef_248 a := ⟨_, rfl⟩
  have hc : Tendsto (fun j : ℕ => (fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i)))
      atTop (𝓝 (fun i => (a i : ℚ_[2]))) := by
    have h0 := PureShimura.E.MatrixLinearNs1720.core_arithmetic_ne_zero_lem_778 (l := 2)
    have hcont : Continuous fun s : ℚ_[2] => (fun i => (a i : ℚ_[2])) + s • (fun i => algebraMap ℚ ℚ_[2] (u i)) := by
      fun_prop
    have h1 := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def] using h1
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := eventually_atTop.1 (hc.eventually (finrank_coeff_eventually_lem T))
  refine le_natTrailingDegree (Matrix.charpoly_monic _).ne_zero fun k hk => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin D.n) (Fin D.n) ℚ[X],
      M = (ad D.L ℚ (submoduleDef_248 a)).map C + (X : ℚ[X]) • (ad D.L ℚ u).map C := ⟨_, rfl⟩
  have hQ : ∀ s : ℚ, (M.charpoly.coeff k).eval s = (ad D.L ℚ (submoduleDef_248 a + s • u)).charpoly.coeff k := by
    intro s
    have e1 : (M.charpoly.coeff k).eval s = (M.charpoly.map (evalRingHom s)).coeff k := by
      rw [coeff_map, coe_evalRingHom]
    have e2 : M.map (evalRingHom s) = ad D.L ℚ (submoduleDef_248 a + s • u) := by
      rw [matrix_linear_eq_lem_13338, map_add, map_smul, ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, hM]
      ext i j
      (simp; ring)
    rw [e1, ← Matrix.charpoly_map, e2]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j ≥ J, (M.charpoly.coeff k).eval ((2 : ℚ) ^ j) = 0 := by
    intro j hj
    rw [hQ]
    have h := matrix_eq_zero_lem_168 j hj k hk
    have matrix_linear_eq_lem_9940 : ad D.L ℚ_[2] ((fun i => (a i : ℚ_[2])) + ((2 : ℚ_[2]) ^ j) • (fun i => algebraMap ℚ ℚ_[2] (u i))) =
        (ad D.L ℚ (submoduleDef_248 a + (2 : ℚ) ^ j • u)).map (algebraMap ℚ ℚ_[2]) := by
      rw [linear_recurrence_eq_lem_856]
      congr 1
    rw [matrix_linear_eq_lem_9940, Matrix.charpoly_map, coeff_map] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ ℚ_[2]).injective).1 h
  have hinf : Set.Infinite {x | IsRoot (M.charpoly.coeff k) x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := fun j : ℕ => (2 : ℚ) ^ (j + J)) ?_)
    · rintro _ ⟨j, rfl⟩
      exact witt_subspace_prop_of_mvpoly_poly_lem_138 _ (Nat.le_add_left J j)
    · intro x y hxy
      have := pow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hxy
      omega
  have h1 := hQ 1
  rw [eq_zero_of_infinite_isRoot _ hinf, eval_zero, one_smul, hu, add_sub_cancel] at h1
  exact h1.symm

theorem linear_recurrence_eq_lem_86 : IsDiffLePred := fun _ _ _ _ _ _ _ _ _ _ _ T T' => le_antisymm (finrank_le_lem_334 T T') (finrank_le_lem_334 T' T)

end
end PureShimura.ArtinGaloisNs896
