import Proofs.MatrixLinear.ArtinGaloisNs2926MatrixLinearEq
import Proofs.SchemesCurves.TCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
open PureShimura.SchemesCurvesNs
open MatrixLinearNs806 (CoreArithmeticNs3900 artinGaloisDef_8 injDef_100 matrix_eq_lem_62 core_arithmetic_eq_of_matrix_lem_304 matrix_inj_eq_lem_12 core_arithmetic_eq_lem_19852 matrix_linear_exists_of_coprime_lem_2 matrix_zmod_iff_lem_18 matrix_iff_lem_62 matrix_linear_eq_of_matrix_lem_1010 matrix_eq_lem_186 inj_tot_deg_eq_lem)

section
variable {p n : ℕ} {v : CoreArithmeticNs226 p} {π : ℂ} {l m o : Type}
open NumberField in
theorem artin_galois_exists_lem_1026 (K : CoreArithmeticNs2402) (f : FiniteDimensional ℚ K) : ComplexAnalyticNs6 fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine core_arithmetic_eq_of_prime_lem_18 (matrix_linear_prop_of_prime_lem_28 fun i => combinatorics_graph_mem_lem_370 (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ ArtinGaloisNs912 v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ ArtinGaloisNs912 v := fun x m m' => by
    obtain ⟨f, linear_recurrence_eq_lem_96, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero linear_recurrence_eq_lem_96 z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := TensorLiouvilleNs16.T.core_arithmetic_eq_lem_236 v.V A (fun a h => TensorLiouvilleNs16.T.core_arithmetic_mem_lem_168 h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), val_mem_of_prime_lem hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (combinatorics_graph_ne_zero_of_prime_val_lem hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem coprime_prod_exists_of_prime_lem (hp : p.Prime) {α : CoreArithmeticNs1920 n ℚ} (h : MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, matrixMatrixDef_106 A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, artin_galois_iff_lem_806.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (prime_exists_lem_40 (v := v) hp (Eq.trans_lt (congrArg _ ?_) (matrix_linear_le_lem_2338 (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def PolynomialRingsNs1866 (v : CoreArithmeticNs226 p) (π : ℂ) (X : Matrix l m ℂ) : Prop := MatrixLinearNs36 v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem PolynomialRingsNs1866.add (h : PolynomialRingsNs1866 v π X) (k : PolynomialRingsNs1866 v π Y) : PolynomialRingsNs1866 v π (X + Y) := by rw [PolynomialRingsNs1866, smul_add]; exact MatrixLinearNs36.add h k
theorem PolynomialRingsNs1866.core_arithmetic_prop_lem_12 (h : PolynomialRingsNs1866 v π X) (k : PolynomialRingsNs1866 v π Y) : PolynomialRingsNs1866 v π (X - Y) := by rw [PolynomialRingsNs1866, smul_sub]; exact MatrixLinearNs36.core_arithmetic_prop_lem_12 h k
theorem PolynomialRingsNs1866.r [Fintype m] {A : Matrix m o ℂ} (h : PolynomialRingsNs1866 v π X) (k : MatrixLinearNs36 v.V.toSubring A) : PolynomialRingsNs1866 v π (X * A) := by
  rw [PolynomialRingsNs1866, ← Matrix.smul_mul]; exact MatrixLinearNs36.mul h k
theorem PolynomialRingsNs1866.q [Fintype l] {A : Matrix o l ℂ} (h : PolynomialRingsNs1866 v π X) (k : MatrixLinearNs36 v.V.toSubring A) : PolynomialRingsNs1866 v π (A * X) := by
  rw [PolynomialRingsNs1866, ← Matrix.mul_smul]; exact MatrixLinearNs36.mul k h
theorem artin_galois_eq_lem_10228 {N : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 N A B) : PolynomialRingsNs1866 v N (coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) - coeff_deg_sum_mem_lem (matrixMatrixDef_106 B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (coeff_deg_sum_mem_lem (matrixMatrixDef_106 A) - coeff_deg_sum_mem_lem (matrixMatrixDef_106 B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem val_ne_zero_lem_80 {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem artin_galois_ne_zero_of_val_lem_6 {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {p : ℕ} {v : CoreArithmeticNs226 p} {θ : CoreArithmeticNs1920 D.n ℚ} {a : IsPolynomialRingsEqPred490 D.n ℚ}
theorem artin_galois_eq_lem_9362 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : CoreArithmeticNs1920 D.n R} (h : L.MatrixLinearNs2814 D.L g) : L.MatrixLinearNs2814 D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * matrixDef_478 D.L S (Pi.single i 1) = matrixDef_478 D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (matrix_sum_eq_lem_132 f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((matrix_sum_eq_lem_132 f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_664 {θ'} (m : D.y₀ ∈ matrixLinearDef_666 𝔱) (h : L.MatrixLinearNs2814 D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (submoduleMatrixMatrixDef_2 θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 θ).mulVecLin .id)).2
      (fun a k => (matrix_eq_lem_1592 θ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (artin_galois_eq_lem_9362 (Rat.castHom ℝ) h).matrix_linear_nonempty_lem_12 ((matrix_eq_lem_2850 ..).symm.trans ((congrArg _ i).trans matrix_eq_lem_870))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem IsNormLePred22 (A : CoreArithmeticNs1920 D.n ℚ) (x) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (A *ᵥ x)) = coeff_deg_sum_mem_lem A *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) := (congrArg mvpoly_poly_eq_lem_10 (matrix_eq_lem_1592 A x)).symm.trans (matrix_prime_coprime_eq_lem A _)
theorem matrix_deriv_coeff_eq_lem (x : IsPolynomialRingsEqPred490 D.n ℚ) : coeff_deg_sum_mem_lem (ad D.L ℚ x) = ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) := matrix_sum_eq_lem_132 (Rat.castHom ℂ) x
theorem combinatorics_graph_iff_lem_90 {A B : CoreArithmeticNs1920 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ core_arithmetic_le_lem 𝔱, coeff_deg_sum_mem_lem A *ᵥ x = coeff_deg_sum_mem_lem B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem A).mulVecLin (coeff_deg_sum_mem_lem B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (IsNormLePred22 A a).symm.trans ((congrArg (fun x => mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) (h a m)).trans (IsNormLePred22 B a)))
theorem matrix_linear_eq_lem_3184 (ρ : ArtinGaloisNs2632 D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.MatrixLinearNs2814 D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := LinearRecurrenceNs94.log_norm_eventually_lem_2 ρ.wt (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 w))
    rw [← matrix_deriv_coeff_eq_lem, ← IsNormLePred22, ← matrix_deriv_coeff_eq_lem, ← IsNormLePred22, ← IsNormLePred22, ← IsNormLePred22] at this
    simpa [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996, mulVec_add, mulVec_sub, z]
  simp only [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem artin_galois_eq_lem_10258 (convexMeasureDef_652 : IsPolySeparableInjExistsPred) : IsCoprimeExistsPred6 := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := convexMeasureDef_652 D 𝔱 o
  obtain ⟨E, E', t, i, h_step_hyp_49130, h_eq_hyp_766, coreArithmeticDef_222, dg⟩ := matrix_linear_exists_lem_1150 ρ
  obtain ⟨P, p1, p2⟩ := MatrixLinearNs806.proj 𝔱
  obtain ⟨d₀, P', -, d0, coreArithmeticDef_660, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_184 P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have core_arithmetic_eq_lem_20068 := (MatrixLinearNs36.mul (M := Eᵀ) (fun x y => h_step_hyp_49130 y x) det_mem_lem_8).mul h_step_hyp_49130
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (artin_galois_exists_lem_1026 (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (prime_eq_lem_224 (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_9710 (matrix_linear_lt_lem_378 (d₀ + 2))
    (matrix_linear_eq_lem_9710 (submodule_mem_of_matrix_lem_14 h_step_hyp_49130) (submodule_mem_of_matrix_lem_14 h_eq_hyp_766))) (matrix_linear_eq_lem_9710 (matrix_linear_eq_lem_5476 fun x => matrix_linear_eq_lem_5476 fun y => matrix_linear_mem_lem_1012 (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (matrix_linear_eq_lem_9710 (submodule_mem_of_matrix_lem_14 (combinatorics_graph_eq_of_matrix_lem_90 P)) (matrix_linear_eq_lem_5476 fun x => matrix_linear_eq_lem_5476 fun y => matrix_linear_mem_lem_1012 (AlgebraicNumbers.inv_mem (core_arithmetic_eq_lem_20068 x y))))))))
        fun p v hp ⟨ap, ⟨matrix_linear_mem_of_mvpoly_poly_lem_134, a, a'⟩, abs_ne_zero_lem_124, coreArithmeticDef_2466, polynomial_rings_eq_lem_6780⟩ u u' j w abs_exists_lem_148 => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (h_step_hyp_49130 _ _), mem_algebraicClosure_iff'.1 (h_eq_hyp_766 _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ val_mem_of_prime_lem hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have core_arithmetic_eq_lem_20322 : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have MatrixLinearNs996 := pow_pos hp.pos (j + 1)
  have h_eq_hyp_8246 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := matrix_linear_le_lem_2338 (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ h_eq_hyp_8246] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ MatrixLinearNs996 (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : CoreArithmeticNs1920 D.n ℂ}, PolynomialRingsNs1866 v (p ^ (j + 1) : ℕ) X → PolynomialRingsNs1866 v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have artin_galois_eq_lem_8148 := fun σ => dg _ _ (ρ.wt σ)
  have absDef_232 : ∀ x ∈ core_arithmetic_le_lem 𝔱, coeff_deg_sum_mem_lem P *ᵥ x = x := fun x m => (combinatorics_graph_iff_lem_90 (B := 1) (by simpa using p2) x m).trans (by rw [matrix_mem_lem_142, one_mulVec])
  have poly_eq_zero_of_matrix_sum_lem : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : CoreArithmeticNs1920 D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ ArtinGaloisNs3002 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, coeff_deg_sum_mem_lem θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (val_lt_lem_176 (h σ).2.1.le) (one_mem _)) (val_lt_lem_176 (by simp [(h σ).2.2]))) (abs_ne_zero_lem_124 _ _))
    have matrixLinearDef_184 := (o.1.2.1 _).1 (p1 (submoduleDef_248 b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, coeff_deg_sum_mem_lem (ad D.L ℚ (P *ᵥ submoduleDef_248 b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (P *ᵥ submoduleDef_248 b))) (σ, 1), fun k => matrix_deriv_coeff_eq_lem _ ▸ (LinearRecurrenceNs94.tor ρ.wt fun σ => by
        rw [matrix_eq_lem_1910, ← matrix_deriv_coeff_eq_lem, combinatorics_graph_iff_lem_90 (B := 0) (by simpa using matrixLinearDef_184) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : coeff_deg_sum_mem_lem P *ᵥ y = (N : ℂ)⁻¹ • (x - mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (P *ᵥ submoduleDef_248 b))) := by
        rw [IsNormLePred22, ← congrArg (· - _) (absDef_232 x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, h_eq_hyp_8246])
      have := MatrixLinearNs36.ad (L := D.L) (coreArithmeticDef_2466.suppCoeffDef m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (P *ᵥ submoduleDef_248 b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_7996, ← matrix_deriv_coeff_eq_lem, x, sum_mem_lem_2116, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), matrix_linear_iff_lem_1086 i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := artin_galois_ne_zero_of_val_lem_6 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (val_ne_zero_lem_80 (x := 2 / (s' σ + 1)) (by simp [h2, core_arithmetic_eq_lem_20322]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (val_ne_zero_lem_80 (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, core_arithmetic_eq_lem_20322])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : CoreArithmeticNs1920 D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, coeff_deg_sum_mem_lem X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem X) ∧ ∀ k, coeff_deg_sum_mem_lem X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => artin_galois_ne_zero_of_val_lem_6 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (matrix_linear_iff_lem_1086 i a a').2 fun k => val_lt_lem_176 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (artin_galois_ne_zero_of_val_lem_6 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← matrix_eq_lem_2252, r, matrix_mem_lem_142, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ submoduleDef_248 b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show coeff_deg_sum_mem_lem (1 - _) = coeff_deg_sum_mem_lem 1 - coeff_deg_sum_mem_lem _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, matrix_mem_lem_142, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := matrix_linear_eq_lem_3184 ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ submoduleDef_248 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ submoduleDef_248 b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, matrixLinearDef_184 a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, coeff_deg_sum_mem_lem ((1 - ad D.L ℚ (P *ᵥ submoduleDef_248 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ submoduleDef_248 b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [matrix_eq_lem_2252, show coeff_deg_sum_mem_lem (1 + _) = coeff_deg_sum_mem_lem 1 + coeff_deg_sum_mem_lem _ from map_add (Rat.castHom ℂ).mapMatrix _ _, matrix_mem_lem_142, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ submoduleDef_248 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ submoduleDef_248 b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := coprime_prod_exists_of_prime_lem hp m1
    obtain ⟨d', matrixLinearDef_936, g1, A', g2⟩ := coprime_prod_exists_of_prime_lem hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, complex_analytic_iff_lem_66.2 ⟨mul_pos e0 matrixLinearDef_936, r1, polynomial_rings_eq_of_mvpoly_poly_lem_664 o.1.1.2.2 g r1 f, polynomial_rings_eq_of_mvpoly_poly_lem_664 o.1.1.2.2 (g.core_arithmetic_eq_lem_90 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [matrix_eq_lem_2158, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [matrix_eq_lem_2158, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := artin_galois_ne_zero_of_val_lem_6 (h σ).2.2
    have := artin_galois_ne_zero_of_val_lem_6 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (val_lt_lem_176 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, artinGaloisDef_8 u *ᵥ MatrixLinearNs806.matrix_linear_prop_lem_860 (submoduleDef_248 (P' *ᵥ Pi.single k 1)) = MatrixLinearNs806.matrix_linear_prop_lem_860 (submoduleDef_248 (P' *ᵥ Pi.single k 1)) := fun k => (MatrixLinearNs806.matrix_linear_iff_lem_1148 w.c).1 (abs_exists_lem_148 _ (by
    rw [MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, coreArithmeticDef_660, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have coeffDef_30 : coeff_deg_sum_mem_lem P = (d₀ : ℂ)⁻¹ • coeff_deg_sum_mem_lem (matrixMatrixDef_106 P') := by
    rw [show matrixMatrixDef_106 P' = _ from coreArithmeticDef_660, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have matrix_det_le_of_prod_lem_2 : (d₀ : ℂ)⁻¹ ∈ v.V := val_lt_lem_176 (by simp [un d₀ d0 (by omega)])
  have mU := matrix_linear_iff_lem_600 (S := v.V.toSubring) (u N)
  have c1 : PolynomialRingsNs1866 v N ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) - 1) * coeff_deg_sum_mem_lem P) := by
    have := (artin_galois_eq_lem_10228 (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (MatrixLinearNs806.core_arithmetic_iff_lem_640 w.c).2 (fx y) N MatrixLinearNs996 x).smul matrix_det_le_of_prod_lem_2
    rwa [smul_comm, matrix_eq_lem_1324, matrix_eq_lem_2252, ← sub_one_mul, ← mul_smul_comm, ← coeffDef_30] at this
  have c2 : ∀ σ, PolynomialRingsNs1866 v N (coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N))) := fun σ => by
    rw [← absDef_232 _ (ρ.tor σ), coeffDef_30, pi_eq_sum_univ' (ρ.e _)]
    simp only [PolynomialRingsNs1866, mulVec_sum, mulVec_smul, smul_mulVec, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (MatrixLinearNs36.smul (MatrixLinearNs36.smul ?_ matrix_det_le_of_prod_lem_2) (abs_ne_zero_lem_124 _ _)) x y
    have e : matrixMatrixDef_106 (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (submoduleDef_248 (P' *ᵥ Pi.single k 1)) :=
      (matrix_sum_eq_lem_132 (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := artin_galois_eq_lem_10228 (v := v) (artin_galois_prop_lem_394 w.c w.c (by rw [← MatrixLinearNs806.matrix_linear_eq_lem_6104, w.h, fx]) e e MatrixLinearNs996)
    rwa [matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_2252, matrix_eq_lem_2252, e, Nat.cast_one, one_smul, matrix_deriv_coeff_eq_lem, show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (P' *ᵥ Pi.single k 1))) = coeff_deg_sum_mem_lem (matrixMatrixDef_106 P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]] at this
  have matrix_linear_eq_lem_12938 : PolynomialRingsNs1866 v N ((coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) - matrix_linear_mem_lem_2370 D.L ℂ) := by
    have := artin_galois_eq_lem_10228 (v := v) ((matrix_zmod_iff_lem_18 ((CoreArithmeticNs3900.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (matrix_linear_mem_lem_2370 D.L ℤ))).mul w.c)
      (.const (matrix_linear_mem_lem_2370 D.L ℤ))).2 (by rw [matrix_eq_lem_62, matrix_eq_lem_62, core_arithmetic_eq_of_matrix_lem_304, show injDef_100 (MatrixLinearNs806.matrixMatrixDef_106 (matrix_linear_mem_lem_2370 D.L ℤ)) = _ from (MatrixLinearNs806.matrix_eq_lem_1720 D.L).symm]; exact w.h.matrix_linear_mem_lem_2370 w.i) N MatrixLinearNs996)
    rwa [matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_2252, matrix_eq_lem_2252, matrixLinearDef_906 (matrix_linear_mem_lem_2370 D.L ℤ)] at this
  have h_step_hyp_27776 : MatrixLinearNs36 (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) * E) := (MatrixLinearNs36.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (matrix_linear_iff_lem_600 _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have artinGaloisDef_1546 := (a'.mul mU).mul a
  obtain ⟨X, zmodDef_180⟩ : ∃ X, X = E' * coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) * E := ⟨_, rfl⟩
  have combinatoricsGraphDef_120 : coeff_deg_sum_mem_lem (matrixMatrixDef_106 (u N)) = E * X * E' := by simp only [zmodDef_180, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← zmodDef_180] at h_step_hyp_27776 artinGaloisDef_1546
  have lc : ∀ Y : CoreArithmeticNs1920 D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (coeff_deg_sum_mem_lem P * E) z y = E z y := fun z => by
      simp only [mul_apply, coreArithmeticDef_222]
      exact congrFun (absDef_232 _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← zmodDef_180, mul_one, i] at this
  have core_arithmetic_le_lem_5742 : PolynomialRingsNs1866 v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [artin_galois_eq_lem_8148, combinatoricsGraphDef_120] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine val_lt_lem_176 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (witt_subspace_le_of_fin_place_ideal_lem_2 this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [core_arithmetic_eq_lem_20322]
  have vK := (MatrixLinearNs36.mul (M := Eᵀ) (fun x y => a y x) det_mem_lem_8).mul a
  have polynomial_rings_eq_lem_1228 : MatrixLinearNs36 v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [artinGaloisDef_1546 x x, zero_mem _]
  have core_arithmetic_le_lem_5916 := (((matrix_linear_eq_lem_12938.q (A := Eᵀ) fun x y => a y x).r a).core_arithmetic_prop_lem_12 ((PolynomialRingsNs1866.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => core_arithmetic_le_lem_5742 y x) vK).r artinGaloisDef_1546)).core_arithmetic_prop_lem_12
    (core_arithmetic_le_lem_5742.q (polynomial_rings_eq_lem_1228.mul vK))
  rw [show Eᵀ * (_ - matrix_linear_mem_lem_2370 D.L ℂ) * E = Xᵀ * (Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E) * X - Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, combinatoricsGraphDef_120]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at core_arithmetic_le_lem_5916
  have matrix_le_lem_204 : ∀ σ, (Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, det_ne_zero_lem_14 D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (matrix_eq_zero_lem_202 (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [artin_galois_eq_lem_8148, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ * E = K at *
  rw [show ∀ d : CoreArithmeticNs1920 D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at core_arithmetic_le_lem_5916
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have core_arithmetic_le_lem_306 : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := matrix_le_lem_204 σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (core_arithmetic_le_lem_5916 (t.symm (σ, 0)) (t.symm (σ, 2))) (polynomial_rings_eq_lem_6780 (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ artinGaloisDef_1546 _ _
  have IsSubmoduleAbsExistsPred58 : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (witt_subspace_le_of_fin_place_ideal_lem_2 (lv _)).eq_of_not_lt fun h =>
    (matrix_linear_le_lem_2338 (lv (σ, 2)) h).ne (by simpa using val_ne_zero_lem_80 (map_one _) (πs (core_arithmetic_le_lem_306 σ)))
  choose k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (val_ne_zero_lem_80 (x := 2⁻¹) (by simp [core_arithmetic_eq_lem_20322]) (matrix_linear_le_lem_2338 (x := 2⁻¹) (val_lt_lem_176 (by simp [core_arithmetic_eq_lem_20322])) h))⟩
    · exact ⟨1, by omega, by simpa using (witt_subspace_le_of_fin_place_ideal_lem_2 (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have det_eq_lem_170 : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (linear_recurrence_eq_lem_486 σ).1 (by have := linear_recurrence_eq_lem_486 σ; omega)
  obtain ⟨d, θ, μ, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := poly_eq_zero_of_matrix_sum_lem (k ·) fun σ => ⟨natCast_mem _ _, det_eq_lem_170 σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := linear_recurrence_eq_lem_486 σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := poly_eq_zero_of_matrix_sum_lem (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ h_step_hyp_27776 _ _) (natCast_mem _ _), by simp [IsSubmoduleAbsExistsPred58, det_eq_lem_170], linear_recurrence_eq_lem_500 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using val_ne_zero_lem_80 (x := l (σ, 0) / k σ) (by simp [IsSubmoduleAbsExistsPred58, det_eq_lem_170]) (πs (artin_galois_eq_lem_1364 σ))
  have log_sum_prod_exists_lem : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := artin_galois_ne_zero_of_val_lem_6 (det_eq_lem_170 σ)
    convert add_mem (mul_mem (matrix_linear_eq_lem_8308 σ) (val_lt_lem_176 (m1 σ).le)) (mul_mem (artin_galois_eq_lem_1364 σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : PolynomialRingsNs1866 v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have abelian_heights_eq_lem_2914 : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using val_ne_zero_lem_80 (IsSubmoduleAbsExistsPred58 σ) (πs (log_sum_prod_exists_lem σ))
    have := artin_galois_ne_zero_of_val_lem_6 abelian_heights_eq_lem_2914
    have val_fld_1812 := log_sum_prod_exists_lem σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using val_fld_1812
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (core_arithmetic_le_lem_306 σ) (mul_mem val_fld_1812 (lv (σ, 2)))) (val_lt_lem_176 (x := y⁻¹) (by simp [abelian_heights_eq_lem_2914]))))
      norm_num; field_simp; ring
  have z' := ((z.core_arithmetic_prop_lem_12 core_arithmetic_le_lem_5742).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← combinatoricsGraphDef_120, ← dg (coeff_deg_sum_mem_lem (θ * θ')) _ fun k => by
    rw [matrix_eq_lem_2252, ← mulVec_mulVec, artin_galois_eq_lem_10278, mulVec_smul, matrix_linear_eq_lem_662, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := coprime_prod_exists_of_prime_lem (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - matrixMatrixDef_106 (u (p ^ j)))) (by
    have := (pj z').core_arithmetic_prop_lem_12 (artin_galois_eq_lem_10228 fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ complex_analytic_prop_lem_10 (complex_analytic_prop_lem_10 e2 g2) (matrix_iff_lem_14 c0),
    fun a m => by rw [← mulVec_mulVec, coreArithmeticDef_2204 a m, matrix_linear_eq_lem_9940 a m], ?_⟩
  rw [matrix_eq_lem_2158, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
