import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.ArtinGalois.TSumMemCard
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
import Proofs.LinearRecurrence.PolynomialRingsNs1734LinearRecurrenceEq
import Proofs.PolynomialRings.PolynomialRingsNs392CoreArithmetic352
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.MatrixLinearNs2290
open Matrix PureShimura.L PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 matrixMatrixDef_106 coeff_deg_sum_mem_lem convex_measure_le_lem_54)

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {R R' : Type} [CommRing R] [CommRing R']
variable (R) in
abbrev PolynomialRingsStruct14 : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n R := (Int.castRingHom R).mapMatrix
theorem matrix_exists_lem_136 (i : Fin n) : ad L R (Pi.single i 1) = PolynomialRingsStruct14 R (L.c i) := by
  simp [ad, Pi.single_apply]
theorem matrix_sum_eq_lem_132 (f : R →+* R') (a : IsPolynomialRingsEqPred490 n R) : f.mapMatrix (ad L R a) = ad L R' (f ∘ a) := by
  ext j k; simp [ad, Matrix.sum_apply]
theorem matrix_inj_eq_lem (f : R →+* R') (A : CoreArithmeticNs1920 n ℤ) : f.mapMatrix (PolynomialRingsStruct14 R A) = PolynomialRingsStruct14 R' A := Matrix.ext fun i j => map_intCast f (A i j)
theorem matrix_inj_eq_zero_lem [CharZero R] : Function.Injective (PolynomialRingsStruct14 R : CoreArithmeticNs1920 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem matrix_eq_lem_2424 {N : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : (N : R) = 0) (c : MatrixLinearNs774 N A B) : PolynomialRingsStruct14 R A = PolynomialRingsStruct14 R B := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Matrix.ext fun i j => ?_))
  obtain ⟨w, e⟩ := c i j
  show (((A - B) i j : ℤ) : R) = 0
  rw [e, Int.cast_mul, Int.cast_natCast, h, zero_mul]
theorem matrix_sum_eq_zero_lem_8 {x : IsPolynomialRingsEqPred490 n R} (h : ad L R x = 0) : (matrix_linear_mem_lem_2370 L ℤ).det • x = 0 := by
  have k : matrix_linear_mem_lem_2370 L R *ᵥ x = 0 := funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := L) (Pi.single i 1) x
    rwa [h, mul_zero, trace_zero, single_one_dotProduct] at this
  have := congrArg (adjugate (matrix_linear_mem_lem_2370 L R) *ᵥ ·) k
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at this
  rwa [← Int.cast_smul_eq_zsmul R, (Int.cast_det (matrix_linear_mem_lem_2370 L ℤ) : ((matrix_linear_mem_lem_2370 L ℤ).det : R) = (matrix_linear_mem_lem_2370 L R).det)]

theorem matrix_linear_prop_of_matrix_lem {u u' Δ Δ' : CoreArithmeticNs1920 n ℤ} {P : CoreArithmeticNs1920 n R} {t c : ℤ} {S : Set (CoreArithmeticNs1920 n ℤ)} (h1 : PolynomialRingsStruct14 R (u * u') = PolynomialRingsStruct14 R 1) (h2 : Δ * Δ' = (t * t) • 1)
    (hu : ∀ a, PolynomialRingsStruct14 R (u * ad L ℤ a) = PolynomialRingsStruct14 R (ad L ℤ (u *ᵥ a) * u)) (hd : ∀ a, t • (Δ * ad L ℤ a) = ad L ℤ (Δ *ᵥ a) * Δ)
    (pu : PolynomialRingsStruct14 R u * P = P * PolynomialRingsStruct14 R u) (pd : PolynomialRingsStruct14 R Δ * P = P * PolynomialRingsStruct14 R Δ) (pd' : PolynomialRingsStruct14 R Δ' * P = P * PolynomialRingsStruct14 R Δ')
    (pc : ∀ i, PolynomialRingsStruct14 R (L.c i) * P = P * PolynomialRingsStruct14 R (L.c i)) (hs : ∀ i, c • L.c i ∈ Submodule.span ℤ S)
    (hS : ∀ G ∈ S, ∃ d d' g, G = d * g ∧ PolynomialRingsStruct14 R g * P = PolynomialRingsStruct14 R 1 * P ∧ Δ' * d' = d * Δ' ∧ PolynomialRingsStruct14 R (u * d) * P = PolynomialRingsStruct14 R (d' * u) * P) :
    PolynomialRingsStruct14 R ((c * t * t * (matrix_linear_mem_lem_2370 L ℤ).det) • (t • u - Δ)) * P = 0 := by
  have w : PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u * P = P * PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u := by rw [mul_assoc, pu, ← mul_assoc, pd']
  have A : ∀ G ∈ Submodule.span ℤ S, PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u * PolynomialRingsStruct14 R G * P = PolynomialRingsStruct14 R G * (PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u * P) := fun G m => by
    induction m using Submodule.span_induction with
    | mem G m =>
      obtain ⟨d, d', g, rfl, a, b, e⟩ := hS G m
      have b := congrArg (PolynomialRingsStruct14 R) b
      simp only [map_mul, map_one, one_mul] at a b e ⊢
      linear_combination (norm := noncomm_ring) PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u * PolynomialRingsStruct14 R d * a + PolynomialRingsStruct14 R Δ' * e + b * (PolynomialRingsStruct14 R u * P) + PolynomialRingsStruct14 R d * w -
        PolynomialRingsStruct14 R d * a * (PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u) - PolynomialRingsStruct14 R d * PolynomialRingsStruct14 R g * w
    | zero => simp
    | add _ _ _ _ a b => simp only [map_add, mul_add, add_mul, a, b]
    | smul r _ _ a => simp only [map_zsmul, mul_smul_comm, smul_mul_assoc, a]
  have pa : ∀ x, ad L R x * P = P * ad L R x := fun x => by
    simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (pc i)
  have pb : ∀ x, ad L R (P *ᵥ x) = ad L R x * P := fun x => mulVec_injective (funext fun z => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, pa, ← mulVec_mulVec, matrix_eq_lem_1910 z, mulVec_neg, neg_neg, mulVec_mulVec, pa])
  have h2 := congrArg (PolynomialRingsStruct14 R) h2
  simp only [map_mul, map_one, map_zsmul] at h1 h2
  have q : PolynomialRingsStruct14 R u * P * PolynomialRingsStruct14 R u' = P := by rw [pu, mul_assoc, h1, mul_one]
  have pt : PolynomialRingsStruct14 R (t • u - Δ) * P = P * PolynomialRingsStruct14 R (t • u - Δ) := by
    rw [map_sub, map_zsmul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, pu, pd]
  rw [map_zsmul, smul_mul_assoc, pt]
  ext j i
  have a := A _ (hs i)
  have b := hu (Pi.single i 1)
  have d := congrArg (PolynomialRingsStruct14 R) (hd (Pi.single i 1))
  rw [matrix_exists_lem_136, show PolynomialRingsStruct14 ℤ (L.c i) = L.c i from rfl] at b d
  simp only [map_mul, map_zsmul] at a b d
  have g : (c * t * t) • ((t • PolynomialRingsStruct14 R (ad L ℤ (u *ᵥ Pi.single i 1)) - PolynomialRingsStruct14 R (ad L ℤ (Δ *ᵥ Pi.single i 1))) * P) = 0 := by
    generalize PolynomialRingsStruct14 R (ad L ℤ (u *ᵥ Pi.single i 1)) = A₁ at b
    generalize PolynomialRingsStruct14 R (ad L ℤ (Δ *ᵥ Pi.single i 1)) = A₂ at d
    linear_combination (norm := skip) t • (PolynomialRingsStruct14 R Δ * a * PolynomialRingsStruct14 R u') - (c * t) • (h2 * (PolynomialRingsStruct14 R u * PolynomialRingsStruct14 R (L.c i) * P * PolynomialRingsStruct14 R u')) -
      (c * t * t * t) • (b * (P * PolynomialRingsStruct14 R u')) - (c * t * t * t) • (A₁ * q) + c • (d * (PolynomialRingsStruct14 R Δ' * PolynomialRingsStruct14 R u * P * PolynomialRingsStruct14 R u')) +
      c • (A₂ * h2 * (PolynomialRingsStruct14 R u * P * PolynomialRingsStruct14 R u')) + (c * t * t) • (A₂ * q)
    simp only [sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  rw [← map_zsmul, ← map_sub, ← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7996, ← smul_mulVec, ← sub_mulVec, matrix_sum_eq_lem_132, ← pb, matrix_linear_eq_lem_13338, ← map_zsmul] at g
  have := congrFun (matrix_sum_eq_zero_lem_8 g) j
  rw [smul_smul, mul_comm, mulVec_single_one] at this
  exact this

theorem flat [IsDomain R] [CharZero R] (P : CoreArithmeticNs1920 n R) :
    P ∈ Submodule.span R (PolynomialRingsStruct14 R '' {z | ∀ C, PolynomialRingsStruct14 R C * P = P * PolynomialRingsStruct14 R C → C * z = z * C}) := by
  let W := Submodule.span ℤ (Set.range fun a : Fin n × Fin n => P a.1 a.2)
  have : Module.Finite ℤ W := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  let b := Module.Free.chooseBasis ℤ W
  let w : Fin n → Fin n → W := fun i j => ⟨P i j, Submodule.subset_span ⟨(i, j), rfl⟩⟩
  have e : ∑ t, (b t : R) • PolynomialRingsStruct14 R (of fun i j => b.repr (w i j) t) = P := Matrix.ext fun i j => by
    have := congrArg W.subtype (b.sum_repr (w i j))
    rw [map_sum] at this
    rw [Matrix.sum_apply]
    exact (Finset.sum_congr rfl fun t _ => by simp [mul_comm]).trans this
  have : ∑ t, (b t : R) • PolynomialRingsStruct14 R (of fun i j => b.repr (w i j) t) ∈
      Submodule.span R (PolynomialRingsStruct14 R '' {z | ∀ C, PolynomialRingsStruct14 R C * P = P * PolynomialRingsStruct14 R C → C * z = z * C}) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun C h => Matrix.ext fun i j => by
      have k : ∑ l, C i l • w l j = ∑ l, C l j • w i l := Subtype.ext (by
        simpa [w, mul_apply, mul_comm] using congrFun₂ h i j)
      simpa [mul_apply, mul_comm] using congrArg (b.repr · t) k, rfl⟩)
  rwa [e] at this
end

variable {D : PolynomialRingsNs280}
theorem artin_galois_le_of_submodule_sum_lem (matrix_linear_eq_lem_5674 : IsSubmoduleLtPred) {M e : ℕ} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (e0 : 0 < e) (t : D.CoreArithmeticNs236 ⊤ D.y₀) : ∃ c : ℤ, c ≠ 0 ∧
    ∀ i, c • D.L.c i ∈ Submodule.span ℤ {G | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, G = (γ ^ e).1} := by
  let ι : CoreArithmeticNs1920 D.n ℤ →ₗ[ℤ] CoreArithmeticNs1920 D.n ℚ := (PolynomialRingsStruct14 ℚ).toAddMonoidHom.toIntLinearMap
  have k : ∀ i, ι (D.L.c i) ∈ Submodule.span ℚ (ι '' {G | ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, G = (γ ^ e).1}) := fun i => by
    have := matrix_linear_eq_lem_5674 D M M0 LinearRecurrenceNs110 t (Pi.single i 1)
    rw [matrix_exists_lem_136] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨γ, g, rfl⟩
    have := MatrixLinearNs826.PolynomialRingsNs1734.pow _ γ e e0 fun i j => (Int.natCast_dvd_natCast.2 LinearRecurrenceNs110).trans ((((card_abs_eq_lem_4 D M).1 γ).1 g).2 i j)
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono (fun x m => ?_) this
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 m
    refine ⟨_, ⟨γ ^ l, pow_mem g l, rfl⟩, ?_⟩
    rw [← pow_mul, ← pow_mul, mul_comm, Units.val_pow_eq_pow_val]
    exact map_pow (PolynomialRingsStruct14 ℚ) _ _
  choose s hs using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ (k i)
  refine ⟨∏ i, (s i).1, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.ne_zero (s i).2, fun i => ?_⟩
  have := hs i
  rw [Submodule.span_image] at this
  obtain ⟨B, m, f⟩ := this
  obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem (fun i => (s i).1) (Finset.mem_univ i)
  rw [g, mul_comm, mul_smul, ← matrix_inj_eq_zero_lem (R := ℚ) (f.trans (ι.map_smul (s i).1 _).symm)]
  exact Submodule.smul_mem _ _ m

theorem matrixMatrixDef_14 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) :
    Complex.ofRealHom.mapMatrix A *ᵥ x = 0 ↔ A *ᵥ (fun i => (x i).re) = 0 ∧ A *ᵥ (fun i => (x i).im) = 0 := by
  simp [funext_iff, mulVec, dotProduct, Complex.ext_iff, forall_and]
theorem matrix_linear_iff_of_submodule_lem_24 (D : PolynomialRingsNs280) : ∃ (m : ℤ) (P : CoreArithmeticNs1920 D.n ℂ), m ≠ 0 ∧ (∀ i j, IsIntegral ℤ (P i j)) ∧ (∀ y ∈ D.X, D.artinGaloisDef_152 y * P = 0) ∧
    (∀ x, (∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ x = 0) → P *ᵥ x = m • x) ∧ (∀ a, PolynomialRingsStruct14 ℂ (ad D.L ℤ a) * P = P * PolynomialRingsStruct14 ℂ (ad D.L ℤ a)) ∧
    ∀ (β β' : CoreArithmeticNs1920 D.n ℚ) (t : ℤ) B, D.Hom D β → β * β' = 1 → PolynomialRingsStruct14 ℚ B = t • β → PolynomialRingsStruct14 ℂ B * P = P * PolynomialRingsStruct14 ℂ B := by
  obtain ⟨e, h⟩ := MatrixLinearNs826.MatrixLinearNs1796.ex D
  have c : ∀ y, D.artinGaloisDef_152 y = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := fun y => (matrix_sum_eq_lem_132 Complex.ofRealHom y).symm
  choose s s0 hs using fun a : Fin D.n × Fin D.n =>
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (MatrixLinearNs826.MatrixLinearNs1796.mvpoly_poly_exists_of_ideal_prime_lem h MatrixLinearNs826.PolynomialRingsNs392.sum_ne_zero_of_abs_lem a.1 a.2)).exists_integral_multiple
  have k : ∀ B, PolynomialRingsStruct14 ℝ B * e = e * PolynomialRingsStruct14 ℝ B → PolynomialRingsStruct14 ℂ B * Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) =
      Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)) * PolynomialRingsStruct14 ℂ B := fun B b => by
    rw [← matrix_inj_eq_lem Complex.ofRealHom, ← map_mul, ← map_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b, mul_one, one_mul]
  refine ⟨∏ a, s a, Complex.ofRealHom.mapMatrix ((∏ a, s a) • (1 - e)), Finset.prod_ne_zero_iff.2 fun a _ => s0 a, fun i j => ?_,
    fun y hy => ?_, fun x hx => ?_, fun a => k _ ?_, fun β β' t B b i f => k _ ?_⟩
  · obtain ⟨r, g⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ (i, j))
    refine IsIntegral.map (Complex.ofRealAm.restrictScalars ℤ) (?_ : IsIntegral ℤ ((∏ a, s a) • ((1 : CoreArithmeticNs1920 D.n ℝ) i j - e i j)))
    rw [smul_sub]
    refine .sub (.smul _ ?_) (by rw [g, mul_comm, mul_smul]; exact (hs (i, j)).smul _)
    rw [one_apply]; split_ifs
    exacts [isIntegral_one, isIntegral_zero]
  · rw [c, ← map_mul, mul_smul_comm, show ad D.L ℝ y * (1 - e) = 0 from mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, (h.2 v).2 y hy, zero_mulVec]), smul_zero, map_zero]
  · simp only [c, matrixMatrixDef_14] at hx
    rw [map_zsmul, map_sub, map_one, smul_mulVec, sub_mulVec, one_mulVec, (matrixMatrixDef_14 e x).2 ⟨MatrixLinearNs826.MatrixLinearNs1796.val h (zero_mem _) fun y hy => by
      rw [sub_zero]; exact (hx y hy).1, MatrixLinearNs826.MatrixLinearNs1796.val h (zero_mem _) fun y hy => by rw [sub_zero]; exact (hx y hy).2⟩, sub_zero]
  · rw [matrix_sum_eq_lem_132]; exact MatrixLinearNs826.MatrixLinearNs1796.combinatoricsGraphDef_12 h _
  · rw [← matrix_inj_eq_lem (Rat.castHom ℝ), f, map_zsmul, smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (MatrixLinearNs826.MatrixLinearNs1796.mvpoly_poly_tot_deg_exists_lem_18 h (g := submoduleMatrixMatrixDef_2 β) ⟨⟨isUnit_det_of_right_inverse (B := submoduleMatrixMatrixDef_2 β') (by rw [← matrix_eq_lem_2850, i, matrix_eq_lem_870]), submodule_abs_mem_lem_16 b⟩, b.2⟩)

theorem core_arithmetic_eq_lem_134 {d : ℕ} {δ : CoreArithmeticNs1920 D.n ℚ} (h : ArtinGaloisNs3002 D D d δ) : ∃ Δ Δ' : CoreArithmeticNs1920 D.n ℤ, PolynomialRingsStruct14 ℚ Δ = (d : ℤ) • δ ∧ Δ * Δ' = ((d : ℤ) * d) • 1 ∧
    (∀ a, (d : ℤ) • (Δ * ad D.L ℤ a) = ad D.L ℤ (Δ *ᵥ a) * Δ) ∧ (∀ g g', PolynomialRingsStruct14 ℚ g' * δ = δ * PolynomialRingsStruct14 ℚ g → Δ' * g' = g * Δ') ∧
    ∃ β, D.Hom D β ∧ β * δ = 1 ∧ δ * β = 1 ∧ PolynomialRingsStruct14 ℚ Δ' = (d : ℤ) • β := by
  obtain ⟨-, a, β, b, i, i', e⟩ := h
  have k : ∀ α : CoreArithmeticNs1920 D.n ℚ, (∀ i j, (d * α i j).den = 1) → ∃ A, PolynomialRingsStruct14 ℚ A = (d : ℤ) • α := fun α z =>
    ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => (Rat.coe_int_num_of_den_eq_one (z i j)).trans (by simp)⟩
  obtain ⟨Δ, f⟩ := k δ fun i j => (e i j).1
  obtain ⟨Δ', f'⟩ := k β fun i j => (e j i).2
  refine ⟨Δ, Δ', f, matrix_inj_eq_zero_lem (R := ℚ) ?_, fun x => matrix_inj_eq_zero_lem (R := ℚ) ?_, fun g g' s => matrix_inj_eq_zero_lem (R := ℚ) ?_, β, b, i, i', f'⟩
  · rw [map_mul, map_zsmul, map_one, f, f', smul_mul_smul_comm, i']
  · rw [map_zsmul, map_mul, map_mul, matrix_sum_eq_lem_132, matrix_sum_eq_lem_132, show Int.castRingHom ℚ ∘ (Δ *ᵥ x) = PolynomialRingsStruct14 ℚ Δ *ᵥ (Int.castRingHom ℚ ∘ x) from
      funext fun l => (Int.castRingHom ℚ).map_mulVec Δ x l, f, smul_mulVec, matrix_linear_eq_lem_13338 (_ • _), map_zsmul, smul_mul_assoc, smul_mul_assoc, a.1,
      mul_smul_comm, matrix_linear_eq_lem_13338]
  · rw [map_mul, map_mul, f', smul_mul_assoc, mul_smul_comm, ← mul_one (PolynomialRingsStruct14 ℚ g'), ← i', ← mul_assoc (PolynomialRingsStruct14 ℚ g'), s, ← mul_assoc, ← mul_assoc, i,
      one_mul]

theorem val_iff_lem_160 {p : ℕ} (v : CoreArithmeticNs226 p) (hp : p.Prime) {C : ℤ} (C0 : C ≠ 0) : ∃ s : ℕ, (p : ℂ) ^ s / C ∈ v.V := by
  obtain ⟨s, m, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 C0) p hp.ne_one
  have : v.V.valuation C = v.V.valuation (C.natAbs : ℂ) := by obtain ⟨m, rfl | rfl⟩ := C.eq_nat_or_neg <;> simp
  refine ⟨s, (v.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, this, e, Nat.cast_mul, map_mul, TensorLiouvilleNs16.T.combinatorics_graph_eq_lem_1820 v.V hp v.lt a, mul_one, Nat.cast_pow]
  exact div_le_one_of_le₀ le_rfl zero_le

theorem core_arithmetic_exists_lem_318 (matrix_linear_eq_lem_5674 : IsSubmoduleLtPred) : IsPrimeExistsPred160 := by
  intro D M e M0 LinearRecurrenceNs110 e0 convexMeasureDef_126
  obtain ⟨c, c0, hs⟩ := artin_galois_le_of_submodule_sum_lem matrix_linear_eq_lem_5674 M0 LinearRecurrenceNs110 e0 convexMeasureDef_126
  have linear_recurrence_eq_lem_476 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_14 (R := ℚ) D.mem ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨(c * (matrix_linear_mem_lem_2370 D.L ℤ).det).natAbs, Int.natAbs_pos.2 (mul_ne_zero c0 linear_recurrence_eq_lem_476), fun p v a N₁ i δ u u' hp coreArithmeticDef_782 H _ _ wf cen => ?_⟩
  obtain ⟨Δ, Δ', f, h2, hd, matrix_linear_eq_lem_2540, β, b, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, f'⟩ := core_arithmetic_eq_lem_134 H
  have dg : ∀ d γ : matrixLinearDef_768 D.n, γ.1 = d.1 * (d⁻¹ * γ).1 := fun d γ => by rw [← Units.val_mul, mul_inv_cancel_left]
  refine ⟨fun N MatrixLinearNs996 val_lt_lem_128 => ?_, fun val_lt_lem_128 j x xV schemesCurvesDef_372 l => ?_⟩
  · have WittSubspaceWeightNs10 : N₁ ≠ 0 := fun z => mul_ne_zero c0 linear_recurrence_eq_lem_476 (Int.natAbs_eq_zero.1 (by rw [coreArithmeticDef_782, z, mul_zero]))
    have K0 := mul_pos MatrixLinearNs996 (Nat.pos_of_ne_zero WittSubspaceWeightNs10)
    obtain ⟨s, K, nd, eK⟩ := Nat.exists_eq_pow_mul_and_not_dvd K0.ne' p hp.ne_one
    have z : ((N * N₁ : ℕ) : ZMod K) = 0 := by rw [eK, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have := matrix_linear_prop_of_matrix_lem (P := (1 : CoreArithmeticNs1920 D.n (ZMod K))) (matrix_eq_lem_2424 z (wf.inv _ K0).2) h2 (fun x => matrix_eq_lem_2424 z (wf.matrix_linear_le_of_matrix_lem_2 _ K0 x).1) hd (by simp) (by simp) (by simp)
      (by simp) hs (by
        rintro _ ⟨γ, g, rfl⟩
        obtain ⟨d, d', m, s, ⟨k, A, q⟩, -⟩ := val_lt_lem_128 γ g
        refine ⟨d, d', _, dg d _, by rw [matrix_eq_lem_2424 z (((card_abs_eq_lem_4 D _).1 _).1 m.1).2], matrix_linear_eq_lem_2540 _ _ s, congrArg (· * 1) (matrix_eq_lem_2424 (ZMod.natCast_self K) fun r r' => ?_)⟩
        rw [pow_zero, mul_one] at q
        have q : (p : ℤ) ^ k • (u (N * N₁) * d.1 - d'.1 * u (N * N₁)) = ((N * N₁ : ℕ) : ℤ) • A := matrix_inj_eq_zero_lem (R := ℚ) (by
          rw [map_zsmul, map_zsmul, map_sub, map_mul, map_mul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow,
            Int.cast_natCast, Int.cast_natCast]; exact q)
        refine (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 nd).symm).pow_right.dvd_of_dvd_mul_left (?_ : _ ∣ (p : ℤ) ^ k * _)
        rw [show (p : ℤ) ^ k * _ = ((N * N₁ : ℕ) : ℤ) * A r r' from congrFun₂ q r r']
        exact (Int.natCast_dvd_natCast.2 (Dvd.intro_left _ eK.symm)).mul_right _)
    rw [mul_one] at this
    have w : ∀ r r', (N : ℤ) ∣ (p : ℤ) ^ (s + a + i + i) * (Δ r r' - p ^ i * u N r r') := fun r r' => by
      have y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ K).1 (congrFun₂ this r r')
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Nat.cast_pow] at y
      have core_arithmetic_le_lem_1694 : c * (matrix_linear_mem_lem_2370 D.L ℤ).det ∣ (p : ℤ) ^ a * N₁ := Int.natAbs_dvd.1 (by rw [coreArithmeticDef_782]; simp)
      obtain ⟨o, core_arithmetic_le_lem_1694⟩ := core_arithmetic_le_lem_1694
      obtain ⟨o', y⟩ := y
      obtain ⟨h_step_hyp_44458, y2⟩ := (wf.core_arithmetic_ne_zero_lem_468 N _ K0 (Dvd.intro _ rfl)).1 r r'
      rw [Matrix.sub_apply] at y2
      have eK : (N : ℤ) * N₁ = p ^ s * K := by exact_mod_cast eK
      refine ⟨-(o * o') - p ^ (s + a + i + i) * p ^ i * h_step_hyp_44458, mul_left_cancel₀ (Int.natCast_ne_zero.2 WittSubspaceWeightNs10) ?_⟩
      linear_combination (-(p : ℤ) ^ s * o) * y - p ^ s * p ^ i * p ^ i * (p ^ i * u (N * N₁) r r' - Δ r r') * core_arithmetic_le_lem_1694 + o * o' * eK -
        N₁ * p ^ (s + a + i + i) * p ^ i * y2
    choose A w using w
    refine ⟨s + a + i + i + i, of A, Matrix.ext fun r r' => ?_⟩
    have w := congrArg (Int.cast : ℤ → ℚ) (w r r')
    have f : (Δ r r' : ℚ) = p ^ i * δ r r' := (congrFun₂ f r r').trans (by simp)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_apply, of_apply]
    push_cast at w
    linear_combination w - p ^ (s + a + i + i) * f
  obtain ⟨m, Q, m0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := matrix_linear_iff_of_submodule_lem_24 D
  have t0 : ((p ^ i : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (pow_pos hp.pos i).ne'
  have C0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero c0 t0) t0) linear_recurrence_eq_lem_476) t0) m0
  obtain ⟨s, schemesCurvesDef_666⟩ := val_iff_lem_160 v hp C0
  choose P₀ coreArithmeticDef_660 using fun r r' => IsIntegrallyClosed.algebraMap_eq_of_integral ((witt_subspace_eq_lem_336 r r').tower_top (A := v.V))
  obtain ⟨P, rfl⟩ : ∃ P : CoreArithmeticNs1920 D.n v.V, v.V.subtype.mapMatrix P = Q := ⟨of P₀, Matrix.ext coreArithmeticDef_660⟩
  let q := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ (j + s)})
  have ConvexMeasureNs1902 := pow_pos hp.pos (j + s)
  have z : ((p ^ (j + s) : ℕ) : v.V ⧸ Ideal.span {(p : v.V) ^ (j + s)}) = 0 := by
    rw [← map_natCast q, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ B, PolynomialRingsStruct14 _ B * q.mapMatrix P = 0 ↔ ∀ r r', ∃ w ∈ v.V, (PolynomialRingsStruct14 ℂ B * v.V.subtype.mapMatrix P) r r' = p ^ (j + s) * w := fun B => by
    rw [← matrix_inj_eq_lem q, ← map_mul, ← matrix_inj_eq_lem v.V.subtype, ← map_mul, ← Matrix.ext_iff]
    refine forall₂_congr fun r r' => (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton).trans
      ⟨fun ⟨w, e⟩ => ⟨w, w.2, (congrArg v.V.subtype e).trans (by simp)⟩, fun ⟨w, a, e⟩ => ⟨⟨w, a⟩, Subtype.ext (e.trans (by simp))⟩⟩
  have off : ∀ A B, MatrixLinearNs2764 v D (j + s) (PolynomialRingsStruct14 ℚ A) (PolynomialRingsStruct14 ℚ B) → PolynomialRingsStruct14 _ A * q.mapMatrix P = PolynomialRingsStruct14 _ B * q.mapMatrix P := fun A B o => by
    rw [← sub_eq_zero, ← sub_mul, ← map_sub, core_arithmetic_eq_of_matrix_lem_184]
    intro r r'
    have := o (fun k => P k r') (fun k => (P k r').2) (fun y hy => funext fun k => congrFun₂ (core_arithmetic_exists_lem_182 y hy) k r') r
    rwa [← map_sub, show coeff_deg_sum_mem_lem (PolynomialRingsStruct14 ℚ (A - B)) = PolynomialRingsStruct14 ℂ (A - B) from matrix_inj_eq_lem (Rat.castHom ℂ) _] at this
  have up : ∀ B, PolynomialRingsStruct14 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * PolynomialRingsStruct14 ℂ B → PolynomialRingsStruct14 _ B * P = P * PolynomialRingsStruct14 _ B := fun B h =>
    Matrix.map_injective v.V.subtype_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by rwa [map_mul, map_mul, matrix_inj_eq_lem])
  have deriv_norm_integral_le_lem_2 : ∀ B, PolynomialRingsStruct14 ℂ B * v.V.subtype.mapMatrix P = v.V.subtype.mapMatrix P * PolynomialRingsStruct14 ℂ B → PolynomialRingsStruct14 _ B * q.mapMatrix P = q.mapMatrix P * PolynomialRingsStruct14 _ B :=
    fun B h => by rw [← matrix_inj_eq_lem q, ← map_mul, up B h, map_mul]
  have pu : ∀ X ∈ Submodule.span v.V (PolynomialRingsStruct14 v.V '' {z | ∀ C, PolynomialRingsStruct14 v.V C * P = P * PolynomialRingsStruct14 v.V C → C * z = z * C}),
      PolynomialRingsStruct14 _ (u (p ^ (j + s))) * q.mapMatrix X = q.mapMatrix X * PolynomialRingsStruct14 _ (u (p ^ (j + s))) := fun X h => by
    induction h using Submodule.span_induction with
    | mem X h =>
      obtain ⟨Z, h, rfl⟩ := h
      rw [matrix_inj_eq_lem, ← map_mul, ← map_mul, matrix_eq_lem_2424 z (cen Z (fun x => (h _ (up _ (core_arithmetic_exists_lem_1208 x))).symm) _ ConvexMeasureNs1902)]
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, mul_add, add_mul, a, b]
    | smul r X _ a =>
      rw [show q.mapMatrix (r • X) = q r • q.mapMatrix X from Matrix.ext fun k k' => map_mul q r (X k k'), mul_smul_comm, smul_mul_assoc, a]
  have := (core_arithmetic_eq_of_matrix_lem_184 _).1 (matrix_linear_prop_of_matrix_lem (matrix_eq_lem_2424 z (wf.inv _ ConvexMeasureNs1902).2) h2 (fun x => matrix_eq_lem_2424 z (wf.matrix_linear_le_of_matrix_lem_2 _ ConvexMeasureNs1902 x).1) hd (pu _ (flat P)) (deriv_norm_integral_le_lem_2 _ (polynomial_rings_eq_lem_2634 _ _ _ _ H.2.1 core_arithmetic_le_lem_2850 f))
    (deriv_norm_integral_le_lem_2 _ (polynomial_rings_eq_lem_2634 _ _ _ _ b core_arithmetic_le_lem_4728 f')) (fun k => deriv_norm_integral_le_lem_2 _ (by have := core_arithmetic_exists_lem_1208 (Pi.single k 1); rwa [matrix_exists_lem_136] at this)) hs (by
      rintro _ ⟨γ, g, rfl⟩
      obtain ⟨d, d', m, s, -, o⟩ := val_lt_lem_128 (j + s) γ g
      rw [one_mul] at o
      exact ⟨d, d', _, dg d _, off _ _ (by rw [map_one]; exact m.2), matrix_linear_eq_lem_2540 _ _ s, off _ _ (by rw [map_mul, map_mul]; exact o)⟩)) l
  choose w h_mem_hyp_996 primeSpectrumIdealPrimeSpectrumDef_10 using this
  choose B eB using (wf.core_arithmetic_ne_zero_lem_468 (p ^ j) _ ConvexMeasureNs1902 (pow_dvd_pow p (Nat.le_add_right j s))).1 l
  have y : ((PolynomialRingsStruct14 ℂ ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (matrix_linear_mem_lem_2370 D.L ℤ).det) • (((p ^ i : ℕ) : ℤ) • u (p ^ (j + s)) - Δ)) *
      v.V.subtype.mapMatrix P) *ᵥ x) l = p ^ (j + s) * ∑ r, w r * x r := by
    simp only [mulVec, dotProduct, primeSpectrumIdealPrimeSpectrumDef_10]
    simp only [Finset.mul_sum, mul_assoc]
  rw [← mulVec_mulVec, matrix_linear_ne_zero_lem_334 x schemesCurvesDef_372, mulVec_smul, map_zsmul, map_sub, map_zsmul, ← matrix_inj_eq_lem (Rat.castHom ℂ) Δ, f, map_zsmul, ← smul_sub, smul_smul,
    smul_mulVec, smul_smul, mul_comm m, Pi.smul_apply, zsmul_eq_mul, sub_mulVec, Pi.sub_apply] at y
  have y' : (PolynomialRingsStruct14 ℂ (u (p ^ j) - u (p ^ (j + s))) *ᵥ x) l = p ^ j * ∑ r, B r * x r := by
    simp [mulVec, dotProduct, eB, Finset.mul_sum, mul_assoc, -Matrix.sub_apply, -map_sub]
  rw [map_sub, sub_mulVec, Pi.sub_apply] at y'
  refine ⟨_, sub_mem (neg_mem (mul_mem schemesCurvesDef_666 (sum_mem (t := Finset.univ) fun r _ => mul_mem (h_mem_hyp_996 r) (xV r))))
    (sum_mem (t := Finset.univ) fun r _ => mul_mem (intCast_mem _ (B r)) (xV r)), ?_⟩
  rw [show coeff_deg_sum_mem_lem (δ - matrixMatrixDef_106 (u (p ^ j))) = (Rat.castHom ℂ).mapMatrix δ - PolynomialRingsStruct14 ℂ (u (p ^ j)) from (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans
    (congrArg _ (matrix_inj_eq_lem (Rat.castHom ℂ) _)), sub_mulVec, Pi.sub_apply]
  have C0 := Int.cast_ne_zero (α := ℂ).2 C0
  generalize ((c * (p ^ i : ℕ) * (p ^ i : ℕ) * (matrix_linear_mem_lem_2370 D.L ℤ).det * (p ^ i : ℕ) * m : ℤ) : ℂ) = C at y C0
  linear_combination -C⁻¹ * y - y' + (((PolynomialRingsStruct14 ℂ (u (p ^ (j + s)))) *ᵥ x) l - ((Rat.castHom ℂ).mapMatrix δ *ᵥ x) l) * inv_mul_cancel₀ C0

end PureShimura.MatrixLinearNs832.MatrixLinearNs2290
