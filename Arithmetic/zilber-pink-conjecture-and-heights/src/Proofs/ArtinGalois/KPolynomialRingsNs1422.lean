import Proofs.MatrixLinear.KMatrixLinearEqPart5
import Proofs.WittSubspace.KMatrixLinearEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
import Proofs.ArtinGalois.EIffPred16
import Proofs.PolynomialRings.CurveReductionCoeffNatDegPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.ArtinGaloisNs3102.K
open Matrix Polynomial PureShimura.L
open Lie (matrix_linear_le_of_matrix_lem_2 MatrixLinearNs34)
open NormedSpace (exp)
open ArtinGaloisNs880 (MatrixLinearNs2040 MatrixLinearNs2044 matrix_linear_prop_lem_28 ev)
open TensorLiouvilleNs180 (ConvexMeasureConeNs2 One)
open PureShimura.MatrixLinearNs806 (core_arithmetic_dvd_lem_168 matrix_eq_lem_450 matrix_dvd_lem_12 artin_galois_eq_lem_6518 core_arithmetic_eq_lem_21510)
variable {n p : ℕ} [f : Fact p.Prime]

theorem PolynomialRingsNs1422 : IsPrimeDvdPred16 := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact matrix_linear_eq_of_submodule_lem_42 (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem deriv_sum_eq_zero_lem : IsHasDerivEventuallyPred4 := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := matrix_linear_exists_lem_22 ℚ_[p] Q
  have e : ∀ a, mvpoly_poly_eq_lem_1066 (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (wittSubspaceDef_28 j a) = ∑ b ∈ s, ev (.id _) (F b) (matrix_linear_prop_lem_28 a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (matrix_linear_eq_lem_5332 _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (tendsto_eq_lem_480 (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem artin_galois_eq_lem_3146 (coreArithmeticDef_1672 : MatrixLinearNs2372.CurveReduction.IsMatrixExistsPred210) : IsMvpolyPolyIdealExistsPred158 := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := coreArithmeticDef_1672 _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((mvpoly_poly_prop_lem_208 Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev matrixLinearDef_1552 (p : ℕ) [Fact p.Prime] : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev finrankDef_12 (m : ℕ) : CoreArithmeticNs1920 n ℤ_[p] →+* CoreArithmeticNs1920 n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev separable_eq_lem_16 (N : ℕ) : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem ideal_matrix_zmod_iff_lem_2 {m : ℕ} {a b : CoreArithmeticNs1920 n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ finrankDef_12 m a = finrankDef_12 m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem matrix_zmod_iff_lem_28 (m : ℕ) (A : CoreArithmeticNs1920 n ℤ) : finrankDef_12 m (matrixLinearDef_1552 p A) = separable_eq_lem_16 _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem artin_galois_iff_lem_204 {m : ℕ} {a : CoreArithmeticNs1920 n ℤ_[p]} {A : CoreArithmeticNs1920 n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ finrankDef_12 m a = separable_eq_lem_16 _ A :=
  (ideal_matrix_zmod_iff_lem_2 (b := matrixLinearDef_1552 p A)).trans (by rw [matrix_zmod_iff_lem_28])
theorem matrix_zmod_exists_lem_20 {a b : CoreArithmeticNs1920 n ℤ_[p]} (h : ∀ m, finrankDef_12 m a = finrankDef_12 m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem artin_galois_eq_lem_8862 (u : ℕ → CoreArithmeticNs1920 n ℤ) (h : ∀ m, MatrixLinearNs774 (p ^ m) (u m) (u (m + 1))) : ∃ a : CoreArithmeticNs1920 n ℤ_[p], ∀ m, finrankDef_12 m a = separable_eq_lem_16 _ (u m) :=
  (matrix_dvd_lem_2 u fun m i i' => by exact_mod_cast matrix_eq_lem_450 (h m) i i').imp fun _ k m => artin_galois_iff_lem_204.1 (k m)
theorem artin_galois_exists_lem_752 {L : MatrixMatrixSumStruct n} {a : CoreArithmeticNs1920 n ℤ_[p]} {u : ℕ → CoreArithmeticNs1920 n ℤ} (h : ∀ m, finrankDef_12 m a = separable_eq_lem_16 _ (u m)) {v} (i : MatrixLinearNs774 (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, MatrixLinearNs774 (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : MatrixLinearNs34 L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => matrix_zmod_exists_lem_20 fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (separable_eq_lem_16 _) _ _).symm.trans ((MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 i).trans (map_one (separable_eq_lem_16 _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : IsPolynomialRingsEqPred490 n ℤ_[p]) (z : IsPolynomialRingsEqPred490 n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      finrankDef_12 m (ad L _ x) = separable_eq_lem_16 _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 (k m z)

theorem schemes_curves_eq_lem_1218 (artin_galois_lt_lem_126 : TensorLiouvilleNs180.IsLinearRecurrenceExistsPred54) (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) : AnalyticSubmoduleStruct := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : ConvexMeasureConeNs2 k σ) => show ∃ a : CoreArithmeticNs1920 D.n ℤ_[l], ∀ u, C.SchemesCurvesNs244 σ y y u → ∀ m, finrankDef_12 m a = separable_eq_lem_16 _ (u (l ^ m)) from
    let ⟨u, m⟩ := (matrix_linear_lt_lem_352 D C k y hk).2.1 σ f
    (artin_galois_eq_lem_8862 _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, ConvexMeasureConeNs2 k σ → ConvexMeasureConeNs2 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => matrix_zmod_exists_lem_20 fun m => by
    obtain ⟨u, c⟩ := (matrix_linear_lt_lem_352 D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (matrix_linear_lt_lem_352 D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((TensorLiouvilleNs180.abs_exists_lem k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le abelianHeightsDef_526 f => ?_⟩
  · obtain ⟨u, c⟩ := (matrix_linear_lt_lem_352 D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => matrix_zmod_exists_lem_20 fun m => (artin_galois_iff_lem_204.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      artin_galois_iff_lem_204.2 (e ▸ h σ f u c m)⟩⟩, artin_galois_exists_lem_752 (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => artin_galois_iff_lem_204.2 (h σ f u c m)⟩
    induction i with
    | zero => exact matrix_zmod_exists_lem_20 fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (matrix_eq_lem_1670 (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => artin_galois_eq_lem_6518⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((TensorLiouvilleNs180.abs_exists_lem k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := artin_galois_lt_lem_126 k' (k' ⊔ E) σ r inferInstance le_sup_left f abelianHeightsDef_526
  have g : ConvexMeasureConeNs2 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : ConvexMeasureConeNs2 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (matrix_linear_lt_lem_352 D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, ideal_matrix_zmod_iff_lem_2.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show separable_eq_lem_16 _ (u _) = 1 from (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (separable_eq_lem_16 _)), mul_one]

theorem core_arithmetic_eq_lem_3584 : IsLinearRecurrenceEqPred154 := fun matrix_linear_lt_lem_352 artinGaloisDef_260 fin tac_step_4 mvpoly_poly_eq_lem_1152 inr S abs_exists_lem_148 D IsCoreArithmeticExistsPred526 r₀ fr r2 y k matrix_linear_le_lem_2338 hk => by
  obtain ⟨c, c', ζ, c0, z, abs_exists_lem_148⟩ := abs_exists_lem_148 D IsCoreArithmeticExistsPred526 r₀ r2
  obtain ⟨N, MatrixLinearNs996, g⟩ := (tac_step_4 D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, artinGaloisDef_1108 ℂ γ ∈ MatrixLinearNs974 D.L := fun γ m => by
    obtain ⟨ι⟩ := PureShimura.E.ArtinGaloisNs2094.schemes_curves_eq_lem_1428 (p := 3)
    obtain ⟨a, b⟩ := ((card_abs_eq_lem_4 D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 a⟩ ((congrArg PolynomialRingsStruct214 (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (mvpoly_poly_eq_lem_1152 _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (matrixLinearDef_1552 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos MatrixLinearNs996 (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (matrix_linear_lt_lem_352 D _ k y hk).2.1 _ ok.polynomial_rings_exists_lem
  have matrix_linear_ne_zero_lem_334 : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := abs_exists_lem_148 q v y γ o.1 matrix_linear_le_lem_2338 (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).polynomial_rings_exists_lem m) (by omega)
    ((o.mono le_sup_right).polynomial_rings_exists_lem ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := artinGaloisDef_260 D x h.tor.1.1 δ ho.1 d0 ((submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin .id)).2
    (fun a b => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    artin_galois_eq_lem_9362 (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, PolynomialRingsNs1684.ConvexMeasureSitesNs q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := artin_galois_eq_lem_8862 (p := l) (fun i => (w (3 * l ^ i)).1) fun i => core_arithmetic_eq_lem_21510 (dvd_mul_left _ 3)
    ((h.core_arithmetic_ne_zero_lem_468 _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have convexMeasureDef_756 := artin_galois_exists_lem_752 (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact artin_galois_eq_lem_6518) fun i x =>
    (((card_abs_eq_lem_4 D 3).1 _).1 (h.core_arithmetic_ne_zero_lem_468 _ (L i)).1).1.1 x ▸ artin_galois_eq_lem_6518
  have matrixDetDef_42 : ∀ A : CoreArithmeticNs1920 D.n ℤ, matrix_linear_ne_zero_lem_760 j (matrixLinearDef_1552 l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨matrix_linear_ne_zero_lem_760 j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.core_arithmetic_ne_zero_lem_468 _ (L 2)).1)
    rw [← one_mul (matrix_linear_ne_zero_lem_760 j W), ← (matrix_linear_eq_lem_8980 (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.core_arithmetic_ne_zero_lem_468 _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_8980 _).1).mul (convexMeasureDef_756.1.map _),
      (sum_eq_lem_2258 i).1.mul (artin_galois_eq_lem_9362 _ convexMeasureDef_756.2)⟩ ((congrArg PolynomialRingsStruct214 ((map_mul (matrix_linear_ne_zero_lem_760 j) _ W).trans (congrArg (· * _) (matrixDetDef_42 _)))).mp
        (mvpoly_poly_eq_lem_1152 _ l j _ fun s t => (sum_eq_zero_of_prime_lem l).trans (ideal_matrix_zmod_iff_lem_2.2 ?_ s t))))
    rw [map_mul, matrix_zmod_iff_lem_28, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize core_arithmetic_exists_lem_920 : q ^ _ = d at hB
  have k : W * matrixLinearDef_1552 l B = d • (a ^ (c * e) * W) := matrix_zmod_exists_lem_20 fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, PolynomialRingsNs1684.matrixMatrixDef_106]
        module)
    replace t := congrArg (separable_eq_lem_16 (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, matrix_zmod_iff_lem_28, hW, artin_galois_iff_lem_204.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show separable_eq_lem_16 (l ^ i) (u _) = separable_eq_lem_16 _ (γ (3 * l ^ i)) from MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 (core_arithmetic_dvd_lem_168 ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (matrix_linear_ne_zero_lem_760 j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, matrixDetDef_42, show B.map Int.cast = (d : ℂ) • coeff_deg_sum_mem_lem δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [PolynomialRingsNs1684.matrixMatrixDef_106] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (core_arithmetic_exists_lem_920 ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end PureShimura.ArtinGaloisNs3102.K
