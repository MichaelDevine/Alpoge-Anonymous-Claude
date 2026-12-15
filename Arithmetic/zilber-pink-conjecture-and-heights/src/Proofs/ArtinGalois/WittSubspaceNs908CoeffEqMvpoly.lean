import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe

noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_of_mvpoly_poly_lem_314 {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (CoreArithmeticNs16 K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (CoreArithmeticNs16 K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoreArithmeticNs16 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (CoreArithmeticNs16 K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (threeSiteGhzOrWittVar p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, IsPolynomialRingsExistsPred102]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem artin_galois_eq_of_prime_lem_22 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : ConvexMeasureNs106 (fun _ : σ => m + 1))
    (core_arithmetic_eq_lem_15176 : v.1.2 = 0) : deg_ne_lem p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [val_iff_lem_160, core_arithmetic_eq_lem_15176, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem artin_galois_eq_lem_6574 : MvpolyPolyPrimeStruct := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  have h_step_hyp_40868 := coeff_eq_of_mvpoly_poly_lem_314 p (MatrixLinearNs370.AlgClosureLoc6 p) n (mvpolyPolyAbsDef_80 (s := s) n k τ ρ u i)
  refine ⟨h_step_hyp_40868, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_le_hyp_1824 : 1 ≤ polynomialRingsDef_150 k := by
    have h_dvd_hyp_98 := Nat.one_le_pow 8 k hk
    unfold polynomialRingsDef_150
    omega
  let v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct392 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : PolynomialRingsStruct392 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have IsPolyCoeffNatDegLePred6 := artin_galois_eq_of_prime_lem_22 (σ := PolynomialRingsStruct392 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (supp_iff_lem_72 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact IsPolyCoeffNatDegLePred6.ge
  · refine (supp_iff_lem_50 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [IsPolyCoeffNatDegLePred6]
    exact_mod_cast h_le_hyp_1824
  · simp only [AlgHom.toLinearMap_apply, map_pow, ideal_eq_lem_354, Nat.add_sub_cancel]
    rfl

end Arithmetic2.E.WittSubspaceNs908
