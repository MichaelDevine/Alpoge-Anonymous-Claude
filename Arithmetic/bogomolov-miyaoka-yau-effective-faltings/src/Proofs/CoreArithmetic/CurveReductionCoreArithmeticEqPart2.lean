module
public import Proofs.CoreArithmetic.CurveReductionDerivEq262

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction
open Polynomial WittSubspaceCarryNs
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] [CharP K p]

theorem core_arithmetic_eq_zero_of_deriv_lem_4 {G : (WittSubspaceCarryNs p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (coeff_nat_deg_mem_lem G) = 0)
    (h1 : aevalAeval x y (derivative (coeff_nat_deg_mem_lem G)) ≠ 0) :
    ∃ z : WittSubspaceCarryNs p K, wittSubspaceDef_76 z = y ∧ (coreArithmeticDef_1288 (algebraMap k K) G).evalEval (witt_teichmuller_prop_lem_4 x) z = 0 := by
  have hg : aevalAeval x y (derivative (coeff_nat_deg_mem_lem G)) ^ p ≠ 0 := pow_ne_zero _ h1
  refine ⟨wittDef_16 y (-aevalAeval x y (derivDef_44 G) / aevalAeval x y (derivative (coeff_nat_deg_mem_lem G)) ^ p),
    witt_prime_coeff_eq_lem _ _, witt_subspace_eq_zero_lem_146 ?_ ?_⟩
  · rw [core_arithmetic_eq_lem_7228, prime_eq_zero_lem_64, witt_prime_coeff_eq_lem, h0, map_zero]
  · rw [deriv_eq_lem_818, witt_prime_coeff_eq_lem, witt_coeff_eq_zero_lem_2, witt_coeff_eq_zero_lem_4, mul_div_cancel₀ _ hg, add_neg_cancel]

theorem DerivStruct18 {G : (WittSubspaceCarryNs p k)[X][Y]} {x y : K} (h0 : aevalAeval x y (coeff_nat_deg_mem_lem G) = 0)
    (h1 : aevalAeval x y (derivative (coeff_nat_deg_mem_lem G)) ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (WittSubspaceCarryNs p k) A) (M : CoreArithmeticNs3300 p k K A) (z : A),
      M.ArtinGaloisStruct12 = x ∧ M.red z = y ∧ aevalAeval M.coord z G = 0 := by
  obtain ⟨z, h_step_hyp_21172, hz⟩ := core_arithmetic_eq_zero_of_deriv_lem_4 h0 h1
  let I : Ideal (WittSubspaceCarryNs p k)[X][Y] := Ideal.span {G}
  have h_mem_hyp_2910 : G ∈ I := Ideal.subset_span rfl
  let primeZmodPrimeDef : (WittSubspaceCarryNs p k)[X][Y] →+* K :=
    (aevalAeval x y : k[X][Y] →ₐ[k] K).toRingHom.comp (mapRingHom (mapRingHom wittSubspaceDef_76))
  have h_step_hyp_6458 : ∀ Q, primeZmodPrimeDef Q = aevalAeval x y (coeff_nat_deg_mem_lem Q) := fun _ => rfl
  let artin_galois_iff_lem_64 : (WittSubspaceCarryNs p k)[X][Y] ⧸ I →+* K := Ideal.Quotient.lift I primeZmodPrimeDef fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_step_hyp_6458 G, h0, mul_zero]
  let J := RingHom.ker artin_galois_iff_lem_64
  have : J.IsPrime := RingHom.ker_isPrime artin_galois_iff_lem_64
  have matrix_eq_zero_lem_168 : ∀ s : J.primeCompl, artin_galois_iff_lem_64 s ≠ 0 := fun s => s.2
  let A := Localization.AtPrime J
  let red : A →+* K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := artin_galois_iff_lem_64)
    fun s => isUnit_iff_ne_zero.mpr (matrix_eq_zero_lem_168 s)
  have h_step_hyp_26672 : ∀ Q, red (algebraMap _ A (Ideal.Quotient.mk I Q)) = aevalAeval x y (coeff_nat_deg_mem_lem Q) := fun Q => by
    simp only [red, IsLocalization.lift_eq, artin_galois_iff_lem_64, Ideal.Quotient.lift_mk, h_step_hyp_6458]
  let f : (WittSubspaceCarryNs p k)[X][Y] →ₐ[WittSubspaceCarryNs p k] A :=
    (IsScalarTower.toAlgHom (WittSubspaceCarryNs p k) ((WittSubspaceCarryNs p k)[X][Y] ⧸ I) A).comp (Ideal.Quotient.mkₐ _ I)
  have h_mem_hyp_2654 : ∀ Q, f Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun _ => rfl
  have hf : ∀ Q, aevalAeval (f (C X)) (f X) Q = algebraMap _ A (Ideal.Quotient.mk I Q) := fun Q =>
    congrArg (fun g => g Q) ((aevalAevalEquiv (WittSubspaceCarryNs p k) A).apply_symm_apply f)
  have hG : aevalAeval (f (C X)) (f X) G = 0 := by
    rw [hf, Ideal.Quotient.eq_zero_iff_mem.mpr h_mem_hyp_2910, map_zero]
  let h_eq_hyp_3892 : (WittSubspaceCarryNs p k)[X][Y] →+* WittSubspaceCarryNs p K :=
    (evalEvalRingHom (witt_teichmuller_prop_lem_4 x) z).comp (mapRingHom (mapRingHom (IsTensorLiouvilleEqPred8 (algebraMap k K))))
  have h_step_hyp_41756 : ∀ Q, h_eq_hyp_3892 Q = (coreArithmeticDef_1288 (algebraMap k K) Q).evalEval (witt_teichmuller_prop_lem_4 x) z := fun _ => rfl
  let schemesCurvesDef_408 : (WittSubspaceCarryNs p k)[X][Y] ⧸ I →+* WittSubspaceCarryNs p K := Ideal.Quotient.lift I h_eq_hyp_3892 fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, h_step_hyp_41756 G, hz, mul_zero]
  have hc0 : ∀ a, wittSubspaceDef_76 (schemesCurvesDef_408 a) = artin_galois_iff_lem_64 a := fun a => by
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [schemesCurvesDef_408, artin_galois_iff_lem_64, Ideal.Quotient.lift_mk, h_step_hyp_41756, h_step_hyp_6458, core_arithmetic_eq_lem_7228, prime_eq_zero_lem_64, h_step_hyp_21172]
  let hom : A →+* WittSubspaceCarryNs p K := IsLocalization.lift (M := J.primeCompl) (S := A) (g := schemesCurvesDef_408)
    fun s => val_iff_lem_2.mpr (by rw [hc0]; exact isUnit_iff_ne_zero.mpr (matrix_eq_zero_lem_168 s))
  have halg : ∀ l : WittSubspaceCarryNs p k,
      algebraMap (WittSubspaceCarryNs p k) A l = algebraMap _ A (Ideal.Quotient.mk I (C (C l))) := fun l => by
    rw [IsScalarTower.algebraMap_apply (WittSubspaceCarryNs p k) ((WittSubspaceCarryNs p k)[X][Y] ⧸ I) A]
    rfl
  refine ⟨A, inferInstance, inferInstance,
    { red := red
      coord := f (C X)
      artin_galois_eq_lem_5758 := fun l => by rw [halg, h_step_hyp_26672]; simp [coeff_nat_deg_mem_lem]
      prop_fld_2280 := fun u hu => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
        rw [IsLocalization.AtPrime.isUnit_mk'_iff]
        intro ha
        apply hu
        have hs := congrArg red (IsLocalization.mk'_spec A a s)
        simp only [map_mul, red, IsLocalization.lift_eq] at hs
        rw [RingHom.mem_ker.mp ha] at hs
        exact (mul_eq_zero.mp hs).resolve_right (matrix_eq_zero_lem_168 s)
      prop_fld_2032 := fun D hD h_coeff_ne_zero_hyp_14 => hD.core_arithmetic_eq_zero_of_deriv_lem h_coeff_ne_zero_hyp_14 hG
        (by rw [hf, h_step_hyp_26672, deriv_eq_lem_200]; exact h1) fun u => by
          obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl u
          obtain ⟨h_step_hyp_34288, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨Qs, hQs⟩ := Ideal.Quotient.mk_surjective (s : (WittSubspaceCarryNs p k)[X][Y] ⧸ I)
          refine ⟨h_step_hyp_34288, Qs, ?_, ?_⟩
          · rw [hf, h_step_hyp_26672, ← h_step_hyp_6458]
            simpa only [← hQs, artin_galois_iff_lem_64, Ideal.Quotient.lift_mk] using matrix_eq_zero_lem_168 s
          · rw [hf, hf, hQs]
            exact IsLocalization.mk'_spec A _ s
      val_fld_1786 := ⟨
        { hom := hom
          prop_fld_722 := fun u => by
            refine RingHom.congr_fun (IsLocalization.ringHom_ext J.primeCompl (S := A)
              (j := wittSubspaceDef_76.comp hom) (k := red) ?_) u
            refine RingHom.ext fun a => ?_
            simp only [RingHom.comp_apply, hom, red, IsLocalization.lift_eq, hc0]
          prop_fld_900 := fun l => by
            rw [halg]
            simp only [hom, IsLocalization.lift_eq, schemesCurvesDef_408, Ideal.Quotient.lift_mk, h_step_hyp_41756]
            simp [coreArithmeticDef_1288] }⟩ },
    f X, ?_, ?_, hG⟩
  · show red (f (C X)) = x
    rw [h_mem_hyp_2654, h_step_hyp_26672]
    simp [coeff_nat_deg_mem_lem]
  · show red (f X) = y
    rw [h_mem_hyp_2654, h_step_hyp_26672]
    simp [coeff_nat_deg_mem_lem]

end Arithmetic2.CurveReduction
