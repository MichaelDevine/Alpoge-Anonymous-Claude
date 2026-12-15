import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.MatrixLinear.CoreArithmeticNs2568DecompMatrixLinearDecomp
import Proofs.MatrixLinear.MatrixLinearNs1282MatrixLinearEqPart2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix PureShimura.L LieModule LieAlgebra
open PureShimura Polynomial
theorem artin_galois_eq_lem_10108 (D : PolynomialRingsNs280) (hS : W.IsPolynomialRingsNeZeroPred D) : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_2836 D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, prop_fld_860, h_step_hyp_54376⟩, ⟨hhom, ⟨N, h_step_hyp_62672, h_exists_hyp_264⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (matrix_linear_mem_lem_2370 D.L ℚ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  have det_ne_zero_fld : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := det_ne_zero_lem_14 D.mem
  obtain ⟨val_fld_4070, diff_det_eq_of_matrix_lem_6, A, -, hA, -⟩ := h_exists_hyp_264
  have hs : PolynomialRingsNs2058.AbelianHeightsNs16 D.L δ 𝔱 := ⟨hk, hhom.1, diff_det_eq_of_matrix_lem_6, h_step_hyp_54376, prop_fld_860, hsep, hreg, hn⟩
  have hxp : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := PolynomialRingsNs2058.polynomial_rings_exists_lem h_step_hyp_54376 hadm.2.2
  have hu : ∀ l ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs2058.matrix_linear_exists_lem_936 δ hl
    exact PolynomialRingsNs2058.matrix_linear_eq_lem_208 hs x hxp hfix abs_sum_le_lem_246 core_arithmetic_eq_lem_15176
  have hy : PolynomialRingsNs2058.PolynomialRingsNs2228 D.L δ 𝔱 := ⟨hs, det_ne_zero_fld, hu⟩
  obtain ⟨r, hr0, h_card_le_hyp_374, h_step_hyp_2084⟩ := PolynomialRingsNs2058.tensor_liouville_le_lem_2 hA val_fld_4070 hsep hn hu
  have IsPolyCoeffNatDegLePred6 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ PolynomialRingsNs2058.coreArithmeticDef_62 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => PolynomialRingsNs2058.poly_coeff_prod_mem_lem_2 μ h
  have hst : ∀ i, (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ (PolynomialRingsNs2058.matrix_linear_eq_lem_8260 δ i)) := by
    intro i
    rw [show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map star =
      (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs _ (PolynomialRingsNs2058.card_ne_lem i),
      PolynomialRingsNs2058.card_eq_lem_46 hy]
    rfl
  refine ⟨PolynomialRingsNs2058.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos val_fld_4070 hr0, PolynomialRingsNs2058.sum_iff_lem hy D.mem⟩, fun i => ?_, ?_⟩, IsPolyCoeffNatDegLePred6, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) := by exact_mod_cast h_card_le_hyp_374
    have hd : (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card ≤ D.n := by rw [PolynomialRingsNs2058.separable_card_nat_deg_lt_lem δ hsep]; exact     IsPolyCoeffNatDegLePred6
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((PolynomialRingsNs2058.coreArithmeticDef_62 δ).card * (PolynomialRingsNs2058.coreArithmeticDef_62 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨PolynomialRingsNs2058.poly_mem_lem_8 _, fun p j => ?_, fun p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j, fun j => PolynomialRingsNs2058.matrix_linear_mem_of_card_lem_2 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_hyp_28792 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_hyp_28792.mul (h_step_hyp_2084 _ (PolynomialRingsNs2058.card_ne_lem i) p j)
    · have hσ : σ (PolynomialRingsNs2058.lam δ i) ∈ PolynomialRingsNs2058.ArtinGaloisNs46 δ := by
        refine Finset.mem_erase.2 ⟨fun h => PolynomialRingsNs2058.inj_ne_of_card_lem i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact PolynomialRingsNs2058.artin_galois_mem_lem_1242 σ.toRingHom (PolynomialRingsNs2058.card_ne_lem i)
      obtain ⟨j, hj⟩ := PolynomialRingsNs2058.sum_exists_lem_246 hσ
      refine ⟨j, ?_⟩
      show (PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ i)).map σ = PolynomialRingsNs2058.idealSumDef (PolynomialRingsNs2058.supp_coeff_eq_lem_16 δ) (PolynomialRingsNs2058.coreArithmeticDef_62 δ) (PolynomialRingsNs2058.lam δ j)
      rw [PolynomialRingsNs2058.matrix_linear_eq_lem_310 hs σ (PolynomialRingsNs2058.card_ne_lem i), ← hj]
  · intro c a ha hz
    exact PolynomialRingsNs2058.matrixLinearDef_1292 (PolynomialRingsNs2058.R hy) D.mem (fun i => PolynomialRingsNs2058.card_eq_lem_408 hy i) hst _ (fun i p j => PolynomialRingsNs2058.matrix_linear_mem_lem_2088 _ hK (PolynomialRingsNs2058.card_ne_lem i) p j) c a ha hz
  · intro χ hχ
    rw [PolynomialRingsNs2058.card_lt_lem_46, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (PolynomialRingsNs2058.matrix_linear_prop_lem_1838 hA hχ)
end PureShimura.CoreArithmeticNs2568
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
open Matrix NumberField
open E (AlgClosureLoc10)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
theorem det_exists_lem_52 (hA : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (hB : DiscrFinrankMatrixStruct) : ∀ D, IsPolynomialRingsNeZeroPred D → ∀ f, ∃ c ≤ ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_2000 D f c := by
  classical
  refine fun D h_step_hyp_36044 f => ⟨((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf coreArithmeticDef_2500 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : CoreArithmeticNs1920 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, coreArithmeticDef_2500 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, complexAnalyticDef_134, dt, ci⟩, one, e1, e2, logHeightFinrankDef_2, om, kl, deriv_norm_integral_le_lem_2⟩ := hB F D ε h_step_hyp_36044
    (fun y => matrix_iff_lem_90 (algebraMap F ℂ) (by rw [complexAnalyticDef_6, complexAnalyticDef_6, val_eq_lem_8, hε])) (matrix_iff_lem_90 (algebraMap F ℂ) (by rw [complexAnalyticDef_6, id])) (fun z => ε0 (by rw [z, matrix_abs_lt_lem_2]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (polynomial_rings_eq_of_mvpoly_poly_lem_762 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← complexAnalyticDef_6] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_iff_lem_90 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have linear_recurrence_eq_lem_486 : (matrix_linear_mem_lem_2370 D₁.L ℂ).det ≠ 0 := PureShimura.L.det_ne_zero_lem_14 D₁.mem
  obtain ⟨J, h_step_hyp_63304, h_step_hyp_43616⟩ : ∃ J, IsMatrixMemPred6 F J ∧ matrix_linear_mem_lem_2370 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ :=
    ⟨((matrix_linear_mem_lem_2370 D₁.L F)⁻¹ * (Pᵀ * matrix_linear_mem_lem_2370 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← matrix_eq_lem_1062 (algebraMap F ℂ), ← complexAnalyticDef_6, mul_nonsing_inv_cancel_left _ _ (PureShimura.L.det_ne_zero_lem_14 D₁.mem).isUnit, complexAnalyticDef_6, matrix_eq_lem_1062]; rfl⟩
  have val_fld_2604 : IsMatrixMemPred6 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := matrix_linear_eq_lem_3186 linear_recurrence_eq_lem_486 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← matrix_eq_lem_1062 (x τ), ← complexAnalyticDef_6, ← Matrix.mul_assoc, h_step_hyp_43616, ← matrix_eq_lem_1062 (algebraMap F ℂ), ← transpose_map, ← complexAnalyticDef_6, ← complexAnalyticDef_6]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : LinearRecurrenceNs94) : ∃! τ, τ ∈ Finset.univ.image x ∧ CoreArithmeticNs3388 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have artinGaloisDef_1498 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (matrix_linear_mem_lem_2370 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← matrix_eq_lem_1062 (algebraMap F ℂ), ← complexAnalyticDef_6, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (deriv_norm_integral_le_lem_2 i k).map (algebraMap F ℂ).toIntAlgHom
  have artinGaloisDef_392 (z) (m : z ∈ F) : ∃ ω ∈ cen D₁.L ℚ, P.map (algebraMap F ℂ) * polynomial_rings_eq_of_matrix_lem_166 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show polynomial_rings_eq_of_matrix_lem_166 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← complexAnalyticDef_6, h.2]; rfl⟩
  replace logHeightFinrankDef_2 := log_height_eq_zero_lem_26 (algebraMap F ℂ) logHeightFinrankDef_2
  replace e1 := (complexAnalyticDef_6 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * matrixMatrixDef_208 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, complexAnalyticDef_6]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have matrix_linear_eq_lem_534 : J * ε' = J := (matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (matrix_linear_iff_lem_858 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (logHeightFinrankDef_2 y) ((PureShimura.L.matrix_linear_eq_lem_290 y).trans (mul_neg _ _).symm) ((PureShimura.L.matrix_linear_eq_lem_290 _).trans (mul_neg _ _).symm)
  have or (σ : LinearRecurrenceNs94) (n : ¬ CoreArithmeticNs3388 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := artinGaloisDef_392 z m
    have p : polynomial_rings_eq_of_matrix_lem_166 ω * J = z • J := by
      simpa using matrix_det_mem_lem_20 linear_recurrence_eq_lem_486 h_step_hyp_43616 (A := polynomial_rings_eq_of_matrix_lem_166 ω) (A' := polynomial_rings_eq_of_matrix_lem_166 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (matrix_linear_iff_lem_858 (polynomial_rings_eq_of_mvpoly_poly_lem_762 (Rat.castHom ℂ) c)) (by simp)
    have p' : polynomial_rings_eq_of_matrix_lem_166 ω * J.map σ = σ z • J.map σ := by
      rw [← matrix_eq_lem_348 σ, ← complexAnalyticDef_6, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have combinatoricsGraphDef_306 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * matrixMatrixDef_208 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [complexAnalyticDef_6, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', matrix_linear_eq_lem_5786 e⟩), Matrix.zero_mul], ← matrix_eq_lem_1710 (matrix_eq_lem_1686 h_step_hyp_63304 val_fld_2604) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, matrix_linear_eq_lem_534] at this
  have IsDerivExistsPred14 : J * J' ∈ cen D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, logHeightFinrankDef_2, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have prop_fld_68 : J * J' * J = J := by rw [Matrix.mul_assoc, combinatoricsGraphDef_306, matrix_linear_eq_lem_534]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [logHeightFinrankDef_2, mulVec_mulVec, combinatoricsGraphDef_306, cont_eq_lem_42 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, combinatoricsGraphDef_306, cont_eq_lem_42 hε, ← Matrix.mul_assoc, matrix_linear_eq_lem_534]
  have z0 (D : PolynomialRingsNs280) : 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => PureShimura.L.det_ne_zero_lem_14 (R := ℚ) D.mem
    ((Int.cast_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (matrix_linear_mem_lem_2370 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨complexAnalyticDef_134.1, complexAnalyticDef_134.2.1, complexAnalyticDef_134.2.2.1, complexAnalyticDef_134.2.2.2.1, complexAnalyticDef_134.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), complexAnalyticDef_134.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨combinatoricsGraphDef_306, matrix_linear_eq_lem_534, e1, by rw [Matrix.mul_assoc, e2, matrix_linear_eq_lem_534], IsDerivExistsPred14, fun ω c => ?_, fun y => ?_⟩, h_step_hyp_63304, val_fld_2604,
      witt_subspace_eq_of_matrix_lem_112 ?_ (det_prop_of_matrix_lem_8 (L := D₁.L) (d := discr F) fun i j => ?_), witt_subspace_eq_of_matrix_lem_112 ?_ (det_prop_of_matrix_lem_8 artinGaloisDef_1498), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← prop_fld_68, ← Matrix.mul_assoc, matrix_eq_lem_2616 D₁ c IsDerivExistsPred14, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, matrix_linear_eq_lem_534]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← cont_eq_lem_42 IsDerivExistsPred14, mulVec_mulVec, prop_fld_68]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [h_step_hyp_43616, ← PureShimura.L.matrix_eq_zero_lem_248, ← transpose_mul]; exact artinGaloisDef_1498 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1282
