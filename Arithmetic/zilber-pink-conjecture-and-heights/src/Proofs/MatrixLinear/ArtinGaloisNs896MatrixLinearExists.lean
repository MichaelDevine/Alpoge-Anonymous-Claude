import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticNs1144
import Proofs.CombinatoricsGraph.ArtinGaloisNs896CoeffExists94

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix
open Polynomial PolynomialRingsNs606.MatrixLinearNs1606 PureShimura.L
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
theorem matrix_linear_exists_lem_1310 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (D : PolynomialRingsNs280) (hn : D.n ≤ submoduleAbsDef_18) {mm : ℕ} (_ : mm ≤ submoduleAbsDef_18) (h_exists_hyp_226 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2108 ((mm + 1) * (1 + D.n + D.n)) c) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2144 D mm c := by
  obtain ⟨c, _, h_exists_hyp_226⟩ := h_exists_hyp_226
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, matrix_linear_eq_lem_6442⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨(mm + 1) * (c + e1 + e2 * D.n), by subst matrix_linear_eq_lem_6442 he1; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun 𝔱 x B₀ a f d combinatoricsGraphDef_90 hT mp => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = mm * B₀ := ⟨_, rfl⟩
  set ι := Int.castRingHom ℂ
  set h_matrix_eq_hyp_28 := ad D.L ℤ a
  set MatrixLinearNs2194 := h_matrix_eq_hyp_28.map ι
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 h_matrix_eq_hyp_28 := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = MatrixLinearNs2194 := witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := combinatoricsGraphDef_90.1
  have H : MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) := by
    show ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = 0) ?_ ?_ ?_ ?_ combinatoricsGraphDef_90.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [matrix_eq_lem_1910, matrix_eq_lem_2154, matrix_eq_lem_1592, show ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [matrix_linear_prop_of_prime_lem_26]
    · rw [sum_eq_zero_lem_176, zero_mulVec]
    · intro y z _ _ hy hz; rw [matrix_linear_eq_lem_7480, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, hy, smul_zero]
  have matrix_linear_prop_of_matrix_abs_lem_10 := @ex D x hx (submoduleDef_248 a) H MatrixLinearNs2194 hA
  have ex' : ∀ MatrixLinearNs328 M2 : CoreArithmeticNs1920 D.n ℂ, (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ∀ v, MatrixLinearNs2194 *ᵥ v = μ • v → MatrixLinearNs328 *ᵥ v = M2 *ᵥ v) → MatrixLinearNs328 = M2 :=
    fun MatrixLinearNs328 M2 hh => matrix_linear_prop_of_matrix_abs_lem_10 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_62 h_matrix_eq_hyp_28
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → MatrixLinearNs2194 *ᵥ v = μ • v → ‖μ‖ ≤ B₀ := fun μ v z e => by
    have t := matrix_linear_eq_lem_5474 e (f.map ι)
    rw [← polynomial_rings_prop_lem_392, hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.2 μ (mem_rootSet.2 ⟨hT.matrix_linear_eq_of_mvpoly_poly_lem_274.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have h_nat_deg_hyp_62 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ‖μ‖ ≤ B₀ := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨𝓡, hR⟩ : ∃ 𝓡 : Set ℂ, 𝓡 = (fun p : ℕ × ℂ => p.1 * p.2) '' Set.Iic mm ×ˢ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 := ⟨_, rfl⟩
  have sk : ∀ k ≤ mm, ∀ {μ}, μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 → k * μ ∈ 𝓡 := fun k h μ m => hR.ge ⟨(k, μ), ⟨h, m⟩, rfl⟩
  have artin_galois_le_lem_2234 : ∀ {μ}, μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 → μ ∈ 𝓡 := fun m => by simpa using sk 1 mp m
  have matrix_linear_le_lem_2338 : ((mm : ℂ) * ·) '' IsMultiplicativeSpectrumPoint MatrixLinearNs2194 ⊆ 𝓡 := Set.forall_mem_image.2 fun _ => sk mm le_rfl
  have fn := (Set.finite_Iic mm).prod s1
  have hRb : ∀ μ ∈ 𝓡, IsIntegral ℤ μ ∧ ‖μ‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ 𝓡 := fun μ m₀ => by
    obtain ⟨⟨k, μ⟩, ⟨h, m⟩, rfl⟩ := hR.le m₀
    refine ⟨(isIntegral_natCast k).mul (witt_subspace_eq_lem_2272 μ m).1, ?_, fun σ => by simpa using sk k h ((witt_subspace_eq_lem_2272 μ m).2 σ)⟩
    rw [norm_mul, Complex.norm_natCast, hB, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 h) (h_nat_deg_hyp_62 μ m) (norm_nonneg _) mm.cast_nonneg
  obtain ⟨MatrixLinearNs298, h_measurable_hyp_14⟩ : ∃ MatrixLinearNs298, MatrixLinearNs298 = mm • h_matrix_eq_hyp_28 := ⟨_, rfl⟩
  have eg : ∀ (μ : ℂ) v, MatrixLinearNs2194 *ᵥ v = μ • v → MatrixLinearNs298.map ι *ᵥ v = (mm * μ) • v := fun μ v k => by
    rw [h_measurable_hyp_14, ← RingHom.mapMatrix_apply, map_nsmul, smul_mulVec, mul_smul, Nat.cast_smul_eq_nsmul]; exact congrArg _ k
  obtain ⟨P, q, m, z₀, u⟩ := h_exists_hyp_226 𝓡 B (hR ▸ fn.image _) (by
    rw [hR]
    refine (Set.ncard_image_le fn).trans ?_
    rw [Set.ncard_prod, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
    exact Nat.mul_le_mul_left _ s2) hRb
  obtain ⟨h_eq_hyp_4996, hPc, hqs, hm0, hz₀, polynomial_rings_eq_lem_1442, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ ((mm : ℂ) * ·) '' IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [combinatorics_graph_eq_lem_2010, Int.cast_natCast, ← u.zero (artin_galois_le_lem_2234 (.inl rfl)), sub_eq_zero]
    exact ⟨fun t => u.inj (matrix_linear_le_lem_2338 hμ) (artin_galois_le_lem_2234 (.inl rfl)) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, h_lt_hyp_894, h_le_hyp_6800, h_mem_hyp_2498, h_step_hyp_53074⟩ := norm_le_lem_1202 MatrixLinearNs298 _ (s1.image _) (fun MatrixLinearNs328 M2 hh => ex' MatrixLinearNs328 M2 fun μ m v k => hh _ ⟨μ, m, rfl⟩ v (eg μ v k)) _ hy0
  obtain ⟨C1, h_step_hyp_22398⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => h_step_hyp_22398 ▸ abs_le_of_coeff_nat_deg_lem (hPc k).1 (hPc k).2 hz₀
  have h_step_hyp_37684 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans h_eq_hyp_4996) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨AbelianHeightsNs314, h_step_hyp_41696⟩ : ∃ AbelianHeightsNs314 : ℕ, AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have h_lt_hyp_590 : 0 < C1 := by rw [h_step_hyp_22398]; positivity
  have h_lt_hyp_706 : 0 < AbelianHeightsNs314 := by rw [h_step_hyp_41696]; positivity
  have h_norm_hyp_176 : ρ.natAbs ≤ AbelianHeightsNs314 ^ D.n := by
    have t := h_step_hyp_53074 AbelianHeightsNs314 (by exact_mod_cast h_lt_hyp_706) fun μ hμ => (norm_le_of_coeff_nat_deg_lem h_step_hyp_37684 hyc (hRb μ (matrix_linear_le_lem_2338 hμ)).2.1).trans_eq (by rw [h_step_hyp_41696]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (AbelianHeightsNs314 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero polynomial_rings_eq_lem_1442 hqz) h_lt_hyp_894), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have polynomial_rings_eq_lem_4406 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have val_fld_5610 : C1 ≤ (B + 2) ^ e1 := by
      rw [h_step_hyp_22398, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) le_rfl) (Nat.pow_le_pow_left (coeff_nat_deg_abs_le_lem_8 _ _) _)
    have h_step_hyp_16512 : AbelianHeightsNs314 ≤ (B + 2) ^ e2 := by
      calc AbelianHeightsNs314 = (c + 1) * (2 * C1) * (B + 1) ^ c := h_step_hyp_41696
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (coeff_nat_deg_abs_le_lem_8 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact polynomial_rings_eq_lem_4406) val_fld_5610)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [matrix_linear_eq_lem_6442, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans val_fld_5610)) (h_norm_hyp_176.trans (Nat.pow_le_pow_left h_step_hyp_16512 _))
      _ = (B + 2) ^ (c + e1 + e2 * D.n) := by rw [pow_add, pow_add, pow_mul]
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by have := @Nat.lt_pow_self mm (B₀ + 2) (by omega); rw [hB, pow_succ]; nlinarith) _
  · intro l _ N hl hN h_eq_hyp_2344
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have h_zmod_ne_zero_hyp_12 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have h_zmod_ne_zero_hyp_4 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have val_fld_3768 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have h_dvd_hyp_84 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 h_eq_hyp_2344)
    have fN : (N : ZMod l) ≠ 0 := fun h => h_dvd_hyp_84 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have h_step_hyp_15874 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ h_zmod_ne_zero_hyp_4
    have h_step_hyp_12316 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => h_step_hyp_15874 (by rw [h, map_zero])
    obtain ⟨IsCoreArithmeticLePred110, h_le_hyp_916⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have h_eq_hyp_3954 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * IsCoreArithmeticLePred110) := by linear_combination h_le_hyp_916
    have hu0 : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) ≠ 0 := fun h => h_step_hyp_12316 (by rw [h_eq_hyp_3954, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [coeff_exists_lem_6]; exact Int.cast_ne_zero.2 h_step_hyp_12316
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have linear_recurrence_eq_lem_476 : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(polynomial_rings_eq_lem_6110 P q _ 0).1, u.zero (artin_galois_le_lem_2234 (.inl rfl)), ← (polynomial_rings_eq_lem_6110 P q _ 0).2, inv_mul_cancel₀ n']
    have artin_galois_le_lem_818 : ∀ μ ∈ 𝓡, ∀ ν ∈ 𝓡, μ + ν ∈ 𝓡 → aeval (μ + ν) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        aeval μ (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) * aeval ν (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := fun μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' polynomial_rings_mem_of_mvpoly_poly_lem_170)
      rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q _ 0).2] at this
      rw [(polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, (polynomial_rings_eq_lem_6110 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    obtain ⟨Is, inv, fix⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA linear_recurrence_eq_lem_476 fun μ m ν m' h => artin_galois_le_lem_818 μ (artin_galois_le_lem_2234 m) ν (artin_galois_le_lem_2234 m') (artin_galois_le_lem_2234 h)
    have core_arithmetic_ne_zero_lem_632 : ∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, ∀ k ≤ mm, aeval (k * μ) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = aeval μ (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ k := fun μ m k => by
      induction k with
      | zero => intro; rw [Nat.cast_zero, zero_mul, linear_recurrence_eq_lem_476, pow_zero]
      | succ k i =>
        intro h
        have := sk _ h m
        rw [Nat.cast_succ, add_one_mul] at this ⊢
        rw [artin_galois_le_lem_818 _ (sk k (by omega) m) μ (artin_galois_le_lem_2234 m) this, i (by omega), pow_succ]
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : aeval (ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) ^ mm = aeval (matrixMatrixDef_106 MatrixLinearNs298) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) :=
      Matrix.map_injective (algebraMap ℚ ℂ).injective (matrix_linear_prop_of_matrix_abs_lem_10 fun μ m _ v k => by
        simp only [← map_pow, polynomial_rings_prop_lem_392]
        rw [matrix_linear_eq_lem_5474 (M := (ad D.L ℚ (submoduleDef_248 a)).map (algebraMap ℚ ℂ)) (hA.symm ▸ k :), matrix_linear_eq_lem_5474 (M := (matrixMatrixDef_106 MatrixLinearNs298).map (algebraMap ℚ ℂ))
          ((congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Rat.cast_intCast _)).trans (eg μ v k)), eval_map_algebraMap, eval_map_algebraMap,
          map_pow, core_arithmetic_ne_zero_lem_632 μ m mm le_rfl])
    set s := aeval (ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have matrix_eq_zero_lem_168 : ∀ (A' : CoreArithmeticNs1920 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, MatrixLinearNs2194 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194, -μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194 → sg μ ∈ IsMultiplicativeSpectrumPoint MatrixLinearNs2194) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg h_step_hyp_50370 h_finrank_eq_hyp_16 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (matrix_linear_prop_of_matrix_abs_lem_10 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : CoreArithmeticNs1920 D.n ℤ)).map ι) fun μ m m' v k => (coeff_eq_lem_556 P 0 (h_step_hyp_50370 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.mvpoly_poly_ideal_eq_zero_lem_10 _ (artin_galois_le_lem_2234 (h_finrank_eq_hyp_16 μ m m'))).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have CoreArithmeticNs3954 := matrix_eq_zero_lem_168 h_matrix_eq_hyp_28 id (fun μ v k => k) fun μ m _ => m
    have G2 := matrix_eq_zero_lem_168 (-h_matrix_eq_hyp_28) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, h_le_hyp_1782⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ CoreArithmeticNs3954 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    obtain ⟨H2, h_step_hyp_49376⟩ := combinatorics_graph_eq_of_coeff_lem_2 _ _ G2 N w q _ h_eq_hyp_3954 hu0 polynomial_rings_eq_lem_1442
    have hs : s = ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H1) := by
      rw [← h_le_hyp_1782, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, ← witt_subspace_eq_lem_336]
    have hs' : aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * IsCoreArithmeticLePred110 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • matrixMatrixDef_106 H2) := by
      rw [← h_step_hyp_49376, ← coeff_exists_lem_6, ← linearRecurrenceDef_156, witt_subspace_eq_lem_336, matrixMatrixDef_106, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (h_matrix_eq_hyp_28.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (submoduleDef_248 a)) _ = _
      rw [witt_subspace_eq_lem_336]; exact linearRecurrenceDef_156 P q _ h_matrix_eq_hyp_28
    generalize hu : (1 + N * w * IsCoreArithmeticLePred110 : ℤ) = u at hs hs' h_eq_hyp_3954 hu0
    obtain ⟨ε, prop_fld_734, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have h_step_hyp_22564 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, prop_fld_734, Int.cast_mul]
    have cont_eq_zero_lem : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (submoduleDef_248 a)) (core_arithmetic_eq_lem_4396 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - IsCoreArithmeticLePred110 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, aeval_mem_adjoin_singleton ℚ _, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => h_step_hyp_15874 ?_)
        rw [h_eq_hyp_3954, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) IsCoreArithmeticLePred110)
          rwa [show u - ↑N * w * IsCoreArithmeticLePred110 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, h_step_hyp_22564]
      have hu' : (u : ℚ) = 1 + N * w * IsCoreArithmeticLePred110 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro convexMeasureDef_152 _
      set CoreArithmeticNs3124 := aeval MatrixLinearNs298 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set IsArtinGaloisMemPred14 := aeval MatrixLinearNs298 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (V * CoreArithmeticNs3124)
      have h_step_hyp_28750 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 h_lt_hyp_894
      have h_step_hyp_43242 : ∀ A X : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 A * matrixMatrixDef_106 X = matrixMatrixDef_106 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have h_eq_hyp_2550 : matrixMatrixDef_106 MatrixLinearNs298 * PolynomialRingsNs782 = 0 := by
        have e : PolynomialRingsNs782 = (ρ : ℚ)⁻¹ • matrixMatrixDef_106 (ρ • 1 - V * CoreArithmeticNs3124) := Matrix.ext fun i j => by
          simp only [PolynomialRingsNs782, matrixMatrixDef_106, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, h_step_hyp_43242, h_mem_hyp_2498]
        ext i j; simp [matrixMatrixDef_106]
      have hcol : ∀ j, ad D.L ℚ (submoduleDef_248 a) *ᵥ (fun k => PolynomialRingsNs782 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun h_eq_hyp_2550 i) j
        rw [h_measurable_hyp_14, show matrixMatrixDef_106 (mm • h_matrix_eq_hyp_28) = (mm : ℚ) • matrixMatrixDef_106 h_matrix_eq_hyp_28 from (map_nsmul (Int.castRingHom ℚ).mapMatrix mm h_matrix_eq_hyp_28).trans
          (Nat.cast_smul_eq_nsmul ℚ mm _).symm, Matrix.smul_mul] at this
        rw [witt_subspace_eq_lem_336]; exact ((mul_eq_zero (a := (mm : ℚ)) (b := (matrixMatrixDef_106 h_matrix_eq_hyp_28 * PolynomialRingsNs782) i j)).1 this).resolve_left (Nat.cast_ne_zero.2 mp.ne')
      have hsP : s * PolynomialRingsNs782 = PolynomialRingsNs782 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      replace hsP : s ^ mm * PolynomialRingsNs782 = PolynomialRingsNs782 := Nat.rec (motive := fun k => s ^ k * PolynomialRingsNs782 = PolynomialRingsNs782) (by rw [pow_zero, one_mul])
        (fun k i => by rw [pow_succ, mul_assoc, hsP, i]) mm
      have hmem : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 ∈ sumDef_80 l 𝔱 := by
        have e : (E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 : CoreArithmeticNs1920 D.n ℚ_[l]) *ᵥ convexMeasureDef_152 = ∑ j, convexMeasureDef_152 j • PolynomialRingsNs606.matrix_linear_eq_lem_11738 (fun k => PolynomialRingsNs782 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.core_arithmetic_eq_lem_218, PolynomialRingsNs606.matrix_linear_eq_lem_11738, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have h_eq_hyp_2662 : matrixMatrixDef_106 IsArtinGaloisMemPred14 = (aeval (MatrixLinearNs298.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have h_step_hyp_50370 := polynomial_rings_prop_lem_392 (evalRingHom (q.eval 0 * N * w)) (MatrixLinearNs298.map C) P
        rw [show (MatrixLinearNs298.map C).map (evalRingHom (q.eval 0 * N * w)) = MatrixLinearNs298 from Matrix.ext fun i j => by simp] at h_step_hyp_50370
        ext i j
        simp only [IsArtinGaloisMemPred14, map_sub, aeval_C, ← h_step_hyp_50370, Algebra.algebraMap_eq_smul_one, matrixMatrixDef_106, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, coeff_exists_lem_6, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have h_ideal_hyp_96 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s ^ mm - 1) = matrixMatrixDef_106 IsArtinGaloisMemPred14 := by
        rw [h_eq_hyp_2662, polynomial_rings_eq_of_mvpoly_poly_lem_560, linearRecurrenceDef_156, coeff_exists_lem_6, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 h_step_hyp_12316), one_smul]
      have hS := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_ideal_hyp_96
      rw [matrix_eq_of_prime_lem_20] at hS
      have h_eq_hyp_1520 : ((ρ : ℤ) : ℚ) • (1 - PolynomialRingsNs782) = matrixMatrixDef_106 (V * CoreArithmeticNs3124) := by
        simp only [PolynomialRingsNs782, sub_sub_cancel, smul_smul, mul_inv_cancel₀ h_step_hyp_28750, one_smul]
      have hP := combinatorics_graph_eq_of_prime_lem_30 (l := l) h_eq_hyp_1520
      rw [matrix_eq_of_prime_lem_20] at hP
      have hK : V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) * (V * CoreArithmeticNs3124) := by
        calc V * IsArtinGaloisMemPred14 * (V * CoreArithmeticNs3124) = V * CoreArithmeticNs3124 * (V * CoreArithmeticNs3124) + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124) * (V * CoreArithmeticNs3124) := by noncomm_ring
          _ = _ := by rw [h_le_hyp_6800, add_mul, smul_mul, one_mul]
      have h_exists_hyp_214 : IsArtinGaloisMemPred14.map φ = CoreArithmeticNs3124.map φ := by
        simp only [IsArtinGaloisMemPred14, CoreArithmeticNs3124]
        rw [polynomial_rings_prop_lem_392, polynomial_rings_prop_lem_392, combinatorics_graph_eq_lem_5018, combinatorics_graph_eq_lem_5018, hφt]
      have h_le_hyp_10896 : φ.mapMatrix (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)) = φ ρ • (1 : CoreArithmeticNs1920 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ IsArtinGaloisMemPred14, RingHom.mapMatrix_apply φ CoreArithmeticNs3124, h_exists_hyp_214, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have diff_det_eq_of_matrix_lem_6 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (IsArtinGaloisMemPred14 - CoreArithmeticNs3124)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, h_le_hyp_10896, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ val_fld_3768 e
      have hSP : (E.core_arithmetic_eq_lem_218 (s ^ mm) : CoreArithmeticNs1920 D.n ℚ_[l]) * E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 = E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.core_arithmetic_eq_lem_218 PolynomialRingsNs782 *ᵥ convexMeasureDef_152, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact norm_le_of_det_prime_lem _ _ _ V IsArtinGaloisMemPred14 (V * CoreArithmeticNs3124) _ ρ h_step_hyp_12316 h_lt_hyp_894 hS hP hK diff_det_eq_of_matrix_lem_6 hSP convexMeasureDef_152
end PureShimura.ArtinGaloisNs896
