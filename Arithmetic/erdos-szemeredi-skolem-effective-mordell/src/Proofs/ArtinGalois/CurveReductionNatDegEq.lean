module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart23
public import Proofs.ArtinGalois.CurveReductionCoeffNatDeg
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGalois2234

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]
variable {x y : L} {G : k[X][Y]}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem nat_deg_eq_lem_160 {P : CoreArithmeticNs226 k L} (hx : 1 < P.1 x) {q : k[X]} (hq : q ≠ 0) :
    P.1 (aeval x q) = P.1 x ^ q.natDegree := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hc : ∀ i, P.1 (algebraMap k L (q.coeff i)) ≤ 1 := fun i => by
    rcases eq_or_ne (q.coeff i) 0 with h | h
    · simp [h]
    · rw [P.2.2 _ h]
  have htop :
      P.1 (aeval x (monomial q.natDegree (q.coeff q.natDegree))) = P.1 x ^ q.natDegree := by
    rw [aeval_monomial, map_mul, map_pow, ← leadingCoeff, P.2.2 _ (leadingCoeff_ne_zero.2 hq),
      one_mul]
  rw [P.sum_eq_zero_lem_206 hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
  conv_lhs => rw [q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)]
  rw [map_sum, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, htop]
  rw [htop]
  refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [aeval_monomial, map_mul, map_pow]
  calc _ ≤ 1 * P.1 x ^ i := by gcongr; exact hc i
    _ < _ := by
      rw [one_mul, P.sum_eq_zero_lem_206 hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp,
        nsmul_eq_mul, nsmul_eq_mul]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) hx

theorem nat_deg_prop_lem_12 (hx : IsDerivCoeffExistsPred2 k x) (htop : adjoin k {x, y} = ⊤)
    (hy : y ∈ matrixDef_200 (val_iff_lem_160 k x)⁻) : ∃ G : k[X][Y], ArtinGaloisNs1122 x y G ∧ ArtinGaloisNs2758 G.natDegree G := by
  have hxt := hx.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  have := separable_exists_lem_6 hxt
  have hneg : ∀ P : CoreArithmeticNs226 k L, (val_iff_lem_160 k x)⁻ P = max (-P.nat_deg_exists_lem x) 0 := fun P => by
    rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, supp_eq_lem_4]
  have h_step_hyp_30152 : ∀ P : CoreArithmeticNs226 k L, min (P.nat_deg_exists_lem x) 0 ≤ P.nat_deg_exists_lem y := fun P => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [CoreArithmeticNs226.nat_deg_exists_lem]
    · have := (artin_galois_iff_lem_798 hy0).1 hy P
      rw [hneg] at this
      omega
  have hinv : ∀ P : CoreArithmeticNs226 k L, P.nat_deg_exists_lem x⁻¹ = -P.nat_deg_exists_lem x := fun P => by
    simpa using P.artin_galois_eq_zero_lem_668 x (-1)
  have hyi : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  choose q hq using coeff_mem_lem_166 hx y fun P h => by have := h_step_hyp_30152 P; omega
  obtain ⟨G, hGf, h_step_hyp_55716, h_measurable_hyp_90⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨q i, (hq i).symm⟩) (minpoly.monic hyi)
  have h_step_hyp_10820 : k⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]; exact htop)
  have hP : ArtinGaloisNs1122 x y G :=
    ⟨hxt, h_measurable_hyp_90, by rw [← artin_galois_eq_lem_234, hGf]; exact minpoly.aeval k⟮x⟯ y, htop,
      by rw [h_step_hyp_55716, ← IntermediateField.adjoin.finrank hyi, h_step_hyp_10820, finrank_top']⟩
  refine ⟨G, hP, ?_⟩
  have hK : k⟮x⁻¹⟯ = k⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))
  have primeSpectrumIdealPrimeDef : IsDerivCoeffExistsPred2 k x⁻¹ := ⟨fun h => hxt (IsAlgebraic.inv_iff.1 h), by rw [hK]; exact hx.2⟩
  choose r hr using coeff_mem_lem_166 primeSpectrumIdealPrimeDef (y / x) fun P h => by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [CoreArithmeticNs226.nat_deg_exists_lem]
    · rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 hy0 (inv_ne_zero hx0)]
      have := h_step_hyp_30152 P; have := hinv P; omega
  have h_norm_le_hyp_160 : ∀ i, algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ (y / x)).coeff i) = aeval x⁻¹ (r i) :=
      fun i => by
    have e := congrArg
      (fun E : IntermediateField k L => ((minpoly E (y / x)).map (algebraMap E L)).coeff i) hK
    simp only [coeff_map] at e
    rw [← e, hr, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hzi : IsIntegral k⟮x⟯ (y / x) := Algebra.IsIntegral.isIntegral _
  have hg : algebraMap k⟮x⟯ L (AdjoinSimple.gen k x) = x := AdjoinSimple.algebraMap_gen k x
  have mvpoly_poly_supp_mem_lem_114 : (minpoly k⟮x⟯ (y / x)).scaleRoots (AdjoinSimple.gen k x) = minpoly k⟮x⟯ y := by
    refine minpoly.unique k⟮x⟯ y ((monic_scaleRoots_iff _).2 (minpoly.monic hzi)) ?_
      fun p hp hp0 => ?_
    · have := scaleRoots_aeval_eq_zero (r := AdjoinSimple.gen k x) (minpoly.aeval k⟮x⟯ (y / x))
      rwa [hg, mul_div_cancel₀ y hx0] at this
    · rw [degree_scaleRoots]
      refine (minpoly.min k⟮x⟯ (y / x)
        ((monic_scaleRoots_iff (AdjoinSimple.gen k x)⁻¹).2 hp) ?_).trans (degree_scaleRoots p).le
      have := scaleRoots_aeval_eq_zero (r := (AdjoinSimple.gen k x)⁻¹) hp0
      rwa [map_inv₀, hg, inv_mul_eq_div] at this
  have hcoeff : ∀ j, aeval x (G.coeff j) = aeval x⁻¹ (r j) * x ^ (G.natDegree - j) := fun j => by
    have e := congrArg (fun p => algebraMap k⟮x⟯ L (p.coeff j)) mvpoly_poly_supp_mem_lem_114
    simp only [coeff_scaleRoots, map_mul, map_pow, h_norm_le_hyp_160, hg] at e
    have hn : G.natDegree = (minpoly k⟮x⟯ (y / x)).natDegree := by
      rw [h_step_hyp_55716, ← mvpoly_poly_supp_mem_lem_114, natDegree_scaleRoots]
    rw [hn, e, ← hGf, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
      hg]
  obtain ⟨P, hP1⟩ : ∃ P : CoreArithmeticNs226 k L, 1 < P.1 x := by
    by_contra! h
    have h0 : (val_iff_lem_160 k x)⁻ = 0 := Finsupp.ext fun P => by
      have := (P.val_eq_zero_lem_16 x).2 (h P)
      rw [hneg]; simp; omega
    have := finrank_deg_eq_lem_2 hxt
    rw [h0] at this
    simp at this
    exact (Module.finrank_pos (R := k⟮x⟯) (M := L)).ne' (by exact_mod_cast this.symm)
  intro i j hij
  have hj0 : G.coeff j ≠ 0 := fun h => hij (by simp [h])
  have hjn : j ≤ G.natDegree := le_natDegree_of_ne_zero hj0
  have hi := le_natDegree_of_ne_zero hij
  have core_arithmetic_eq_lem_1284 : P.1 x⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hP1.le
  have core_arithmetic_eq_lem_15176 := nat_deg_eq_lem_160 hP1 hj0
  rw [hcoeff, map_mul, map_pow] at core_arithmetic_eq_lem_15176
  have hle : P.1 x ^ (G.coeff j).natDegree ≤ P.1 x ^ (G.natDegree - j) := by
    rw [← core_arithmetic_eq_lem_15176]
    calc _ ≤ 1 * P.1 x ^ (G.natDegree - j) := by
          gcongr
          simpa using artin_galois_le_lem_358 P core_arithmetic_eq_lem_1284 core_arithmetic_eq_lem_1284 (C (r j))
      _ = _ := one_mul _
  rw [P.sum_eq_zero_lem_206 hx0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_le_exp,
    nsmul_eq_mul, nsmul_eq_mul] at hle
  rw [P.sum_eq_zero_lem_206 hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP1
  have := le_of_mul_le_mul_right hle hP1
  omega

theorem artin_galois_mem_lem_1054 (hx : x ≠ 0) (hy : y ∈ matrixDef_200 (val_iff_lem_160 k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : ArtinGaloisNs2758 m q) : aevalAeval x y q ∈ matrixDef_200 ((m : ℤ) • (val_iff_lem_160 k x)⁻) := by
  have hD : 0 ≤ (val_iff_lem_160 k x)⁻ := negPart_nonneg _
  have h1 : x ∈ matrixDef_200 (val_iff_lem_160 k x)⁻ := (artin_galois_iff_lem_658 hx).2 (by
    rw [← sub_eq_iff_eq_add.1 (posPart_sub_negPart (val_iff_lem_160 k x))]; exact posPart_nonneg _)
  rw [hq.artin_galois_eq_lem_3922, coeffNatDegSumDef_20]
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [one_pow, mul_one, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (artin_galois_le_lem_3462 ?_ (artin_galois_mem_lem_690 (lin_indep_abs_mem_lem h1 i) (lin_indep_abs_mem_lem hy j)))
  rw [← add_nsmul, natCast_zsmul]
  exact nsmul_le_nsmul_left hD (by omega)

theorem artin_galois_mem_of_nat_deg_lem_2 (hx : x ≠ 0) (hG : G.Monic) (hd : ArtinGaloisNs2758 G.natDegree G)
    (h0 : aevalAeval x y G = 0) : y ∈ matrixDef_200 (val_iff_lem_160 k x)⁻ := by
  refine artin_galois_iff_lem_392.2 fun P => ?_
  by_contra hlt
  rw [not_le] at hlt
  set n := G.natDegree
  have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
  rw [P.sum_eq_zero_lem_206 hy0] at hlt
  have key : ∀ j < n, P.1 (aeval x (G.coeff j) * y ^ j) < P.1 (y ^ n) := by
    intro j hj
    have hc := artin_galois_iff_lem_392.1 (artin_galois_mem_lem_1054 (y := 0) hx (zero_mem _)
      (coeff_eq_of_nat_deg_lem_2 (hd.coeff_nat_deg_abs_eq_zero_lem j))) P
    rw [aevalAeval_C, Finsupp.smul_apply, smul_eq_mul] at hc
    rw [WithZero.exp_lt_exp] at hlt
    rw [map_mul, map_pow, map_pow, P.sum_eq_zero_lem_206 hy0, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul]
    calc _ ≤ WithZero.exp (((n - j : ℕ) : ℤ) * (val_iff_lem_160 k x)⁻ P) * WithZero.exp (j • -P.nat_deg_exists_lem y) := by
          gcongr
      _ < _ := ?_
    rw [← WithZero.exp_add, WithZero.exp_lt_exp, nsmul_eq_mul, nsmul_eq_mul]
    have : (0 : ℤ) < ((n - j : ℕ) : ℤ) := by omega
    push_cast [hj.le] at this ⊢
    nlinarith
  have hsum : aevalAeval x y G = (∑ j ∈ Finset.range n, aeval x (G.coeff j) * y ^ j) + y ^ n := by
    conv_lhs => rw [G.as_sum_range' (n + 1) (Nat.lt_succ_self n)]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    rw [Finset.sum_range_succ, hG.coeff_natDegree, map_one, one_mul]
  have coeff_ne_zero_of_val_lem : P.1 (y ^ n) ≠ 0 := by simp [hy0]
  rw [hsum] at h0
  have := Valuation.map_add_eq_of_lt_left P.1
    (Valuation.map_sum_lt P.1 coeff_ne_zero_of_val_lem fun j hj => key j (Finset.mem_range.1 hj))
  rw [add_comm, h0, map_zero] at this
  exact coeff_ne_zero_of_val_lem this.symm

end Arithmetic2.CurveReduction

