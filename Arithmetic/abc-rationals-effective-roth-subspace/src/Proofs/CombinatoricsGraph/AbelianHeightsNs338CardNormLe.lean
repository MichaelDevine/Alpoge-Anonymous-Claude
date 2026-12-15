import Proofs.AbelianHeights.AbelianHeightsNs338MvpolyPolyEq
import Proofs.WittSubspace.ArtinGaloisNs2960CardCoeffNormPart2
import Proofs.WittSubspace.WittSubspaceNs940MatrixEq1204

section

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial NumberField Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

namespace CombinatoricsGraphNs736

private theorem card_norm_le_lem_40 {ι : Type} [Fintype ι] (f : ι → ℂ) (j : ℕ) :
    ‖(Finset.univ.val.map f).esymm j‖ ≤ 2 ^ Fintype.card ι * ∏ i, max 1 ‖f i‖ := by
  classical
  rw [Finset.esymm_map_val]
  have hA : 0 ≤ ∏ i, max 1 ‖f i‖ := Finset.prod_nonneg fun i _ =>
      le_trans zero_le_one (le_max_left _ _)
  have h1 : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ‖t.prod f‖ ≤ ∏ i,
      max 1 ‖f i‖ := by
    intro t _
    rw [norm_prod, ← Finset.prod_sdiff (Finset.subset_univ t)]
    have h2 : ∏ i ∈ t, ‖f i‖ ≤ ∏ i ∈ t, max 1 ‖f i‖ := by
      gcongr with i hi
      exact le_max_right _ _
    have h3 : (1 : ℝ) ≤ ∏ i ∈ Finset.univ \ t, max 1 ‖f i‖ := by
      calc (1 : ℝ) = ∏ i ∈ Finset.univ \ t, (1 : ℝ) := by simp
        _ ≤ ∏ i ∈ Finset.univ \ t, max 1 ‖f i‖ := by
          gcongr with i hi
          exact le_max_left _ _
    exact h2.trans (le_mul_of_one_le_left
      (Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)) h3)
  calc ‖∑ t ∈ Finset.powersetCard j Finset.univ, t.prod f‖
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, ‖t.prod f‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max 1 ‖f i‖ :=
        Finset.sum_le_sum h1
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max 1 ‖f i‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max 1 ‖f i‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hA
          rw [Finset.card_powersetCard, Finset.card_univ]
          exact_mod_cast Nat.choose_le_two_pow _ _

private theorem witt_subspace_lt_lem_88 {F : Type} [Field F] [NumberField F] {x : F}
    (hx : x ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) ∧ (D : ℝ) = ∏ᶠ v : FinitePlace F, max (v x) 1 := by
  classical
  obtain ⟨y, hy0, hyi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  set m₀ : ℕ := y.natAbs * y.natAbs with hm₀
  have hm0 : 0 < m₀ := Nat.mul_pos (Int.natAbs_pos.mpr hy0) (Int.natAbs_pos.mpr hy0)
  have hcast : (m₀ : F) = (y : F) * y := by
    rw [hm₀, ← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul]
  have h_step_hyp_62116 : IsIntegral ℤ ((m₀ : F) * x) := by
    rw [hcast, mul_assoc]
    refine IsIntegral.mul ?_ (by rwa [zsmul_eq_mul] at hyi)
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F y))
  set a : 𝓞 F := ⟨(m₀ : F) * x, h_step_hyp_62116⟩ with h_step_hyp_7092
  set v : Fin 2 → 𝓞 F := ![(m₀ : 𝓞 F), a] with h_step_hyp_56988
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp only [h_step_hyp_56988, Matrix.cons_val_zero, Pi.zero_apply, Nat.cast_eq_zero] at h0
    exact hm0.ne' h0
  set J : Ideal (𝓞 F) := Ideal.span (Set.range v) with h_step_hyp_5574
  have matrix_eq_zero_lem_168 := absNorm_mul_finprod_finitePlace_eq_one core_arithmetic_eq_lem_15176
  have h_card_le_hyp_190 : (m₀ : 𝓞 F) ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have haJ : a ∈ J := Ideal.subset_span ⟨1, rfl⟩
  obtain ⟨𝔡, h_ne_zero_hyp_392⟩ : J ∣ Ideal.span {(m₀ : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem J).mpr h_card_le_hyp_190)
  have hnorm : Ideal.absNorm (Ideal.span {(m₀ : 𝓞 F)}) = m₀ ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have mvpoly_poly_tot_deg_le_lem_206 : Ideal.absNorm J * Ideal.absNorm 𝔡 = m₀ ^ Module.finrank ℚ F := by
    rw [← map_mul, ← h_ne_zero_hyp_392, hnorm]
  refine ⟨Ideal.absNorm 𝔡, Nat.pos_of_ne_zero fun h0 => ?_, ?_, ?_⟩
  · rw [h0, mul_zero] at mvpoly_poly_tot_deg_le_lem_206
    exact (pow_ne_zero _ hm0.ne') mvpoly_poly_tot_deg_le_lem_206.symm
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp
        (h_ne_zero_hyp_392 ▸ Ideal.mul_mem_mul haJ (Ideal.absNorm_mem 𝔡))
    have hbF : (b : F) * m₀ = ((m₀ : F) * x) * (Ideal.absNorm 𝔡 : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hb
      simp only [map_mul, map_natCast] at this
      exact this
    have hb' : (b : F) = (Ideal.absNorm 𝔡 : F) * x := by
      refine mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne' : (m₀ : F) ≠ 0) ?_
      rw [hbF]; ring
    rw [← hb']
    exact b.2
  · have h_step_hyp_62976 : ∀ g : Fin 2 → ℝ, ⨆ i, g i = max (g 0) (g 1) := fun g => by
      apply le_antisymm
      · exact ciSup_le fun i => by fin_cases i <;> simp
      · exact max_le (le_ciSup (Set.finite_range g).bddAbove 0)
            (le_ciSup (Set.finite_range g).bddAbove 1)
    have hsup : ∀ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F) = w (m₀ : F) * max (w x) 1 :=
        fun w => by
      rw [h_step_hyp_62976]
      have h0 : ((v 0 : 𝓞 F) : F) = (m₀ : F) := by simp [h_step_hyp_56988]
      have h1 : ((v 1 : 𝓞 F) : F) = (m₀ : F) * x := rfl
      rw [h0, h1, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w _), mul_one, max_comm]
    have hf1 : Function.HasFiniteMulSupport fun w : FinitePlace F => w (m₀ : F) :=
      FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hm0.ne')
    have hf2 : Function.HasFiniteMulSupport fun w : FinitePlace F => max (w x) 1 :=
      (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw (by simp only [h, max_self])
    have hm : ∏ᶠ w : FinitePlace F, w (m₀ : F) = ((m₀ : ℝ) ^ Module.finrank ℚ F)⁻¹ := by
      rw [FinitePlace.prod_eq_inv_abs_norm (Nat.cast_ne_zero.mpr hm0.ne'),
        ← map_natCast (algebraMap ℚ F), Algebra.norm_algebraMap]
      push_cast
      rw [abs_of_nonneg (by positivity)]
    have hP : ∏ᶠ w : FinitePlace F, ⨆ i, w ((v i : 𝓞 F) : F) =
        ((m₀ : ℝ) ^ Module.finrank ℚ F)⁻¹ * ∏ᶠ w : FinitePlace F, max (w x) 1 := by
      rw [finprod_congr hsup, finprod_mul_distrib hf1 hf2, hm]
    have h_ideal_norm_ideal_eq_hyp_10 : (Ideal.absNorm J : ℝ) * (Ideal.absNorm 𝔡 : ℝ) =
        (m₀ : ℝ) ^ Module.finrank ℚ F := by
      exact_mod_cast mvpoly_poly_tot_deg_le_lem_206
    calc (Ideal.absNorm 𝔡 : ℝ)
        = (Ideal.absNorm 𝔡 : ℝ) * ((Ideal.absNorm J : ℝ) * ∏ᶠ w : FinitePlace F, ⨆ i,
            w ((v i : 𝓞 F) : F)) := by
          rw [matrix_eq_zero_lem_168, mul_one]
      _ = ((Ideal.absNorm J : ℝ) * Ideal.absNorm 𝔡) * ∏ᶠ w : FinitePlace F, ⨆ i,
          w ((v i : 𝓞 F) : F) := by ring
      _ = ∏ᶠ w : FinitePlace F, max (w x) 1 := by
          rw [h_ideal_norm_ideal_eq_hyp_10, hP, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hm0.ne')),
              one_mul]

private theorem inf_place_prop_of_norm_prod_lem_2 {F : Type} [Field F] [NumberField F] {d : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ))
    (x : F) : ∏ i, max 1 ‖σ i x‖ = ∏ v : InfinitePlace F, max (v x) 1 ^ v.mult := by
  classical
  have e := Equiv.prod_comp (σ.trans (RingHom.equivRatAlgHom F ℂ).symm) fun ψ : F →+* ℂ =>
      max 1 ‖ψ x‖
  refine e.trans ?_
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl fun ψ hψ => (show max 1 ‖ψ x‖ = max (v x) 1 by
    rw [← (Finset.mem_filter.mp hψ).2, InfinitePlace.apply, max_comm]), Finset.prod_const]
  congr 1
  convert InfinitePlace.card_filter_mk_eq v

private theorem abs_le_of_finrank_lem {F : Type} [Field F] [NumberField F] {d : ℕ} (x : F)
    (hd : Module.finrank ℚ F = d) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ) ≤ 2 ^ d * Height.mulHeight₁ x ^ d ∧ ∃ z : Fin d → ℤ,
      (∀ l, (z l : ℚ) = N * WittSubspaceNs940.coeffDef_90 d x l) ∧ ∀ l, |(z l : ℝ)| ≤
          2 ^ d * Height.mulHeight₁ x ^ d := by
  classical
  let σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  set f : Fin d → ℂ := fun i => σ i x with hf
  set A : ℝ := ∏ i, max 1 ‖f i‖ with hA
  have hA1 : 1 ≤ A := by
    calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ A := by rw [hA]; gcongr with i; exact le_max_left _ _
  have h_lt_hyp_842 : 0 < d := hd ▸ Module.finrank_pos
  obtain ⟨D, hD0, h_coeff_ne_zero_hyp_14, hAD⟩ : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) ∧ A * D =
      Height.mulHeight₁ x := by
    by_cases hx : x = 0
    · refine ⟨1, one_pos, by simpa [hx] using isIntegral_zero, ?_⟩
      simp [hA, hf, hx]
    · obtain ⟨D, hD0, h_coeff_ne_zero_hyp_14, h_step_hyp_25818⟩ := witt_subspace_lt_lem_88 hx
      exact ⟨D, hD0, h_coeff_ne_zero_hyp_14, by rw [NumberField.mulHeight₁_eq, ← h_step_hyp_25818, hA,
                                                  ← inf_place_prop_of_norm_prod_lem_2 σ x]⟩
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hDA : (D : ℝ) ^ d * A ≤ Height.mulHeight₁ x ^ d := by
    rw [← hAD, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 h_lt_hyp_842.ne') (by positivity)
  have h_le_hyp_12488 : (D : ℝ) ^ d ≤ 2 ^ d * Height.mulHeight₁ x ^ d :=
    (le_mul_of_one_le_right (by positivity) hA1).trans
        (hDA.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))))
  have h_step_hyp_40776 : ∀ l : Fin d, algebraMap ℚ ℂ (WittSubspaceNs940.coeffDef_90 d x l) =
      (∏ i, (Polynomial.X - Polynomial.C (f i))).coeff l :=
    fun l => by
      have h := congrArg (fun p => Polynomial.coeff p l) (WittSubspaceNs940.linear_recurrence_eq_lem_366 F σ x hd)
      simpa only [Polynomial.coeff_map, WittSubspaceNs940.coeffDef_90, hf] using h
  have hnorm : ∀ l : Fin d, ‖(∏ i, (Polynomial.X - Polynomial.C (f i))).coeff l‖ ≤ 2 ^ d * A :=
      fun l => by
    have hcard : Multiset.card (Finset.univ.val.map f) = d := by simp
    have hp : ∏ i, (Polynomial.X - Polynomial.C (f i)) =
        ((Finset.univ.val.map f).map fun t => Polynomial.X - Polynomial.C t).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    rw [hp, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact l.2.le), hcard, norm_mul, norm_pow,
        norm_neg,
      norm_one, one_pow, one_mul]
    simpa using card_norm_le_lem_40 f (d - l)
  have hint : ∀ l : Fin d, ∃ z : ℤ, (z : ℚ) = ((D ^ d : ℕ) : ℚ) * WittSubspaceNs940.coeffDef_90 d x l :=
      fun l => by
    have h := (WittSubspaceNs512.card_coeff_norm_le_lem (c := f) (N := D) (Height.one_le_mulHeight₁ x)
      (fun j => by simpa [hf] using map_isIntegral_int (σ j) h_coeff_ne_zero_hyp_14)
      (fun j => WittSubspaceNs512.norm_le_lem_360 (σ j).toRingHom x) Finset.univ l).1
    rw [Finset.card_univ, Fintype.card_fin, ← h_step_hyp_40776] at h
    have h' : IsIntegral ℤ (algebraMap ℚ ℂ (((D ^ d : ℕ) : ℚ) * WittSubspaceNs940.coeffDef_90 d x l)) := by
      rw [map_mul, map_natCast, Nat.cast_pow]
      exact h
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
        ((isIntegral_algebraMap_iff (B := ℂ)).1 h')
    exact ⟨z, by simpa using hz⟩
  choose z hz using hint
  refine ⟨D ^ d, pow_ne_zero _ hD0.ne', by push_cast; exact h_le_hyp_12488, z, hz, fun l => ?_⟩
  have h_log_height_finrank_le_hyp : (z l : ℝ) = (D : ℝ) ^ d * (WittSubspaceNs940.coeffDef_90 d x l : ℝ) := by exact_mod_cast hz l
  have hc : |(WittSubspaceNs940.coeffDef_90 d x l : ℝ)| ≤ 2 ^ d * A := by
    rw [← Complex.norm_ratCast]
    exact (h_step_hyp_40776 l ▸ hnorm l :)
  rw [h_log_height_finrank_le_hyp, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) ^ d * |(WittSubspaceNs940.coeffDef_90 d x l : ℝ)| ≤ (D : ℝ) ^ d * (2 ^ d * A) := by gcongr
    _ = 2 ^ d * ((D : ℝ) ^ d * A) := by ring
    _ ≤ 2 ^ d * Height.mulHeight₁ x ^ d := by gcongr

private theorem abs_le_of_mvpoly_poly_lem {d e N : ℕ} {M : ℝ} (a : Fin d → ℚ) (z : Fin d → ℤ)
    (hz : ∀ l, (z l : ℚ) = N * a l) (h_step_hyp_58938 : ∀ l, |(z l : ℝ)| ≤ M) (hNM : (N : ℝ) ≤ M)
    (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) :
    ∃ Q : ℤ, (Q : ℚ) = (N : ℚ) ^ e * aeval a P ∧ |(Q : ℝ)| ≤ ExplicitBounds.mvpolyPolySuppDef_48 P * M ^ e := by
  classical
  have IsPolyCoeffNatDegLePred6 : ∀ m ∈ P.support, m.degree ≤ e := fun m hm => by
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have prop_fld_1538 : 0 ≤ M := (Nat.cast_nonneg N).trans hNM
  refine ⟨∑ m ∈ P.support, P.coeff m * (N : ℤ) ^ (e - m.degree) * ∏ l, z l ^ m l, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq', Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hz, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finsupp.degree_eq_sum]
    rw [← pow_sub_mul_pow (N : ℚ) (IsPolyCoeffNatDegLePred6 m hm), algebraMap_int_eq, eq_intCast]
    ring
  · push_cast
    rw [ExplicitBounds.mvpolyPolySuppDef_48, Nat.cast_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have mvpoly_poly_tot_deg_le_lem_206 : |∏ l, (z l : ℝ) ^ m l| ≤ M ^ m.degree := by
      rw [Finset.abs_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      gcongr with l
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h_step_hyp_58938 l) _
    have h_lt_hyp_628 : |(N : ℝ) ^ (e - m.degree)| ≤ M ^ (e - m.degree) := by
      rw [abs_pow, Nat.abs_cast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNM _
    calc _ = |(P.coeff m : ℝ)| * |(N : ℝ) ^ (e - m.degree)| * |∏ l, (z l : ℝ) ^ m l| := by
          rw [abs_mul, abs_mul]
      _ ≤ |(P.coeff m : ℝ)| * M ^ (e - m.degree) * M ^ m.degree := by gcongr
      _ = ((P.coeff m).natAbs : ℝ) * M ^ e := by
        rw [mul_assoc, pow_sub_mul_pow M (IsPolyCoeffNatDegLePred6 m hm), Nat.cast_natAbs, Int.cast_abs]

end CombinatoricsGraphNs736

open CombinatoricsGraphNs736 in
theorem combinatorics_graph_eq_lem_5920 : CombinatoricsGraphNs736 := by
  intro X b e d F _ _ x₀ P hd hX he val_fld_1682
  obtain ⟨N, val_fld_4070, hNM, z, hz, h_step_hyp_58938⟩ := abs_le_of_finrank_lem x₀ hd
  set M : ℝ := 2 ^ d * Height.mulHeight₁ x₀ ^ d with hM
  obtain ⟨Q, hQ, h_mem_hyp_1032⟩ := abs_le_of_mvpoly_poly_lem (WittSubspaceNs940.coeffDef_90 d x₀) z hz h_step_hyp_58938 hNM P he
  set q : ℚ := aeval (WittSubspaceNs940.coeffDef_90 d x₀) P
  have hNe : (0 : ℝ) < (N : ℝ) ^ e := by positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ X))
  have h_le_hyp_9356 : (ExplicitBounds.mvpolyPolySuppDef_48 P : ℝ) ≤ (X : ℝ) ^ b := by exact_mod_cast val_fld_1682
  have h_exp_hyp_50 : (N : ℝ) ^ e ≤ M ^ e := pow_le_pow_left₀ (by positivity) hNM e
  have hA1 : 1 ≤ (X : ℝ) ^ b * M ^ e / (N : ℝ) ^ e := by
    rw [le_div_iff₀ hNe, one_mul]
    exact h_exp_hyp_50.trans (le_mul_of_one_le_left (hNe.le.trans h_exp_hyp_50) hX1)
  have h_mem_hyp_18 : |(q : ℝ)| ≤ (X : ℝ) ^ b * M ^ e / (N : ℝ) ^ e := by
    have hQq : (Q : ℝ) = (N : ℝ) ^ e * q := by exact_mod_cast hQ
    rw [le_div_iff₀ hNe]
    calc |(q : ℝ)| * (N : ℝ) ^ e = |(Q : ℝ)| := by rw [hQq, abs_mul, abs_of_pos hNe, mul_comm]
      _ ≤ (X : ℝ) ^ b * M ^ e := h_mem_hyp_1032.trans (mul_le_mul_of_nonneg_right h_le_hyp_9356 (by positivity))
  have hH : Height.mulHeight₁ q ≤ (X : ℝ) ^ b * M ^ e := by
    have h := WittSubspaceNs512.witt_subspace_le_of_abs_lem_6 (n := N ^ e) (pow_ne_zero e val_fld_4070)
        (by push_cast; exact hQ) hA1 h_mem_hyp_18
    rwa [Nat.cast_pow, div_mul_cancel₀ _ hNe.ne'] at h
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast (hd ▸ Module.finrank_pos : 0 < d)
  have h_le_hyp_3986 : Real.log M ≤ d ^ 2 * (AbcStatement.ht x₀ + 1) := by
    have h_eq_hyp_7622 : (d : ℝ) * AbcStatement.ht x₀ = Height.logHeight₁ x₀ := by
      rw [AbcStatement.ht, hd, mul_div_cancel₀ _ (by positivity)]
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    rw [hM, Real.log_mul (by positivity) (by positivity [Height.mulHeight₁_pos x₀]), Real.log_pow,
        Real.log_pow,
      ← Height.logHeight₁_eq_log_mulHeight₁, ← h_eq_hyp_7622]
    nlinarith [Height.zero_le_logHeight₁ x₀,
        mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) (by linarith : (0 : ℝ) ≤ d)]
  rw [Height.logHeight₁_eq_log_mulHeight₁]
  calc Real.log (Height.mulHeight₁ q) ≤ Real.log ((X : ℝ) ^ b * M ^ e) :=
        Real.log_le_log (Height.mulHeight₁_pos q) hH
    _ = b * Real.log X + e * Real.log M := by
        rw [Real.log_mul (by positivity) (by positivity [(hNe.trans_le h_exp_hyp_50).ne']), Real.log_pow,
            Real.log_pow]
    _ ≤ b * Real.log X + e * (d ^ 2 * (AbcStatement.ht x₀ + 1)) := by gcongr
    _ = e * d ^ 2 * (AbcStatement.ht x₀ + 1) + b * Real.log X := by ring

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
