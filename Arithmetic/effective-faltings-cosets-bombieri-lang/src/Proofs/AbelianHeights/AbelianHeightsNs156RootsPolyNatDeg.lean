module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial IsDedekindDomain NumberField CombinatoricsGraphPointsNs AbcStatement Arithmetic2.V.EffectiveForm

section Roots

variable {K : Type*} [Field K] [IsAlgClosed K]

private theorem poly_nat_deg_eq_lem {p : K[X]} {c : K} (h : ∀ r, p.IsRoot r → r = c) :
    p = C p.leadingCoeff * (X - C c) ^ p.natDegree := by
  have hroots : p.roots = Multiset.replicate p.natDegree c :=
    Multiset.eq_replicate.2
      ⟨IsAlgClosed.card_roots_eq_natDegree, fun r hr ↦ h r (isRoot_of_mem_roots hr)⟩
  conv_lhs =>
    rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree]
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate]

private theorem abelian_heights_exists_of_nat_deg_lem [CharZero K] {p : K[X]} (hd : 2 ≤ p.natDegree)
    (hp : ∀ c, p ≠ C c * X ^ p.natDegree) : ∃ z ≠ 0, p.eval (p.eval z) = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hd
  have IsPolyCoeffNatDegLePred6 : 0 < p.degree := natDegree_pos_iff_degree_pos.1 (by omega)
  by_cases h : ∃ r, p.IsRoot r ∧ r ≠ p.eval 0
  · obtain ⟨r, hr, hr0⟩ := h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - C r) (by rw [degree_sub_C IsPolyCoeffNatDegLePred6]; exact IsPolyCoeffNatDegLePred6.ne')
    have hpz : p.eval z = r := by simpa [sub_eq_zero] using hz
    refine ⟨z, ?_, by rw [hpz]; exact hr⟩
    rintro rfl
    exact hr0 hpz.symm
  push Not at h
  set c := p.eval 0 with hc
  have hpc := poly_nat_deg_eq_lem h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, C_0, sub_zero] at hpc
    exact hp _ hpc
  obtain ⟨u, hu⟩ : X ∣ p - C c := X_dvd_iff.2 (by simp [hc, coeff_zero_eq_eval_zero])
  have hu0 : u.eval 0 ≠ 0 := by
    have h1 : (derivative (X * u)).eval 0 = u.eval 0 := by simp [derivative_mul]
    have h2 : (derivative (p - C c)).eval 0 =
        p.leadingCoeff * p.natDegree * (-c) ^ (p.natDegree - 1) := by
      rw [derivative_sub, derivative_C, sub_zero]
      conv_lhs => rw [hpc]
      simp [derivative_X_sub_C_pow, mul_assoc]
    rw [← h1, ← hu, h2]
    exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hp0) (Nat.cast_ne_zero.2 (by omega)))
      (pow_ne_zero _ (neg_ne_zero.2 hc0))
  have h_deg_ne_zero_hyp : u.degree ≠ 0 := by
    intro h0
    rw [eq_C_of_degree_eq_zero h0] at hu
    have h3 := congrArg natDegree hu
    rw [natDegree_sub_C] at h3
    have h4 : (X * C (u.coeff 0)).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u h_deg_ne_zero_hyp
  have hpz : p.eval z = c := by
    have h5 := congrArg (eval z) hu
    simp only [eval_sub, eval_C, eval_mul, eval_X, hz.eq_zero, mul_zero] at h5
    exact sub_eq_zero.1 h5
  refine ⟨z, ?_, ?_⟩
  · rintro rfl
    exact hu0 hz
  · rw [hpz, hpc]
    simp [zero_pow (by omega : p.natDegree ≠ 0)]

end Roots

private theorem mvpoly_poly_nat_deg_eq_lem_14 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : R[X]) (hn : p.natDegree ≠ 0) (x : Fin 2 → A) (hx : x 1 = 0) :
    MvPolynomial.aeval x (p.homogenize p.natDegree) =
      algebraMap R A p.leadingCoeff * x 0 ^ p.natDegree := by
  have hsplit : p.homogenize p.natDegree =
      (p.eraseLead * 1).homogenize (p.natDegree - 1 + 1) +
        (C p.leadingCoeff * X ^ p.natDegree).homogenize p.natDegree := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), mul_one, ← homogenize_add,
      eraseLead_add_C_mul_X_pow]
  rw [hsplit, homogenize_mul _ _ (eraseLead_natDegree_le p) (by simp), homogenize_C_mul,
    homogenize_X_pow le_rfl]
  simp [hx]

private def natDegNatDegDef (g : ℚ[X]) (hg : g.natDegree ≠ 0) : CombinatoricsGraphPointsNs ℚ g.natDegree where
  form := g.toTupleMvPolynomial
  homogeneous := g.isHomogeneous_toTupleMvPolynomial
  val_fld_5852 x hx := by
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have h1 : x 1 = 0 := (pow_eq_zero_iff hg).1 (by simpa [toTupleMvPolynomial] using hx 1)
    have h0 : x 0 = 0 := by
      have h := hx 0
      rw [toTupleMvPolynomial_zero_eq, mvpoly_poly_nat_deg_eq_lem_14 g hg x h1] at h
      exact (pow_eq_zero_iff hg).1 ((mul_eq_zero.1 h).resolve_left
        ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hg0)))
    ext i
    fin_cases i <;> simpa

private theorem abelian_heights_eq_of_nat_deg_lem_6 (g : ℚ[X]) (hg : g.natDegree ≠ 0) (a : ℚ) :
    (natDegNatDegDef g hg).apply ![a, 1] = ![g.eval a, 1] := by
  ext i
  fin_cases i <;> simp [CombinatoricsGraphPointsNs.apply, natDegNatDegDef, toTupleMvPolynomial, eval_homogenize]

private theorem abelian_heights_eq_of_nat_deg_lem_8 (g : ℚ[X]) (hg : g.natDegree ≠ 0)
    (z : AlgebraicClosure ℚ) :
    (natDegNatDegDef g hg).abelianHeightsDef_250 ![z, 1] = ![aeval z g, 1] := by
  ext i
  fin_cases i <;>
    simp [CombinatoricsGraphPointsNs.abelianHeightsDef_250, natDegNatDegDef, toTupleMvPolynomial, aeval_homogenize_of_eq_one]

private theorem abelian_heights_eq_of_nat_deg_lem_12 (f : ℤ[X]) (hf : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0)
    (α : ℤ) (n : ℕ) :
    (natDegNatDegDef _ hf).zmodZmodDef_10 ![(α : ℚ), 1] n = ![(((fun t ↦ f.eval t)^[n] α : ℤ) : ℚ), 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CombinatoricsGraphPointsNs.zmodZmodDef_10, Function.iterate_succ_apply', ← CombinatoricsGraphPointsNs.zmodZmodDef_10, ih,
      abelian_heights_eq_of_nat_deg_lem_6, Function.iterate_succ_apply', eval_intCast_map, eq_intCast, Int.cast_id]

private theorem abelian_heights_finite_lem {α : Type*} {T : α → α} {x : α} {i j : ℕ} (hij : i < j)
    (h : T^[i] x = T^[j] x) : (Set.range fun n ↦ T^[n] x).Finite := by
  refine ((Set.finite_Iio j).image fun n ↦ T^[n] x).subset ?_
  rintro _ ⟨n, rfl⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < j
    · exact ⟨n, hn, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + j := ⟨n - j, by omega⟩
    change T^[k + j] x ∈ _
    rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply]
    exact ih (k + i) (by omega)

private theorem val_iff_of_prime_spectrum_prime_lem (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℕ, p.Prime ∧ ∀ z : ℤ, (p : ℤ) ∣ z ↔ v.valuation ℚ (z : ℚ) < 1 := by
  refine ⟨Rat.HeightOneSpectrum.natGenerator v, Rat.HeightOneSpectrum.prime_natGenerator v,
    fun z ↦ ?_⟩
  rw [← Ideal.mem_span_singleton, Rat.HeightOneSpectrum.span_natGenerator, ← Ideal.comap_symm,
    Ideal.mem_comap, ← v.valuation_lt_one_iff_mem (K := ℚ)]
  simp

private theorem log_height_finrank_le_of_abs_lem_2 (hR : AbelianHeightsStruct112) {g : ℕ} (hg : 1 ≤ g) {n : ℤ}
    (hn : |n| ≤ g) : ht (n : ℚ) ≤ g := by
  have hb : AbelianHeightsFieldNs6 g (n : ℚ) := by
    refine ⟨?_, by simpa using hg⟩
    rw [Rat.num_intCast, ← Int.ofNat_le, Int.natCast_natAbs]
    exact hn
  simpa using (hR ℚ n g).1 hb

private theorem abelian_heights_prop_of_nat_deg_lem (hR : AbelianHeightsStruct112) {g : ℕ} {f : ℤ[X]}
    (hf : AbelianHeightsFieldNs8 g f) (core_arithmetic_eq_zero_lem_46 : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0) :
    IsPolyLePred g (natDegNatDegDef _ core_arithmetic_eq_zero_lem_46) := by
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree ≤ g :=
    (natDegree_map_le).trans hf.1
  have hg : 1 ≤ g := by omega
  refine ⟨IsPolyCoeffNatDegLePred6, fun e ↦ ⟨((isHomogeneous_toTupleMvPolynomial _ e).totalDegree_le).trans IsPolyCoeffNatDegLePred6,
    fun m ↦ ?_⟩⟩
  have h1 : ht (1 : ℚ) ≤ g := by simp
  have h0 : ht (0 : ℚ) ≤ g := by simp
  fin_cases e
  · change ht (((f.map _).homogenize (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [coeff_homogenize]
    split_ifs
    · simpa using log_height_finrank_le_of_abs_lem_2 hR hg (hf.2 (m 0))
    · exact h0
  · change ht ((MvPolynomial.X 1 ^ (f.map (Int.castRingHom ℚ)).natDegree).coeff m) ≤ g
    rw [MvPolynomial.coeff_X_pow]
    split_ifs
    · exact h1
    · exact h0

theorem nat_deg_eq_lem_62 : IsAbelianHeightsEqPred290 := by
  intro B hR h g f α hf hd hmono hinf n hn
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have hg : (f.map (Int.castRingHom ℚ)).natDegree ≠ 0 := by omega
  have hfin : ¬ (natDegNatDegDef _ hg).IsAbelianHeightsExistsPred256 ![(α : ℚ), 1] := by
    rintro ⟨i, j, hij, diff_det_eq_of_matrix_lem_6⟩
    exact hinf (abelian_heights_finite_lem hij
      (by simpa [abelianHeightsDef_592, abelian_heights_eq_of_nat_deg_lem_12, sub_eq_zero] using diff_det_eq_of_matrix_lem_6))
  have h_norm_le_hyp_172 : (natDegNatDegDef _ hg).IsMvpolyPolyAbsExistsPred44 0 := by
    set P := (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ))
    have hP : P.natDegree = f.natDegree := by simp [P, IsPolyCoeffNatDegLePred6]
    obtain ⟨z, h_step_hyp_21172, hz⟩ := abelian_heights_exists_of_nat_deg_lem (p := P) (by omega) (by
      intro c hc
      apply hmono f.leadingCoeff
      rw [hP] at hc
      ext k
      have hk := congrArg (coeff · k) hc
      by_cases abs_exists_lem_270 : k = f.natDegree
      · subst abs_exists_lem_270
        simp
      · simp only [P, coeff_map, coeff_C_mul_X_pow, abs_exists_lem_270, ↓reduceIte] at hk ⊢
        simpa using hk)
    refine ⟨![z, 1], fun h0 ↦ by simpa using congrFun h0 1, ?_, by simpa using h_step_hyp_21172⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, abelian_heights_eq_of_nat_deg_lem_8]
    simpa [P, eval_map_algebraMap] using hz
  have hgd : 2 ≤ g := hd.trans hf.1
  obtain ⟨v, core_arithmetic_eq_lem_15176, hv'⟩ := h g (by simp only [Module.finrank_self]; omega) _ (natDegNatDegDef _ hg)
    ![(α : ℚ), 1] 0 (by omega) (abelian_heights_prop_of_nat_deg_lem hR hf hg) (by simp)
    (fun h0 ↦ by simpa using congrFun h0 1) hfin h_norm_le_hyp_172 n hn
  obtain ⟨p, hp, h_step_hyp_45388⟩ := val_iff_of_prime_spectrum_prime_lem v
  refine ⟨p, hp, (h_step_hyp_45388 _).2 ?_, fun m hm hm0 ↦ ?_⟩
  · simpa [CombinatoricsGraphPointsNs.SchemesCurvesNs516, abelian_heights_eq_of_nat_deg_lem_12] using core_arithmetic_eq_lem_15176
  · rw [h_step_hyp_45388]
    simpa [CombinatoricsGraphPointsNs.SchemesCurvesNs516, abelian_heights_eq_of_nat_deg_lem_12] using
      hv' m hm (by simpa [abelian_heights_eq_of_nat_deg_lem_12] using hm0)

end Corollaries.AbelianHeightsNs156
