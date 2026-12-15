module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealCardMem
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrime
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime
public import Proofs.ArtinGalois.ArtinGaloisNs890DedekindZetaMem

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs2276

open NumberField IsDedekindDomain Filter Topology

theorem artin_galois_eq_of_norm_lem_6 {z : ℂ} (hz : ‖z‖ = 1) (core_arithmetic_eq_of_has_deriv_lem_2 : 1 ≤ z.re) : z = 1 := by
  have h1 : z.re = 1 := le_antisymm ((Complex.re_le_norm z).trans hz.le) core_arithmetic_eq_of_has_deriv_lem_2
  have h2 : z.im = 0 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, h1] at h
    have : z.im * z.im = 0 := by linarith
    exact mul_self_eq_zero.mp this
  exact Complex.ext (by simp [h1]) (by simp [h2])

theorem norm_eq_lem_44 {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    ‖(ψ g : ℂ)‖ = 1 := by
  have h : (ψ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h (orderOf_pos g).ne'

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

theorem norm_le_of_prime_spectrum_lem (φ : Gal(M/F) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ g, ‖φ g‖ ≤ C)
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) : ‖sumPrimeSpectrumDef φ v j‖ ≤ C := by
  unfold sumPrimeSpectrumDef
  by_cases hfin : (IsPrimeSpectrumIdealPrimeMemPred (L := M) v j).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
    rcases Nat.eq_zero_or_pos hfin.toFinset.card with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero, norm_zero]
      exact hC
    · rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast hpos)]
      calc ‖∑ x ∈ hfin.toFinset, φ x.2‖ ≤ ∑ x ∈ hfin.toFinset, ‖φ x.2‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, C := Finset.sum_le_sum fun x _ => hφ x.2
        _ = C * hfin.toFinset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · rw [Set.Infinite.ncard hfin, Nat.cast_zero, div_zero, norm_zero]
    exact hC

variable [IsGalois F M]

theorem artin_galois_mem_of_prime_spectrum_ideal_lem_2 (ψ : Gal(M/F) →* ℂˣ) (c : ZetaLSeriesNs6 F) (hc : IsIdealGaloisMemPred ψ c) (hP : c.IdealSuppSchemeStruct)
    (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : IsCoprime v.asIdeal c.modulus) (j : ℕ) (hj : 1 ≤ j) :
    ∀ x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := M) v j, ψ x.2 = 1 := by
  have hloc := CoreArithmeticNs70.ideal_eq_of_prime_spectrum_galois_lem ψ c hc v j hj
  rw [hP v.asIdeal v.ne_bot core_arithmetic_eq_lem_15176, one_pow] at hloc
  simp only [sumPrimeSpectrumDef] at hloc
  have hn : (IsPrimeSpectrumIdealPrimeMemPred (L := M) v j).ncard ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, div_zero] at hloc
    exact zero_ne_one hloc
  have hfin : (IsPrimeSpectrumIdealPrimeMemPred (L := M) v j).Finite := Set.finite_of_ncard_ne_zero hn
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin] at hloc
  have hcard : (hfin.toFinset.card : ℂ) ≠ 0 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast hn
  have hsum : ∑ x ∈ hfin.toFinset, (ψ x.2 : ℂ) = ∑ x ∈ hfin.toFinset, (1 : ℂ) := by
    rw [Finset.sum_const, nsmul_one]
    exact (div_eq_one_iff_eq hcard).mp hloc
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ x ∈ hfin.toFinset, (ψ x.2 : ℂ).re = ∑ x ∈ hfin.toFinset, (1 : ℝ) := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hle : ∀ x ∈ hfin.toFinset, (ψ x.2 : ℂ).re ≤ 1 := fun x _ =>
    (Complex.re_le_norm _).trans (norm_eq_lem_44 ψ x.2).le
  intro x hx
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).mp core_arithmetic_eq_of_has_deriv_lem_2 x (hfin.mem_toFinset.mpr hx)
  exact Units.val_eq_one.mp (artin_galois_eq_of_norm_lem_6 (norm_eq_lem_44 ψ x.2) h1.ge)

open scoped Classical in
noncomputable def defect (H : Subgroup Gal(M/F)) (g : Gal(M/F)) : ℂ :=
  (if g ∈ H then (H.index : ℂ) else 0) - H.index

theorem polynomial_rings_prop_of_mvpoly_poly_lem_640 (H : Subgroup Gal(M/F)) (g : Gal(M/F)) : ‖defect H g‖ ≤ H.index := by
  unfold defect
  split_ifs <;> simp

theorem prime_spectrum_ideal_coprime_not_lem (c : ZetaLSeriesNs6 F) :
    {v : HeightOneSpectrum (𝓞 F) | ¬ IsCoprime v.asIdeal c.modulus}.Finite := by
  refine (Ideal.finite_factors c.val_fld_6644).subset fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [Set.mem_setOf_eq] at core_arithmetic_eq_lem_15176 ⊢
  rw [Ideal.isCoprime_iff_sup_eq] at core_arithmetic_eq_lem_15176
  rw [Ideal.dvd_iff_le]
  exact le_sup_right.trans (v.isMaximal.eq_of_le core_arithmetic_eq_lem_15176 le_sup_left).symm.le

theorem ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem artin_galois_eq_zero_of_prime_spectrum_ideal_lem (ψ : Gal(M/F) →* ℂˣ) (c : ZetaLSeriesNs6 F) (hc : IsIdealGaloisMemPred ψ c)
    (hP : c.IdealSuppSchemeStruct) (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : IsCoprime v.asIdeal c.modulus)
    (j : ℕ) (hj : 1 ≤ j) : sumPrimeSpectrumDef (defect ψ.ker) v j = 0 := by
  unfold sumPrimeSpectrumDef
  rw [finsum_mem_eq_zero_of_forall_eq_zero fun x hx => by
    simp [defect, MonoidHom.mem_ker.mpr (artin_galois_mem_of_prime_spectrum_ideal_lem_2 ψ c hc hP v core_arithmetic_eq_lem_15176 j hj x hx)], zero_div]

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_46 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hN : (2:ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast ideal_norm_ideal_le_of_fin_place_lem_14 v
  have h_le_hyp_1950 : (0:ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have ha : (j:ℝ) ≤ ((j:ℝ) + 1) * s.re := by nlinarith
  have ha0 : 0 ≤ ((j:ℝ) + 1) * s.re := by nlinarith
  rw [show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos h_le_hyp_1950]
  have core_arithmetic_eq_of_has_deriv_lem_2 : (-(((j : ℂ) + 1) * s)).re = -(((j:ℝ) + 1) * s.re) := by simp
  rw [core_arithmetic_eq_of_has_deriv_lem_2, Real.rpow_neg h_le_hyp_1950.le]
  calc ((Ideal.absNorm v.asIdeal : ℝ) ^ (((j:ℝ) + 1) * s.re))⁻¹ ≤ ((2:ℝ) ^ (j:ℝ))⁻¹ := by
        apply inv_anti₀ (by positivity)
        calc (2:ℝ) ^ (j:ℝ) ≤ (2:ℝ) ^ (((j:ℝ) + 1) * s.re) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hN ha0
    _ = (1 / 2 : ℝ) ^ j := by rw [Real.rpow_natCast, one_div, inv_pow]

theorem witt_subspace_exists_lem_6 (ψ : Gal(M/F) →* ℂˣ) (c : ZetaLSeriesNs6 F) (hc : IsIdealGaloisMemPred ψ c)
    (hP : c.IdealSuppSchemeStruct) : ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → ‖repSumDef (defect ψ.ker) s‖ ≤ C := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      S = (prime_spectrum_ideal_coprime_not_lem c).toFinset := ⟨_, rfl⟩
  have hf : Summable fun v : HeightOneSpectrum (𝓞 F) => if v ∈ S then (ψ.ker.index : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := S) fun v core_arithmetic_eq_lem_15176 => if_neg core_arithmetic_eq_lem_15176
  have hb : Summable fun vj : HeightOneSpectrum (𝓞 F) × ℕ =>
      (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2 :=
    Summable.mul_of_nonneg (f := fun v : HeightOneSpectrum (𝓞 F) =>
        if v ∈ S then (ψ.ker.index : ℝ) else 0) (g := fun j : ℕ => (1 / 2 : ℝ) ^ j)
      hf summable_geometric_two
      (fun v => by
        show 0 ≤ (if v ∈ S then (ψ.ker.index : ℝ) else 0)
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl) fun j => by positivity
  refine ⟨∑' vj : HeightOneSpectrum (𝓞 F) × ℕ,
    (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2, fun s hs => ?_⟩
  have hle : ∀ vj : HeightOneSpectrum (𝓞 F) × ℕ, ‖idealNormIdealPrimeSpectrumDef (defect ψ.ker) s vj‖ ≤
      (if vj.1 ∈ S then (ψ.ker.index : ℝ) else 0) * (1 / 2 : ℝ) ^ vj.2 := by
    rintro ⟨v, j⟩
    simp only [idealNormIdealPrimeSpectrumDef]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · have h1 : ‖sumPrimeSpectrumDef (defect ψ.ker) v (j + 1)‖ ≤ ψ.ker.index :=
        norm_le_of_prime_spectrum_lem _ (Nat.cast_nonneg _) (polynomial_rings_prop_of_mvpoly_poly_lem_640 _) v (j + 1)
      have h3 : 1 ≤ ‖(j : ℂ) + 1‖ := by
        rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos j
      rw [if_pos core_arithmetic_eq_lem_15176, norm_div, norm_mul]
      calc ‖sumPrimeSpectrumDef (defect ψ.ker) v (j + 1)‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ / ‖(j : ℂ) + 1‖ ≤
          ‖sumPrimeSpectrumDef (defect ψ.ker) v (j + 1)‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(((j : ℂ) + 1) * s))‖ :=
            div_le_self (by positivity) h3
        _ ≤ (ψ.ker.index : ℝ) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul h1 (ideal_norm_ideal_le_of_prime_spectrum_lem_46 v j hs) (norm_nonneg _) (Nat.cast_nonneg _)
    · have hcop : IsCoprime v.asIdeal c.modulus := by
        by_contra hnc
        exact core_arithmetic_eq_lem_15176 (hS ▸ (prime_spectrum_ideal_coprime_not_lem c).mem_toFinset.mpr hnc)
      rw [artin_galois_eq_zero_of_prime_spectrum_ideal_lem ψ c hc hP v hcop (j + 1) (by omega), zero_mul, zero_div,
        norm_zero]
      rw [if_neg core_arithmetic_eq_lem_15176, zero_mul]
  have hsn : Summable fun vj => ‖idealNormIdealPrimeSpectrumDef (defect ψ.ker) s vj‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hb
  calc ‖repSumDef (defect ψ.ker) s‖ = ‖∑' vj, idealNormIdealPrimeSpectrumDef (defect ψ.ker) s vj‖ := rfl
    _ ≤ ∑' vj, ‖idealNormIdealPrimeSpectrumDef (defect ψ.ker) s vj‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ _ := hsn.tsum_le_tsum hle hb

open scoped Classical in
theorem artin_galois_mem_lem_570 (H : Subgroup Gal(M/F)) {s : ℂ} (hs : 1 < s.re) :
    repSumDef (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      (H.index : ℂ) * repSumDef (fun _ : Gal(M/F) => (1 : ℂ)) s + repSumDef (defect H) s := by
  have h := CoreArithmeticNs70.sum_mem_lem_414 (K := F) (L := M) (Finset.univ : Finset (Fin 2))
    ![(H.index : ℂ), 1] ![fun _ => (1 : ℂ), defect H] hs
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    one_mul, mul_one] at h
  rw [← h]
  congr 1
  funext g
  unfold defect
  ring

theorem artin_galois_le_of_dedekind_zeta_norm_lem (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
    (n : ℕ) {B : ℝ} (hB : 0 < B)
    (h : ∀ s : ℝ, 1 < s → s < 2 → B * ‖dedekindZeta K s‖ ^ n ≤ ‖dedekindZeta K' s‖) :
    n ≤ 1 := by
  by_contra hn
  push_neg at hn
  have hr : 0 < dedekindZeta_residue K := dedekindZeta_residue_pos K
  have hf := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have hg := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K').norm
  rw [Complex.norm_of_nonneg hr.le] at hf
  set r := dedekindZeta_residue K
  set R := ‖(dedekindZeta_residue K' : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  set δ := B * (r / 2) ^ n / (2 * R)
  have hδ : 0 < δ := by positivity
  have e1 : ∀ᶠ s : ℝ in 𝓝[>] 1, r / 2 < ‖((s : ℂ) - 1) * dedekindZeta K s‖ :=
    hf.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ s : ℝ in 𝓝[>] 1, ‖((s : ℂ) - 1) * dedekindZeta K' s‖ < R :=
    hg.eventually (gt_mem_nhds (by linarith))
  have matrix_linear_eq_lem_9940 : ∀ᶠ s : ℝ in 𝓝[>] 1, s ∈ Set.Ioo 1 (1 + min δ 1) :=
    Ioo_mem_nhdsGT (by have := lt_min hδ one_pos; linarith)
  obtain ⟨s, h1, h2, h3⟩ := (e1.and (e2.and matrix_linear_eq_lem_9940)).exists
  obtain ⟨hs1, det_eq_lem_132⟩ := h3
  set t := s - 1
  have ht : 0 < t := by simp only [t]; linarith
  have htd : t < δ := by simp only [t]; linarith [min_le_left δ 1]
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by simp only [t]; linarith [min_le_right δ 1]
  have hnorm : ∀ z : ℂ, ‖((s : ℂ) - 1) * z‖ = t * ‖z‖ := fun z => by
    rw [norm_mul, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg ht.le]
  rw [hnorm] at h1 h2
  have hz := h s hs1 (by linarith [min_le_right δ 1])
  set a := ‖dedekindZeta K s‖
  set a' := ‖dedekindZeta K' s‖
  have hA : (r / 2) ^ n < t ^ n * a ^ n := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
  have hB1 : B * (t ^ n * a ^ n) ≤ t ^ n * a' := by
    have := mul_le_mul_of_nonneg_left hz (pow_nonneg ht.le n)
    linarith
  have core_arithmetic_eq_lem_4152 : t ^ n ≤ t * t := by
    rw [← sq]
    exact pow_le_pow_of_le_one ht.le core_arithmetic_eq_lem_1284 hn
  have hC : t ^ n * a' ≤ t * (t * a') := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_4152 (norm_nonneg _)
  have hD : t * (t * a') < t * R := mul_lt_mul_of_pos_left h2 ht
  have hE : t * R < δ * R := mul_lt_mul_of_pos_right htd hR
  have hF : δ * R = B * (r / 2) ^ n / 2 := by
    simp only [δ]
    field_simp
  have hG : B * (r / 2) ^ n < B * (t ^ n * a ^ n) := mul_lt_mul_of_pos_left hA hB
  have hpos : 0 < B * (r / 2) ^ n := by positivity
  linarith

end ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisNs2276

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField

theorem artin_galois_eq_of_galois_lem_4 {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] [IsGalois F M] (ψ : Gal(M/F) →* ℂˣ) (c : ZetaLSeriesNs6 F) (hc : IsIdealGaloisMemPred ψ c)
    (hP : c.IdealSuppSchemeStruct) : ψ = 1 := by
  obtain ⟨C, hC⟩ := ArtinGaloisNs2276.witt_subspace_exists_lem_6 ψ c hc hP
  have hidx : ψ.ker.index ≤ 1 := by
    refine ArtinGaloisNs2276.artin_galois_le_of_dedekind_zeta_norm_lem F (IntermediateField.fixedField ψ.ker) ψ.ker.index
      (Real.exp_pos (-C)) fun s hs1 _ => ?_
    have hs : 1 < (s : ℂ).re := by simpa using hs1
    have matrix_linear_eq_lem_5150 : Real.exp (-C) ≤ ‖Complex.exp (repSumDef (ArtinGaloisNs2276.defect ψ.ker) s)‖ := by
      rw [Complex.norm_exp]
      have h1 := hC s hs
      have h2 := abs_le.mp (Complex.abs_re_le_norm (repSumDef (ArtinGaloisNs2276.defect ψ.ker) s))
      exact Real.exp_le_exp.mpr (by linarith [h2.1])
    rw [← ArtinGaloisNs890.dedekind_zeta_mem_of_galois_lem ψ.ker hs, ArtinGaloisNs2276.artin_galois_mem_lem_570 ψ.ker hs,
      Complex.exp_add, Complex.exp_nat_mul, CoreArithmeticNs70.dedekind_zeta_eq_of_galois_lem (L := M) hs, norm_mul, norm_pow,
      mul_comm]
    exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (by positivity)
  have htop : ψ.ker = ⊤ := Subgroup.index_eq_one.mp
    (le_antisymm hidx (Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite))
  refine MonoidHom.ext fun g => ?_
  have hg : g ∈ ψ.ker := by
    rw [htop]
    exact Subgroup.mem_top g
  simpa using MonoidHom.mem_ker.mp hg

end ArtinDedekindLSeries.WittSubspaceNs1140
