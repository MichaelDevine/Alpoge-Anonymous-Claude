import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4
import Proofs.NumberField.NumberFieldMvpolyFinrank32
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs3255

open aux_sym_8266 aux_sym_8266.F aux_sym_8266.G NumberField IsDedekindDomain

theorem log_sum_le_of_prime_lem_13 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have aux_sym_10106 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem sum_lem_29 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem aux_lem_3790 : aux_sym_934 := by
  intro h_step_20283 aux_sym_4641 h_step_34942 h_step_27543 h_step_51502 K _ _ W _ N T h_step_55044 fr aux_sym_5781 h_step_15953
  classical
  have h_step_7190 := h_step_55044.1
  have hM1 : 1 ≤ Core.aux_sym_2850 aux_sym_5781 := Nat.one_le_pow _ _ (by omega)
  by_cases aux_sym_5204 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.aux_sym_2850 aux_sym_5781 : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases h_step_20283 K W N T h_step_55044 aux_sym_5204 fr aux_sym_5781 h_step_15953 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨aux_sym_6672, h_step_43967, hsub, -⟩ := h_step_34942 K W N T h_step_55044 fr
  have hK0 : fr.aux_sym_5451 ≠ 0 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_zero_lem_569 fr (congrArg Subtype.val h)
  have hK1 : fr.aux_sym_5451 ≠ 1 := fun h => WeierstrassIntermediateFieldNs2.aux_ne_lem_26 fr (congrArg Subtype.val h)
  obtain ⟨h_step_12408, S, hS, hRS⟩ := h_step_27543 (aux_sym_7328 W) fr.aux_sym_5451 hK0 hK1
  let ι : aux_sym_7328 W →+* aux_sym_10258 fr T :=
    (algebraMap (aux_sym_7328 W) (AlgebraicClosure K)).codRestrict (aux_sym_10258 fr T) (fun a => hsub a a.2)
  have hD := (aux_sym_4641 (aux_sym_7328 W) fr.aux_sym_5451 (aux_sym_10258 fr T) ι).2
  have aux_sym_1930 : 1 ≤ Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) := Module.finrank_pos
  have h_step_34630 : Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) ≤ Module.finrank ℚ (aux_sym_7328 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (auxDef_1251 fr.aux_sym_5451).val.toLinearMap) Subtype.val_injective
  have aux_sym_6653 : (0 : ℝ) < (Module.finrank ℚ (aux_sym_7328 W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_step_53826 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 := by
    rw [hRS]; field_simp
  generalize Core.aux_sym_2850 aux_sym_5781 = M at *
  set P := (discr (auxDef_1251 fr.aux_sym_5451)).natAbs.primeFactors with h_step_45036
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let aux_sym_8494 : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (aux_sym_7328 W)), (p : 𝓞 (aux_sym_7328 W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (aux_sym_7328 W) fr.aux_sym_5451 = 1 ∧ v.valuation (aux_sym_7328 W) (1 - fr.aux_sym_5451) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have aux_sym_7858 := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) aux_sym_8494 (fun p => Real.log p)
  have aux_sym_8407 : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    log_sum_le_of_prime_lem_13 _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have aux_sym_6691 : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := sum_lem_29 ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have aux_sym_5404 : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter aux_sym_8494, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set aux_sym_6164 := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter aux_sym_8494 with aux_sym_2909
    have h_step_123 : ∀ p ∈ aux_sym_6164, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ aux_sym_6164, ∃ v ∈ S, (p : 𝓞 (aux_sym_7328 W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, aux_sym_6589, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, aux_sym_6589⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 h_step_26560 h_step_45131 using hch
    have hinj : ∀ x ∈ aux_sym_6164.attach, ∀ y ∈ aux_sym_6164.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := h_step_45131 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((h_step_51502 (aux_sym_7328 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_step_123 x.1 x.2) (h_step_45131 x.1 x.2)).2 (y.1 : ℤ)
      have aux_sym_10106 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast aux_sym_10106
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h_step_123 x.1 x.2) (h_step_123 y.1 y.2)).1 h7)
    calc ∑ p ∈ aux_sym_6164, Real.log p = ∑ x ∈ aux_sym_6164.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach aux_sym_6164 (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ aux_sym_6164.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (h_step_123 x.1 x.2).pos
          · exact ((h_step_51502 (aux_sym_7328 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_step_123 x.1 x.2) (h_step_45131 x.1 x.2)).1
      _ = ∑ v ∈ aux_sym_6164.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (aux_sym_7328 W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v aux_sym_6589
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 aux_sym_6589
            exact h_step_26560 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have aux_sym_9087 := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ aux_sym_8494 p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, h_step_40982⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, h_step_40366⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, h_step_40982, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v aux_sym_6589
    by_contra hcon
    exact hnb ⟨v, aux_sym_6589, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * numberFieldFinrankLogDef_59 (aux_sym_7328 W) fr.aux_sym_5451 +
      (Module.finrank ℚ (aux_sym_7328 W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / aux_sym_5781 + (M : ℝ)) := by
    rw [h_step_53826] at aux_sym_5404
    linarith
  have h_step_9113 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have h_step_8984 : (1 : ℝ) ≤ (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) := by exact_mod_cast aux_sym_1930
  have h_step_3297 : (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) ≤ (Module.finrank ℚ (aux_sym_7328 W) : ℝ) := by exact_mod_cast h_step_34630
  have hrd : numberFieldFinrankLogDef_31 (auxDef_1251 fr.aux_sym_5451) ≤ (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold numberFieldFinrankLogDef_31
    have hpos : (0 : ℝ) < (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) := by ring
    linarith
  calc numberFieldFinrankLogDef_31 (auxDef_1251 fr.aux_sym_5451) ≤ (Module.finrank ℚ (auxDef_1251 fr.aux_sym_5451) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (aux_sym_7328 W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right h_step_3297 h_step_9113
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig aux_sym_6653.le



end aux_sym_8266.F.AuxNs3255

namespace aux_sym_8266.F

theorem aux_lem_16104 : aux_sym_934 := AuxNs3255.aux_lem_3790

end aux_sym_8266.F
