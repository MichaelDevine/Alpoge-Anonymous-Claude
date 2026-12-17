import Proofs.Galois.GaloisNumberFieldMatrix6

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs2209
open NumberField IsDedekindDomain

namespace GaloisNumberFieldNs111

variable {L : Type} [Field L] [NumberField L]

theorem of_alg_hom_lem_13 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (aux_sym_8528.auxDef_3566 u y) =
    aux_sym_8528.auxDef_3566 u (γ y) := by
  fin_cases u <;> simp [aux_sym_8528.auxDef_3566]

omit [NumberField L] in
theorem finset_sum_mem_lem_78 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d)
    (k : Fin d.factorial) :
    (aux_sym_8528.auxDef_12738 π u i k).aux_sym_363 ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ j) i)) :=
          by
  simp [aux_sym_8528.AuxNs323.aux_sym_363, aux_sym_8528.auxDef_12738]

theorem aux_eq_lem_4321 {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d))
        (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h

theorem aux_sym_10938 {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : aux_sym_8528.aux_decl_536 ζ x
        γ π) :
    ζ ^ (k : ℕ) * γ ((aux_sym_8528.auxDef_12738 π u i k).aux_sym_363 ζ x) = (aux_sym_8528.auxDef_12738 π u i
        k).aux_sym_363 ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, of_alg_hom_lem_13, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ'
      (fun j => ζ ^ (j * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ j) i)))
      d.factorial
  have h2 := Finset.sum_range_succ
      (fun j => ζ ^ (j * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ j) i)))
      d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * aux_sym_8528.auxDef_3566 u (x ((π ^ 0) i)) := by
    rw [aux_eq_lem_4321, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [finset_sum_mem_lem_78, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)

theorem aux_le_lem_8192 (w : aux_sym_8528.numberFieldDef_206 L) {ξ : L} {n : ℕ} (hn : 0 < n) (h
    : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_eq_lem_9859 {w : aux_sym_8528.numberFieldDef_206 L} {q n : ℕ} (hw : aux_sym_8528.auxDef_100 w
    q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)

theorem aux_eq_lem_13846 {w : aux_sym_8528.numberFieldDef_206 L} {q n : ℕ} (hw : aux_sym_8528.auxDef_100 w
    q) (hn : ¬ q ∣ n) {ξ : L}
    (h_step_15142 : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have aux_sym_1930 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have h_step_28908 := aux_le_lem_8192 w aux_sym_1930 h_step_15142
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) h_step_28908)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have aux_sym_5406 : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' h_step_28908 j)) hlt
  have h_step_54523 : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, h_step_15142, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, h_step_54523]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => aux_sym_5406 j
  rw [aux_eq_lem_9859 hw hn] at hlt'
  exact lt_irrefl _ hlt'

theorem eq_of_alg_hom_subgroup_lem_2 {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y)
    (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)

theorem aux_lt_lem_1129 (w : aux_sym_8528.numberFieldDef_206 L) {y : L} (hy : y ≠ 0) (h : w.valuation L y <
    1) :
    0 < aux_sym_8528.aux_sym_5622 w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold aux_sym_8528.aux_sym_5622
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

theorem le_of_galois_alg_hom_lem (h_step_38548 : AuxNs2868.galoisNumberFieldDef_3) [IsGalois ℚ L] {d : ℕ} (ζ :
    L) (x : Fin d → L)
    (w : aux_sym_8528.numberFieldDef_206 L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : aux_sym_8528.aux_decl_536 ζ x γ π) (hw : aux_sym_8528.auxDef_100 w q)
        (h_step_49406 : d < q)
    (hgen : aux_sym_8528.algHomSubgroupDef w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (h_step_40667 : ∀ j : ℕ, w.valuation L (aux_sym_8528.auxDef_3566 u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (aux_sym_8528.auxDef_12738 π u i k).aux_sym_363 ζ x ≠ 0) :
    1 / (e : ℝ) ≤ aux_sym_8528.aux_sym_4704 w q ((aux_sym_8528.auxDef_12738 π u i k).aux_sym_363 ζ x) := by
  set B := (aux_sym_8528.auxDef_12738 π u i k).aux_sym_363 ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := aux_sym_10938 ζ x γ π u i k hζ hγ
  have h_step_48168 : ¬ q ∣ d.factorial := fun h =>
      absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 h_step_49406)
  have hζ1 : w.valuation L ζ ≤ 1 := aux_le_lem_8192 w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, finset_sum_mem_lem_78]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (h_step_40667 j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have h_step_15142 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := aux_eq_lem_13846 hw h_step_48168 h_step_15142 hξ
  have hlt : w.valuation L B < 1 := by
    have aux_sym_8526 : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) aux_sym_8526
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have h_step_37493 : (γ ^ e) ζ = ζ := eq_of_alg_hom_subgroup_lem_2 hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, finset_sum_mem_lem_78, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, h_step_37493, of_alg_hom_lem_13, hfix j]
  have aux_sym_5406 : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) =
            ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := aux_sym_5406 e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have h_step_6829 : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := h_step_38548 L w q (B ^ e) hw fun h hh => eq_of_alg_hom_subgroup_lem_2 h_step_6829 (hgen.2 h hh)
  have h_step_18509 : aux_sym_8528.aux_sym_4704 w q (B ^ e) = e * aux_sym_8528.aux_sym_4704 w q B := by
    unfold aux_sym_8528.aux_sym_4704 aux_sym_8528.aux_sym_5622
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul,
        Int.cast_natCast]
    ring
  have h_step_5852 : 0 < aux_sym_8528.aux_sym_4704 w q B := by
    have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have aux_sym_1386 : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (aux_lt_lem_1129 w hB0 hlt))
      (Int.cast_pos.2 (aux_lt_lem_1129 w aux_sym_2439 aux_sym_1386))
  have aux_sym_7719 : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, h_step_18509]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ aux_sym_7719]
  linarith [hn, h_step_18509]

end GaloisNumberFieldNs111

open GaloisNumberFieldNs111

theorem aux_lem_4576 : aux_sym_8528.galoisNumberFieldAlgHomDef_4 := by
  intro h_step_38548 L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨aux_sym_10938 ζ x γ π u i k hζ hγ, fun hw h_step_49406 hgen hk he hfix h_step_40667 hB0 =>
    le_of_galois_alg_hom_lem h_step_38548 ζ x w q γ π u i k e hζ hγ hw h_step_49406 hgen hk he hfix h_step_40667 hB0⟩

end aux_sym_4781.aux_sym_9190.AuxNs2209
