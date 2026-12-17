module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem of_alg_hom_lem_13 (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (auxDef_3566 u y) = auxDef_3566 u (σ y) := by
  fin_cases u <;> simp [auxDef_3566]

theorem eq_of_alg_hom_subgroup_lem {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem finset_sum_eq_lem_161 {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem finset_sum_mem_lem_54 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (auxDef_12738 π u i k).aux_sym_363 ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * auxDef_3566 u (x ((π ^ j) i)) := by
  simp [auxDef_12738, AuxNs323.aux_sym_363]

theorem eq_of_alg_hom_lem_79 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : aux_decl_536 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((auxDef_12738 π u i k).aux_sym_363 ζ x) = (auxDef_12738 π u i k).aux_sym_363 ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * auxDef_3566 u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * auxDef_3566 u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [finset_sum_mem_lem_54, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (finset_sum_eq_lem_161 _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, of_alg_hom_lem_13, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem aux_eq_lem_16509 (w : aux_sym_7730 L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem aux_iff_lem_177 (w : aux_sym_7730 L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem lt_of_coprime_lem_5 (w : aux_sym_7730 L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (aux_iff_lem_177 w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem aux_eq_lem_13846 (w : aux_sym_7730 L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (aux_sym_6804 : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (h_step_39489 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have aux_sym_6589 : w.valuation L ω = 1 := aux_eq_lem_16509 w aux_sym_6804 hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) aux_sym_6589.le)
  by_contra aux_sym_8036
  have hlt := lt_of_le_of_ne hle aux_sym_8036
  apply lt_of_coprime_lem_5 w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq h_step_39489, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, aux_sym_6589, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem aux_lem_281 {w : aux_sym_7730 L} {y : L} (hy : y ≠ 0) (aux_sym_6589 : w.valuation L y < 1) : 0 < aux_sym_61 w y := by
  unfold aux_sym_61
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at aux_sym_6589
  omega

theorem aux_lt_lem_414 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (aux_sym_6589 : w.valuation L y < 1) :
    0 < aux_sym_7136 w q y := by
  unfold aux_sym_7136
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (aux_iff_lem_177 w q).mpr hq.2
  exact div_pos (by exact_mod_cast aux_lem_281 hy aux_sym_6589) (by exact_mod_cast aux_lem_281 aux_sym_2439 hqv)

theorem aux_eq_lem_14155 (w : aux_sym_7730 L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : aux_sym_7136 w q (y ^ n) = n * aux_sym_7136 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold aux_sym_7136 aux_sym_61
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem aux_lem_4576 : galoisNumberFieldAlgHomDef_4 := by
  intro h_step_38548 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨eq_of_alg_hom_lem_79 u i k hζ hact, fun hq h_step_49406 hγ hk he hfix hint aux_sym_8036 => ?_⟩
  set ξ := (auxDef_12738 π u i k).aux_sym_363 ζ x with hξ
  have h_step_1233 : ζ ^ (k : ℕ) * γ ξ = ξ := eq_of_alg_hom_lem_79 u i k hζ hact
  have aux_sym_6804 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have h_step_15210 : w.valuation L ζ = 1 := aux_eq_lem_16509 w aux_sym_6804 hζ.pow_eq_one
  have h_step_11752 : w.valuation L ξ ≤ 1 := by
    rw [hξ, finset_sum_mem_lem_54]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, h_step_15210, one_pow, one_mul]
    exact hint j
  have h_step_47319 : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have h_step_50161 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := aux_eq_lem_13846 w hq hcop aux_sym_6804 h_step_50161 h_step_47319
  have h_step_47917 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ h_step_11752
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -h_step_1233
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, h_step_15210, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have h_step_46749 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have h_step_15804 : (γ ^ e) ξ = ξ := by
    rw [hξ, finset_sum_mem_lem_54, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, eq_of_alg_hom_subgroup_lem hact.1 (h_step_46749 e), of_alg_hom_lem_13, hfix j]
  have h_step_25556 : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h_step_20110 : (γ ^ n) ζ = ζ := eq_of_alg_hom_subgroup_lem hact.1 (h_step_46749 n)
      have h := congrArg (γ ^ n) h_step_1233
      rw [map_mul, map_pow, h_step_20110] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have h_step_45990 : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := h_step_25556 e
    rw [h_step_15804] at h
    exact mul_right_cancel₀ aux_sym_8036 (h.trans (one_mul ξ).symm)
  have h_step_47699 : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) h_step_1233
    rw [mul_pow, ← pow_mul, h_step_45990, one_mul] at h
    rw [map_pow]
    exact h
  have h_step_19762 : ∀ h, auxDef_11916 w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    eq_of_alg_hom_subgroup_lem h_step_47699 (hγ.2 h hh)
  obtain ⟨n, hn⟩ := h_step_38548 L w q (ξ ^ e) hq h_step_19762
  rw [aux_eq_lem_14155 w q aux_sym_8036 e] at hn
  have hpos := aux_lt_lem_414 hq aux_sym_8036 h_step_47917
  have aux_sym_7719 : (0 : ℝ) < e := by exact_mod_cast he
  have aux_sym_1930 : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast aux_sym_1930
    omega
  have h_step_14462 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ aux_sym_7719]
  linarith

end aux_sym_5167.aux_sym_10678.AuxNs6472
