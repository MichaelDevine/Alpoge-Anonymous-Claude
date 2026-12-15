import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem core_arithmetic_le_lem_3556 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) hle)) hs

private theorem coeff_eq_zero_lem_66 (k : ℕ) : CoreArithmeticEchelonNs2 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem combinatorics_graph_le_lem_320 (C : CoreArithmeticNs2430 R g) (j : ℕ) : C.f j ∈ C.ring :=
  Algebra.subset_adjoin ⟨j, rfl⟩

private theorem core_arithmetic_lt_lem_766 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) : C.polynomial_rings_eq_lem_74 b ∈ C.ring :=
  add_mem (combinatorics_graph_le_lem_320 C a) (sum_mem fun h _ => core_arithmetic_mem_lem_1086 _ _ (combinatorics_graph_le_lem_320 C h))

private theorem core_arithmetic_eq_lem_18810 (hL : IdealCoeffStruct) (hR : ComplexAnalyticNs2) (hg : 0 < g)
    (hu : IsUnit ((2 * g : ℕ) : R)) {x : R⸨X⸩} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsCoeffEqZeroPred6 1 Φ) (hΨ : IsCoeffEqZeroPred6 1 Ψ)
    (h_diff_hyp_60 : Φ x = single (-(2 * g : ℕ) : ℤ) 1) (h_step_hyp_34498 : Ψ x = single (-(2 * g : ℕ) : ℤ) 1) : Φ = Ψ := by
  have hsymm : IsCoeffEqZeroPred6 1⁻¹ Φ.symm := (((hL R).2 1).2 Φ hΦ).1
  have hΘ : IsCoeffEqZeroPred6 (1⁻¹ * 1) (Φ.symm.trans Ψ) := (((hL R).2 1⁻¹).2 Φ.symm hsymm).2.1 1 Ψ hΨ
  rw [inv_one, one_mul] at hΘ
  have hx : Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) = x := by rw [AlgEquiv.symm_apply_eq, h_diff_hyp_60]
  have h_sum_hyp_128 : (Φ.symm.trans Ψ) (single (-(2 * g : ℕ) : ℤ) 1) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [AlgEquiv.trans_apply, hx, h_step_hyp_34498]
  have h1 := (hR R (2 * g) (single (-(2 * g : ℕ) : ℤ) 1) (by omega) hu (coeff_eq_zero_lem_66 _)).unique
    ⟨hΘ, h_sum_hyp_128⟩ ⟨(hL R).1, rfl⟩
  refine AlgEquiv.ext fun z => ?_
  have h2 := congrArg (fun e : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => e (Φ z)) h1
  simpa using h2.symm

private theorem core_arithmetic_eq_lem_14874 (C : CoreArithmeticNs2430 R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).polynomial_rings_eq_lem_74 (ρ ∘ b) = (C.polynomial_rings_eq_lem_74 b).map ρ := by
  ext n
  simp [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, CoreArithmeticNs2430.map, HahnSeries.coeff_sum]

theorem core_arithmetic_eq_lem_23990 : IsCoreArithmeticEqPred708 := by
  intro hS R _ g C hg hs core_arithmetic_eq_lem_15176
  have hu := core_arithmetic_le_lem_3556 hg hs
  refine ⟨fun S b C' hst => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, hC', -, Φ, hiso, hΦ⟩ := hst
    have hmem : single (-(2 * g : ℕ) : ℤ) (1 : R) ∈ C'.ring := by
      rw [← hiso.2]
      exact Subalgebra.mem_map.2 ⟨C.polynomial_rings_eq_lem_74 b, core_arithmetic_lt_lem_766 C b, hΦ⟩
    rw [(hS.val_fld_5560 R g C' hC').1 _ |>.1 hmem]
    rw [finsum_eq_single _ (2 * g) fun l hl => by
      rw [HahnSeries.coeff_single_of_ne (fun h => hl (by omega)), zero_smul]]
    simp
  · intro C'' h_step_hyp_464
    obtain ⟨-, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨-, hC'', hS'', Ψ, h_step_hyp_7320, hΨ⟩ := h_step_hyp_464
    have h_step_hyp_3484 := core_arithmetic_eq_lem_18810 hS.val_fld_4804 hS.root hg hu hiso.1 h_step_hyp_7320.1 hΦ hΨ
    refine (hS.val_fld_5560 R g C' hC').2.2.1 C'' hC'' (hS''.trans hS'.symm) ?_
    rw [← h_step_hyp_7320.2, ← hiso.2, h_step_hyp_3484]
  · intro R' _ ρ
    obtain ⟨hb, hC', hS', Φ, hiso, hΦ⟩ := hst
    obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((hS.val_fld_4804 R).2 1).2 Φ hiso.1).2.2.1 R' ρ
    have h_step_hyp_48018 := ((hS.val_fld_5560 R g C core_arithmetic_eq_lem_15176).2.2.2.2.2.1 R' ρ).2.2.2.2 C' 1 Φ Φ' hC' hiso h_step_hyp_48670 hcomm
    rw [map_one] at h_step_hyp_48018
    refine ⟨fun h hh => by simp [hb h hh], ((hS.val_fld_5560 R g C' hC').2.2.2.2.2.1 R' ρ).1, hS', Φ', h_step_hyp_48018, ?_⟩
    rw [core_arithmetic_eq_lem_14874, hcomm, hΦ]
    ext n
    simp [HahnSeries.coeff_single]
  · intro C' Φ hC' hiso hf
    have hmem : C'.f (2 * g) ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := by
      rw [hiso.2]
      exact combinatorics_graph_le_lem_320 C' _
    obtain ⟨x, hx, h_diff_hyp_60⟩ := Subalgebra.mem_map.1 hmem
    rw [hf] at h_diff_hyp_60
    replace h_diff_hyp_60 : Φ x = single (-(2 * g : ℕ) : ℤ) 1 := h_diff_hyp_60
    have hxs : x = Φ.symm (single (-(2 * g : ℕ) : ℤ) 1) := by rw [AlgEquiv.eq_symm_apply]; exact h_diff_hyp_60
    have hsymm : IsCoeffEqZeroPred6 1⁻¹ Φ.symm := (((hS.val_fld_4804 R).2 1).2 Φ hiso.1).1
    obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, htop⟩ := hsymm (-(2 * g : ℕ) : ℤ) (single (-(2 * g : ℕ) : ℤ) 1) fun m hm => by
      rw [HahnSeries.coeff_single_of_ne hm.ne]
    rw [← hxs] at polynomial_rings_le_of_mvpoly_poly_lem_152 htop
    simp only [inv_one, one_zpow, Units.val_one, HahnSeries.coeff_single_same, mul_one] at htop
    let b : Fin (2 * g) → R := fun h => if h.1 ∈ C.card_le_of_prime_lem_16 then 0 else x.coeff (-(h.1 : ℤ))
    have matrix_eq_lem_224 : C.polynomial_rings_eq_lem_74 b = x := by
      have hsum := (hS.val_fld_5560 R g C core_arithmetic_eq_lem_15176).1 x |>.1 hx
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (2 * g + 1)) _ (fun l hl => by
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hl'
        exact hl (by
          show x.coeff _ • C.f l = 0
          rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ (by omega), zero_smul]))] at hsum
      rw [Finset.sum_range_succ, htop, one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [hsum, CoreArithmeticNs2430.polynomial_rings_eq_lem_74]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16
      · simp [b, hh, core_arithmetic_eq_lem_15176.zero _ hh]
      · simp [b, hh]
    refine ⟨b, ⟨fun h hh => by simp [b, hh], hC', rfl, Φ, hiso, ?_⟩, ?_⟩ <;> rw [matrix_eq_lem_224, h_diff_hyp_60]

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
