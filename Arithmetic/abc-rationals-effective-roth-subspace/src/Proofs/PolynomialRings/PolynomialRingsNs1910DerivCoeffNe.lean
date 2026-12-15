import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1910
open Arithmetic2 Arithmetic2.V MvPolynomial Arithmetic2.V.EffectiveForm

variable {ι : Type}

theorem deriv_coeff_ne_zero_of_mvpoly_poly_lem (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem supp_mem_of_mvpoly_poly_lem_18 {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, deriv_coeff_ne_zero_of_mvpoly_poly_lem] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_40 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (supp_mem_of_mvpoly_poly_lem_18 hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem deriv_subset_of_mvpoly_poly_lem_6 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, coreArithmeticDef_2274⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, supp_mem_of_mvpoly_poly_lem_18 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at coreArithmeticDef_2274 ⊢
  rw [Finsupp.add_apply]
  omega

theorem supp_coeff_le_of_mvpoly_poly_lem_50 (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ mvpolyPolySuppDef_48 P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, mvpolyPolySuppDef_48]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_16 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    mvpolyPolySuppDef_48 ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * mvpolyPolySuppDef_48 P := by
  calc mvpolyPolySuppDef_48 ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [deriv_coeff_ne_zero_of_mvpoly_poly_lem, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (supp_mem_of_mvpoly_poly_lem_18 hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * mvpolyPolySuppDef_48 P :=
        Nat.mul_le_mul_left _ (supp_coeff_le_of_mvpoly_poly_lem_50 P _ _ fun _ hm => supp_mem_of_mvpoly_poly_lem_18 hm)

theorem mvpoly_poly_tot_deg_ne_zero_lem_4 [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      mvpolyPolySuppDef_48 Q ≤ mvpolyPolySuppDef_48 P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have h_eq_hyp_5872 : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => supp_mem_of_mvpoly_poly_lem_18 hm
  have witt_subspace_eq_zero_lem_174 : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (h_eq_hyp_5872 m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have h_le_hyp_532 : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have h_submodule_eq_hyp_14 : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, deriv_coeff_ne_zero_of_mvpoly_poly_lem, witt_subspace_eq_zero_lem_174 m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, matrix_linear_mem_lem_2736⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have h_le_hyp_6494 : m ∈ D.support := by
      rw [mem_support_iff, hD, deriv_coeff_ne_zero_of_mvpoly_poly_lem, matrix_linear_mem_lem_2736]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [h_le_hyp_6494, ↓reduceIte, matrix_linear_mem_lem_2736, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, coreArithmeticDef_2274⟩ := (mem_vars_iff_mem_support i).1 hi
    have h_le_hyp_12744 := h_le_hyp_532 hd
    refine Finset.mem_erase.2 ⟨?_, deriv_subset_of_mvpoly_poly_lem_6 j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, h_le_hyp_12744, coreArithmeticDef_2274⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 coreArithmeticDef_2274 (witt_subspace_eq_zero_lem_174 d h_le_hyp_12744)
  · refine le_trans ?_ (deriv_tot_deg_le_of_mvpoly_poly_lem_40 j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (h_le_hyp_532 hd)
  · calc mvpolyPolySuppDef_48 Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, h_le_hyp_532 hm]
      _ ≤ mvpolyPolySuppDef_48 P := supp_coeff_le_of_mvpoly_poly_lem_50 P _ _ fun m hm => h_eq_hyp_5872 m (h_le_hyp_532 hm)
  · have h := hy
    rw [h_submodule_eq_hyp_14, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_878 (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : mvpolyPolySuppDef_48 P ≤ X ^ b) (hy : aeval y P = 0)
    (core_arithmetic_eq_lem_15176 : ∀ i ∈ P.vars, i ∈ Set.range t) :
    WittSubspaceNs940.IsMvpolyPolyExistsPred246 X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => core_arithmetic_eq_lem_15176 i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold mvpolyPolySuppDef_48
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem mvpoly_poly_deriv_ne_zero_lem_26 (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      mvpolyPolySuppDef_48 P ≤ X ^ b → aeval y P = 0 → WittSubspaceNs940.IsMvpolyPolyExistsPred246 X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, WittSubspaceNs940.ConvexMeasurePermNs X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (polynomial_rings_prop_of_mvpoly_poly_lem_878 X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra core_arithmetic_le_of_exp_norm_lem
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, core_arithmetic_le_of_exp_norm_lem⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases core_arithmetic_eq_lem_7230 : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (polynomial_rings_prop_of_mvpoly_poly_lem_878 X b k y t P hP hd hl hy core_arithmetic_eq_lem_7230)
    push Not at core_arithmetic_eq_lem_7230
    obtain ⟨j, h_ne_hyp_74, h_step_hyp_17044⟩ := core_arithmetic_eq_lem_7230
    have h_step_hyp_15468 : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases core_arithmetic_eq_lem_15176 : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, h_ne_hyp_74, h_step_hyp_17044, ?_⟩
      have matrix_linear_eq_zero_lem_1390 := Nat.find_spec core_arithmetic_eq_lem_15176
      have artin_galois_exists_of_submodule_matrix_lem := fun i (hi : i < Nat.find core_arithmetic_eq_lem_15176) => Nat.find_min core_arithmetic_eq_lem_15176 hi
      have hpos : Nat.find core_arithmetic_eq_lem_15176 ≠ 0 := by
        intro h0
        rw [h0] at matrix_linear_eq_zero_lem_1390
        exact matrix_linear_eq_zero_lem_1390.2 (by simpa using hy)
      have hi : Nat.find core_arithmetic_eq_lem_15176 - 1 ≤ b := by omega
      have h_le_hyp_12828 : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find core_arithmetic_eq_lem_15176 - 1] P, ⟨?_, ?_⟩, deriv_subset_of_mvpoly_poly_lem_6 j P _, ?_, ?_⟩
      · exact (deriv_tot_deg_le_of_mvpoly_poly_lem_40 j P _).trans (hd.trans (by nlinarith))
      · calc mvpolyPolySuppDef_48 ((⇑(pderiv j))^[Nat.find core_arithmetic_eq_lem_15176 - 1] P)
            ≤ P.totalDegree ^ (Nat.find core_arithmetic_eq_lem_15176 - 1) * mvpolyPolySuppDef_48 P := deriv_tot_deg_le_of_mvpoly_poly_lem_16 j P _
          _ ≤ (X ^ b) ^ (Nat.find core_arithmetic_eq_lem_15176 - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans h_le_hyp_12828) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := artin_galois_exists_of_submodule_matrix_lem (Nat.find core_arithmetic_eq_lem_15176 - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact matrix_linear_eq_zero_lem_1390.2
    · push Not at core_arithmetic_eq_lem_15176
      obtain ⟨Q, h_ne_zero_hyp_604, h_eq_hyp_7032, h_step_hyp_19510, hQl, h_step_hyp_38968⟩ := mvpoly_poly_tot_deg_ne_zero_lem_4 j P hP y (core_arithmetic_eq_lem_15176 _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := h_eq_hyp_7032 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have core_arithmetic_lt_lem_364 : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨h_ne_hyp_74, h_step_hyp_17044⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem core_arithmetic_lt_lem_364] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (h_eq_hyp_7032 hi)
      rcases ih Q hc' h_ne_zero_hyp_604 (h_step_hyp_19510.trans hd)
          (hQl.trans hl) h_step_hyp_38968 with h | ⟨j', hj', h_step_hyp_30642, R, hR, h_supp_mem_hyp_58, h_step_hyp_14068, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', h_step_hyp_30642, R, hR, h_supp_mem_hyp_58.trans hQP, h_step_hyp_14068, hR1⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1088 [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : IsMvpolyPolyPropPred238 T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : IsMvpolyPolyPropPred238 (T.erase j) (Function.update ρ j R) y := by
  have coeff_ne_zero_of_val_lem : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v core_arithmetic_eq_lem_15176 ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_mem_hyp_4128 => hi (Finset.mem_erase.2 ⟨hij, h_mem_hyp_4128⟩)
  · have h_eq_zero_hyp_56 : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact h_eq_zero_hyp_56
      · exact core_arithmetic_eq_lem_15176 l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (coeff_ne_zero_of_val_lem i hi)] at h'

end ExplicitBounds.CountingFieldsBounds.TowerConstants.PolynomialRingsNs1910

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V

theorem abs_eq_lem_1036 : PolynomialRingsNs1910 := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases CountingFieldsBounds.TowerConstants.PolynomialRingsNs1910.mvpoly_poly_deriv_ne_zero_lem_26 X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, h_step_hyp_17044, R, hR, h_supp_mem_hyp_58, h_step_hyp_14068, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, h_step_hyp_17044, R, hR,
      CountingFieldsBounds.TowerConstants.PolynomialRingsNs1910.polynomial_rings_prop_of_mvpoly_poly_lem_1088 hE (hHT hj) (h_supp_mem_hyp_58.trans hHT) h_step_hyp_14068 hR1⟩

end ExplicitBounds.CountingFieldsBounds.TowerConstants
