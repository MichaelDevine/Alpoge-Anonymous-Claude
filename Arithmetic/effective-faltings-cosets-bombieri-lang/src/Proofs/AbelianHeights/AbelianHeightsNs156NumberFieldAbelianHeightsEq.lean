module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.CoreArithmetic.MatrixLinearNs1572NatDegLe
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.NumberTheory.Height.MvPolynomial

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

variable {K : Type} [Field K]

private theorem abelian_heights_eq_of_nat_deg_lem_14 {A B u v : K[X]} {m n : ℕ} (hA : A.natDegree ≤ n)
    (hB : B.natDegree ≤ n) (hu : u.natDegree ≤ m) (core_arithmetic_eq_lem_15176 : v.natDegree ≤ m)
    (h : u * A + v * B = 1) :
    u.reflect m * A.reflect n + v.reflect m * B.reflect n = X ^ (m + n) := by
  rw [← reflect_mul _ _ hu hA, ← reflect_mul _ _ core_arithmetic_eq_lem_15176 hB, ← reflect_add, h, reflect_one]

private theorem coprime_prop_of_coeff_lem_4 {a b c d : K[X]} {m : ℕ}
    (h : c * a + d * b = X ^ m) (h0 : a.coeff 0 ≠ 0 ∨ b.coeff 0 ≠ 0) : IsCoprime a b := by
  rcases h0 with ha | hb
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := a) m (by rwa [X_dvd_iff])
    exact ⟨s + t * c, t * d, by linear_combination hst + t * h⟩
  · obtain ⟨s, t, hst⟩ := irreducible_X.coprime_pow_of_not_dvd (a := b) m (by rwa [X_dvd_iff])
    exact ⟨t * c, s + t * d, by linear_combination hst + t * h⟩

private theorem nat_deg_le_of_coprime_lem_4 {A B : K[X]} {n : ℕ} (hAB : IsCoprime A B) (hn : 1 ≤ n)
    (hmax : max A.natDegree B.natDegree = n) :
    (∃ r s : K[X], r.natDegree ≤ n - 1 ∧ s.natDegree ≤ n - 1 ∧
      r * A + s * B = X ^ (n - 1 + n)) ∧
      ∃ u v : K[X], u.natDegree ≤ n - 1 ∧ v.natDegree ≤ n - 1 ∧ u * A + v * B = 1 := by
  have h_step_hyp_30744 := Corollaries.MatrixLinearNs1572.nat_deg_le_lem_6
  have hA : A.natDegree ≤ n := hmax ▸ le_max_left _ _
  have hB : B.natDegree ≤ n := hmax ▸ le_max_right _ _
  obtain ⟨u, v, huv, hu, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_30744 K A B n hAB hn hmax
  have hlead : A.coeff n ≠ 0 ∨ B.coeff n ≠ 0 := by
    rcases le_total A.natDegree B.natDegree with h | h
    · right
      rw [← show B.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
    · left
      rw [← show A.natDegree = n by omega, Ne, ← leadingCoeff, leadingCoeff_eq_zero]
      rintro rfl
      simp only [natDegree_zero] at *
      omega
  have witt_subspace_eq_zero_lem_174 : A.coeff 0 ≠ 0 ∨ B.coeff 0 ≠ 0 := by
    by_contra! h
    exact not_isUnit_X (hAB.isUnit_of_dvd' (X_dvd_iff.2 h.1) (X_dvd_iff.2 h.2))
  have hcop : IsCoprime (A.reflect n) (B.reflect n) :=
    coprime_prop_of_coeff_lem_4 (abelian_heights_eq_of_nat_deg_lem_14 hA hB hu core_arithmetic_eq_lem_15176 huv)
      (by simpa [coeff_reflect] using hlead)
  have h_log_hyp_54 : max (A.reflect n).natDegree (B.reflect n).natDegree = n := by
    refine le_antisymm (max_le ?_ ?_) ?_
    · exact natDegree_reflect_le.trans (by omega)
    · exact natDegree_reflect_le.trans (by omega)
    · rcases witt_subspace_eq_zero_lem_174 with h | h
      · exact le_max_of_le_left (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
      · exact le_max_of_le_right (le_natDegree_of_ne_zero (by simpa [coeff_reflect] using h))
  obtain ⟨u', v', huv', hu', hv'⟩ := h_step_hyp_30744 K _ _ n hcop hn h_log_hyp_54
  refine ⟨⟨u'.reflect (n - 1), v'.reflect (n - 1), natDegree_reflect_le.trans (by omega),
    natDegree_reflect_le.trans (by omega), ?_⟩, u, v, hu, core_arithmetic_eq_lem_15176, huv⟩
  simpa using abelian_heights_eq_of_nat_deg_lem_14 ((le_max_left _ _).trans h_log_hyp_54.le)
    ((le_max_right _ _).trans h_log_hyp_54.le) hu' hv' huv'

section NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem mvpoly_poly_coeff_lt_lem_14 (g : ℕ) : MatrixLinearNs1500 g (1 : F[X]) :=
  ⟨by simp, fun k ↦ by rw [coeff_one]; split_ifs <;> simp⟩

private theorem coeff_nat_deg_le_lem_64 {g m : ℕ} (hm : m ≤ g) : MatrixLinearNs1500 g (X ^ m : F[X]) :=
  ⟨by simpa using hm, fun k ↦ by rw [coeff_X_pow]; split_ifs <;> simp⟩

open Height in
private theorem log_height_finrank_le_lem_72 (hF : MvpolyPolyFinrankStruct50) {A B r s u v : F[X]} {n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hrs : r * A + s * B = X ^ (n - 1 + n)) (huv : u * A + v * B = 1)
    (hr : r.natDegree ≤ n - 1) (hs : s.natDegree ≤ n - 1) (hu : u.natDegree ≤ n - 1)
    (core_arithmetic_eq_lem_15176 : v.natDegree ≤ n - 1) (core_arithmetic_eq_lem_22782 : ∀ k, ht (r.coeff k) ≤ b) (finrank_le_lem_260 : ∀ k, ht (s.coeff k) ≤ b)
    (combinatoricsGraphDef_132 : ∀ k, ht (u.coeff k) ≤ b) (hvb : ∀ k, ht (v.coeff k) ≤ b) (w : F) :
    n * logHeight ![w, 1] ≤ logHeight ![A.eval w, B.eval w] +
      finrank ℚ F * (Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * b)) := by
  let q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F := fun a ↦
    ![![r.homogenize (n - 1), s.homogenize (n - 1)],
      ![u.homogenize (n - 1), v.homogenize (n - 1)]] a.1 a.2
  have hq : ∀ a, (q a).IsHomogeneous (n - 1) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> exact isHomogeneous_homogenize _
  have hhom (P : F[X]) (hP : ∀ k, ht (P.coeff k) ≤ b) (m : Fin 2 →₀ ℕ) :
      ht ((P.homogenize (n - 1)).coeff m) ≤ b := by
    rw [coeff_homogenize]
    split_ifs <;> simp [hb, hP]
  have hcoeff : ∀ a m, ht ((q a).coeff m) ≤ b := by
    rintro ⟨i, j⟩ m
    fin_cases i <;> fin_cases j
    exacts [hhom r core_arithmetic_eq_lem_22782 m, hhom s finrank_le_lem_260 m, hhom u combinatoricsGraphDef_132 m, hhom v hvb m]
  have hM := hF F (Fin 2 × Fin 2) q n b hb
    (fun a ↦ (hq a).totalDegree_le.trans (Nat.sub_le n 1)) hcoeff
  have key := logHeight_eval_ge (N := n) hq (fun j ↦ MvPolynomial.C (![A.eval w, B.eval w] j))
    (x := ![w, 1]) fun k ↦ by
      fin_cases k
      · simpa [q, Fin.sum_univ_two, eval_homogenize hr, eval_homogenize hs] using
          congrArg (eval w) hrs
      · simpa [q, Fin.sum_univ_two, eval_homogenize hu, eval_homogenize core_arithmetic_eq_lem_15176] using
          congrArg (eval w) huv
  simp only [MvPolynomial.eval_C] at key
  have diff_on_diff_exists_lem_8 : Real.log (Nat.card (Fin 2) ^ totalWeight F * max (mulHeightBound q) 1) =
      finrank ℚ F * Real.log 2 + Real.log (max (mulHeightBound q) 1) := by
    rw [Real.log_mul (by simp) (one_pos.trans_le (le_max_right _ _)).ne', Real.log_pow,
      totalWeight_eq_finrank]
    simp
  simp only [Fintype.card_prod, Fintype.card_fin] at hM
  push_cast at hM
  nlinarith

end NumberField

theorem finrank_lt_lem_56 : IsAbelianHeightsEqPred552 := by
  intro G G' hL hF hC g F _ _ A B hA hB hAB w hw
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hng : max A.natDegree B.natDegree ≤ g := max_le hA.1 hB.1
  obtain ⟨n, hn⟩ : ∃ n, max A.natDegree B.natDegree = n := ⟨_, rfl⟩
  rw [hn] at hng ⊢
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using add_nonneg (log_height_le_lem_88 (B.eval w / A.eval w)) (Nat.cast_nonneg (G' g))
  obtain ⟨⟨r₀, s₀, hr₀, hs₀, h_le_hyp_10620⟩, u₀, v₀, h_ne_zero_hyp_810, hv₀, h_step_hyp_15616⟩ := nat_deg_le_of_coprime_lem_4 hAB hpos hn
  have hA' := hA.mono (show g ≤ 2 * g + 1 by omega)
  have hB' := hB.mono (show g ≤ 2 * g + 1 by omega)
  obtain ⟨r, s, hr, hs, core_arithmetic_eq_lem_22782, finrank_le_lem_260, hrs⟩ := hC (2 * g + 1) (n - 1) F A B _ (by omega) hA' hB'
    (coeff_nat_deg_le_lem_64 (by omega)) ⟨r₀, s₀, hr₀, hs₀, h_le_hyp_10620⟩
  obtain ⟨u, v, hu, core_arithmetic_eq_lem_15176, combinatoricsGraphDef_132, hvb, huv⟩ := hC (2 * g + 1) (n - 1) F A B 1 (by omega) hA' hB'
    (mvpoly_poly_coeff_lt_lem_14 _) ⟨u₀, v₀, h_ne_zero_hyp_810, hv₀, h_step_hyp_15616⟩
  have key := log_height_finrank_le_lem_72 hF (Nat.cast_nonneg (G (2 * g + 1))) hrs huv hr hs hu core_arithmetic_eq_lem_15176
    core_arithmetic_eq_lem_22782.2 finrank_le_lem_260.2 combinatoricsGraphDef_132.2 hvb.2 w
  have log_height_abs_le_lem : 1 + (g + 1) ^ 2 * (1 + 4 * G (2 * g + 1)) ≤ G' g := by
    have h := hL.1
    have hc {k : ℕ} (hk : 2 ≤ k) : 1000 ≤ G^[k] g := h.up (h.core_arithmetic_le_lem_2840 g) hk
    have hg2 : g ≤ G^[2] g := h.core_arithmetic_le_lem_262 2 g
    have h2g : 2 * g + 1 ≤ G^[4] g :=
      h.log_le_lem_14 (h.tensor_liouville_le_lem_8 (by linarith [hc le_rfl]) hg2) (by linarith [hc (k := 3) (by norm_num)])
    have hG : 1 + 4 * G (2 * g + 1) ≤ G^[7] g :=
      h.log_le_lem_14 (by linarith [hc (k := 6) (by norm_num)])
        (h.tensor_liouville_le_lem_8 (by linarith [hc (k := 5) (by norm_num)]) (h.abelian_heights_le_lem_2 h2g))
    have hsq : (g + 1) ^ 2 ≤ G^[7] g :=
      h.up (h.artin_galois_le_of_nat_deg_lem (h.log_le_lem_14 hg2 (by linarith [hc le_rfl]))
        (by linarith [hc (k := 3) (by norm_num)])) (by norm_num)
    exact hL.le (h.log_le_lem_14 (by linarith [hc (k := 8) (by norm_num)]) (h.tensor_liouville_le_lem_8 hsq hG)) (by norm_num)
  have hK : Real.log 2 + ((n : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ)) ≤ G' g := by
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hn' : ((n : ℝ) + 1) ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by gcongr
    have : (1 + ((g : ℝ) + 1) ^ 2 * (1 + 4 * (G (2 * g + 1) : ℝ))) ≤ G' g := by
      exact_mod_cast log_height_abs_le_lem
    nlinarith [Nat.cast_nonneg (α := ℝ) (G (2 * g + 1))]
  rw [ht, ht, Height.logHeight₁_div_eq_logHeight, Height.logHeight_swap,
    Height.logHeight₁_eq_logHeight]
  rw [mul_div_assoc', div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

end Corollaries.AbelianHeightsNs156
