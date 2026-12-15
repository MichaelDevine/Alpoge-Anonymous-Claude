import Proofs.WittSubspace.CoreArithmeticNs2568WittSubspace900
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix NumberField
open E (AlgClosureLoc10 MatrixLinearNs2246)
open PolynomialRingsNs606 (MatrixLinearNs2716 WittSubspaceNs24 CoreArithmeticNs6 MatrixLinearNs1280 IsMatrixExistsPred156 IsMvpolyPolyEqZeroPred22)
open W (IsPolynomialRingsNeZeroPred)
theorem combinatorics_graph_eq_lem_6258 [PureShimuraBounds.T.Sc] [PureShimuraBounds.T.Sized2 PolynomialRingsNs280] [CombinatoricsGraphNs140] (core_arithmetic_eq_lem_1192 : PureShimura.CoreArithmeticNs2568.T.IsMvpolyPolyDerivIffPred2) (h_step_hyp_49562 : IsFinrankLogPrimeExistsPred) (hF : IsNormExistsPred60) : PureShimura.CoreArithmeticNs2568.T.IsCoreArithmeticExistsPred42 := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := core_arithmetic_eq_lem_1192 D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  have h_eq_hyp_2652 := PureShimuraBounds.T.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hT'.le
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.1
  have hN : IsLeast {N | IsMatrixExistsPred156 i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have val_fld_4070 : i.N ≠ 0 := hN.1.1.ne'
  have h_step_hyp_39566 : FiniteDimensional ℚ s.L := s.IsMvpolyPolyCoeffNeZeroPred.1.pt.2.2.1
  have h_dvd_hyp_138 : FiniteDimensional ℚ s.L' := s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.2.2.1
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.IsMvpolyPolyCoeffNeZeroPred.2.2
  have h_eq_hyp_2194 : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨h_step_hyp_19450, -, h_step_hyp_51410, h_exp_le_hyp_42, -⟩ := s.det_le_lem_16.1.mu
  let ContainsSpecialLinear : Finset CoreArithmeticInjNs2 := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : CoreArithmeticInjNs2, ∃ (v : CoreArithmeticNs226 l) (h x E F hw : IsPolynomialRingsEqPred490 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ ContainsSpecialLinear →
      (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 ∧ MatrixLinearNs1262 s.R (core_arithmetic_le_lem i.val_fld_846) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        ArtinGaloisNs1958 D.L v.toVal (core_arithmetic_le_lem i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ ContainsSpecialLinear
    swap
    · exact ⟨(h_step_hyp_49562 l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Finset.mem_filter.1 hl
    have h_log_ne_zero_hyp : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 val_fld_1682)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => witt_subspace_not_of_matrix_prime_lem hN l.2 h h_log_ne_zero_hyp
    obtain ⟨m, j, k, hm, hint, h_step_hyp_38534⟩ := witt_subspace_exists_of_matrix_prime_lem hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (h_eq_hyp_2194 j k)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (h_step_hyp_49562 l).2.2 c (i.N.factorization l - 1) _ (nat_deg_le_of_finrank_lem_2 h_step_hyp_39566 h_dvd_hyp_138 IsPolyCoeffNatDegLePred6 hz) hint h_step_hyp_38534
    rw [map_mul, padic_norm_prime_ne_zero_lem v hm, one_mul, Nat.sub_add_cancel hA] at core_arithmetic_eq_lem_15176
    have hpd := s.pd v.toVal (by have := padic_norm_prime_ne_zero_lem v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := witt_subspace_eq_of_prime_lem_66 v hq.ne'
    have diff_det_eq_of_matrix_lem_6 : (matrix_linear_mem_lem_2370 D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have h_lt_hyp_1986 : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have matrix_linear_eq_lem_9940 : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have h_eq_hyp_6070 : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ h_lt_hyp_1986 (not_lt.1 hh) _
      rw [matrix_linear_eq_lem_9940] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 polynomial_rings_mem_of_mvpoly_poly_lem_170
      linarith
    have hP := hC D.L D'.L ℂ (core_arithmetic_le_lem i.𝔱) (core_arithmetic_le_lem i.val_fld_846) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ h_step_hyp_19450 h_step_hyp_51410 h_exp_le_hyp_42 j k h_eq_hyp_6070
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have norm_le_lem_480 : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have matrix_linear_eq_lem_662 : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) h_lt_hyp_1986) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have core_arithmetic_eq_lem_23628 : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [matrix_linear_eq_lem_662, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_15176 norm_le_lem_480
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [matrix_linear_eq_lem_9940, one_mul]
      exact le_of_mul_le_mul_right core_arithmetic_eq_lem_23628 hpos
    obtain ⟨c1, matrix_linear_eq_lem_12938, a0, abelian_heights_le_lem_112, matrixLinearDef_800⟩ := witt_subspace_le_lem_622 l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨diff_det_eq_of_matrix_lem_6, htp, ⟨hcop, a0, ?_, hr0, c1, matrix_linear_eq_lem_12938, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (abelian_heights_le_lem_112.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : CoreArithmeticInjNs2 → IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine prod_le_lem_136 val_fld_4070 hq.ne' ContainsSpecialLinear a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have val_fld_1682 : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, val_fld_4070⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨val_fld_1682, not_le.1 hh⟩)
  rcases ContainsSpecialLinear.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at supp_coeff_le_of_mvpoly_poly_lem_80
    exact supp_coeff_le_of_mvpoly_poly_lem_80.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, h_step_hyp_29824⟩ := card_prod_exists_lem_6 ContainsSpecialLinear ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have diff_det_eq_of_matrix_lem_6 := (hs l₀ hl₀).1
  have hsub : ContainsSpecialLinear.image ty ⊆ ContainsSpecialLinear.image h ×ˢ (ContainsSpecialLinear.image x ×ˢ (ContainsSpecialLinear.image E ×ˢ (ContainsSpecialLinear.image F ×ˢ
      (ContainsSpecialLinear.image hw ×ˢ ContainsSpecialLinear.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have h_eq_hyp_198 : (ContainsSpecialLinear.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image h)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.sum_prop_of_coeff_lem.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_ne_zero_hyp_1302 : (ContainsSpecialLinear.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image x)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨witt_subspace_prop_lem_900 c2 (hs l hl).2.1.ty.sum_prop_of_coeff_lem.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_step_hyp_10708 : (ContainsSpecialLinear.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(ContainsSpecialLinear.image hw)) diff_det_eq_of_matrix_lem_6 (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.norm_le_of_matrix_abs_lem_2 _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_le_hyp_14146 : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using witt_subspace_le_of_submodule_lem_10 s.R)
  have hFE : (ContainsSpecialLinear.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_hyp_14146
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have h_mem_hyp_2840 : (ContainsSpecialLinear.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans h_le_hyp_14146
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (ContainsSpecialLinear.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul h_eq_hyp_198 (Nat.mul_le_mul h_ne_zero_hyp_1302 (Nat.mul_le_mul hFE (Nat.mul_le_mul h_mem_hyp_2840
      (Nat.mul_le_mul h_step_hyp_10708 (card_le_lem_644 _)))))
  have hmem : ∀ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l ∈ ContainsSpecialLinear ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at polynomial_rings_mem_of_mvpoly_poly_lem_170
    exact ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170.1, polynomial_rings_mem_of_mvpoly_poly_lem_170.2.2.2.2.1⟩
  let τ : CoreArithmeticNs1994 s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, ContainsSpecialLinear.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨h_log_le_hyp_1098, hh, h_weighted_homog_hyp_4⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, val_fld_5902⟩, -⟩ := hs l h_log_le_hyp_1098
      refine ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, ?_⟩
      rw [← hh, ← h_weighted_homog_hyp_4]
      exact val_fld_5902⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ ContainsSpecialLinear, l.1 ^ a l) ^ (8 * c ^ 2) := supp_coeff_le_of_mvpoly_poly_lem_80
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ ContainsSpecialLinear.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact h_step_hyp_29824.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))
end PureShimura.CoreArithmeticNs2568
