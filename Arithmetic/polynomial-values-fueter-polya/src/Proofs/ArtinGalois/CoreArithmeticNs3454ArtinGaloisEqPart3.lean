module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.SchemesCurves.CoreArithmeticNs3454SchemesCurves494

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
namespace ArtinGaloisNs2198

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_7626 {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    Algebra.trdeg k K = 1 := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set K)
  rw [Cardinal.mk_singleton] at hle
  have : Algebra.Transcendental k K := ⟨⟨t, ht⟩⟩
  exact le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr this))

theorem artin_galois_eq_lem_7846 [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    KaehlerDifferential.D k K t ≠ 0 ∧ ∀ w : Ω[K⁄k], ∃ a : K, w = a • KaehlerDifferential.D k K t := by
  obtain ⟨b, hb⟩ := SchemesCurvesNs378.sum_exists_lem (artin_galois_eq_lem_7626 ht) t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

theorem artin_galois_eq_lem_3784 [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] {w : K}
    (hw : KaehlerDifferential.D k K w ≠ 0) (u : K) :
    KaehlerDifferential.D k K u = mvpolyPolyDerivDef_20 k K w u • KaehlerDifferential.D k K w := by
  obtain ⟨-, hrep⟩ := artin_galois_eq_lem_7846 ht
  obtain ⟨a, ha⟩ := hrep (KaehlerDifferential.D k K u)
  obtain ⟨c, hc⟩ := hrep (KaehlerDifferential.D k K w)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw (by rw [hc, zero_smul])
  have hex : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K w :=
    ⟨a / c, by rw [ha, hc, smul_smul, div_mul_cancel₀ a hc0]⟩
  rw [mvpolyPolyDerivDef_20, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

variable {t : K} {P : k[X]} {O : ValuationSubring K}

theorem val_eq_lem_416 {x : K} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff x).mpr h1) ?_
  have h := O.valuation.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, map_one] at h
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).mpr h2) _
    _ = O.valuation x := mul_one _

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (hk : IsArtinGaloisMemPred28 k K O) (ht : t ∈ O) (f : k[X]) : aeval t f ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_286 {f : k[X]} (hO : IsPolynomialRingsEqPred4 k K t P O) (hc : IsCoprime P f) :
    O.valuation (aeval t f) = 1 := by
  obtain ⟨hk, ht, hq⟩ := hO
  obtain ⟨A, B, hAB⟩ := hc
  have hm : ∀ g : k[X], O.valuation (aeval t g) ≤ 1 := fun g =>
    (O.valuation_le_one_iff _).mpr (artin_galois_mem_of_mvpoly_poly_lem_90 hk ht g)
  refine le_antisymm (hm f) (not_lt.mp fun hf => ?_)
  have h1 : aeval t A * aeval t P + aeval t B * aeval t f = 1 := by
    simpa using congrArg (aeval t) hAB
  have hA : O.valuation (aeval t A * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm A) _) (by rwa [one_mul])
  have hB : O.valuation (aeval t B * aeval t f) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm B) _) (by rwa [one_mul])
  have h := O.valuation.map_add_lt hA hB
  rw [h1, map_one] at h
  exact lt_irrefl _ h

theorem val_eq_of_irred_lem (hO : IsPolynomialRingsEqPred4 k K t P O) (hP : Irreducible P) {f : k[X]}
    (hf : f ≠ 0) : ∃ a : ℕ, O.valuation (aeval t f) = O.valuation (aeval t P) ^ a := by
  obtain ⟨a, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf hP
  refine ⟨a, ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow,
    polynomial_rings_prop_of_mvpoly_poly_lem_286 hO ((hP.coprime_iff_not_dvd).mpr hg), mul_one]

theorem val_le_of_irred_lem_2 (hO : IsPolynomialRingsEqPred4 k K t P O) (hP : Irreducible P) (polynomial_rings_eq_lem_1442 : aeval t P ≠ 0) {c : K}
    (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) : 1 ≤ O.valuation c ∨ O.valuation c ≤ O.valuation (aeval t P) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).mp hc
  have hs : aeval t s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval t r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  obtain ⟨a, ha⟩ := val_eq_of_irred_lem hO hP (f := r) (by rintro rfl; simp at hr)
  obtain ⟨b, hb⟩ := val_eq_of_irred_lem hO hP (f := s) (by rintro rfl; simp at hs)
  have hx1 : O.valuation (aeval t P) ≤ 1 := hO.2.2.le
  have hx0 : O.valuation (aeval t P) ≠ 0 := (Valuation.ne_zero_iff _).mpr polynomial_rings_eq_lem_1442
  rw [map_div₀, ha, hb]
  rcases le_or_gt a b with hab | hab
  · left
    rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hx0)), one_mul]
    exact pow_le_pow_right_of_le_one' hx1 hab
  · right
    obtain ⟨n, hn⟩ : ∃ n, a - b = n + 1 := ⟨a - b - 1, by omega⟩
    rw [div_eq_mul_inv, ← pow_sub₀ _ hx0 hab.le, hn, pow_succ]
    exact (mul_le_mul_left (pow_le_one' hx1 n) _).trans (one_mul _).le

theorem artin_galois_eq_of_lin_indep_irred_lem (hO : IsPolynomialRingsEqPred4 k K t P O) (hP : Irreducible P) (polynomial_rings_eq_lem_1442 : aeval t P ≠ 0)
    {π : K} (hπ : IsValIffPred K O π) (h : ∀ n : ℕ, O.valuation (aeval t P) ≤ O.valuation π ^ n) :
    LinearIndependent k⟮t⟯ fun n : ℕ => π ^ n := by
  classical
  obtain ⟨val_fld_6744, nat_deg_lt_fld_2, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π val_fld_6744).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have prop_fld_54 : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr nat_deg_lt_fld_2
  have coeff_ne_zero_of_val_lem : ∀ (c d : k⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_det_mem_hyp : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_ne_zero_hyp_1252 : ((c / d : k⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i prop_fld_54) heq, mul_comm]
    have zmodDef_48 : O.valuation ((c / d : k⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_det_mem_hyp) hcd
    rcases val_le_of_irred_lem_2 hO hP polynomial_rings_eq_lem_1442 (SetLike.coe_mem _) h_ne_zero_hyp_1252 with h1 | h1
    · rw [zmodDef_48] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [zmodDef_48] at h1
      have h2 := h1.trans (h (m + 2))
      rw [pow_succ] at h2
      have h3 := mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr (pow_ne_zero (m + 1) prop_fld_54))
      rw [mul_one] at h3
      exact absurd h2 (not_le.mpr h3)
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hsum' : ∑ n ∈ s, (g n : K) * π ^ n = 0 := by
    simpa [Algebra.smul_def] using hsum
  rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0) (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
  obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
    (fun n => O.valuation ((g n : K) * π ^ n)) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have h_ne_zero_hyp_298 : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
    obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
    have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hnj : n ≠ j := by simpa using hnj
    refine lt_of_le_of_ne (hmax n hn) ?_
    rcases lt_or_gt_of_ne hnj with hl | hl
    · exact coeff_ne_zero_of_val_lem _ _ _ _ hgn h_ne_zero_hyp_298 hl
    · exact (coeff_ne_zero_of_val_lem _ _ _ _ h_ne_zero_hyp_298 hgn hl).symm
  rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
  exact mul_ne_zero (by exact_mod_cast h_ne_zero_hyp_298) (pow_ne_zero j nat_deg_lt_fld_2) heq

theorem val_le_of_irred_lem [FiniteDimensional k⟮t⟯ K] (hO : IsPolynomialRingsEqPred4 k K t P O) (hP : Irreducible P)
    (polynomial_rings_eq_lem_1442 : aeval t P ≠ 0) {π : K} (hπ : IsValIffPred K O π) :
    ∃ n : ℕ, ¬ O.valuation (aeval t P) ≤ O.valuation π ^ n := by
  by_contra! h
  have : Finite ℕ := (artin_galois_eq_of_lin_indep_irred_lem hO hP polynomial_rings_eq_lem_1442 hπ h).finite
  exact _root_.not_finite ℕ

theorem deg_lt_of_det_lem [FiniteDimensional k⟮t⟯ K] (hO : IsPolynomialRingsEqPred4 k K t P O) (hP : Irreducible P)
    (polynomial_rings_eq_lem_1442 : aeval t P ≠ 0) {π : K} (hπ : IsValIffPred K O π) :
    ∃ (m : ℕ) (w : K), w ∈ O ∧ O.valuation w = 1 ∧ aeval t P = π ^ (m + 1) * w := by
  classical
  have supp_coeff_le_of_mvpoly_poly_lem_80 := val_le_of_irred_lem hO hP polynomial_rings_eq_lem_1442 hπ
  obtain ⟨val_fld_6744, nat_deg_lt_fld_2, hiff⟩ := hπ
  obtain ⟨hk, ht, polynomial_rings_eq_lem_774⟩ := hO
  have hle : ∀ x ∈ O, O.valuation x < 1 → O.valuation x ≤ O.valuation π := fun x hx hx1 => by
    obtain ⟨y, hy, rfl⟩ := (hiff x hx).mp hx1
    rw [map_mul]
    exact (mul_le_mul_right ((O.valuation_le_one_iff y).mpr hy) _).trans (mul_one _).le
  have h_eq_hyp_190 := hle _ (artin_galois_mem_of_mvpoly_poly_lem_90 hk ht P) polynomial_rings_eq_lem_774
  have hn := Nat.find_spec supp_coeff_le_of_mvpoly_poly_lem_80
  have h0 : Nat.find supp_coeff_le_of_mvpoly_poly_lem_80 ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact polynomial_rings_eq_lem_774.le)
  have h1 : Nat.find supp_coeff_le_of_mvpoly_poly_lem_80 ≠ 1 := fun h => hn (by rw [h, pow_one]; exact h_eq_hyp_190)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find supp_coeff_le_of_mvpoly_poly_lem_80 = m + 2 := ⟨Nat.find supp_coeff_le_of_mvpoly_poly_lem_80 - 2, by omega⟩
  rw [hm] at hn
  have artin_galois_exists_of_submodule_matrix_lem : O.valuation (aeval t P) ≤ O.valuation π ^ (m + 1) :=
    not_not.mp (Nat.find_min supp_coeff_le_of_mvpoly_poly_lem_80 (by omega : m + 1 < Nat.find supp_coeff_le_of_mvpoly_poly_lem_80))
  have h_mem_hyp_1878 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ nat_deg_lt_fld_2
  have hq : aeval t P = π ^ (m + 1) * (aeval t P / π ^ (m + 1)) := by field_simp
  set w := aeval t P / π ^ (m + 1)
  have prop_fld_54 : O.valuation π ^ (m + 1) ≠ 0 := by rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr h_mem_hyp_1878
  have hw1 : O.valuation w ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr prop_fld_54)).mpr artin_galois_exists_of_submodule_matrix_lem
  have h_ideal_mem_hyp_32 : w ∈ O := (O.valuation_le_one_iff w).mp hw1
  refine ⟨m, w, h_ideal_mem_hyp_32, le_antisymm hw1 (not_lt.mp fun hlt => hn ?_), hq⟩
  rw [hq, map_mul, map_pow, pow_succ]
  exact mul_le_mul_right (hle w h_ideal_mem_hyp_32 hlt) _

end ArtinGaloisNs2198

open Polynomial ArtinGaloisNs2198 in
theorem artin_galois_eq_lem_3524 : ArtinGaloisNs2198 := by
  intro hD k K _ _ _ _ t P O π ht hfin hP hO hπ
  set s := mvpolyPolyDerivDef_20 k K t π
  by_cases hs : s = 0
  · simp [hs]
  have polynomial_rings_eq_lem_1442 : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  obtain ⟨h_step_hyp_24056, -⟩ := artin_galois_eq_lem_7846 (K := K) ht
  have h_dvd_hyp_146 : KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t :=
    artin_galois_eq_lem_3784 ht h_step_hyp_24056 π
  have h_eq_hyp_3704 : KaehlerDifferential.D k K π ≠ 0 := by
    rw [h_dvd_hyp_146]
    exact smul_ne_zero hs h_step_hyp_24056
  obtain ⟨m, w, h_ideal_mem_hyp_32, hw1, hqw⟩ := deg_lt_of_det_lem hO hP polynomial_rings_eq_lem_1442 hπ
  obtain ⟨val_fld_6744, nat_deg_lt_fld_2, hiff⟩ := hπ
  have h_step_hyp_58820 : mvpolyPolyDerivDef_20 k K π w ∈ O := hD k K t ht hfin O π hO.1 ⟨val_fld_6744, nat_deg_lt_fld_2, hiff⟩ w h_ideal_mem_hyp_32
  set d := mvpolyPolyDerivDef_20 k K π w
  have h_deg_hyp_22 : KaehlerDifferential.D k K w = d • KaehlerDifferential.D k K π :=
    artin_galois_eq_lem_3784 ht h_eq_hyp_3704 w
  have key : aeval t (derivative P) = π ^ m * (((m + 1 : ℕ) : K) * w + π * d) * s := by
    apply smul_left_injective K h_step_hyp_24056
    simp only
    rw [← Derivation.map_aeval, hqw, Derivation.leibniz, Derivation.leibniz_pow, h_deg_hyp_22, h_dvd_hyp_146, Nat.add_sub_cancel]
    module
  have h_val_ne_zero_hyp_6 : O.valuation π < 1 := (hiff π val_fld_6744).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have h_step_hyp_51144 : ((m + 1 : ℕ) : K) = algebraMap k K ((m + 1 : ℕ) : k) := (map_natCast _ _).symm
  have hc0 : ((m + 1 : ℕ) : K) ≠ 0 := by
    rw [h_step_hyp_51144]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hc1 : O.valuation ((m + 1 : ℕ) : K) = 1 := by
    refine val_eq_lem_416 hc0 (by rw [h_step_hyp_51144]; exact hO.1 _) ?_
    rw [h_step_hyp_51144, ← map_inv₀]
    exact hO.1 _
  have hU : O.valuation (((m + 1 : ℕ) : K) * w + π * d) = 1 := by
    have hlt : O.valuation (π * d) < O.valuation (((m + 1 : ℕ) : K) * w) := by
      rw [map_mul, map_mul, hc1, hw1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right ((O.valuation_le_one_iff d).mpr h_step_hyp_58820) _)
        (by rwa [mul_one])
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hc1, hw1, one_mul]
  have hP' : O.valuation (aeval t (derivative P)) = 1 := polynomial_rings_prop_of_mvpoly_poly_lem_286 hO hP.separable
  have hX : s * aeval t P / π * (((m + 1 : ℕ) : K) * w + π * d) = aeval t (derivative P) * w := by
    rw [key, hqw]
    field_simp
    ring
  have h_step_hyp_14060 : O.valuation (s * aeval t P / π) = 1 := by
    have h := congrArg O.valuation hX
    rwa [map_mul, map_mul, hU, hP', hw1, mul_one, mul_one] at h
  refine ⟨(O.valuation_le_one_iff _).mp h_step_hyp_14060.le, ?_⟩
  rw [← inv_div]
  exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_step_hyp_14060, inv_one])

end Arithmetic2.CoreArithmeticNs3454
