module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEqPart3
public import Foundations.WittJets.WittJetPolynomialsZmod270Part2
public import Foundations.TensorSpectrum.WittJetPolynomialsCoeffEqNatPart2
public import Foundations.TensorSpectrum.WittJetPolynomialsSumLe1216Part2

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialRingsNs1714

theorem nat_deg_le_of_mvpoly_poly_lem_40 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (mvpolyPolyDef_720 y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := coeff_eq_zero_of_mvpoly_poly_lem_40 y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem mvpoly_poly_eq_lem_1254 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : CoreArithmeticNs1322 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    mvpolyPolyDef_720 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((mvpolyPolyDef_720 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have artin_galois_eq_lem_3756 : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [mvpoly_poly_ne_lem_16, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, mvpoly_poly_ne_lem_16, poly_eq_of_mvpoly_lem_132 artin_galois_eq_lem_3756 hr]
    · have h_step_hyp_914 : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp core_arithmetic_eq_lem_15176) fun h => hvy (hrk (h.trans hy.symm))
      have h_step_hyp_32584 : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr h_step_hyp_914
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans h_step_hyp_914) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [poly_eq_of_mvpoly_lem_132 artin_galois_eq_lem_3756 h_step_hyp_32584, mvpoly_poly_eq_lem_1080 hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, mvpoly_poly_coeff_eq_zero_lem_48]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end PolynomialRingsNs1714

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : PolynomialRingsNs1934 w N P) (h_le_hyp_4876 : PolynomialRingsNs1934 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ PolynomialRingsNs1934 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, CoreArithmeticNs1322 rk τ → PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w s (τ Q) → PolynomialRingsNs1090 w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (core_arithmetic_eq_lem_15176 : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp core_arithmetic_eq_lem_15176) (h v) : rk v < l)) hPl)
  have hm : 0 < (PolynomialRingsNs1714.mvpolyPolyDef_720 y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 core_arithmetic_eq_lem_15176
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl core_arithmetic_eq_lem_15176)) fun h_step_hyp_914 => ?_
    have h1 := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_40 y ha
    rw [h0, ← hrk (h_step_hyp_914.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (PolynomialRingsNs1714.mvpolyPolyDef_720 y P) (PolynomialRingsNs1714.mvpolyPolyDef_720 y Q) ≠ 0 := by
    have e : Polynomial.resultant (PolynomialRingsNs1714.mvpolyPolyDef_720 y P) (PolynomialRingsNs1714.mvpolyPolyDef_720 y Q) =
        rename Subtype.val (Polynomial.resultant (PolynomialRingsNs1714.zmodDef_270 (k := k) y P) (PolynomialRingsNs1714.zmodDef_270 y Q)) := by
      simp only [PolynomialRingsNs1714.nat_deg_eq_of_mvpoly_poly_lem]
      rw [PolynomialRingsNs1714.polynomial_rings_ne_of_mvpoly_poly_lem y P, PolynomialRingsNs1714.polynomial_rings_ne_of_mvpoly_poly_lem y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (PolynomialRingsNs1714.zmodDef_270 (k := k) y P) (PolynomialRingsNs1714.zmodDef_270 y Q) := fun d hdP h_step_hyp_3190 => by
      have h1 := map_dvd (PolynomialRingsNs1714.zmodDef_270 (k := k) y).symm hdP
      have h2 := map_dvd (PolynomialRingsNs1714.zmodDef_270 (k := k) y).symm h_step_hyp_3190
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (PolynomialRingsNs1714.zmodDef_270 (k := k) y)
    have hf : PolynomialRingsNs1714.zmodDef_270 (k := k) y P ≠ 0 := fun h => hP ((PolynomialRingsNs1714.zmodDef_270 y).injective (by simp [h]))
    rw [e]
    exact fun h => PolynomialRingsNs1714.polynomial_rings_ne_zero_of_prime_lem_8 hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_lt_hyp_1472 : ((PolynomialRingsNs1714.mvpolyPolyDef_720 y P).natDegree + (PolynomialRingsNs1714.mvpolyPolyDef_720 y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_42 (y := y) hPN
    have h2 := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_42 (y := y) h_le_hyp_4876
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := PolynomialRingsNs1714.sum_le_lem_1216 (by omega) (hw y) hs hM h_lt_hyp_1472
  refine ⟨_, _, _, hR, PolynomialRingsNs1714.combinatorics_graph_mem_of_poly_coeff_lem_2 (supported k {v | rk v < l}).toSubring
    (PolynomialRingsNs1714.supp_coeff_lt_of_mvpoly_poly_lem_2 hrk hy hPl) (PolynomialRingsNs1714.supp_coeff_lt_of_mvpoly_poly_lem_2 hrk hy hQl) _ _,
    PolynomialRingsNs1714.polynomial_rings_prop_of_mvpoly_poly_lem_508 (fun i => (PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_44 hPN i).mono (Nat.sub_le _ _))
      (fun i => (PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_44 h_le_hyp_4876 i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ h_step_hyp_31498 h_mem_hyp_4282
  have e : τ (Polynomial.resultant (PolynomialRingsNs1714.mvpolyPolyDef_720 y P) (PolynomialRingsNs1714.mvpolyPolyDef_720 y Q)) = Polynomial.resultant
      (PolynomialRingsNs1714.mvpolyPolyDef_720 y (τ P)) (PolynomialRingsNs1714.mvpolyPolyDef_720 y (τ Q)) (PolynomialRingsNs1714.mvpolyPolyDef_720 y P).natDegree (PolynomialRingsNs1714.mvpolyPolyDef_720 y Q).natDegree := by
    rw [PolynomialRingsNs1714.mvpoly_poly_eq_lem_1254 hrk hy hτ hPl, PolynomialRingsNs1714.mvpoly_poly_eq_lem_1254 hrk hy hτ hQl,
      PolynomialRingsNs1714.polynomial_rings_eq_of_nat_deg_lem_10 _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact PolynomialRingsNs1714.sum_mem_of_mvpoly_poly_lem_100 (fun i => PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_28 h_step_hyp_31498 i) (fun i => PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_28 h_mem_hyp_4282 i) _ _
end WittJetPolynomials
