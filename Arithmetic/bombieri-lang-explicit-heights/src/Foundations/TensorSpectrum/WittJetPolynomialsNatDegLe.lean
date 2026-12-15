module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq
public import Foundations.WittJets.WittJetPolynomialsZmod270
public import Foundations.TensorSpectrum.WittJetPolynomialsCoeffEqNat
public import Foundations.TensorSpectrum.WittJetPolynomialsSumLe1216

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialRingsNs1714

theorem nat_deg_le_of_mvpoly_poly_lem_40 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (mvpolyPolyDef_720 y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeff_eq_zero_of_mvpoly_poly_lem_40, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem mvpoly_poly_eq_lem_1254 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : CoreArithmeticNs1322 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    mvpolyPolyDef_720 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((mvpolyPolyDef_720 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have h_step_hyp_18182 : y ∉ {v | rk v < l} := by simp [hy]
  have h_step_hyp_34098 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((mvpolyPolyDef_720 y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (mvpolyPolyDef_720 y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [h_step_hyp_34098, mvpoly_poly_coeff_eq_zero_lem_48]
    · intro u
      by_cases huy : (u : σ) = y
      · have h_step_hyp_46440 : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, h_step_hyp_46440, mvpoly_poly_ne_lem_16, poly_eq_of_mvpoly_lem_132    h_step_hyp_18182 hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have h_step_hyp_13324 : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (core_arithmetic_eq_lem_15176 : rk v < rk (u : σ)) => (lt_trans core_arithmetic_eq_lem_15176 hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [mvpoly_poly_eq_lem_1080 huy, poly_eq_of_mvpoly_lem_132 h_step_hyp_18182 h_step_hyp_13324]
  have := congrArg (fun f => f P') this
  simpa using this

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
  have h_supp_mem_hyp_62 : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        PolynomialRingsNs1934 w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, CoreArithmeticNs1322 rk τ → PolynomialRingsNs1090 w s (τ P) → PolynomialRingsNs1090 w s (τ Q) → PolynomialRingsNs1090 w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply h_supp_mem_hyp_62
    refine supported_mono ?_ hPl
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (PolynomialRingsNs1714.mvpolyPolyDef_720 y P).natDegree = 0
  · apply h_supp_mem_hyp_62
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_40 u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_42 (y := y) hPN
  have h_step_hyp_3190 := PolynomialRingsNs1714.nat_deg_le_of_mvpoly_poly_lem_42 (y := y) h_le_hyp_4876
  set F := PolynomialRingsNs1714.mvpolyPolyDef_720 y P with hF
  set G := PolynomialRingsNs1714.mvpolyPolyDef_720 y Q with hG
  have hsum := PolynomialRingsNs1714.sum_le_lem_1216 (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (PolynomialRingsNs1714.zmodDef_270 (k := k) y P) (PolynomialRingsNs1714.zmodDef_270 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (PolynomialRingsNs1714.zmodDef_270 y).symm h1)
        (by simpa using map_dvd (PolynomialRingsNs1714.zmodDef_270 y).symm h2)
      simpa using hu.map (PolynomialRingsNs1714.zmodDef_270 y)
    have hP' : PolynomialRingsNs1714.zmodDef_270 (k := k) y P ≠ 0 :=
      fun h => hP ((PolynomialRingsNs1714.zmodDef_270 y).injective (h.trans (map_zero _).symm))
    have coeff_ne_zero_of_val_lem := PolynomialRingsNs1714.polynomial_rings_ne_zero_of_prime_lem_8 hP' hrel
    have h_step_hyp_58844 : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (PolynomialRingsNs1714.zmodDef_270 y P) (PolynomialRingsNs1714.zmodDef_270 y Q)) := by
      rw [hF, hG, PolynomialRingsNs1714.nat_deg_eq_of_mvpoly_poly_lem, PolynomialRingsNs1714.nat_deg_eq_of_mvpoly_poly_lem, PolynomialRingsNs1714.polynomial_rings_ne_of_mvpoly_poly_lem, PolynomialRingsNs1714.polynomial_rings_ne_of_mvpoly_poly_lem,
        Polynomial.resultant_map_map]
      rfl
    rw [h_step_hyp_58844]
    intro h0
    apply coeff_ne_zero_of_val_lem
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact PolynomialRingsNs1714.combinatorics_graph_mem_of_poly_coeff_lem_2 (supported k {v | rk v < l}).toSubring
      (fun i => PolynomialRingsNs1714.supp_coeff_lt_of_mvpoly_poly_lem_2 hrk hy hPl i) (fun i => PolynomialRingsNs1714.supp_coeff_lt_of_mvpoly_poly_lem_2 hrk hy hQl i) _ _
  ·
    exact PolynomialRingsNs1714.polynomial_rings_prop_of_mvpoly_poly_lem_508 (fun i => (PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_44 hPN i).mono (Nat.sub_le _ _))
      (fun i => (PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_44 h_le_hyp_4876 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ h_step_hyp_31498 h_mem_hyp_4282
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (PolynomialRingsNs1714.mvpolyPolyDef_720 y (τ P)) (PolynomialRingsNs1714.mvpolyPolyDef_720 y (τ Q)) F.natDegree G.natDegree := by
      rw [PolynomialRingsNs1714.mvpoly_poly_eq_lem_1254 hrk hy hτ hPl, PolynomialRingsNs1714.mvpoly_poly_eq_lem_1254 hrk hy hτ hQl, PolynomialRingsNs1714.polynomial_rings_eq_of_nat_deg_lem_10 _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact PolynomialRingsNs1714.sum_mem_of_mvpoly_poly_lem_100 (fun i => PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_28 h_step_hyp_31498 i) (fun i => PolynomialRingsNs1714.coeff_prop_of_mvpoly_poly_lem_28 h_mem_hyp_4282 i) _ _

end WittJetPolynomials
