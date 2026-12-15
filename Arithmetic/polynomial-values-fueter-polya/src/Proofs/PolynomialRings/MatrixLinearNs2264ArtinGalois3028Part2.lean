module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12 Function
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (WittSubspaceNs188)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ g)

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (1 : K) := by
  classical
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Option τ → ℤ)) h
    simp at this
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; exact hg
    · simp
  · have hsub : (MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single none 1, 0} := by
      intro a ha
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
        MvPolynomial.coeff_one] at ha
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      split_ifs at ha with h1 h2 <;> simp_all [eq_comm]
    calc _ ≤ ∑ a ∈ ({Finsupp.single none 1, 0} : Finset _),
          ((MvPolynomial.X (none : Option τ) - 1 : MvPolynomial (Option τ) ℤ).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.2 one_ne_zero)]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          have coeff_ne_zero_of_val_lem : (0 : Option τ →₀ ℕ) ≠ Finsupp.single none 1 :=
            (Finsupp.single_ne_zero.2 one_ne_zero).symm
          simp [coeff_ne_zero_of_val_lem]
      _ ≤ 2 ^ g := Nat.le_self_pow (by omega) 2

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' := by
  unfold ComplexAnalyticNs64.PolynomialRingsNs10 at h ⊢
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

private theorem abelian_heights_prop_lem_436 {X : ComplexAnalyticNs64} {g g' : ℕ} {J : ℝ} (h : X.IsWittSubspaceLePred144 g J) (hg : g ≤ g')
    (matrix_eq_zero_lem_168 : 0 ≤ J) : X.IsWittSubspaceLePred144 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) matrix_eq_zero_lem_168
  unfold ComplexAnalyticNs64.IsWittSubspaceLePred144 at h ⊢
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

private theorem abelian_heights_le_lem_194 {X : ComplexAnalyticNs64} {g g' : ℕ} {Φ : Finset X.K} (h : X.CombinatoricsGraphNs372 g Φ)
    (hg : g ≤ g') : X.CombinatoricsGraphNs372 g' Φ := by
  unfold ComplexAnalyticNs64.CombinatoricsGraphNs372 FewOptimal at h ⊢
  exact ⟨⟨h.1.1.trans hg, fun x hx => artin_galois_prop_lem_3028 (h.1.2 x hx) hg⟩, h.2⟩

private theorem combinatorics_graph_prop_lem_842 {X : ComplexAnalyticNs64} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.MatrixLinearNs220 g v) (hg : g ≤ g') : X.MatrixLinearNs220 g' v := by
  unfold ComplexAnalyticNs64.MatrixLinearNs220 at h ⊢
  exact ⟨h.1, h.2.1, fun a i => artin_galois_prop_lem_3028 (h.2.2 a i) hg⟩

private theorem polynomial_rings_eq_lem_764 (X : ComplexAnalyticNs64) {g : ℕ} (hg : 1 ≤ g) : X.MatrixLinearNs220 g X.D := by
  unfold ComplexAnalyticNs64.MatrixLinearNs220
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg Derivation.coeFnAddMonoidHom hc) (X.T j)
    rw [map_sum, Finset.sum_apply] at h
    simpa [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, X.dual] using h
  · rw [X.dual]
    split_ifs
    · exact polynomial_rings_prop_lem_778 _ hg
    · exact matrix_linear_le_lem_1434 _ hg

private theorem prime_supp_sum_mem_lem (a : ℝ) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    (support fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0).Finite ∧
      (∑ᶠ w : Option Nat.Primes, w.elim a fun q => if q ∈ S then f q else 0) =
        a + ∑ q ∈ S, f q := by
  have hsub :
      support (fun w : Option Nat.Primes => w.elim a fun q => if q ∈ S then f q else 0) ⊆
      ↑(insert none (S.map Function.Embedding.some)) := by
    rintro (_ | q) hw
    · simp
    · by_cases hq : q ∈ S
      · simp [hq]
      · simp [hq] at hw
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun q hq => by simp [hq]

private theorem sum_le_of_prime_supp_lem {A B c g e p : Option Nat.Primes → ℝ}
    (h : ∀ w, A w + c w ≤ B w + g w + e w + p w) (hA : (support A).Finite)
    (hB : (support B).Finite) (hc : (support c).Finite) (hg : (support g).Finite)
    (he : (support e).Finite) (hp : (support p).Finite) :
    ∑ᶠ w, A w + ∑ᶠ w, c w ≤
      ∑ᶠ w, B w + ∑ᶠ w, g w + ∑ᶠ w, e w + ∑ᶠ w, p w := by
  have h_step_hyp_34548 : (support fun w => A w + c w).Finite := (hA.union hc).subset (support_add _ _)
  have hBg : (support fun w => B w + g w).Finite := (hB.union hg).subset (support_add _ _)
  have h_supp_eq_hyp_38 : (support fun w => B w + g w + e w).Finite := (hBg.union he).subset (support_add _ _)
  have h_supp_eq_hyp_54 : (support fun w => B w + g w + e w + p w).Finite :=
    (h_supp_eq_hyp_38.union hp).subset (support_add _ _)
  rw [← finsum_add_distrib hA hc, ← finsum_add_distrib hB hg, ← finsum_add_distrib hBg he,
    ← finsum_add_distrib h_supp_eq_hyp_38 hp]
  exact finsum_le_finsum h_step_hyp_34548 h_supp_eq_hyp_54 h

theorem polynomial_rings_eq_lem_4684 : AbelianHeightsNs288 := by
  intro polynomial_rings_le_lem_592 place G G' hL val volume core_arithmetic_eq_lem_14346 gate quot X E Φ r g v J h_eq_hyp_3882 hΦ core_arithmetic_eq_lem_15176
    ⟨b, t, h_step_hyp_47926, ht, primeSpectrumIdealPrimeDef, hvt⟩
  have hG := hL.1
  have matrix_eq_zero_lem_168 : ((G^[99] g : ℕ) : ℝ) ≤ J := by
    obtain ⟨g', hg', h_le_hyp_3290, -⟩ := h_eq_hyp_3882.2.2
    exact le_trans (by exact_mod_cast (hG.core_arithmetic_le_lem_2330 le_rfl hg').trans (hL.2 g')) h_le_hyp_3290.1
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) matrix_eq_zero_lem_168
  have h_sum_hyp_116 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have h_eq_hyp_6772 : G g ≤ G (G g) := (hG.core_arithmetic_le_lem_36 _).le
  have h_step_hyp_17304 : X.IsMatrixLinearPropPred40 G (G (G g)) J :=
    polynomial_rings_le_lem_592 G G' X g (G (G g)) 2 J hG (h_sum_hyp_116.trans h_eq_hyp_6772) le_rfl
      (fun b _ => (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (hL.2 b)) h_eq_hyp_3882
  have h_eq_hyp_1118 := (val X (G (G g)) J).1 h_step_hyp_17304
  have h_step_hyp_60960 : X.SchemesCurvesNs180 (G g) (G (G g)) J := by
    unfold ComplexAnalyticNs64.SchemesCurvesNs180 at h_eq_hyp_1118 ⊢
    exact ⟨polynomial_rings_le_lem_1326 h_eq_hyp_3882.1 h_sum_hyp_116, abelian_heights_prop_lem_436 h_eq_hyp_3882.2.1 h_sum_hyp_116 h_lt_hyp_1466, h_eq_hyp_1118.2.2.1, h_eq_hyp_1118.2.2.2⟩
  have h_le_hyp_9454 : 1 ≤ G g := le_trans (by omega) (hG.witt_subspace_le_lem_236 g)
  obtain ⟨D, h_step_hyp_15350, h_step_hyp_45240⟩ := (core_arithmetic_eq_lem_14346 X g h_eq_hyp_3882.1).2 b t primeSpectrumIdealPrimeDef ht
  obtain ⟨Δ, hΔ, hloc⟩ := quot X E Φ b r (G g) t D v J h_step_hyp_60960 (abelian_heights_le_lem_194 hΦ h_sum_hyp_116) h_step_hyp_47926 ht
    (fun k => artin_galois_prop_lem_3028 (primeSpectrumIdealPrimeDef k) h_sum_hyp_116) h_step_hyp_15350 h_step_hyp_45240 (combinatorics_graph_prop_lem_842 core_arithmetic_eq_lem_15176 h_sum_hyp_116) hvt
  choose τ h_le_hyp_8702 hτ h_le_hyp_3706 using hloc
  obtain ⟨h_step_hyp_35148, h_sum_mem_hyp_122⟩ := gate X b (G (G g)) t D J τ h_step_hyp_17304 ht
    (fun k => artin_galois_prop_lem_3028 (primeSpectrumIdealPrimeDef k) (h_sum_hyp_116.trans h_eq_hyp_6772)) h_step_hyp_15350 fun w => ⟨h_le_hyp_8702 w, hτ w⟩
  have h_eq_hyp_5178 := abelian_heights_le_lem_194 hΦ h_sum_hyp_116
  have h_eq_hyp_7680 := volume X E Φ (G g) (Fin X.s) X.D J h_step_hyp_60960 h_eq_hyp_5178 (polynomial_rings_eq_lem_764 X h_le_hyp_9454)
  have h_eq_hyp_4322 := volume X E Φ (G g) (Fin r) v J h_step_hyp_60960 h_eq_hyp_5178 (combinatorics_graph_prop_lem_842 core_arithmetic_eq_lem_15176 h_sum_hyp_116)
  obtain ⟨h_step_hyp_46274, h_step_hyp_43726, -⟩ := place.2.2 Δ hΔ
  obtain ⟨P, hP, hcard⟩ : ∃ P : Finset Nat.Primes,
      (∀ q : Nat.Primes, q ∈ P ↔ (q : ℕ) ≤ G (G g)) ∧ P.card ≤ G (G g) + 1 := by
    refine ⟨(Finset.range (G (G g) + 1)).subtype Nat.Prime, fun q => ?_, ?_⟩
    · exact (Finset.mem_subtype (p := Nat.Prime) (a := q)).trans
        (Finset.mem_range.trans Nat.lt_succ_iff)
    · exact ((Finset.card_subtype Nat.Prime _).trans_le (Finset.card_filter_le _ _)).trans
        (Finset.card_range _).le
  obtain ⟨he, h_step_hyp_36300⟩ := prime_supp_sum_mem_lem (G (G g) : ℝ) P fun _ => (G (G g) : ℝ)
  obtain ⟨hp, h_step_hyp_58342⟩ := prime_supp_sum_mem_lem 0 E fun q => Real.log (q : ℕ)
  have matrix_linear_exists_lem_288 : ∀ w, Real.log (X.IsMatrixDetPrimeMemPred E Φ X.D w) + Real.log (padicNormAbsPrimeDef w Δ) ≤
      Real.log (X.IsMatrixDetPrimeMemPred E Φ v w) + IsLogPrimeExistsPred2 X D (τ w) w +
        (w.elim (G (G g) : ℝ) fun q => if q ∈ P then (G (G g) : ℝ) else 0) +
        (w.elim 0 fun q => if q ∈ E then Real.log (q : ℕ) else 0) := by
    intro w
    have h := h_le_hyp_3706 w
    rcases w with _ | q
    · simp only [Option.elim] at h ⊢
      linarith
    · simp only [Option.elim, hP] at h ⊢
      linarith
  have hsum := sum_le_of_prime_supp_lem matrix_linear_exists_lem_288 h_eq_hyp_7680.2.1 h_eq_hyp_4322.2.1 h_step_hyp_46274 h_step_hyp_35148 he hp
  rw [h_step_hyp_36300, h_step_hyp_58342, h_step_hyp_43726, Finset.sum_const, nsmul_eq_mul] at hsum
  have hN2 : 2 * (g + 1) ≤ G g := by
    have := (Nat.pow_le_pow_right (by omega : 0 < g + 2) (by omega : 2 ≤ g + 2)).trans (hG.2 g)
    nlinarith
  have hM : G (G g) * (G (G g) + 2) * (2 * (g + 1)) ≤ G^[99] g := by
    have a : G (G g) ≤ G^[2] g := le_rfl
    have two : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
    have c : G (G g) + 2 ≤ G^[3] g := hG.log_le_lem_14 a two
    have d : G (G g) * (G (G g) + 2) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (hG.up a (by norm_num)) c
    have e : 2 * (g + 1) ≤ G^[4] g := hG.up (i := 1) hN2 (by norm_num)
    exact hG.up (hG.tensor_liouville_le_lem_8 d e) (by norm_num)
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have log_le_fld_16 : (2 : ℝ) * (g + 1) ≤ G (G g) + 1 := by
    exact_mod_cast (by omega : 2 * (g + 1) ≤ G (G g) + 1)
  have hMr : ((G (G g) : ℝ) * (G (G g) + 2)) * (2 * (g + 1)) ≤ J :=
    le_trans (by exact_mod_cast hM) matrix_eq_zero_lem_168
  have h1 : J / (G (G g) + 1) ≤ J / (2 * (g + 1)) :=
    div_le_div_of_nonneg_left h_lt_hyp_1466 (by positivity) log_le_fld_16
  have h2 : (G (G g) : ℝ) * G (G g) + 2 * G (G g) ≤ J / (2 * (g + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hMr]
  have h3 : J / (2 * (g + 1)) * 2 = J / (g + 1) := by field_simp
  have h4 : (P.card : ℝ) * G (G g) ≤ G (G g) * G (G g) + G (G g) := by
    have : (P.card : ℝ) ≤ G (G g) + 1 := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]
  unfold ComplexAnalyticNs64.matrixLinearDef_792 ComplexAnalyticNs64.convex_measure_eq_lem_7024
  rw [mass_2]
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
