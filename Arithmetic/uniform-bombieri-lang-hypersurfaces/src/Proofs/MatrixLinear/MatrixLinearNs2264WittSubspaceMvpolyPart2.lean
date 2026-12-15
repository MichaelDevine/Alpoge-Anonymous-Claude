module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem power_2 IsSumEqZeroPred26)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

private theorem log_height_le_lem_88 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_lem_1478 {X : ComplexAnalyticNs64} {g g' e e' : ℕ} {J : ℝ} (h : X.SchemesCurvesNs180 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.SchemesCurvesNs180 g' e' J := by
  obtain ⟨hs, ht, polynomial_rings_eq_lem_5442, hgen⟩ := h
  have matrix_eq_zero_lem_168 : 0 ≤ J := (Nat.cast_nonneg e).trans polynomial_rings_eq_lem_5442.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have matrix_linear_eq_zero_lem_1192 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨polynomial_rings_le_lem_1326 hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' matrix_eq_zero_lem_168),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' matrix_eq_zero_lem_168)⟩,
    ⟨matrix_linear_eq_zero_lem_1192.trans polynomial_rings_eq_lem_5442.1, fun k => (mul_le_mul_of_nonneg_right matrix_linear_eq_zero_lem_1192 (log_height_le_lem_88 _)).trans (polynomial_rings_eq_lem_5442.2 k)⟩,
    fun f hf => hgen f (artin_galois_prop_lem_3028 hf he)⟩

private theorem abelian_heights_le_lem_194 {X : ComplexAnalyticNs64} {g g' : ℕ} {Φ : Finset X.K} (h : X.CombinatoricsGraphNs372 g Φ) (hg : g ≤ g') :
    X.CombinatoricsGraphNs372 g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => artin_galois_prop_lem_3028 (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem combinatorics_graph_prop_lem_842 {X : ComplexAnalyticNs64} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.MatrixLinearNs220 g v) (hg : g ≤ g') : X.MatrixLinearNs220 g' v :=
  ⟨h.1, h.2.1, fun a i => artin_galois_prop_lem_3028 (h.2.2 a i) hg⟩

private theorem matrix_linear_eq_zero_of_submodule_lem_48 {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem matrix_linear_prop_of_submodule_lem_48 {X : ComplexAnalyticNs64} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (h_mem_hyp_2074 : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.IsMatrixLinearExistsPred284 g v')
    (hg : g ≤ g') : X.IsMatrixLinearExistsPred284 g' v := by
  obtain ⟨b, t, hb, ht, log_height_finrank_log_le_lem_8, h_step_hyp_14332⟩ := h
  refine ⟨b, t, hb, ht, fun k => artin_galois_prop_lem_3028 (log_height_finrank_log_le_lem_8 k) hg, fun a k => ?_⟩
  refine matrix_linear_eq_zero_of_submodule_lem_48 (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact h_step_hyp_14332 c k
  · rw [h_mem_hyp_2074]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem matrix_linear_le_of_prime_lem_24 {G : ℕ → ℕ} (hvol : IsPrimeExistsPred50 G) {X : ComplexAnalyticNs64} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.SchemesCurvesNs180 g (G g) J)
    (hΦ : X.CombinatoricsGraphNs372 g Φ) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, diff_det_eq_of_matrix_lem_6, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ core_arithmetic_eq_lem_15176).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra coeff_ne_zero_of_val_lem
    apply diff_det_eq_of_matrix_lem_6
    unfold abelianHeightsDef_608
    exact Matrix.det_zero_of_column_eq coeff_ne_zero_of_val_lem (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem matrix_linear_prop_lem_2334 {G : ℕ → ℕ} (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64} {r k p : ℕ} (hX : X.PolynomialRingsNs10 p)
    (i : Fin (r + 1) → Fin X.s) (IsPolyCoeffNatDegLePred6 : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    AlgOfSize (G p) X.y (power_2 (X.T ∘ i) b) := by
  classical
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, AlgOfSize p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := IsPolyCoeffNatDegLePred6
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, power_2]

private theorem matrix_det_nat_deg_exists_lem {G : ℕ → ℕ} (h_step_hyp_20304 : MatrixDetStruct34) (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (zmodDef_48 : SchemesCurvesNs258 G)
    (h_step_hyp_10160 : IsMatrixLinearEqZeroPred20 G) {X : ComplexAnalyticNs64} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (h_eq_hyp_2620 : p ≤ G p) (h_le_hyp_3146 : G p ≤ G (G p)) (hX : X.PolynomialRingsNs10 p) (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 p v) (IsPolyCoeffNatDegLePred6 : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (h_step_hyp_21810 : G (G p) ≤ q) (h_mem_hyp_362 : q ≤ G q) (h_le_hyp_4028 : X.SchemesCurvesNs180 q (G q) J)
    (hind : IsSumEqZeroPred26 v (power_2 (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v ∘ a) (power_2 (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, diff_det_eq_of_matrix_lem_6⟩ := h_step_hyp_20304 X.K r (Fin (r + 1) → Fin k) v (power_2 (X.T ∘ i)) hind
  have h_card_le_hyp_136 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => abs_sum_exists_of_deg_lem (v ∘ a b) (power_2 (X.T ∘ i) l) with h_step_hyp_22732
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, AlgOfSize (G (G p)) X.y (M b l) := by
    intro b l
    refine h_step_hyp_10160 X (G p) (mm b) (v ∘ a b) _ (polynomial_rings_le_lem_1326 hX h_eq_hyp_2620) ((hmm b).le.trans (h_card_le_hyp_136 ▸ hcard)) ?_
      (matrix_linear_prop_lem_2334 witt_subspace_eq_of_mvpoly_poly_lem_350 hX i IsPolyCoeffNatDegLePred6 l)
    intro c
    exact ⟨core_arithmetic_eq_lem_15176.1 (a b c), fun j => artin_galois_prop_lem_3028 (core_arithmetic_eq_lem_15176.2.2 _ _) h_eq_hyp_2620⟩
  have h_step_hyp_46678 : AlgOfSize (G (G (G p))) X.y M.det :=
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [h_card_le_hyp_136]; exact hcard.trans h_le_hyp_3146) hentry
  have h_step_hyp_8582 : X.z.val M.det ≠ 0 :=
    (((zmodDef_48 X q J).2 h_le_hyp_4028 M.det (artin_galois_prop_lem_3028 h_step_hyp_46678 hq)).1) diff_det_eq_of_matrix_lem_6
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    h_le_hyp_4028.2.2.2 _ (artin_galois_prop_lem_3028 (hentry b l) (h_step_hyp_21810.trans h_mem_hyp_362))
  rw [Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.det_mem_of_matrix_lem_30 X.z M hmem] at h_step_hyp_8582
  have coeff_ne_zero_of_val_lem : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero h_step_hyp_8582
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
  refine ⟨mm b, a b, by rw [← h_card_le_hyp_136]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, h_step_hyp_22732, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem matrix_linear_le_lem_2144 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.core_arithmetic_le_lem_2840 g)) hi
  have h0 : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.log_le_lem_14 h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.tensor_liouville_le_lem_8 h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.log_le_lem_14 (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.tensor_liouville_le_lem_8 (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.log_le_lem_14 h5 h4

private theorem combinatorics_graph_le_lem_1892 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g g₂ h_prime_hyp N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (h_ne_zero_hyp_1496 : h_prime_hyp = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G h_prime_hyp + 1) + 1) : G^[N + 1] h_prime_hyp ≤ jump G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.core_arithmetic_le_lem_2840 g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.core_arithmetic_le_lem_6198 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.core_arithmetic_le_lem_770 a1
  have a3 : h_prime_hyp ≤ G^[13] g := h_ne_zero_hyp_1496 ▸ hG.up (hG.core_arithmetic_le_lem_6198 6 hg₂) (by norm_num)
  have polynomial_rings_le_lem_1128 : G h_prime_hyp ≤ G^[14] g := hG.abelian_heights_le_lem_2 a3
  have polynomial_rings_le_lem_1056 : G h_prime_hyp + 1 ≤ G^[15] g := hG.log_le_lem_14 polynomial_rings_le_lem_1128 (hc 1 (by norm_num) 14 (by norm_num))
  have polynomial_rings_exists_lem_148 : 2 ^ G^[2] g₂ * (G h_prime_hyp + 1) ≤ G^[16] g := hG.tensor_liouville_le_lem_8 (hG.up a2 (by norm_num)) polynomial_rings_le_lem_1056
  have a7 : 2 ^ G^[2] g₂ * (G h_prime_hyp + 1) + 15 ≤ G^[17] g := hG.log_le_lem_14 polynomial_rings_exists_lem_148 (hc 15 (by norm_num) 16 (by norm_num))
  have h_step_hyp_54318 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G h_prime_hyp + 1) + 15 := by rw [hN]
  have core_arithmetic_le_lem_6554 : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (h_step_hyp_54318.le.trans a7) (by norm_num)
  exact (hG.core_arithmetic_le_lem_6198 (N + 1) a3).trans (hG.core_arithmetic_le_lem_3712 core_arithmetic_le_lem_6554)

theorem matrix_linear_eq_lem_4602 : IsMatrixLinearEqPred1478 := by
  intro h_step_hyp_20304 G G' hGG' witt_subspace_eq_of_mvpoly_poly_lem_350 zmodDef_48 h_step_hyp_40760 h_step_hyp_10160 comm indep small h_step_hyp_1358 order X E Φ r g v J h_le_hyp_4028 hΦ core_arithmetic_eq_lem_15176 h_step_hyp_61588
  classical
  have hG : CoreArithmeticNs3170 G := hGG'.1
  have h_step_hyp_46212 : ∀ b, jump G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := CoreArithmeticNs78.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := h_le_hyp_4028.2.2.1.1
  have h_le_hyp_14754 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have h_le_hyp_13138 : g + 2 ≤ G g := hG.witt_subspace_le_lem_236 g
  have h_lt_hyp_600 : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have h_le_hyp_6140 : g₂ ≤ G^[7] g := hg₂ ▸ matrix_linear_le_lem_2144 hG g
  have h_le_hyp_10748 : G g ≤ g₂ := by rw [hg₂]; omega
  have h_step_hyp_24042 : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.core_arithmetic_le_lem_6198 i h_le_hyp_6140) (by omega)
  obtain ⟨k, hkle, core_arithmetic_exists_lem_758, h_step_hyp_47216⟩ := small g₂
  obtain ⟨h_prime_hyp, h_ne_zero_hyp_1496⟩ : ∃ h_prime_hyp, h_prime_hyp = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G h_prime_hyp + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] h_prime_hyp := ⟨_, rfl⟩
  have h_step_hyp_26470 : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N h_prime_hyp]
    exact (combinatorics_graph_le_lem_1892 hG h_le_hyp_6140 h_ne_zero_hyp_1496 hN).trans (h_step_hyp_46212 g)
  have h_le_hyp_7638 : ∀ j ≤ N, G^[j] h_prime_hyp ≤ e := fun j hj => he ▸ hG.core_arithmetic_le_lem_2330 hj le_rfl
  have heG : e ≤ G e := (hG.core_arithmetic_le_lem_36 e).le
  have h_le_hyp_8812 : ∀ j, g₂ ≤ G^[j] h_prime_hyp := fun j =>
    (h_ne_zero_hyp_1496 ▸ hG.core_arithmetic_le_lem_262 6 g₂ : g₂ ≤ h_prime_hyp).trans (hG.core_arithmetic_le_lem_262 j h_prime_hyp)
  have h_le_hyp_9292 : ∀ j, G g ≤ G^[j] h_prime_hyp := fun j => h_le_hyp_10748.trans (h_le_hyp_8812 j)
  have h_mem_hyp_4372 : ∀ j, g ≤ G^[j] h_prime_hyp := fun j => (by omega : g ≤ G g).trans (h_le_hyp_9292 j)
  have IsSumExistsPred28 : g ≤ e := he ▸ h_mem_hyp_4372 N
  have h_step_hyp_54106 : G g ≤ e := he ▸ h_le_hyp_9292 N
  have h_step_hyp_53530 : r ≤ g := matrix_linear_le_of_prime_lem_24 h_step_hyp_40760 (E := E) (matrix_linear_prop_lem_1478 h_le_hyp_4028 le_rfl h_le_hyp_14754) hΦ core_arithmetic_eq_lem_15176.1
  obtain ⟨v', h_step_hyp_58656, h_mem_hyp_2074, hcomm, h_not_hyp_46⟩ := comm X r g e v J IsSumExistsPred28 (matrix_linear_prop_lem_1478 h_le_hyp_4028 le_rfl h_step_hyp_26470) core_arithmetic_eq_lem_15176
  have h_subset_hyp_50 : ∀ Φ', X.CombinatoricsGraphNs372 e Φ' → Φ ⊆ Φ' → X.IsMatrixDetExistsPred60 E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => h_not_hyp_46 E Φ' _ h₁ (h_step_hyp_61588 Φ' (abelian_heights_le_lem_194 h₁ (heG.trans h_step_hyp_26470)) h₂)
  have h_lt_hyp_1934 : g₂ ≤ G g₂ := (hG.core_arithmetic_le_lem_36 g₂).le
  rcases indep X r (G g₂) k v' (polynomial_rings_le_lem_1326 h_le_hyp_4028.1 ((by omega : g ≤ g₂).trans h_lt_hyp_1934))
      (combinatorics_graph_prop_lem_842 h_step_hyp_58656 (h_le_hyp_10748.trans h_lt_hyp_1934)) hkle with hint | ⟨i, hind⟩
  · exact matrix_linear_prop_of_submodule_lem_48 h_mem_hyp_2074 hint (h_step_hyp_24042 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, h_step_hyp_3062, h_mem_hyp_1406⟩ := h_step_hyp_47216 X r v' i J
    (matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (h_step_hyp_24042 1 (by norm_num))) (combinatorics_graph_prop_lem_842 h_step_hyp_58656 h_le_hyp_10748) hcomm
  have schemes_curves_mem_lem_272 : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans h_lt_hyp_1934
  have IsPolyCoeffNatDegLePred6 : (r + 1) * k ≤ G^[2] g₂ := hG.tensor_liouville_le_lem_8 hr1 schemes_curves_mem_lem_272
  have deriv_coeff_nat_deg_le_lem_6 : k ^ (r + 1) ≤ G^[2] g₂ := hG.artin_galois_le_of_nat_deg_lem schemes_curves_mem_lem_272 hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.core_arithmetic_le_lem_262 2 g₂)
  have h_le_hyp_7640 : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.core_arithmetic_le_lem_262 5 g₂)
  obtain ⟨m₀, a₀, hm₀, coeff_ne_zero_of_val_lem⟩ := matrix_det_nat_deg_exists_lem h_step_hyp_20304 witt_subspace_eq_of_mvpoly_poly_lem_350 zmodDef_48 h_step_hyp_10160 (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.core_arithmetic_le_lem_36 _).le (hG.1 (hG.core_arithmetic_le_lem_36 _).le) (polynomial_rings_le_lem_1326 h_le_hyp_4028.1 h2g)
    (combinatorics_graph_prop_lem_842 h_step_hyp_58656 (h_le_hyp_10748.trans (hG.core_arithmetic_le_lem_262 2 g₂))) IsPolyCoeffNatDegLePred6 (deriv_coeff_nat_deg_le_lem_6.trans (hG.core_arithmetic_le_lem_36 _).le) le_rfl
    (hG.core_arithmetic_le_lem_2330 (i := 4) (j := 5) (by norm_num) le_rfl) (hG.core_arithmetic_le_lem_36 _).le
    (matrix_linear_prop_lem_1478 h_le_hyp_4028 h_le_hyp_7640 (h_step_hyp_24042 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (abs_sum_exists_of_deg_lem (v' ∘ a) (power_2 (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, coeff_ne_zero_of_val_lem⟩
  have h_le_hyp_2606 : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, coeff_ne_zero_of_val_lem⟩
  have h_le_hyp_13936 : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_mem_hyp_1406 _ (not_le.mp h) a)
  have h_le_hyp_1626 : Nat.find hex ≤ G^[2] g₂ := by omega
  have h_le_hyp_6000 : r + 1 + k + Nat.find hex ≤ h_prime_hyp := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.log_le_lem_14 hr1 schemes_curves_mem_lem_272
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.log_le_lem_14 h₁ h_le_hyp_1626
    exact h₂.trans (h_ne_zero_hyp_1496 ▸ hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have core_arithmetic_exists_lem_630 : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.CombinatoricsGraphNs372 (G^[j] h_prime_hyp) Ψ ∧ Φ ⊆ Ψ ∧
      X.convex_measure_eq_lem_7024 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.convex_measure_eq_lem_7024 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, abelian_heights_le_lem_194 hΦ (h_mem_hyp_4372 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, h_step_hyp_3806⟩ := ih (by omega)
      have h_step_hyp_50542 : G (G^[j] h_prime_hyp) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j h_prime_hyp]
        exact (h_le_hyp_7638 (j + 1) hj).trans (heG.trans h_step_hyp_26470)
      obtain ⟨h_step_hyp_19362, h_le_hyp_12496, h_step_hyp_7400, h_eq_hyp_1620⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] h_prime_hyp) v' i y
        (J / (g + 1)) g J (matrix_linear_prop_lem_1478 h_le_hyp_4028 (h_mem_hyp_4372 j) h_step_hyp_50542) hΨ (combinatorics_graph_prop_lem_842 h_step_hyp_58656 (h_le_hyp_9292 j))
        (h_le_hyp_6000.trans (hG.core_arithmetic_le_lem_262 j h_prime_hyp)) (fun l => h_le_hyp_4028.2.1.2 l)
        (h_subset_hyp_50 Ψ (abelian_heights_le_lem_194 hΨ (h_le_hyp_7638 j (by omega))) hsub) h_step_hyp_3062
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨h_step_hyp_19362, by rw [Function.iterate_succ_apply']; exact h_le_hyp_12496, hsub.trans h_step_hyp_7400, ?_⟩
      set m := Nat.find hex
      have PolynomialRingsNs1186 : (g₂ : ℝ) * k ≤ m := by exact_mod_cast h_le_hyp_13936
      have MatrixLinearNs1124 : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have PolynomialRingsNs2176 : (r : ℝ) ≤ g := by exact_mod_cast h_step_hyp_53530
      have MatrixLinearNs1284 : (1 : ℝ) ≤ k := by exact_mod_cast core_arithmetic_exists_lem_758
      have PolynomialRingsNs692 : (G (G^[j] h_prime_hyp) : ℝ) ≤ J := (by exact_mod_cast h_step_hyp_50542 : (G (G^[j] h_prime_hyp) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right MatrixLinearNs1124 (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right PolynomialRingsNs1186 h_lt_hyp_600.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_le_hyp_7752 : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this h_le_hyp_7752
        linarith
      have h_le_hyp_7752 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_lt_hyp_600.le MatrixLinearNs1284
      have hΔ : J ≤ 2 ^ m * (X.convex_measure_eq_lem_7024 E h_step_hyp_19362 v' - X.convex_measure_eq_lem_7024 E Ψ v') := by linarith
      have h_step_hyp_55418 : J / 2 ^ m ≤ X.convex_measure_eq_lem_7024 E h_step_hyp_19362 v' - X.convex_measure_eq_lem_7024 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, h_step_hyp_3806⟩ := core_arithmetic_exists_lem_630 N le_rfl
  have h_step_hyp_11838 : X.CombinatoricsGraphNs372 e Ψ := he ▸ hΨ
  have mvpoly_poly_ideal_exists_lem_42 := h_step_hyp_1358 X E Ψ r e v' (-(J / (g + 1))) J (matrix_linear_prop_lem_1478 h_le_hyp_4028 IsSumExistsPred28 h_step_hyp_26470) h_step_hyp_11838
    (combinatorics_graph_prop_lem_842 h_step_hyp_58656 h_step_hyp_54106) (h_subset_hyp_50 Ψ h_step_hyp_11838 hsub)
  have h_le_hyp_12536 : G h_prime_hyp ≤ G' g := h_ne_zero_hyp_1496 ▸ h_step_hyp_24042 7 (by norm_num)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (h_step_hyp_40760 X E Φ h_prime_hyp (Fin r) v' J (matrix_linear_prop_lem_1478 h_le_hyp_4028 (h_mem_hyp_4372 0) h_le_hyp_12536) (abelian_heights_le_lem_194 hΦ (h_mem_hyp_4372 0))
    (combinatorics_graph_prop_lem_842 h_step_hyp_58656 (h_le_hyp_9292 0))).2.2.1
  set m := Nat.find hex
  have h_mem_hyp_3442 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 h_step_hyp_53530).trans h_le_hyp_14754 : (G r : ℝ) ≤ G' g).trans hJ'
  have h_le_hyp_11472 : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have h_eq_hyp_1262 := (abs_le.mp polynomial_rings_le_of_mvpoly_poly_lem_152).1
  have ht : 0 < J / 2 ^ m := by positivity
  have h_le_hyp_4158 : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have matrix_linear_eq_lem_7668 : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) h_le_hyp_1626
  have hN' : (2 : ℝ) ^ m * (G h_prime_hyp + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G h_prime_hyp + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G h_prime_hyp + 1) * (J / 2 ^ m) = (G h_prime_hyp + 1) * J := by
    calc (2 : ℝ) ^ m * (G h_prime_hyp + 1) * (J / 2 ^ m) = (G h_prime_hyp + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G h_prime_hyp + 1) * J := by rw [h_le_hyp_4158]
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
