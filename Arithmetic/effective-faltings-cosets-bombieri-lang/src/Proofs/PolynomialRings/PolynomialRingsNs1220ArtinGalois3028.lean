module
public import Proofs.PolynomialRings.PolynomialRingsNs1220EqPrimeSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
open AbcStatement MvPolynomial NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem inj_le_lem_42 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : IsWittSubspaceLePred70 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem val_le_lem_160 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem polynomial_rings_prop_lem_286 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    Bounded2 g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  unfold CoreArithmeticNs62.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem witt_subspace_le_lem_860 {F : Type} [Field F] [NumberField F] (hl : WittSubspaceNs188) (w : Place F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem abelian_heights_prop_lem_246 {G : ℕ → ℕ} (hl : WittSubspaceNs188) (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hT : ValStruct60 G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : IsWittSubspaceLePred70 g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, AlgOfSize g (P.x ∘ T) (t i j)) (ha : ∀ i, AlgOfSize g (P.x ∘ T) (a i))
    (hσ : ∀ l, AlgOfSize g (P.x ∘ T) (σ l))
    (h_step_hyp_7254 : ∀ i (O : ValuationSubring P.K), SchemesCurvesSchemeNs O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G (G (g + 1))) (P.x ∘ T) z)
    (w : Place F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial_2 g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (factorial_2 (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have IsSumExistsPred28 : g + 1 < e := hG.core_arithmetic_le_lem_36 (g + 1)
  have heG : e < G e := hG.core_arithmetic_le_lem_36 e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, artin_galois_eq_zero_lem_6, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : ArtinGaloisNs758 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := inj_le_lem_42 hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have core_arithmetic_eq_lem_15176 : ∀ k, AlgOfSize (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact artin_galois_prop_lem_3028 (hσ l) (Nat.le_succ g)
    · exact artin_galois_prop_lem_3028 (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have matrix_linear_le_lem_796 : Bounded2 (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact polynomial_rings_prop_lem_286 0 (by simp)
  have log_height_finrank_le_lem_62 := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have h_step_hyp_18548 : AlgOfSize e E.y (σ l * a i ^ m) :=
    log_height_finrank_le_lem_62 _ core_arithmetic_eq_lem_15176 ⟨monomial d 1, 1, polynomial_rings_prop_lem_286 d hd, matrix_linear_le_lem_796, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have h_le_hyp_12640 : AlgOfSize e E.y (σ l * a i ^ m)⁻¹ :=
    log_height_finrank_le_lem_62 _ core_arithmetic_eq_lem_15176 ⟨1, monomial d 1, matrix_linear_le_lem_796, polynomial_rings_prop_lem_286 d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.ConvexMeasureNs1988 e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => artin_galois_prop_lem_3028 (ht i j) (by omega)⟩
  have h_step_hyp_11026 : E.ConvexMeasureNs1988 e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => h_le_hyp_12640⟩
  have zmodDef_48 : ∀ O : ValuationSubring E.K, SchemesCurvesSchemeNs O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, val_le_lem_160 O (inv_ne_zero hb) (by rw [inv_inv]; exact h_step_hyp_7254 i O hO l)⟩
  have h_cont_hyp_52 : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorial_2 e) := fun j =>
    (hw j).trans (witt_subspace_le_lem_860 hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa h_step_hyp_11026 zmodDef_48 F z w hz h_cont_hyp_52
  have hmem : σ l * a i ^ m ∈ z.A := witt_subspace_mem_lem_362 z hz heG.le h_step_hyp_18548
  have h_mem_hyp_2002 : (σ l * a i ^ m)⁻¹ ∈ z.A := witt_subspace_mem_lem_362 z hz heG.le h_le_hyp_12640
  obtain ⟨hinv, coeff_ne_zero_of_val_lem⟩ := abs_ne_zero_lem z hmem h_mem_hyp_2002 hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => coeff_ne_zero_of_val_lem (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end Arithmetic2.CompleteVarieties.PolynomialRingsNs1220
