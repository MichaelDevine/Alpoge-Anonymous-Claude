module
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPolyCoeff
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem artin_galois_lt_lem_650 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem artin_galois_prop_lem_408 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G)
    (E : ArtinGaloisNs758) {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize (EffectiveForm.IsCoreArithmeticLePred352 m) W (a j)) (j : κ) :
    AlgOfSize (G (G (EffectiveForm.IsCoreArithmeticLePred352 m))) E.y (a j) :=
  (h_step_hyp_56674 E (G (EffectiveForm.IsCoreArithmeticLePred352 m)) ι).1 W (a j) (fun l ↦ AlgOfSize.mono (hG.1 (EffectiveForm.core_arithmetic_le_lem_474 m)) (hW l))
    (QuotOfSize.mono (artin_galois_lt_lem_650 hG _).le (ha j))

theorem artin_galois_prop_lem_60 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758)
    {ι κ : Type} (W : ι → E.K) (m : ℕ) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (a : κ → E.K) (ha : ∀ j, QuotOfSize (EffectiveForm.IsCoreArithmeticLePred352 m) W (a j)) (j : κ) :
    AlgOfSize (EffectiveForm.coreArithmeticDef_2228 G m) E.y (a j) :=
  AlgOfSize.mono (h_step_hyp_55074.1 (artin_galois_lt_lem_650 h_step_hyp_55074 _).le)
    (artin_galois_prop_lem_408 h_step_hyp_55074 h_step_hyp_56674 E W m hW a ha j)

theorem artin_galois_exists_of_card_lem_6 {G : ℕ → ℕ} (h_step_hyp_55074 : CoreArithmeticNs3170 G) (h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G)
    (h_step_hyp_33998 : PolynomialRingsNs10.WittSubspaceStruct6 G) (E : ArtinGaloisNs758) {ι κ : Type} [Fintype κ] (W : ι → E.K)
    (m : ℕ) (hτ : Fintype.card E.τ ≤ m) (hW : ∀ l, AlgOfSize (G m) E.y (W l))
    (hκ : Fintype.card κ ≤ EffectiveForm.IsCoreArithmeticLePred352 m) (a : κ → E.K)
    (ha : ∀ j, QuotOfSize (EffectiveForm.IsCoreArithmeticLePred352 m) W (a j)) (y : E.K) (h_step_hyp_4652 : AlgOfSize (G m) E.y y)
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) y) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ EffectiveForm.coreArithmeticDef_2228 G m ∧
      (∀ j, Bounded2 (EffectiveForm.coreArithmeticDef_2228 G m) (A j)) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  classical
  set g₂ := G (G (EffectiveForm.IsCoreArithmeticLePred352 m))
  have hf : EffectiveForm.IsCoreArithmeticLePred352 m < G (EffectiveForm.IsCoreArithmeticLePred352 m) := artin_galois_lt_lem_650 h_step_hyp_55074 _
  have hf₂ : G (EffectiveForm.IsCoreArithmeticLePred352 m) < g₂ := artin_galois_lt_lem_650 h_step_hyp_55074 _
  have ideal_iff_lem_88 : m ≤ g₂ := (EffectiveForm.core_arithmetic_le_lem_474 m).trans (hf.trans hf₂).le
  have h_measurable_hyp_90 : G m ≤ g₂ := (h_step_hyp_55074.1 (EffectiveForm.core_arithmetic_le_lem_474 m)).trans hf₂.le
  obtain ⟨s, hs⟩ := (AlgebraicIndependent.matroid ℚ E.K).exists_isBasis (Set.range a)
  obtain ⟨hind, hsub, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hs
  have h_step_hyp_47550 : IsAlgebraic (Algebra.adjoin ℚ s) y :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis hs).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp hy)
  choose e he using fun x : s ↦ hsub x.2
  have hae : a ∘ e = ((↑) : s → E.K) := funext he
  have h_inj_hyp_274 : Function.Injective e := fun x x' h ↦ Subtype.ext (by rw [← he x, ← he x', h])
  have : Fintype s := Fintype.ofInjective e h_inj_hyp_274
  have hcard : Fintype.card s ≤ Fintype.card κ := Fintype.card_le_of_injective e h_inj_hyp_274
  have h_inj_hyp_40 : AlgebraicIndependent ℚ ((↑) : s → E.K) := hind
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    rw [AlgebraicIndependent.option_iff, Subtype.range_coe]
    exact fun h ↦ h.2 h_step_hyp_47550
  have sumDef_588 : E.ConvexMeasureNs1988 g₂ (fun o : Option s ↦ o.elim y ((↑) : s → E.K)) := by
    refine ⟨hτ.trans ideal_iff_lem_88, ?_, ?_⟩
    · rw [Fintype.card_option]
      omega
    · rintro (_ | x)
      · exact AlgOfSize.mono h_measurable_hyp_90 h_step_hyp_4652
      · obtain ⟨j, hj⟩ := hsub x.2
        change AlgOfSize g₂ E.y (x : E.K)
        rw [← hj]
        exact artin_galois_prop_lem_408 h_step_hyp_55074 h_step_hyp_56674 E W m hW a ha j
  obtain ⟨H, hH, h_step_hyp_60686, h_step_hyp_24646⟩ := h_step_hyp_33998 E g₂ (Option s) _ sumDef_588 h_lin_indep_not_hyp
  obtain ⟨L, A, hL, hA, hlast, hsum⟩ :=
    mvpoly_poly_coeff_exists_lem_70 _ h_inj_hyp_40 y H hH h_step_hyp_24646
  refine ⟨L, fun j ↦ rename e (A j), hL.trans h_step_hyp_60686.1, fun j ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [hA j]
    exact Bounded2.rename e (Bounded2.coeff_eq_of_mvpoly_poly_lem_288 h_step_hyp_60686 j)
  · rwa [aeval_rename, hae]
  · simpa only [aeval_rename, hae] using hsum

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
