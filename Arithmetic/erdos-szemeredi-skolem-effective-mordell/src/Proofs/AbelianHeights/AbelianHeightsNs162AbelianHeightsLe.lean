module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum
public import Proofs.AbelianHeights.AbelianHeightsNs420AbelianHeightsNe
public import Proofs.CoreArithmetic.CoreArithmeticNs2798WittSubspace10
public import Proofs.CoreArithmetic.CoreArithmeticNs3966CoreArithmeticEq
public import Proofs.AbelianHeights.AbelianHeightsNs406AbelianHeightsIff

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsNs162
open Finset Real NumberField IsDedekindDomain AbelianHeightsNs448
open scoped Classical

variable {Ω α β γ δ : Type}

private lemma abelian_heights_le_lem_46 (hE : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (Z : Ω → γ)
    (Y : Ω → β) : μ.abelianHeightsDef_846 (fun ω => (X ω, Z ω)) Y ≤ μ.abelianHeightsDef_846 X Y + μ.abelianHeightsDef_846 Z Y := by
  have h1 := (hE μ X Y Z hμ).2.2.2.2.2
  have h2 := (hE μ X Y (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 fun ω _ ω' _ h => congrArg Prod.fst h
  linarith

private lemma abelian_heights_le_lem_790 (hE : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.IsPrimeSpectrumMemPred2 (fun ω => (W ω, Y ω)) X) : μ.abelianHeightsDef_846 X W ≤ μ.abelianHeightsDef_846 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := CoreArithmeticNs3966.abelian_heights_eq_lem_202 μ X Y W
  linarith

private lemma abelian_heights_le_lem_942 (hE : IsLogEqZeroPred) {μ : CoreArithmeticNs1810 Ω} (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (h : μ.IsPrimeSpectrumMemPred2 Z Y) : μ.abelianHeightsDef_846 X Z ≤ μ.abelianHeightsDef_846 X Y :=
  (hE μ X Y Z hμ).2.2.2.1 h

private lemma abelian_heights_eq_lem_1010 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (W : Ω → γ) : (μ.IsSumEqPred W).IsSumLePred20 := by
  refine ⟨AbelianHeightsNs420.abelian_heights_le_lem_348 μ hμ W, ?_⟩
  have h := CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ W hμ fun _ => True
  simp only [CoreArithmeticNs1810.normDef_24, filter_true] at h
  rw [h]
  exact hμ.2

variable {K : Type} [Field K] [NumberField K]

theorem abelian_heights_prop_of_prime_spectrum_lem_24 (hE : IsLogEqZeroPred) {ε κ val_fld_1698 h_step_hyp_32378 : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} {Δ : ℕ} (m : K → ℤ)
    (hy : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) ≤ val_fld_1698)
    (hξ : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846
      (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ h_step_hyp_32378) :
    ((σ.schemes_curves_eq_lem_2 B C).IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)).abelianHeightsDef_846
      (fun x => (artinGaloisDef_40 q m Δ x.1.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        absPrimeSpectrumDef q (σ.n q + lift Δ) x.1.2.1, absPrimeSpectrumDef q (σ.n q + lift Δ) x.2.2.1))
      (fun x => (Quotient.mk σ.F (x.1.1, x.1.2.2), combinatoricsGraphDef_30 P σ.n x.1.2.1)) ≤ 2 * val_fld_1698 + 2 * h_step_hyp_32378 := by
  have core_arithmetic_eq_lem_15176 := hst.1
  set μ := σ.schemes_curves_eq_lem_2 B C with h_step_hyp_50600
  have hμ : μ.IsSumLePred20 := AbelianHeightsNs420.abelian_heights_prop_lem_438 core_arithmetic_eq_lem_15176.2.1 hB hC
  set ν := μ.IsSumEqPred fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1) with h_step_hyp_8420
  have hν : ν.IsSumLePred20 := abelian_heights_eq_lem_1010 μ hμ _
  have hsupp : ∀ x ∈ ν.supp, (x.1.1 ∈ σ.A' ∧ x.1.2.1 ∈ B ∧ x.1.2.2 ∈ C) ∧ (x.2.1 ∈ σ.A' ∧ x.2.2.1 ∈ B ∧ x.2.2.2 ∈ C) ∧
      x.1.1 + x.1.2.1 = x.2.1 + x.2.2.1 ∧ combinatoricsGraphDef_30 P σ.n x.1.1 = combinatoricsGraphDef_30 P σ.n x.2.1 := by
    intro x hx
    simp only [h_step_hyp_8420, h_step_hyp_50600, CoreArithmeticNs1810.IsSumEqPred, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, mem_filter, mem_product, Prod.mk.injEq] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  set e : K → ℤ := artinGaloisDef_40 q m Δ
  set k : ℤ := σ.n q + lift Δ
  set MatrixLinearNs1762 : K × K × K → Quotient σ.F := fun ω => Quotient.mk σ.F (ω.1, ω.2.2)
  set V : (K × K × K) × (K × K × K) → Quotient σ.F × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun x => (MatrixLinearNs1762 x.1, combinatoricsGraphDef_30 P σ.n x.1.2.1)
  set X₁ : (K × K × K) × (K × K × K) → ℤ × Set K := fun x => (e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.1.1 * x.1.2.2))
  set X₂ : (K × K × K) × (K × K × K) → Set K := fun x => absPrimeSpectrumDef q (k + e x.1.2.2) (x.2.1 * x.1.2.2)
  set X₃ : (K × K × K) × (K × K × K) → Set K := fun x => absPrimeSpectrumDef q k x.1.2.1
  set X₄ : (K × K × K) × (K × K × K) → Set K := fun x => absPrimeSpectrumDef q k x.2.2.1
  have h_sum_hyp_254 : ν.abelianHeightsDef_846 (fun x => (e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.1.1 * x.1.2.2), X₂ x, X₃ x, X₄ x)) V ≤
      ν.abelianHeightsDef_846 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V :=
    abelian_heights_le_lem_790 hE hν _ _ V fun x _ x' _ h => by
      simp only [Prod.mk.injEq, X₁] at h ⊢
      exact ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hsplit : ν.abelianHeightsDef_846 (fun x => (X₁ x, X₂ x, X₃ x, X₄ x)) V ≤
      ν.abelianHeightsDef_846 X₁ V + ν.abelianHeightsDef_846 X₂ V + ν.abelianHeightsDef_846 X₃ V + ν.abelianHeightsDef_846 X₄ V := by
    have a1 := abelian_heights_le_lem_46 hE hν X₁ (fun x => (X₂ x, X₃ x, X₄ x)) V
    have a2 := abelian_heights_le_lem_46 hE hν X₂ (fun x => (X₃ x, X₄ x)) V
    have a3 := abelian_heights_le_lem_46 hE hν X₃ X₄ V
    linarith
  have h₁ : ν.abelianHeightsDef_846 X₁ V ≤ h_step_hyp_32378 := by
    have s1 := abelian_heights_le_lem_942 hE hν X₁ (fun x => MatrixLinearNs1762 x.1) V fun x _ x' _ h => congrArg Prod.fst h
    have s2 : ν.abelianHeightsDef_846 X₁ (fun x => MatrixLinearNs1762 x.1) = μ.abelianHeightsDef_846
        (fun ω => (e ω.2.2, absPrimeSpectrumDef q (k + e ω.2.2) (ω.1 * ω.2.2))) MatrixLinearNs1762 :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 ν μ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ _ hμ fun ω => E ((e ω.2.2, absPrimeSpectrumDef q (k + e ω.2.2) (ω.1 * ω.2.2)), MatrixLinearNs1762 ω)
    linarith
  have h₂ : ν.abelianHeightsDef_846 X₂ V ≤ h_step_hyp_32378 := by
    have s0 := abelian_heights_le_lem_790 hE hν X₂
      (fun x => (e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) V fun x _ x' _ h => by
        simp only [Prod.mk.injEq] at h
        exact h.2.2
    have diff_det_eq_of_matrix_lem_6 : ν.IsPrimeSpectrumMemPred2 V (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) := by
      intro x hx x' hx' h
      simp only [V, MatrixLinearNs1762, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := hsupp x hx
      obtain ⟨h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := hsupp x' hx'
      have e1 : Quotient.mk σ.F (x.2.1, x.1.2.2) = Quotient.mk σ.F (x.1.1, x.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (core_arithmetic_eq_lem_15176.2.2.2.2 _ h1.1 _ h2.1 _ h1.2.2 h4))
      have e2 : Quotient.mk σ.F (x'.2.1, x'.1.2.2) = Quotient.mk σ.F (x'.1.1, x'.1.2.2) :=
        Quotient.sound (σ.F.iseqv.symm (core_arithmetic_eq_lem_15176.2.2.2.2 _ h_eq_hyp_8490.1 _ h2'.1 _ h_eq_hyp_8490.2.2 h_eq_hyp_1048))
      dsimp only
      rw [e1, e2]
      exact h.1
    have s1 := abelian_heights_le_lem_942 hE hν
      (fun x => (e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.2.1 * x.1.2.2))) _ V diff_det_eq_of_matrix_lem_6
    have s2 : ν.abelianHeightsDef_846 (fun x => (e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.2.1 * x.1.2.2)))
        (fun x => Quotient.mk σ.F (x.2.1, x.1.2.2)) =
        μ.abelianHeightsDef_846 (fun ω => (e ω.2.2, absPrimeSpectrumDef q (k + e ω.2.2) (ω.1 * ω.2.2))) MatrixLinearNs1762 := by
      refine CoreArithmeticNs616.core_arithmetic_eq_lem_7692 ν μ _ _ _ _ fun E => ?_
      have hx := CoreArithmeticNs2798.core_arithmetic_eq_lem_7154 σ.A' B C (fun p => (p.1 + p.2, combinatoricsGraphDef_30 P σ.n p.1))
        fun x => E ((e x.1.2.2, absPrimeSpectrumDef q (k + e x.1.2.2) (x.1.1 * x.1.2.2)), MatrixLinearNs1762 x.1)
      rw [← CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ _ hμ fun ω => E ((e ω.2.2, absPrimeSpectrumDef q (k + e ω.2.2) (ω.1 * ω.2.2)), MatrixLinearNs1762 ω)]
      exact hx
    linarith
  have h₃ : ν.abelianHeightsDef_846 X₃ V ≤ val_fld_1698 := by
    have s1 := abelian_heights_le_lem_942 hE hν X₃ (fun x => combinatoricsGraphDef_30 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have s2 : ν.abelianHeightsDef_846 X₃ (fun x => combinatoricsGraphDef_30 P σ.n x.1.2.1) =
        μ.abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q k ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 ν μ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ _ hμ fun ω => E (absPrimeSpectrumDef q k ω.2.1, combinatoricsGraphDef_30 P σ.n ω.2.1)
    linarith
  have h₄ : ν.abelianHeightsDef_846 X₄ V ≤ val_fld_1698 := by
    have s1 := abelian_heights_le_lem_942 hE hν X₄ (fun x => combinatoricsGraphDef_30 P σ.n x.1.2.1) V
      fun x _ x' _ h => congrArg Prod.snd h
    have hb : ∀ x ∈ ν.supp, combinatoricsGraphDef_30 P σ.n x.1.2.1 = combinatoricsGraphDef_30 P σ.n x.2.2.1 := by
      intro x hx
      obtain ⟨-, -, h3, h4⟩ := hsupp x hx
      have artin_galois_le_lem_2990 : x.1.2.1 = (x.1.1 + x.1.2.1) - x.1.1 := by ring
      have eb' : x.2.2.1 = (x.1.1 + x.1.2.1) - x.2.1 := by rw [h3]; ring
      rw [artin_galois_le_lem_2990, eb']
      exact AbelianHeightsNs406.abelian_heights_eq_of_prime_spectrum_lem_52 P σ.n _ h4
    have s2 : ν.abelianHeightsDef_846 X₄ (fun x => combinatoricsGraphDef_30 P σ.n x.1.2.1) = ν.abelianHeightsDef_846 X₄ (fun x => combinatoricsGraphDef_30 P σ.n x.2.2.1) :=
      CoreArithmeticNs3966.core_arithmetic_eq_lem_17112 hE hν _ _ _
        (fun x hx x' hx' h => by rw [← hb x hx, ← hb x' hx']; exact h)
        (fun x hx x' hx' h => by rw [hb x hx, hb x' hx']; exact h)
    have witt_subspace_eq_lem_2272 : ν.abelianHeightsDef_846 X₄ (fun x => combinatoricsGraphDef_30 P σ.n x.2.2.1) =
        μ.abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q k ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 ν μ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_12308 μ _ hμ fun ω => E (absPrimeSpectrumDef q k ω.2.1, combinatoricsGraphDef_30 P σ.n ω.2.1)
    linarith
  have := h_sum_hyp_254.trans hsplit
  linarith

end Corollaries.SumProduct.AbelianHeightsNs162
