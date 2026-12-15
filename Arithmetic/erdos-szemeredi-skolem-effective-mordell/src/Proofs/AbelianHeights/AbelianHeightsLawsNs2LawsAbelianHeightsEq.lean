module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2962SumLe1214
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum
public import Proofs.CoreArithmetic.CoreArithmeticNs616SumMem546
public import Proofs.AbelianHeights.AbelianHeightsNs420AbelianHeightsNe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsLawsNs2
open Finset Real NumberField IsDedekindDomain AbelianHeightsNs542 AbelianHeightsNs448
open scoped Classical

section Laws
variable {Ω α β γ : Type}

private lemma abelian_heights_eq_of_inj_lem_4 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.artinGaloisDef_934 (fun ω => f (X ω)) = μ.artinGaloisDef_934 X := by
  unfold CoreArithmeticNs1810.artinGaloisDef_934
  rw [show μ.supp.image (fun ω => f (X ω)) = (μ.supp.image X).image f by rw [Finset.image_image]; rfl,
    Finset.sum_image fun x _ y _ h => hf h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [CoreArithmeticNs1810.normDef_24, hf.eq_iff]

private lemma abelian_heights_eq_lem_202 (μ : CoreArithmeticNs1810 Ω) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    μ.abelianHeightsDef_846 (fun ω => (Z ω, X ω)) Y = μ.abelianHeightsDef_846 (fun ω => (X ω, Z ω)) Y := by
  unfold CoreArithmeticNs1810.abelianHeightsDef_846
  congr 1
  have h := abelian_heights_eq_of_inj_lem_4 μ (fun ω => ((X ω, Z ω), Y ω)) (fun p => ((p.1.2, p.1.1), p.2))
    (fun p p' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)
  exact h

private lemma abelian_heights_le_lem_790 (hE : IsLogEqZeroPred) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (Y : Ω → γ)
    (W : Ω → β) (h : μ.IsPrimeSpectrumMemPred2 (fun ω => (W ω, Y ω)) X) : μ.abelianHeightsDef_846 X W ≤ μ.abelianHeightsDef_846 Y W := by
  have h1 := (hE μ Y W X hμ).2.2.2.2.2
  have h2 := (hE μ X W Y hμ).2.2.2.2.2
  have h3 := (hE μ X (fun ω => (W ω, Y ω)) X hμ).2.2.2.2.1 h
  have h4 := (hE μ Y (fun ω => (W ω, X ω)) X hμ).1
  have h5 := abelian_heights_eq_lem_202 μ X Y W
  linarith

private lemma abelian_heights_le_lem_1064 (hE : IsLogEqZeroPred) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (IsConvexMeasureExistsPred82 : μ.IsPrimeSpectrumMemPred2 (fun ω => (Y ω, X ω)) Z)
    (hY : μ.IsPrimeSpectrumMemPred2 (fun ω => (Y ω, Z ω)) Y') : μ.abelianHeightsDef_846 X Y - μ.abelianHeightsDef_846 X Y' ≤ μ.abelianHeightsDef_846 Z Y := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h3 := (hE μ Z (fun ω => (Y ω, X ω)) Z hμ).2.2.2.2.1 IsConvexMeasureExistsPred82
  have h4 := (hE μ X Y' (fun ω => (Y ω, Z ω)) hμ).2.2.2.1 hY
  have h5 := abelian_heights_eq_lem_202 μ X Z Y
  linarith

private lemma abelian_heights_le_lem_126 (hE : IsLogEqZeroPred) (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) {δ : Type} (X : Ω → α) (Y : Ω → β)
    (Y' : Ω → δ) (Z : Ω → γ) (hY : μ.IsPrimeSpectrumMemPred2 Y' (fun ω => (Y ω, Z ω))) :
    μ.abelianHeightsDef_846 Z Y - μ.abelianHeightsDef_846 Z (fun ω => (Y ω, X ω)) ≤ μ.abelianHeightsDef_846 X Y - μ.abelianHeightsDef_846 X Y' := by
  have h1 := (hE μ Z Y X hμ).2.2.2.2.2
  have h2 := (hE μ X Y Z hμ).2.2.2.2.2
  have h4 := (hE μ X (fun ω => (Y ω, Z ω)) Y' hμ).2.2.2.1 hY
  have h5 := abelian_heights_eq_lem_202 μ X Z Y
  linarith

private lemma abelian_heights_ne_zero_lem_274 (s : Finset Ω) (hs : s.Nonempty) : (CoreArithmeticNs1810.ncard_eq_lem s).IsSumLePred20 := by
  refine ⟨fun _ => by simp [CoreArithmeticNs1810.ncard_eq_lem], ?_⟩
  simp only [CoreArithmeticNs1810.ncard_eq_lem, Finset.sum_const, nsmul_eq_mul]
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

end Laws

variable {K : Type} [Field K] [NumberField K]

def IsPrimeSpectrumLogIffPred (K₁ : ℝ) : ℝ := 3 + Real.log (2 + 3 * K₁)

private lemma abelian_heights_iff_of_prime_spectrum_lem_14 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x y : K) :
    absPrimeSpectrumDef q k x = absPrimeSpectrumDef q k y ↔ x - y ∈ abelianHeightsDef_676 q k := by
  constructor
  · intro h
    have hx : x ∈ absPrimeSpectrumDef q k x := by simp [absPrimeSpectrumDef]
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [absPrimeSpectrumDef, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (abelianHeightsDef_676 q k).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (abelianHeightsDef_676 q k).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

private lemma abelian_heights_eq_of_prime_spectrum_lem (hE : IsLogEqZeroPred) {ε κ K₁ : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_eq_hyp_24 : (0 : K) ∉ C) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (mvpoly_poly_supp_mem_lem_114 : σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ IsPrimeSpectrumLogIffPred K₁ + 2 * IsPrimeSpectrumLogIffPred K₁ / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_le_hyp_4516, h_step_hyp_12434, h_step_hyp_39248, h_step_hyp_12176, h_step_hyp_20554⟩ := hV
  obtain ⟨hΔ, hm, matrix_linear_eq_lem_5150, -⟩ := mvpoly_poly_supp_mem_lem_114
  have hμ : (σ.schemes_curves_eq_lem_2 B C).IsSumLePred20 := abelian_heights_ne_zero_lem_274 _ (h_step_hyp_12434.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.schemes_curves_eq_lem_2 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, Finset.mem_product] using hω
  let h_step_hyp_54740 : K × K → ℤ × Set K := fun p =>
    (artinGaloisDef_40 q m Δ p.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ artinGaloisDef_40 q m Δ c = artinGaloisDef_40 q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ h_step_hyp_54740 p = h_step_hyp_54740 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : MatrixLinearStateNs K := ⟨σ.A', σ.n, σ.lam, mu', F'⟩
  let τ₂ : MatrixLinearStateNs K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have InfPlacePrimeCardStruct : MatrixLinearStateNs.CoreArithmeticModelNs P A C τ₁ := by
    refine ⟨h_le_hyp_4516, h_step_hyp_12434, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨h_step_hyp_39248 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_eq_hyp_9392
      refine ⟨h_step_hyp_12176 a ha a' ha' c hc c' hc' hz h_eq_hyp_9392.1, ?_⟩
      show (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ c) (a * c)) =
        (artinGaloisDef_40 q m Δ c', absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ c') (a' * c'))
      rw [h_eq_hyp_9392.2, hz]
    · intro a ha a' ha' c hc h
      refine ⟨h_step_hyp_20554 a ha a' ha' c hc h, ?_⟩
      show (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ c) (a * c)) =
        (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_log_eq_hyp_24 (h0 ▸ hc)
      have h2 := (abelian_heights_iff_of_prime_spectrum_lem_16 q σ.n a a' hq).1 (congrFun h q)
      have := abelian_heights_mem_lem_56 q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((abelian_heights_iff_of_prime_spectrum_lem_14 _ _ _ _).2 ?_)
      exact abs_ne_zero_lem_180 q (by linarith [abelian_heights_le_lem_86 q m hΔ c]) this
  have core_arithmetic_exists_lem_630 : MatrixLinearStateNs.CoreArithmeticNs24 P A C σ τ₁ τ₂ := by
    refine ⟨InfPlacePrimeCardStruct, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨le_rfl, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hcard : (#σ.A' : ℝ) ≠ 0 := by exact_mod_cast h_step_hyp_12434.card_pos.ne'
  have h_eq_hyp_8354 : ∀ f : MatrixLinearStateNs K → ℝ, MatrixLinearStateNs.integrable_integral_eq_of_tendsto_lem σ τ₁ τ₂ f = f τ₁ := by
    intro f
    show (#σ.A' / #σ.A' : ℝ) * f τ₁ + (#(∅ : Finset K) / #σ.A' : ℝ) * f τ₂ = f τ₁
    rw [div_self hcard]
    simp
  have h_step_hyp_49282 := hnc τ₁ τ₂
  unfold MatrixLinearStateNs.IsSubmoduleSumFinPlaceIffPred at h_step_hyp_49282
  rw [h_eq_hyp_8354, h_eq_hyp_8354] at h_step_hyp_49282
  set μ := σ.schemes_curves_eq_lem_2 B C with h_step_hyp_50600
  have h_step_hyp_33556 : μ.abelianHeightsDef_846 (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤ IsPrimeSpectrumLogIffPred K₁ := by
    set J : K × K × K → ℤ := fun ω => (nat_deg_exists_lem q ω.2.2 - m ω.2.2) / matrix_det_eq_lem_112 Δ with matrix_eq_zero_lem_168
    have hd := abelian_heights_le_lem_388 hΔ
    have h1 : μ.abelianHeightsDef_846 (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) ≤
        μ.abelianHeightsDef_846 J (fun ω => Quotient.mk σ.mu ω.2.2) := by
      refine abelian_heights_le_lem_790 hE μ hμ _ _ _ fun ω hω ω' h_step_hyp_25444 h => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have matrix_eq_lem_588 : m ω.2.2 = m ω'.2.2 := hm _ (hsupp ω hω).2.2 _ (hsupp ω' h_step_hyp_25444).2.2 (Quotient.exact h1)
      show m ω.2.2 + matrix_det_eq_lem_112 Δ * J ω = m ω'.2.2 + matrix_det_eq_lem_112 Δ * J ω'
      rw [matrix_eq_lem_588, h2]
    have h2 := (hE μ J (fun ω => Quotient.mk σ.mu ω.2.2) J hμ).2.1
    have h3 := CoreArithmeticNs2962.abs_le_lem_1718 μ J hμ
    have matrix_linear_exists_lem_288 : ∀ ω, |(J ω : ℝ)| ≤ |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2| / matrix_det_eq_lem_112 Δ + 1 := by
      intro ω
      have e1 := Int.mul_ediv_add_emod (nat_deg_exists_lem q ω.2.2 - m ω.2.2) (matrix_det_eq_lem_112 Δ)
      have e2 := Int.emod_nonneg (nat_deg_exists_lem q ω.2.2 - m ω.2.2) hd.ne'
      have matrix_linear_eq_lem_9940 := Int.emod_lt_of_pos (nat_deg_exists_lem q ω.2.2 - m ω.2.2) hd
      have hdR : (0 : ℝ) < matrix_det_eq_lem_112 Δ := by exact_mod_cast hd
      have key : (matrix_det_eq_lem_112 Δ : ℝ) * |(J ω : ℝ)| ≤ |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2| + matrix_det_eq_lem_112 Δ := by
        have h_step_hyp_50370 : (matrix_det_eq_lem_112 Δ : ℝ) * (J ω : ℝ) + ((nat_deg_exists_lem q ω.2.2 - m ω.2.2) % matrix_det_eq_lem_112 Δ : ℤ) =
            (nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2 := by exact_mod_cast e1
        have h_finrank_eq_hyp_16 : (0 : ℝ) ≤ ((nat_deg_exists_lem q ω.2.2 - m ω.2.2) % matrix_det_eq_lem_112 Δ : ℤ) := by exact_mod_cast e2
        have h_sum_hyp_146 : (((nat_deg_exists_lem q ω.2.2 - m ω.2.2) % matrix_det_eq_lem_112 Δ : ℤ) : ℝ) < matrix_det_eq_lem_112 Δ := by exact_mod_cast matrix_linear_eq_lem_9940
        rw [← abs_of_pos hdR, ← abs_mul, abs_of_pos hdR]
        have : (matrix_det_eq_lem_112 Δ : ℝ) * (J ω : ℝ) = ((nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2) -
            ((nat_deg_exists_lem q ω.2.2 - m ω.2.2) % matrix_det_eq_lem_112 Δ : ℤ) := by linarith
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h_finrank_eq_hyp_16]
        linarith
      rw [div_add_one hdR.ne', le_div_iff₀ hdR]
      linarith
    have h_exp_hyp_176 : μ.sumDef_6 (fun ω => |(J ω : ℝ)|) ≤ 1 + 3 * K₁ := by
      have hdR : (0 : ℝ) < matrix_det_eq_lem_112 Δ := by exact_mod_cast hd
      have h_step_hyp_42088 : (Δ : ℝ) ≤ 3 * matrix_det_eq_lem_112 Δ := by
        have : (Δ : ℤ) ≤ 3 * matrix_det_eq_lem_112 Δ := by unfold matrix_det_eq_lem_112; omega
        exact_mod_cast this
      have hle : μ.sumDef_6 (fun ω => |(J ω : ℝ)|) ≤
          μ.sumDef_6 (fun ω => |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2|) / matrix_det_eq_lem_112 Δ + 1 := by
        unfold CoreArithmeticNs1810.sumDef_6
        calc ∑ ω ∈ μ.supp, μ.w ω * |(J ω : ℝ)|
            ≤ ∑ ω ∈ μ.supp, μ.w ω * (|(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2| / matrix_det_eq_lem_112 Δ + 1) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (matrix_linear_exists_lem_288 ω) (hμ.1 ω)
          _ = (∑ ω ∈ μ.supp, μ.w ω * |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2|) / matrix_det_eq_lem_112 Δ + ∑ ω ∈ μ.supp, μ.w ω := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => ?_
              ring
          _ = _ := by rw [hμ.2]
      have hK : μ.sumDef_6 (fun ω => |(nat_deg_exists_lem q ω.2.2 : ℝ) - m ω.2.2|) / matrix_det_eq_lem_112 Δ ≤ 3 * K₁ := by
        rw [div_le_iff₀ hdR]
        nlinarith
      linarith
    have h_step_hyp_4904 : 0 ≤ μ.sumDef_6 (fun ω => |(J ω : ℝ)|) :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
    have h4 : Real.log (1 + μ.sumDef_6 fun ω => |(J ω : ℝ)|) ≤ Real.log (2 + 3 * K₁) :=
      Real.log_le_log (by linarith) (by linarith)
    unfold IsPrimeSpectrumLogIffPred
    linarith
  have h_tendsto_hyp_12 : σ.IsLogPrimeEqPred P B C - τ₁.IsLogPrimeEqPred P B C ≤ IsPrimeSpectrumLogIffPred K₁ := by
    have val_fld_1682 : σ.IsLogPrimeEqPred P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : τ₁.IsLogPrimeEqPred P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c2 := abelian_heights_le_lem_1064 hE μ hμ (fun ω => ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2))
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) (fun ω => artinGaloisDef_40 q m Δ ω.2.2)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show artinGaloisDef_40 q m Δ ω.2.2 = artinGaloisDef_40 q m Δ ω'.2.2
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_hyp_13094, h12⟩ := Prod.mk.inj h1
        obtain ⟨h_eq_hyp_5156, h_step_hyp_12196⟩ := Prod.mk.inj h12
        have hr : mu'.r ω.2.2 ω'.2.2 := ⟨Quotient.exact h_step_hyp_12196, h2⟩
        show (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2) =
          (ω'.1 * ω'.2.2, Quotient.mk σ.lam ω'.1, Quotient.mk mu' ω'.2.2)
        rw [h_step_hyp_13094, h_eq_hyp_5156, Quotient.sound (s := mu') hr])
    have core_arithmetic_eq_lem_7086 := (hE μ (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h_step_hyp_13280⟩ := Prod.mk.inj h2
        exact h_step_hyp_13280)
    rw [val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170]
    linarith
  have h_eq_hyp_1620 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - IsPrimeSpectrumLogIffPred K₁ ≤ σ.tensorLiouvilleDef_76 P B C - τ₁.tensorLiouvilleDef_76 P B C := by
    have hp1 : σ.tensorLiouvilleDef_76 P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.tensorLiouvilleDef_76 P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have artin_galois_eq_lem_10278 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have artin_galois_eq_lem_1364 := abelian_heights_le_lem_126 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (artinGaloisDef_40 q m Δ ω.2.2,
        absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have norm_le_lem_480 : h_step_hyp_54740 (ω.1, ω.2.2) = h_step_hyp_54740 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), h_step_hyp_54740 (ω.1, ω.2.2)) =
          (Quotient.mk σ.F (ω'.1, ω'.2.2), h_step_hyp_54740 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, norm_le_lem_480])
    have artin_galois_eq_lem_4184 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.abelianHeightsDef_846 (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      abelian_heights_le_lem_790 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : artinGaloisDef_40 q m Δ ω.2.2 = artinGaloisDef_40 q m Δ ω'.2.2 := h2
        have h_eq_hyp_6714 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (artinGaloisDef_40 q m Δ ω'.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
        rw [h2', h_eq_hyp_6714]
    have matrix_linear_eq_lem_266 := (hE μ (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2)
      (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) hμ).2.2.2.1 (fun ω hω ω' h_step_hyp_25444 h => by
        obtain ⟨h1, -⟩ := Prod.mk.inj h
        exact Quotient.sound (h_step_hyp_39248 _ (hsupp ω hω).1 _ (hsupp ω' h_step_hyp_25444).1 _ (hsupp ω hω).2.2 _ (hsupp ω' h_step_hyp_25444).2.2
          (Quotient.exact h1)))
    rw [hp1, hp2]
    linarith
  have hK₂ : 0 ≤ IsPrimeSpectrumLogIffPred K₁ := by
    unfold IsPrimeSpectrumLogIffPred
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + 3 * K₁ by linarith)
    linarith
  have h_le_hyp_6524 : 0 ≤ IsPrimeSpectrumLogIffPred K₁ / ε := div_nonneg hK₂ hε.le
  by_cases hlt : τ₁.tensorLiouvilleDef_76 P B C < σ.tensorLiouvilleDef_76 P B C
  · have hc : ¬ (σ.IsLogPrimeEqPred P B C - τ₁.IsLogPrimeEqPred P B C ≤ ε * (σ.tensorLiouvilleDef_76 P B C - τ₁.tensorLiouvilleDef_76 P B C)) :=
      fun h => h_step_hyp_49282 ⟨core_arithmetic_exists_lem_630, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_1620 hε.le
    have h2 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
        (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - IsPrimeSpectrumLogIffPred K₁ < IsPrimeSpectrumLogIffPred K₁ / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have : 2 * IsPrimeSpectrumLogIffPred K₁ / ε = 2 * (IsPrimeSpectrumLogIffPred K₁ / ε) := by ring
    linarith
  · rw [not_lt] at hlt
    have : 2 * IsPrimeSpectrumLogIffPred K₁ / ε = 2 * (IsPrimeSpectrumLogIffPred K₁ / ε) := by ring
    linarith

def abelianHeightsDef_620 (ε K₁ : ℝ) : ℝ := IsPrimeSpectrumLogIffPred K₁ + 2 * IsPrimeSpectrumLogIffPred K₁ / ε

def expDef_10 (ε κ₁ K₁ : ℝ) : ℝ := κ₁ / 4 * Real.exp (-4 * abelianHeightsDef_620 ε K₁ / κ₁)

section ConvexMeasureNs2000
variable {Ω γ : Type}

private lemma abelian_heights_eq_lem_2118 (μ : CoreArithmeticNs1810 Ω) (W : Ω → γ) (E : Ω × Ω → Prop) :
    (μ.IsSumEqPred W).normDef_24 (fun x => E x.swap) = (μ.IsSumEqPred W).normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨⟨hx.1.1.2, hx.1.1.1⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [hx.1.2, mul_comm]

private lemma abelian_heights_eq_lem_1010 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (W : Ω → γ) : (μ.IsSumEqPred W).IsSumLePred20 := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold CoreArithmeticNs1810.IsSumEqPred
    exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (Finset.sum_nonneg fun ω _ => hμ.1 ω)
  · have h := CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ W hμ (fun _ => True)
    simp only [CoreArithmeticNs1810.normDef_24] at h
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.filter_true_of_mem (fun _ _ => trivial)] at h
    rw [h, hμ.2]

private lemma abelian_heights_le_lem_406 (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (E F : Ω → Prop) :
    μ.normDef_24 (fun ω => E ω ∨ F ω) ≤ μ.normDef_24 E + μ.normDef_24 F := by
  simp only [CoreArithmeticNs1810.normDef_24, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hμ.1 ω
  split_ifs <;> simp_all

end ConvexMeasureNs2000

theorem prime_spectrum_le_lem_2 (hE : IsLogEqZeroPred) (hC' : ExpStruct18) {ε κ κ₁ K₁ : ℝ} (hε : 0 < ε) (hκ₁ : 0 < κ₁)
    (hK₁ : 0 < K₁) {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_log_eq_hyp_24 : (0 : K) ∉ C) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀)
    {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} (mvpoly_poly_supp_mem_lem_114 : σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁) :
    ∃ x₀ : (HeightOneSpectrum (𝓞 K) → Set K) → Set K, expDef_10 ε κ₁ K₁ * #σ.A' ≤
      #(σ.A'.filter fun a => absPrimeSpectrumDef q (σ.n q + lift Δ) a = x₀ (combinatoricsGraphDef_30 P σ.n a)) := by
  have hK₃ := abelian_heights_eq_of_prime_spectrum_lem hE hε hK₁ hB hC h_log_eq_hyp_24 hst hq mvpoly_poly_supp_mem_lem_114
  obtain ⟨hV, -, -, -⟩ := hst
  obtain ⟨-, h_step_hyp_12434, -, h_step_hyp_12176, h_step_hyp_20554⟩ := hV
  obtain ⟨hΔ, -, -, h_step_hyp_48320⟩ := mvpoly_poly_supp_mem_lem_114
  set μ := σ.schemes_curves_eq_lem_2 B C with h_step_hyp_50600
  have hμ : μ.IsSumLePred20 := abelian_heights_ne_zero_lem_274 _ (h_step_hyp_12434.product (hB.product hC))
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [h_step_hyp_50600, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, Finset.mem_product] using hω
  set ν := μ.IsSumEqPred σ.core_arithmetic_eq_lem_9530 with h_step_hyp_8420
  have hν : ν.IsSumLePred20 := abelian_heights_eq_lem_1010 μ hμ σ.core_arithmetic_eq_lem_9530
  have h_fin_place_log_eq_hyp_6 : ∀ x ∈ ν.supp, x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp ∧ σ.core_arithmetic_eq_lem_9530 x.1 = σ.core_arithmetic_eq_lem_9530 x.2 := fun x hx => by
    simp only [h_step_hyp_8420, CoreArithmeticNs1810.IsSumEqPred, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  set MatrixLinearNs948 : K × K × K → ℤ × Set K := fun ω =>
    (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)) with h_supp_finite_hyp_2
  set V : (K × K × K) × (K × K × K) → (HeightOneSpectrum (𝓞 K) → Set K) × K :=
    fun x => (combinatoricsGraphDef_30 P σ.n x.1.1, x.1.2.2) with hV
  have h_step_hyp_1538 : ν.abelianHeightsDef_846 (fun x => MatrixLinearNs948 x.2) V ≤ abelianHeightsDef_620 ε K₁ := by
    have h1 : ν.abelianHeightsDef_846 (fun x => MatrixLinearNs948 x.2) V ≤ ν.abelianHeightsDef_846 (fun x => MatrixLinearNs948 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) :=
      (hE ν (fun x => MatrixLinearNs948 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) V hν).2.2.2.1 (fun x hx y hy h => by
        obtain ⟨hx1, hx2, hxw⟩ := h_fin_place_log_eq_hyp_6 x hx
        obtain ⟨hy1, hy2, hyw⟩ := h_fin_place_log_eq_hyp_6 y hy
        obtain ⟨hr, hc⟩ := Prod.mk.inj h
        have fx : σ.F.r (x.1.1, x.1.2.2) (x.2.1, x.2.2.2) := by
          simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq, Quotient.eq] at hxw
          exact h_step_hyp_12176 _ (hsupp _ hx1).1 _ (hsupp _ hx2).1 _ (hsupp _ hx1).2.2 _ (hsupp _ hx2).2.2 hxw.1 hxw.2.2
        have polynomial_rings_eq_lem_7266 : σ.F.r (y.1.1, y.1.2.2) (y.2.1, y.2.2.2) := by
          simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq, Quotient.eq] at hyw
          exact h_step_hyp_12176 _ (hsupp _ hy1).1 _ (hsupp _ hy2).1 _ (hsupp _ hy1).2.2 _ (hsupp _ hy2).2.2 hyw.1 hyw.2.2
        have hc' : x.1.2.2 = y.1.2.2 := hc
        have fxy : σ.F.r (x.1.1, x.1.2.2) (y.1.1, y.1.2.2) := by
          rw [← hc']
          exact h_step_hyp_20554 _ (hsupp _ hx1).1 _ (hsupp _ hy1).1 _ (hsupp _ hx1).2.2 hr
        exact Quotient.sound (σ.F.iseqv.trans (σ.F.iseqv.symm fx) (σ.F.iseqv.trans fxy polynomial_rings_eq_lem_7266)))
    have h2 : ν.abelianHeightsDef_846 (fun x => MatrixLinearNs948 x.2) (fun x => Quotient.mk σ.F (x.2.1, x.2.2.2)) =
        μ.abelianHeightsDef_846 MatrixLinearNs948 (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) :=
      CoreArithmeticNs616.core_arithmetic_eq_lem_7692 ν μ _ _ _ _ fun E =>
        CoreArithmeticNs616.core_arithmetic_eq_lem_12308 μ σ.core_arithmetic_eq_lem_9530 hμ (fun ω => E (MatrixLinearNs948 ω, Quotient.mk σ.F (ω.1, ω.2.2)))
    rw [h2] at h1
    exact h1.trans hK₃
  set CoreArithmeticNs3954 : (K × K × K) × (K × K × K) → Prop := fun x => (Δ : ℤ) ≤ nat_deg_exists_lem q x.2.2.2 - nat_deg_exists_lem q x.1.2.2 with val_fld_2938
  have val_fld_2938 : κ₁ / 2 ≤ ν.normDef_24 CoreArithmeticNs3954 := by
    have h1 : ν.normDef_24 (fun p => (Δ : ℤ) ≤ |nat_deg_exists_lem q p.1.2.2 - nat_deg_exists_lem q p.2.2.2|) ≤
        ν.normDef_24 (fun x => CoreArithmeticNs3954 x.swap) + ν.normDef_24 CoreArithmeticNs3954 := by
      refine le_trans (AbelianHeightsNs420.abelian_heights_le_lem_20 ν hν.1 fun x _ hx => ?_) (abelian_heights_le_lem_406 ν hν _ _)
      show (Δ : ℤ) ≤ nat_deg_exists_lem q x.1.2.2 - nat_deg_exists_lem q x.2.2.2 ∨ (Δ : ℤ) ≤ nat_deg_exists_lem q x.2.2.2 - nat_deg_exists_lem q x.1.2.2
      rcases le_abs'.1 hx with h | h
      · right; omega
      · left; omega
    rw [abelian_heights_eq_lem_2118] at h1
    linarith
  obtain ⟨τ, hτ⟩ := hC' ν (fun x => MatrixLinearNs948 x.2) V CoreArithmeticNs3954 (abelianHeightsDef_620 ε K₁) (κ₁ / 2) hν (by positivity) h_step_hyp_1538 val_fld_2938
  let x₀' : (HeightOneSpectrum (𝓞 K) → Set K) × K → Set K := fun v =>
    absPrimeSpectrumDef q (σ.n q + lift Δ) (Classical.epsilon (fun s : K => s ∈ (τ v).2) / v.2)
  have h_exists_hyp_268 : ∀ x ∈ ν.supp, CoreArithmeticNs3954 x → MatrixLinearNs948 x.2 = τ (V x) →
      absPrimeSpectrumDef q (σ.n q + lift Δ) x.1.1 = x₀' (combinatoricsGraphDef_30 P σ.n x.1.1, x.1.2.2) := by
    intro x hx hg ht
    obtain ⟨hx1, hx2, hxw⟩ := h_fin_place_log_eq_hyp_6 x hx
    have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_log_eq_hyp_24 (h0 ▸ (hsupp _ hx1).2.2)
    have hz : x.1.1 * x.1.2.2 = x.2.1 * x.2.2.2 := by
      simp only [MatrixLinearStateNs.core_arithmetic_eq_lem_9530, Prod.mk.injEq] at hxw
      exact hxw.1
    have h_step_hyp_32584 : (τ (V x)).2 = absPrimeSpectrumDef q (σ.n q + artinGaloisDef_40 q m Δ x.2.2.2) (x.2.1 * x.2.2.2) := by
      rw [← ht]
    have coeff_ne_zero_of_val_lem : ∃ s : K, s ∈ (τ (V x)).2 := ⟨x.2.1 * x.2.2.2, by rw [h_step_hyp_32584]; simp [absPrimeSpectrumDef]⟩
    have hs := Classical.epsilon_spec coeff_ne_zero_of_val_lem
    set s := Classical.epsilon (fun s : K => s ∈ (τ (V x)).2) with h_step_hyp_2560
    rw [h_step_hyp_32584] at hs
    have hs' : s - x.1.1 * x.1.2.2 ∈ abelianHeightsDef_676 q (σ.n q + artinGaloisDef_40 q m Δ x.2.2.2) := by
      rw [hz]; exact hs
    have hm1 := abelian_heights_mem_lem_56 q hs' (inv_ne_zero hc0)
    rw [artin_galois_eq_lem_9850] at hm1
    have hlv := abelian_heights_lt_lem_40 q m hΔ x.2.2.2
    have hmem : s / x.1.2.2 - x.1.1 ∈ abelianHeightsDef_676 q (σ.n q + lift Δ) := by
      have e : s / x.1.2.2 - x.1.1 = (s - x.1.1 * x.1.2.2) * (x.1.2.2)⁻¹ := by field_simp
      rw [e]
      refine abs_ne_zero_lem_180 q ?_ hm1
      have hg' : (Δ : ℤ) ≤ nat_deg_exists_lem q x.2.2.2 - nat_deg_exists_lem q x.1.2.2 := hg
      unfold lift
      omega
    show absPrimeSpectrumDef q (σ.n q + lift Δ) x.1.1 = absPrimeSpectrumDef q (σ.n q + lift Δ) (s / x.1.2.2)
    rw [abelian_heights_iff_of_prime_spectrum_lem_14]
    have := neg_mem hmem
    rwa [neg_sub] at this
  have h_step_hyp_34028 : expDef_10 ε κ₁ K₁ ≤
      μ.normDef_24 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.1 = x₀' (combinatoricsGraphDef_30 P σ.n ω.1, ω.2.2)) := by
    have e : κ₁ / 2 / 2 * Real.exp (-2 * abelianHeightsDef_620 ε K₁ / (κ₁ / 2)) = expDef_10 ε κ₁ K₁ := by
      unfold expDef_10
      rw [show -2 * abelianHeightsDef_620 ε K₁ / (κ₁ / 2) = -4 * abelianHeightsDef_620 ε K₁ / κ₁ by field_simp; ring]
      ring
    rw [← e, ← CoreArithmeticNs616.core_arithmetic_eq_lem_17022 μ σ.core_arithmetic_eq_lem_9530 hμ]
    exact hτ.trans (AbelianHeightsNs420.abelian_heights_le_lem_20 ν hν.1 fun x hx h => h_exists_hyp_268 x hx h.1 h.2)
  set g : K → ℕ := fun c => #(σ.A'.filter fun a => absPrimeSpectrumDef q (σ.n q + lift Δ) a = x₀' (combinatoricsGraphDef_30 P σ.n a, c))
    with hg
  obtain ⟨c₀, hc₀, hmax⟩ := C.exists_max_image g hC
  refine ⟨fun r => x₀' (r, c₀), ?_⟩
  have h_card_hyp_132 : #((σ.A' ×ˢ B ×ˢ C).filter fun ω =>
      absPrimeSpectrumDef q (σ.n q + lift Δ) ω.1 = x₀' (combinatoricsGraphDef_30 P σ.n ω.1, ω.2.2)) = #B * ∑ c ∈ C, g c := by
    simp only [hg, Finset.card_filter, Finset.sum_product]
    have hb : ∀ a, (∑ _b ∈ B, ∑ c ∈ C, if absPrimeSpectrumDef q (σ.n q + lift Δ) a = x₀' (combinatoricsGraphDef_30 P σ.n a, c) then 1 else 0) =
        #B * ∑ c ∈ C, if absPrimeSpectrumDef q (σ.n q + lift Δ) a = x₀' (combinatoricsGraphDef_30 P σ.n a, c) then 1 else 0 :=
      fun a => by rw [Finset.sum_const, smul_eq_mul]
    simp only [hb]
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ c ∈ C, g c ≤ #C * g c₀ := by
    calc ∑ c ∈ C, g c ≤ ∑ c ∈ C, g c₀ := Finset.sum_le_sum fun c hc => hmax c hc
      _ = #C * g c₀ := by rw [Finset.sum_const, smul_eq_mul]
  have h_eq_hyp_2926 : μ.normDef_24 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.1 = x₀' (combinatoricsGraphDef_30 P σ.n ω.1, ω.2.2)) =
      (#B * ∑ c ∈ C, g c : ℕ) / (#σ.A' * #B * #C : ℝ) := by
    rw [h_step_hyp_50600, MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs616.combinatorics_graph_eq_lem_4428, Finset.card_product, Finset.card_product]
    convert congrArg (fun k : ℕ => (k : ℝ) / (#σ.A' * (#B * #C) : ℕ)) h_card_hyp_132 using 2
    · ring_nf
    · push_cast; ring_nf
  have h_card_lt_hyp_8 : (0 : ℝ) < #σ.A' := by exact_mod_cast h_step_hyp_12434.card_pos
  have h_step_hyp_24332 : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have h_step_hyp_40406 : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have h1 := h_step_hyp_34028.trans (le_of_eq h_eq_hyp_2926)
  rw [le_div_iff₀ (by positivity)] at h1
  have h_sum_mem_hyp_98 : ((#B * ∑ c ∈ C, g c : ℕ) : ℝ) ≤ #B * (#C * g c₀) := by
    have := Nat.mul_le_mul_left #B hsum
    exact_mod_cast this
  show expDef_10 ε κ₁ K₁ * #σ.A' ≤ (g c₀ : ℝ)
  have h2 : expDef_10 ε κ₁ K₁ * #σ.A' * (#B * #C) ≤ g c₀ * (#B * #C) := by nlinarith
  exact le_of_mul_le_mul_right h2 (by positivity)

end Corollaries.SumProduct.AbelianHeightsLawsNs2
