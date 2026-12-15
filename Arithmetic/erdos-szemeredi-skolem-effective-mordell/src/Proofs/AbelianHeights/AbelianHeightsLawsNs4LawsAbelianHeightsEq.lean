module
public import Proofs.AbelianHeights.SumProductLogEqZero
public import Proofs.AbelianHeights.AbelianHeightsNs542ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2962SumLe1214
public import Proofs.AbelianHeights.AbelianHeightsNs448AbsPrimeSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.AbelianHeightsLawsNs4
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

theorem abelian_heights_prop_of_prime_spectrum_lem_4 (hE : IsLogEqZeroPred) {ε κ K₁ val_fld_1698 : ℝ} (hε : 0 < ε) (hK₁ : 0 < K₁) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MatrixLinearStateNs K} (hB : B.Nonempty)
    (hC : C.Nonempty) (h_log_eq_hyp_24 : (0 : K) ∉ C) (hst : σ.IsAbelianHeightsExistsPred174 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} {m : K → ℤ} {κ₁ : ℝ} (mvpoly_poly_supp_mem_lem_114 : σ.IsPrimeSpectrumAbsPrimeSpectrumLePred B C q Δ m K₁ κ₁)
    (hy : (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) ≤ val_fld_1698) :
    (σ.schemes_curves_eq_lem_2 B C).abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ IsPrimeSpectrumLogIffPred K₁ + (IsPrimeSpectrumLogIffPred K₁ + val_fld_1698) / ε := by
  obtain ⟨hV, -, -, hnc⟩ := hst
  obtain ⟨h_le_hyp_4516, h_step_hyp_12434, h_step_hyp_39248, h_step_hyp_12176, h_step_hyp_20554⟩ := hV
  obtain ⟨hΔ, hm, matrix_linear_eq_lem_5150, -⟩ := mvpoly_poly_supp_mem_lem_114
  have hμ : (σ.schemes_curves_eq_lem_2 B C).IsSumLePred20 := abelian_heights_ne_zero_lem_274 _ (h_step_hyp_12434.product (hB.product hC))
  have hsupp : ∀ ω ∈ (σ.schemes_curves_eq_lem_2 B C).supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω hω => by
    simpa [MatrixLinearStateNs.schemes_curves_eq_lem_2, CoreArithmeticNs1810.ncard_eq_lem, Finset.mem_product] using hω
  have hg : 1 ≤ lift Δ := by simp only [lift, matrix_det_eq_lem_112]; omega
  set n' := Function.update σ.n q (σ.n q + lift Δ) with hn'
  have h_ne_hyp_130 : ∀ x q', q' ≠ q → combinatoricsGraphDef_30 P n' x q' = combinatoricsGraphDef_30 P σ.n x q' := by
    intro x q' coeff_ne_zero_of_val_lem
    simp only [combinatoricsGraphDef_30, hn', Function.update_of_ne coeff_ne_zero_of_val_lem]
  have h_step_hyp_43954 : ∀ x, combinatoricsGraphDef_30 P n' x q = absPrimeSpectrumDef q (σ.n q + lift Δ) x := by
    intro x
    rw [abs_mem_of_prime_spectrum_lem q n' x hq]
    simp [hn', absPrimeSpectrumDef]
  have h_step_hyp_14118 : ∀ a a', combinatoricsGraphDef_30 P n' a = combinatoricsGraphDef_30 P n' a' →
      combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' ∧ a - a' ∈ abelianHeightsDef_676 q (σ.n q + lift Δ) := by
    intro a a' h
    have hq' : a - a' ∈ abelianHeightsDef_676 q (σ.n q + lift Δ) := by
      have := congrFun h q
      rw [h_step_hyp_43954, h_step_hyp_43954, abelian_heights_iff_of_prime_spectrum_lem_14] at this
      exact this
    refine ⟨funext fun q' => ?_, hq'⟩
    by_cases coeff_ne_zero_of_val_lem : q' = q
    · subst coeff_ne_zero_of_val_lem
      rw [abelian_heights_iff_of_prime_spectrum_lem_16 q' σ.n a a' hq]
      exact abs_ne_zero_lem_180 q' (by omega) hq'
    · rw [← h_ne_hyp_130 a q' coeff_ne_zero_of_val_lem, ← h_ne_hyp_130 a' q' coeff_ne_zero_of_val_lem, h]
  have h_step_hyp_24096 : ∀ a a', combinatoricsGraphDef_30 P σ.n a = combinatoricsGraphDef_30 P σ.n a' →
      absPrimeSpectrumDef q (σ.n q + lift Δ) a = absPrimeSpectrumDef q (σ.n q + lift Δ) a' → combinatoricsGraphDef_30 P n' a = combinatoricsGraphDef_30 P n' a' := by
    intro a a' h1 h2
    funext q'
    by_cases coeff_ne_zero_of_val_lem : q' = q
    · subst coeff_ne_zero_of_val_lem
      rw [h_step_hyp_43954, h_step_hyp_43954, h2]
    · rw [h_ne_hyp_130 a q' coeff_ne_zero_of_val_lem, h_ne_hyp_130 a' q' coeff_ne_zero_of_val_lem, h1]
  let h_step_hyp_54740 : K × K → ℤ × Set K := fun p =>
    (artinGaloisDef_40 q m Δ p.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ p.2) (p.1 * p.2))
  let mu' : Setoid K := ⟨fun c c' => σ.mu.r c c' ∧ artinGaloisDef_40 q m Δ c = artinGaloisDef_40 q m Δ c',
    ⟨fun c => ⟨σ.mu.iseqv.refl c, rfl⟩, fun h => ⟨σ.mu.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.mu.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let F' : Setoid (K × K) := ⟨fun p p' => σ.F.r p p' ∧ h_step_hyp_54740 p = h_step_hyp_54740 p',
    ⟨fun p => ⟨σ.F.iseqv.refl p, rfl⟩, fun h => ⟨σ.F.iseqv.symm h.1, h.2.symm⟩,
      fun h h' => ⟨σ.F.iseqv.trans h.1 h'.1, h.2.trans h'.2⟩⟩⟩
  let τ₁ : MatrixLinearStateNs K := ⟨σ.A', n', σ.lam, mu', F'⟩
  let τ₂ : MatrixLinearStateNs K := ⟨∅, σ.n, σ.lam, σ.mu, σ.F⟩
  have InfPlacePrimeCardStruct : MatrixLinearStateNs.CoreArithmeticModelNs P A C τ₁ := by
    refine ⟨h_le_hyp_4516, h_step_hyp_12434, ?_, ?_, ?_⟩
    · intro a ha a' ha' c hc c' hc' h
      exact ⟨h_step_hyp_39248 a ha a' ha' c hc c' hc' h.1, congrArg Prod.fst h.2⟩
    · intro a ha a' ha' c hc c' hc' hz h_eq_hyp_9392
      refine ⟨h_step_hyp_12176 a ha a' ha' c hc c' hc' hz h_eq_hyp_9392.1, ?_⟩
      show (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ c) (a * c)) =
        (artinGaloisDef_40 q m Δ c', absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ c') (a' * c'))
      rw [h_eq_hyp_9392.2, hz]
    · intro a ha a' ha' c hc h
      obtain ⟨h1, h2⟩ := h_step_hyp_14118 a a' h
      refine ⟨h_step_hyp_20554 a ha a' ha' c hc h1, ?_⟩
      show (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ c) (a * c)) =
        (artinGaloisDef_40 q m Δ c, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ c) (a' * c))
      have hc0 : c ≠ 0 := fun h0 => h_log_eq_hyp_24 (h0 ▸ hc)
      have := abelian_heights_mem_lem_56 q h2 hc0
      rw [sub_mul] at this
      refine Prod.ext rfl ((abelian_heights_iff_of_prime_spectrum_lem_14 _ _ _ _).2 ?_)
      exact abs_ne_zero_lem_180 q (by linarith [abelian_heights_le_lem_86 q m hΔ c]) this
  have core_arithmetic_exists_lem_630 : MatrixLinearStateNs.CoreArithmeticNs24 P A C σ τ₁ τ₂ := by
    refine ⟨InfPlacePrimeCardStruct, Or.inl rfl, Finset.disjoint_empty_right _, Finset.union_empty _, ?_⟩
    intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · refine ⟨fun q' => ?_, le_rfl, Setoid.le_def.2 fun h => h.1, Setoid.le_def.2 fun h => h.1⟩
      by_cases coeff_ne_zero_of_val_lem : q' = q
      · subst coeff_ne_zero_of_val_lem
        show σ.n q' ≤ Function.update σ.n q' (σ.n q' + lift Δ) q'
        rw [Function.update_self]
        omega
      · show σ.n q' ≤ Function.update σ.n q (σ.n q + lift Δ) q'
        rw [Function.update_of_ne coeff_ne_zero_of_val_lem]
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
  have h_tendsto_hyp_12 : σ.IsLogPrimeEqPred P B C - τ₁.IsLogPrimeEqPred P B C ≤ val_fld_1698 + IsPrimeSpectrumLogIffPred K₁ := by
    have val_fld_1682 : σ.IsLogPrimeEqPred P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) := rfl
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : τ₁.IsLogPrimeEqPred P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P n' ω.1)) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk mu' ω.2.2)) := rfl
    have c1 := abelian_heights_le_lem_1064 hE μ hμ (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1))
      (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P n' ω.1)) (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.1)
      (fun ω _ ω' _ h => by
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        show absPrimeSpectrumDef q _ ω.1 = absPrimeSpectrumDef q _ ω'.1
        rw [h2])
      (fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_hyp_13094, h12⟩ := Prod.mk.inj h1
        show (ω.1 + ω.2.1, combinatoricsGraphDef_30 P n' ω.1) = (ω'.1 + ω'.2.1, combinatoricsGraphDef_30 P n' ω'.1)
        rw [h_step_hyp_13094, h_step_hyp_24096 _ _ h12 h2])
    have val_fld_1714 : μ.abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) ≤
        μ.abelianHeightsDef_846 (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) :=
      abelian_heights_le_lem_790 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h_step_hyp_13094, -⟩ := Prod.mk.inj h1
        show absPrimeSpectrumDef q _ ω.1 = absPrimeSpectrumDef q _ ω'.1
        have h2' : absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1 = absPrimeSpectrumDef q (σ.n q + lift Δ) ω'.2.1 := h2
        rw [abelian_heights_iff_of_prime_spectrum_lem_14] at h2' ⊢
        have e : ω.1 - ω'.1 = -(ω.2.1 - ω'.2.1) := by linear_combination h_step_hyp_13094
        rw [e]
        exact neg_mem h2'
    have val_fld_1340 := (hE μ (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1)
      (fun ω => (ω.1 + ω.2.1, combinatoricsGraphDef_30 P σ.n ω.1)) hμ).2.2.2.1 (fun ω _ ω' _ h => by
        obtain ⟨h_step_hyp_13094, h12⟩ := Prod.mk.inj h
        show combinatoricsGraphDef_30 P σ.n ω.2.1 = combinatoricsGraphDef_30 P σ.n ω'.2.1
        funext q'
        by_cases hq' : q' ∈ P
        · rw [abelian_heights_iff_of_prime_spectrum_lem_16 q' σ.n _ _ hq']
          have := (abelian_heights_iff_of_prime_spectrum_lem_16 q' σ.n _ _ hq').1 (congrFun h12 q')
          have e : ω.2.1 - ω'.2.1 = -(ω.1 - ω'.1) := by linear_combination h_step_hyp_13094
          rw [e]
          exact neg_mem this
        · simp [combinatoricsGraphDef_30, hq'])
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
  have h_eq_hyp_1620 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - IsPrimeSpectrumLogIffPred K₁ ≤
      σ.tensorLiouvilleDef_76 P B C - τ₁.tensorLiouvilleDef_76 P B C := by
    have hp1 : σ.tensorLiouvilleDef_76 P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) +
        μ.abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) := rfl
    have hp2 : τ₁.tensorLiouvilleDef_76 P B C = μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P n' ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P n' ω.2.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.1) (fun ω => Quotient.mk σ.lam ω.1) +
        μ.abelianHeightsDef_846 (fun ω => ω.2.2) (fun ω => Quotient.mk mu' ω.2.2) +
        μ.abelianHeightsDef_846 (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk F' (ω.1, ω.2.2)) := rfl
    have g1 := (hE μ (fun ω => ω.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.1) (fun ω => combinatoricsGraphDef_30 P n' ω.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_step_hyp_14118 _ _ h).1)
    have g2 := (hE μ (fun ω => ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) (fun ω => combinatoricsGraphDef_30 P n' ω.2.1) hμ).2.2.2.1
      (fun ω _ ω' _ h => (h_step_hyp_14118 _ _ h).1)
    have artin_galois_eq_lem_10278 := (hE μ (fun ω => ω.2.2) (fun ω => Quotient.mk σ.mu ω.2.2) (fun ω => Quotient.mk mu' ω.2.2)
      hμ).2.2.2.1 (fun ω _ ω' _ h => by
        have hr : mu'.r ω.2.2 ω'.2.2 := Quotient.exact h
        exact Quotient.sound hr.1)
    have artin_galois_eq_lem_1364 := abelian_heights_le_lem_126 hE μ hμ (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2))
      (fun ω => Quotient.mk F' (ω.1, ω.2.2)) (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω _ ω' _ h => by
        have hr : F'.r (ω.1, ω.2.2) (ω'.1, ω'.2.2) := Quotient.exact h
        have norm_le_lem_480 : h_step_hyp_54740 (ω.1, ω.2.2) = h_step_hyp_54740 (ω'.1, ω'.2.2) := hr.2
        show (Quotient.mk σ.F (ω.1, ω.2.2), h_step_hyp_54740 (ω.1, ω.2.2)) = (Quotient.mk σ.F (ω'.1, ω'.2.2), h_step_hyp_54740 (ω'.1, ω'.2.2))
        rw [Quotient.sound (s := σ.F) hr.1, norm_le_lem_480])
    have artin_galois_eq_lem_4184 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) ≤
        μ.abelianHeightsDef_846 (fun ω => artinGaloisDef_40 q m Δ ω.2.2) (fun ω => (Quotient.mk σ.F (ω.1, ω.2.2), ω.1 * ω.2.2)) :=
      abelian_heights_le_lem_790 hE μ hμ _ _ _ fun ω _ ω' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨-, h12⟩ := Prod.mk.inj h1
        have h2' : artinGaloisDef_40 q m Δ ω.2.2 = artinGaloisDef_40 q m Δ ω'.2.2 := h2
        have h_eq_hyp_6714 : ω.1 * ω.2.2 = ω'.1 * ω'.2.2 := h12
        show (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2)) =
          (artinGaloisDef_40 q m Δ ω'.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω'.2.2) (ω'.1 * ω'.2.2))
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
  have h_le_hyp_14860 : 0 ≤ val_fld_1698 :=
    le_trans (hE μ (fun ω => absPrimeSpectrumDef q (σ.n q + lift Δ) ω.2.1) (fun ω => combinatoricsGraphDef_30 P σ.n ω.2.1) (fun ω => ω) hμ).1 hy
  by_cases hlt : τ₁.tensorLiouvilleDef_76 P B C < σ.tensorLiouvilleDef_76 P B C
  · have hc : ¬ (σ.IsLogPrimeEqPred P B C - τ₁.IsLogPrimeEqPred P B C ≤ ε * (σ.tensorLiouvilleDef_76 P B C - τ₁.tensorLiouvilleDef_76 P B C)) :=
      fun h => h_step_hyp_49282 ⟨core_arithmetic_exists_lem_630, h, Or.inl hlt⟩
    rw [not_le] at hc
    have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_1620 hε.le
    have h2 : μ.abelianHeightsDef_846 (fun ω => (artinGaloisDef_40 q m Δ ω.2.2, absPrimeSpectrumDef q (σ.n q + lift Δ + artinGaloisDef_40 q m Δ ω.2.2) (ω.1 * ω.2.2))) (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) - IsPrimeSpectrumLogIffPred K₁ < (IsPrimeSpectrumLogIffPred K₁ + val_fld_1698) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    linarith
  · rw [not_lt] at hlt
    have : 0 ≤ (IsPrimeSpectrumLogIffPred K₁ + val_fld_1698) / ε := div_nonneg (by linarith) hε.le
    linarith

end Corollaries.SumProduct.AbelianHeightsLawsNs4
