module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart55
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart39
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ExpLe348

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def IsAbsLePred52 {κ : Type} {Ps : Finset (CoreArithmeticNs226 L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : ArtinGaloisStruct538 κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem artin_galois_le_lem_1286 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ sc₂ : CoreArithmeticNs3364, IsArtinGaloisLePred184 w sc sc₂ g c₂ cF → ∀ sc₁ : CoreArithmeticNs3364,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (convexMeasureDef_462 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], ConvexMeasureNs1910 sc.n a →
        (coreArithmeticDef_1476 g sc.T).CoreArithmeticNs2604 a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.ConvexMeasureNs1206 sc₁ convexMeasureDef_462 N a, ∀ X', MatrixLinearNs1134 X' → w.ConvexMeasureNs14 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : ArtinGaloisStruct538 κ Ps sc.n, NeZero (absDef_88 (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.ConvexMeasureNs1988 sc₂ (ArtinGaloisStruct538 κ Ps sc.n) (absDef_88 (Ps := Ps) g sc.T sc.n q) (absDef_386 g σ sc.n iA artinGaloisDef_970 S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : towerBound → convexMeasureDef_696 w.D (q α)), Λ.part (Sum.inl α) X' = w.mvpoly_poly_matrix_eq_lem_62 (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : towerBound → convexMeasureDef_696 w.D (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr x))), MatrixLinearNs1134 X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = core_arithmetic_prop_lem_1546 Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (ConvexMeasureConeNs14 (y τ') ∧ w.ConvexMeasureNs14 (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs2222.artin_galois_le_lem_3710 (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee h_step_hyp_40434 hG₂
    diff_on_diff_exists_lem_8 h_eq_hyp_5496 coeff_ne_zero_of_val_lem => ?_⟩
  haveI := coeff_ne_zero_of_val_lem
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).log_le_fld_12
  obtain ⟨prod_prop_lem, h_step_hyp_57970, hcard, h_step_hyp_60940⟩ := hc₀ c hc w sc g σ κ iA artinGaloisDef_970 S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, h_eq_hyp_428, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, h_card_lt_hyp_14⟩ := hI
  obtain ⟨hω₁, hn₁, h_lt_hyp_32, h_eq_hyp_166⟩ := h₁
  have hW₂ : w.ArtinGaloisNs2642 c₂ sc₂ (coreArithmeticDef_1476 g sc.T) sc₂.T := h_card_lt_hyp_14.2
  have hω : w.ArtinGaloisNs846 sc₂.ω := hW₂.2.1.artin_galois_le_lem_506
  have hW : w.ArtinGaloisNs2642 c sc g sc.T := h.exp_eventually_lem_18.2
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := hW.2.2
  let injSumDef_2 : Finset (ArtinGaloisStruct538 κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => IsAbsLePred52 σ sc.n i.1
  have ha0 : ∀ i ∉ injSumDef_2, absDef_386 g σ sc.n iA artinGaloisDef_970 S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ IsAbsLePred52 σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [absDef_386, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact ArtinGaloisNs830.artin_galois_prop_lem_1698 σ iA artinGaloisDef_970 S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
  have h_eq_hyp_502 : ∀ α τ', ∃ J' : w.ConvexMeasureNs1206 sc₁ τ' (q α) ((artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594),
      J'.Y = (J α τ').Y := fun α τ' =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α τ') hω₁ hn₁ h_lt_hyp_32 h_eq_hyp_166 hT hee h_step_hyp_40434 (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, h_eq_hyp_166, hn₁]; exact prod_prop_lem α)
  have h_step_hyp_31638 : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.ConvexMeasureNs1206 sc₁ τ' (absDef_88 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (absDef_386 g σ sc.n iA artinGaloisDef_970 S (Sum.inr x, τ')),
        ∀ X', MatrixLinearNs1134 X' → w.ConvexMeasureNs14 (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    h_eq_hyp_5496 τ' _ _ (ArtinGaloisNs830.artin_galois_prop_lem_1568 σ iA artinGaloisDef_970 S h.depth sc.core_arithmetic_le_lem_838 x τ')
      (ArtinGaloisNs830.artin_galois_prop_lem_368 σ iA artinGaloisDef_970 S sc.T x τ') (ArtinGaloisNs830.artin_galois_prop_lem_3104 σ iA artinGaloisDef_970 S x τ')
      (h_step_hyp_57970 x).1 (h_step_hyp_57970 x).2
  let h_step_hyp_36932 : ∀ (γ : ArtinGaloisStruct538 κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.ConvexMeasureNs1206 sc₁ τ' (absDef_88 (Ps := Ps) g sc.T sc.n q γ) (absDef_386 g σ sc.n iA artinGaloisDef_970 S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.ConvexMeasureNs1206 sc₁ τ' (absDef_88 (Ps := Ps) g sc.T sc.n q γ) (absDef_386 g σ sc.n iA artinGaloisDef_970 S (γ, τ')))
      (fun α => (h_eq_hyp_502 α τ').choose) (fun x => (h_step_hyp_31638 x τ').choose) γ
  let matrixLinearDef_602 : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc₁ i.1.2 (absDef_88 (Ps := Ps) g sc.T sc.n q i.1.1) (absDef_386 g σ sc.n iA artinGaloisDef_970 S i.1) :=
    fun i => h_step_hyp_36932 i.1.1 i.1.2
  have h_step_hyp_23722 : (injSumDef_2.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : injSumDef_2.card ≤ Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (injSumDef_2.card : ℝ) ≤ (Fintype.card (ArtinGaloisStruct538 κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, h_le_hyp_1830, ho, hc⟩ := ArtinGaloisNs904.exp_le_lem_348 sc.artin_galois_le_lem_1846 hT₂ he₁ he₂ sc₂.tot_deg_le_lem_36 h_step_hyp_23722
    h_step_hyp_60940 prop_fld_2202 (by linarith [sc₁.polynomial_rings_le_lem_1844, sc₁.artin_galois_le_lem_1846]) hG₂
  have hst : ∀ i : ArtinGaloisStruct538 κ Ps sc.n × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 sc₂.n (absDef_386 g σ sc.n iA artinGaloisDef_970 S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').convex_measure_eq_lem_2594
    · rw [hn₂]; exact ArtinGaloisNs830.artin_galois_prop_lem_1568 σ iA artinGaloisDef_970 S h.depth sc.core_arithmetic_le_lem_838 x τ'
  obtain ⟨Λ, core_arithmetic_le_lem_6836, witt_subspace_eq_zero_lem_174⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1988.artin_galois_prop_of_card_lem_14 w (sc := sc₂) (sc' := sc₁) injSumDef_2 ha0 matrixLinearDef_602 hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (h_eq_hyp_166.trans h_eq_hyp_428.symm) hT₁.ge hst hε he diff_on_diff_exists_lem_8 hN hG h_le_hyp_1830
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => witt_subspace_eq_zero_lem_174 _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (core_arithmetic_le_lem_6836 (Sum.inl α) X').trans ?_
    unfold CombinatoricsGraphNs232.artinGaloisDef_1486 CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
    refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ injSumDef_2 from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (h_eq_hyp_502 α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.artinGaloisDef_1486 injSumDef_2 matrixLinearDef_602 (Sum.inr x) X' from core_arithmetic_le_lem_6836 _ X']
    unfold CombinatoricsGraphNs232.artinGaloisDef_1486
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ injSumDef_2
    · right
      simp only [dif_pos hm]
      exact ⟨(matrixLinearDef_602 ⟨_, hm⟩).coreArithmeticDef_824 X' hX', (h_step_hyp_31638 x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
