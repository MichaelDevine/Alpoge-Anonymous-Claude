module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod52
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
import Proofs.ConvexMeasure.IndepFramesSurjective
import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

open Classical in
private theorem core_arithmetic_prop_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) (u : M.F) (r : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) ^ 2 + 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) u (zmodDef_324 N z) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update z v u) r) ^ 2 := by
  have H := convex_measure_prop_of_zmod_lem_242 N z
  have H' := convex_measure_prop_of_zmod_lem_242 (insert v N) (Function.update z v u)
  have hs := H'.coreArithmeticDef_2430 H.fin
  have hsum : ∑ w ∈ insert v N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w) (Function.update z v u w) (zmodDef_324 N z) =
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) u (zmodDef_324 N z) + ∑ w ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w) (z w) (zmodDef_324 N z) := by
    have h_prod_mem_hyp_4 : ∑ w ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w) (Function.update z v u w) (zmodDef_324 N z) =
        ∑ w ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p w) (z w) (zmodDef_324 N z) :=
      Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw core_arithmetic_eq_lem_15176)]
    rw [Finset.sum_insert core_arithmetic_eq_lem_15176, Function.update_self, h_prod_mem_hyp_4]
  have he := H.eq
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at hs he
  rw [Finset.sum_map] at hs he
  simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at hs he
  rw [hsum] at hs
  have h1 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z r) = norm_integral_eq_of_measurable_lem (zmodDef_324 N z) := by rw [← convex_measure_prop_of_zmod_lem_106 N z r, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  have h2 : norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update z v u) r) =
      norm_integral_eq_of_measurable_lem (zmodDef_324 (insert v N) (Function.update z v u)) := by
    rw [← convex_measure_prop_of_zmod_lem_106 _ _ r, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  rw [h1, h2]
  nlinarith [sq_nonneg (dist (zmodDef_324 N z) (zmodDef_324 (insert v N) (Function.update z v u)))]

private theorem core_arithmetic_eq_of_prime_zmod_lem_20 {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p)))
    {z z' : OnePoint (ZMod p) → M.F} (h : ∀ v ∈ N, z v = z' v) : zmodDef_324 N z = zmodDef_324 N z' := by
  have hd := (convex_measure_prop_of_zmod_lem_242 N z).integral_le_lem (convex_measure_prop_of_zmod_lem_242 N z')
  rw [Finset.sum_map] at hd
  simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at hd
  rw [Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176, dist_self]] at hd
  exact dist_le_zero.1 hd

private theorem core_arithmetic_eq_of_prime_zmod_lem_6 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω α => zmodZmodDef_24 E i j c α ω := by
  let g : (σ → ZMod (p ^ n)) →+ (σ → ZMod (p ^ n)) :=
    { toFun := fun y => Function.update y i (y i + c * y j)
      map_zero' := by
        funext α
        by_cases h : α = i <;> simp [h]
      map_add' := fun y y' => by
        funext α
        by_cases h : α = i <;> (simp [h]; try ring) }
  have hg : Function.Surjective g := fun y => ⟨Function.update y i (y i - c * y j), by
    funext α
    by_cases h : α = i
    · subst h
      simp [g, Function.update_of_ne hij.symm]
    · simp [g, Function.update_of_ne h]⟩
  have h := hE.comp (convex_measure_prop_of_surj_lem_8 g hg)
  convert h using 1
  funext ω α
  by_cases h' : α = i
  · subst h'
    simp [zmodZmodDef_24, g]
  · simp [zmodZmodDef_24, g, Function.update_of_ne h']

private theorem core_arithmetic_prop_of_prime_zmod_lem_12 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E i) (E j)) :=
  hE.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) i).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) j)) fun q =>
      ⟨Function.update (fun _ => q.2) i q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hij.symm])⟩)

private theorem zmod_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {i j : σ}
    {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (hij : i ≠ j) {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) (x : ZMod p) :
    IsPrimeExistsPred20 (zmodDef_344 S n b E i j) (x : OnePoint (ZMod p)) =
      zmodDef_164 S n (b i) (b j) (E i) (E j) (x : OnePoint (ZMod p)) ⊞₂
        ideal_mem_of_mvpoly_poly_lem S n (fun α : {α // ¬(α = i ∨ α = j)} => b α.1) (fun ω α => E α.1 ω) := by
  set c : ZMod (p ^ n) := ((x.val : ℤ) : ZMod (p ^ n)) with hc
  have hF := core_arithmetic_eq_of_prime_zmod_lem_6 hE hij c
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => zmodZmodDef_24 E i j c α ω) hF
  set u : σ → W.M.F := fun α => primeZmodDef_20 S n (b α) fun ω => zmodZmodDef_24 E i j c α ω with h_step_hyp_27284
  have hu : ∀ α, u α ∈ ℒ := fun α => hmem α _ (abs_mem_lem_258 S (hb α))
  let P : σ → Prop := fun α => ¬(α = i ∨ α = j)
  have huniv : (Finset.univ : Finset σ) =
      insert i (insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P))) := by
    ext α
    by_cases h1 : α = i <;> by_cases h2 : α = j <;> simp [P, h1, h2]
  have hj : j ∉ (Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P) := by simp [P]
  have hi : i ∉ insert j ((Finset.univ : Finset {α // P α}).map (Function.Embedding.subtype P)) := by
    simp [P, hij]
  have val_fld_5684 : IsPrimeExistsPred20 (zmodDef_344 S n b E i j) (x : OnePoint (ZMod p)) = core_arithmetic_prop_lem_1546 Finset.univ u := rfl
  have hui : u i = primeZmodDef_20 S n (b i) (absZmodDef_14 (E i) (E j) (x : OnePoint (ZMod p))) := by
    have : (fun ω => zmodZmodDef_24 E i j c i ω) = absZmodDef_14 (E i) (E j) (x : OnePoint (ZMod p)) := by
      funext ω
      simp [zmodZmodDef_24, absZmodDef_14, c]
    simp only [u, this]
  have h_val_hyp_190 : u j = primeZmodDef_20 S n (b j) (E j) := by
    simp only [u, zmodZmodDef_24, Function.update_of_ne hij.symm]
  have complex_analytic_ne_zero_lem_68 : (fun a : {α // P α} => u ((Function.Embedding.subtype P) a)) = fun a : {α // P α} => primeZmodDef_20 S n (b a.1) fun ω => E a.1 ω := by
    funext a
    have ha : a.1 ≠ i := fun h => a.2 (Or.inl h)
    simp only [Function.Embedding.subtype_apply, u, zmodZmodDef_24, Function.update_of_ne ha]
  rw [val_fld_5684, huniv, convex_measure_eq_lem_5106 h_step_hyp_57356 hi (fun α _ => hu α), convex_measure_eq_lem_5106 h_step_hyp_57356 hj (fun α _ => hu α),
    h_step_hyp_57356.core_arithmetic_eq_lem_5520 _ (fun α _ => hu _), ← h_step_hyp_57356.convex_measure_eq_lem_18 (hu i) (hu j) (h_step_hyp_57356.core_arithmetic_mem_lem_430 fun α _ => hu _), complex_analytic_ne_zero_lem_68, hui, h_val_hyp_190]
  rfl


variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (i j : σ)
  (b : σ → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

open Classical in
theorem core_arithmetic_prop_of_card_zmod_lem (hW : IsConvexMeasureIffPred8) (hij : i ≠ j) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (hint : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ))
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (E : σ → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω)
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 (E i) (E j) v L L')
    {Δ' : Type} {Z' : towerBound → Δ'} (hZ' : Indep L Z') (A : Finset σ) (h_submodule_hyp_62 : i ∉ A) (h_coeff_ne_zero_hyp_6 : j ∉ A)
    (hA : ∀ α ∈ A, ∃ (Δ : Type) (h_step_hyp_30322 : towerBound → Δ), Indep (E α) h_step_hyp_30322 ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 L Z') (mvpoly_poly_eq_lem_28 (E α) h_step_hyp_30322) ∧
      IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (E α) h_step_hyp_30322) (mvpoly_poly_eq_lem_28 L Z'))
    (t : ℝ≥0) (r : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) r) ^ 2 +
            2 * (t * mass_2 p n (primeSumZmodDef_8 N (fun _ => b i) fun _ => b j) +
              ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => b i) - fun _ => b j) m))
                (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) +
              N.card * t * ∑ α ∈ A, mass_2 p n (b α) -
              3 * t * IsCardSumPrimeEqZeroPred p n N (fun _ => b i) (fun _ => b j) / (N.card - 2)) ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert v N) (Function.update (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) v
        (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z'))) r) ^ 2 := by
  classical
  set P : σ → Prop := fun α => ¬(α = i ∨ α = j) with hP
  set CoreArithmeticNs1934 : towerBound → {α // P α} → ZMod (p ^ n) := fun ω α => E α.1 ω with h_step_hyp_32580
  set y₀ : W.M.F := ideal_mem_of_mvpoly_poly_lem S n (fun α : {α // P α} => b α.1) CoreArithmeticNs1934 with h_step_hyp_57662
  have h_abs_hyp_6 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E i) (E j)) := core_arithmetic_prop_of_prime_zmod_lem_12 hE hij
  have h_step_hyp_21332 : MatrixLinearNs1134 CoreArithmeticNs1934 := (convex_measure_eq_lem_2132 hE fun α => α = i ∨ α = j).snd
  have hind : Indep (mvpoly_poly_eq_lem_28 (E i) (E j)) CoreArithmeticNs1934 := by
    refine core_arithmetic_eq_of_zmod_lem_44 hE (fun α => α = i ∨ α = j) (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [mvpoly_poly_eq_lem_28, h i (Or.inl rfl), h j (Or.inr rfl)]
    · funext a
      exact h a.1 a.2
  have h_step_hyp_29220 : ∀ α : {α // P α}, ConvexMeasureNs1910 n (b α.1) := fun α => hb α.1
  have hy₀ : ConvexMeasureConeNs14 y₀ ∧ ConvexMeasureConeNs2 CoreArithmeticNs1934 y₀ := ⟨(convex_measure_eq_lem_2708 S h_step_hyp_29220).coreArithmeticDef_824 CoreArithmeticNs1934 h_step_hyp_21332, convex_measure_eq_lem_2588 S h_step_hyp_29220 h_step_hyp_21332⟩
  have h_step_hyp_43784 := (card_eq_zero_lem_56 (N := N) hW (hb i) (hb j) hint hk hd).1
  have hC := sum_mem_of_card_lem_16 S (a := fun _ => b i) (c := fun _ => b j) hW (fun _ => hb i) (fun _ => hb j)
    (fun _ => hint) h_step_hyp_43784 hk h_abs_hyp_6 hind hy₀ core_arithmetic_eq_lem_15176 hF t hZ'
  have h_mem_hyp_2010 : zmodDef_52 S n N (fun _ => b i) (fun _ => b j) y₀ (E i) (E j) =
      zmodDef_324 N (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) := by
    refine core_arithmetic_eq_of_prime_zmod_lem_20 N fun w hw => ?_
    induction w using OnePoint.rec with
    | infty => exact absurd hw h_step_hyp_51838
    | coe x => exact (zmod_eq_of_prime_lem_6 S hb hij hE x).symm
  have h_eq_hyp_1620 := core_arithmetic_prop_of_prime_zmod_lem N (IsPrimeExistsPred20 (zmodDef_344 S n b E i j)) core_arithmetic_eq_lem_15176 (t • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) r
  have hip : ∑ α ∈ A, mass_2 p n (b α) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) y₀ := by
    have h_mem_hyp_862 : Loc (mvpoly_poly_eq_lem_28 L Z') := Loc.mvpoly_poly_eq_lem_28 hZ'.1 hZ'.2.1
    have h_step_hyp_15458 : ConvexMeasureNs956 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) := (convex_measure_eq_lem_6708 h_mem_hyp_862).convex_measure_eq_lem_7594 h_mem_hyp_862
    have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 (E α) := fun α => ((convex_measure_iff_lem_316 (E := E)).1 hE).1 α
    set g : {α // P α} → ℝ := fun a => tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 L Z')) (primeZmodDef_20 S n (b a.1) fun ω => E a.1 ω) with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => by
      simp only [hg]
      rw [convex_measure_eq_lem_500]
      exact core_arithmetic_lt_lem_72 S (hb a.1) (h_eq_hyp_4118 a.1) h_step_hyp_15458
    have hgA : ∀ a : {α // P α}, a.1 ∈ A → g a = mass_2 p n (b a.1) := by
      intro a ha
      obtain ⟨Δ, h_step_hyp_30322, h_step_hyp_9144, h1, h2⟩ := hA a.1 ha
      simp only [hg]
      rw [convex_measure_eq_lem_5488 h1 h2]
      exact convex_measure_eq_lem_1614 S (hb a.1) (h_eq_hyp_4118 a.1) h_step_hyp_9144
    have hsub : ∑ α ∈ A, mass_2 p n (b α) = ∑ a ∈ A.subtype P, g a := by
      rw [Finset.sum_congr rfl fun a ha => hgA a (Finset.mem_subtype.1 ha),
        Finset.sum_subtype_eq_sum_filter (fun α => mass_2 p n (b α)),
        Finset.filter_true_of_mem fun α hα => ?_]
      rintro (h | h)
      · exact h_submodule_hyp_62 (h ▸ hα)
      · exact h_coeff_ne_zero_hyp_6 (h ▸ hα)
    rw [hsub]
    refine (Finset.sum_le_univ_sum_of_nonneg hg0).trans ?_
    exact abs_sum_le_lem_160 _ Finset.univ _
  rw [h_mem_hyp_2010] at hC
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ N.card * t := by positivity
  have := mul_le_mul_of_nonneg_left hip core_arithmetic_exists_lem_758
  linarith

end AnalyticZeroFree
