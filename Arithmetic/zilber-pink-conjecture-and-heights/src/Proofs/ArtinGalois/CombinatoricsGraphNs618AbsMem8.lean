module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsEq290
import Proofs.ArtinGalois.CombinatoricsGraphNs618Abs476
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic3990
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem abs_mem_lem_8 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : h.W.M.F) ∧ ConvexMeasureConeNs14 (0 : h.W.M.F) :=
  (core_arithmetic_mem_lem_642 h Z).zero

theorem convex_measure_eq_zero_lem_266 (x : h.W.M.F) : tensorLiouvilleDef_126 x x = norm_integral_eq_of_measurable_lem x ^ 2 := by
  unfold tensorLiouvilleDef_126
  rw [dist_self]
  ring

theorem convex_measure_eq_zero_lem_1076 (x : h.W.M.F) : tensorLiouvilleDef_126 x 0 = 0 := by
  unfold tensorLiouvilleDef_126 norm_integral_eq_of_measurable_lem
  rw [dist_self]
  ring

theorem artin_galois_eq_lem_3768 {Γ₁ Γ₂ : Type} {Z₁ : towerBound → Γ₁} {Z₂ : towerBound → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : ConvexMeasureConeNs2 Z₁ a ∧ ConvexMeasureConeNs14 a) (ha' : ConvexMeasureConeNs2 Z₁ a' ∧ ConvexMeasureConeNs14 a') (hb : ConvexMeasureConeNs2 Z₂ b ∧ ConvexMeasureConeNs14 b) (hb' : ConvexMeasureConeNs2 Z₂ b' ∧ ConvexMeasureConeNs14 b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : CombinatoricsGraphNs454 fun _ : Unit => mvpoly_poly_eq_lem_28 Z₁ Z₂ := by
    refine ⟨fun _ => Loc.mvpoly_poly_eq_lem_28 hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := core_arithmetic_eq_lem_24282 hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have coeff_ne_zero_of_val_lem : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := sum_eq_lem_1954 h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [ConvexMeasureNs878.convex_measure_eq_lem_6586 coeff_ne_zero_of_val_lem, Finset.sum_pair coeff_ne_zero_of_val_lem, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem artin_galois_eq_lem_8884 {Γ₁ Γ₂ : Type} {Z₁ : towerBound → Γ₁} {Z₂ : towerBound → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : ConvexMeasureConeNs2 Z₁ a ∧ ConvexMeasureConeNs14 a) (ha' : ConvexMeasureConeNs2 Z₁ a' ∧ ConvexMeasureConeNs14 a') (hb : ConvexMeasureConeNs2 Z₂ b ∧ ConvexMeasureConeNs14 b) (hb' : ConvexMeasureConeNs2 Z₂ b' ∧ ConvexMeasureConeNs14 b') :
    tensorLiouvilleDef_126 (a ⊞₂ b) (a' ⊞₂ b') = tensorLiouvilleDef_126 a a' + tensorLiouvilleDef_126 b b' := by
  have h1 := (artin_galois_eq_lem_3768 h hi ha ha' hb hb').1
  have h2 := (artin_galois_eq_lem_3768 h hi ha (abs_mem_lem_8 h Z₁) hb (abs_mem_lem_8 h Z₂)).1
  have h3 := (artin_galois_eq_lem_3768 h hi ha' (abs_mem_lem_8 h Z₁) hb' (abs_mem_lem_8 h Z₂)).1
  simp only [convex_measure_eq_lem_2852] at h2 h3
  simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  rw [h1, h2, h3]
  ring

theorem sum_eq_lem_1998 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_eq_hyp_9606 : ∀ k, towerBound → Γ k} (hX : CombinatoricsGraphNs454 h_eq_hyp_9606)
    (a b : κ → h.W.M.F) (ha : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (a k) ∧ ConvexMeasureConeNs14 (a k)) (hb : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (b k) ∧ ConvexMeasureConeNs14 (b k)) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ a) (core_arithmetic_prop_lem_1546 Finset.univ b) = ∑ k, tensorLiouvilleDef_126 (a k) (b k) := by
  have hz : core_arithmetic_prop_lem_1546 Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold core_arithmetic_prop_lem_1546
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2852]
  have h0 : ∀ k, ConvexMeasureConeNs2 (h_eq_hyp_9606 k) (0 : h.W.M.F) ∧ ConvexMeasureConeNs14 (0 : h.W.M.F) := fun k => abs_mem_lem_8 h (h_eq_hyp_9606 k)
  have h1 := sum_eq_lem_2044 h hX a b ha hb
  have h2 := sum_eq_lem_2044 h hX a (fun _ => 0) ha h0
  have h3 := sum_eq_lem_2044 h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs318

namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

variable {sc : CoreArithmeticNs3364} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.PolynomialRingsNs1196 sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, towerBound → convexMeasureDef_696 w.D (M k)) (V : ∀ k, towerBound → Θ k) {Δ : Type} (Z : towerBound → Δ)
  (S : w.W.M.F)

theorem CombinatoricsGraphNs232.artin_galois_eq_lem_8628 (hX : ∀ k, MatrixLinearNs1134 (X k)) :
    (∀ k, ConvexMeasureConeNs2 (X k) (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) ∧ ConvexMeasureConeNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k))) ∧
      ConvexMeasureConeNs2 (fun o k => X k o) (w.artinGaloisDef_958 J X) ∧ ConvexMeasureConeNs14 (w.artinGaloisDef_958 J X) := by
  have hk : ∀ k, ConvexMeasureConeNs2 (X k) (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) ∧ ConvexMeasureConeNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) := fun k =>
    (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (X k)).core_arithmetic_prop_lem_1546 fun τ' _ =>
      ⟨(CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_eq_lem_1910 w (J k τ').toArtinGaloisNs814).eqv.polynomial_rings_exists_lem (hX k),
        (CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_eq_lem_1910 w (J k τ').toArtinGaloisNs814).coreArithmeticDef_824 _ (hX k)⟩
  exact ⟨hk, (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs (fun o k => X k o)).core_arithmetic_prop_lem_1546 fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem CombinatoricsGraphNs232.artin_galois_eq_lem_2406 (h_step_hyp_5732 : MatrixLinearNs1134 fun o k => (X k o, V k o)) :
    (ConvexMeasureConeNs2 (fun o k => (X k o, V k o)) (w.artinGaloisDef_958 J X) ∧ ConvexMeasureConeNs14 (w.artinGaloisDef_958 J X)) ∧
      (ConvexMeasureConeNs2 (fun o k => (X k o, V k o)) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o) ∧ ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (ConvexMeasureConeNs2 (fun o k => X k o) (w.artinGaloisDef_958 J X) ∧ ConvexMeasureConeNs14 (w.artinGaloisDef_958 J X)) ∧
      (ConvexMeasureConeNs2 (fun o k => V k o) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o) ∧ ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := convex_measure_iff_lem_316.mp h_step_hyp_5732
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := fun k => CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := X k) (E' := V k) (hU k)
  have hy := (w.artin_galois_eq_lem_8628 J X h_step_hyp_7792).2
  have h_step_hyp_31534 : IsConvexMeasureEqPred184 (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have h_le_hyp_4984 : IsConvexMeasureEqPred184 (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have h_step_hyp_53104 : Loc (fun o k => V k o) := Loc.convex_measure_eq_lem_7476 h_step_hyp_5732.1 h_le_hyp_4984
  have h_step_hyp_47076 : ConvexMeasureConeNs2 (fun o k => V k o) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o) ∧ ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o k => V k o) :=
    ⟨convex_measure_eq_lem_6708 h_step_hyp_53104, convex_measure_eq_lem_3042 h_step_hyp_53104⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    core_arithmetic_eq_lem_16958 hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono h_step_hyp_31534, hy.2⟩, ⟨h_step_hyp_47076.1.mono h_le_hyp_4984, h_step_hyp_47076.2⟩, hind, hy, h_step_hyp_47076, h_step_hyp_53104⟩

theorem CombinatoricsGraphNs232.artin_galois_eq_lem_6798 (h_step_hyp_5732 : MatrixLinearNs1134 fun o k => (X k o, V k o)) (IsConvexMeasureExistsPred82 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : ConvexMeasureConeNs14 S ∧ ConvexMeasureConeNs2 Z S) :
    (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) ⊞₂ S = (w.artinGaloisDef_958 J X ⊞₂ S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o) := by
  obtain ⟨hyA, h_step_hyp_12652, -⟩ := w.artin_galois_eq_lem_2406 J X V h_step_hyp_5732
  have key := (ArtinGaloisNs318.artin_galois_eq_lem_3768 w.toConvexMeasureReductionNs IsConvexMeasureExistsPred82 hyA h_step_hyp_12652 ⟨hS.2, hS.1⟩ (ArtinGaloisNs318.abs_mem_lem_8 w.toConvexMeasureReductionNs Z)).2
  simp only [convex_measure_eq_lem_2852] at key
  exact key.symm

theorem CombinatoricsGraphNs232.log_card_sum_le_lem_66 (h_step_hyp_5732 : MatrixLinearNs1134 fun o k => (X k o, V k o)) (IsConvexMeasureExistsPred82 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : ConvexMeasureConeNs14 S ∧ ConvexMeasureConeNs2 Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o))) ≤ θ) :
    tensorLiouvilleDef_126 ((w.artinGaloisDef_958 J X ⊞₂ S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o))
             (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.artin_galois_eq_lem_6798 J X V Z S h_step_hyp_5732 IsConvexMeasureExistsPred82 hS]
  obtain ⟨hU, hE⟩ := convex_measure_iff_lem_316.mp h_step_hyp_5732
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := fun k => CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := X k) (E' := V k) (hU k)
  have h_step_hyp_24176 : ∀ k, Indep (X k) (V k) := fun k => MatrixLinearNs1134.mvpoly_poly_val_le_lem (E := X k) (E' := V k) (hU k)
  have h_step_hyp_40738 := (w.artin_galois_eq_lem_8628 J X h_step_hyp_7792).1
  obtain ⟨hyA, h_step_hyp_12652, -⟩ := w.artin_galois_eq_lem_2406 J X V h_step_hyp_5732
  have hiv : ∀ k, IsConvexMeasureEqPred184 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, hω]
  have h_eq_hyp_134 : ∀ k, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have h_step_hyp_38376 : ∀ k, IsConvexMeasureEqPred184 (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, IsConvexMeasureEqPred184 (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have h_step_hyp_53104 : ∀ k, Loc (V k) := fun k => Loc.convex_measure_eq_lem_7476 (hLE k) (h_step_hyp_38376 k)
  have h_finrank_hyp_62 : ∀ k, Loc (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k)) := fun k =>
    Loc.convex_measure_eq_lem_7476 (hLE k) (h_eq_hyp_134 k)
  have h_eq_hyp_9294 : ∀ k, Loc (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) := fun k => Loc.convex_measure_eq_lem_7476 (h_step_hyp_7792 k).1 (hiv k)
  have h_lin_indep_hyp_92 : CombinatoricsGraphNs454 V := core_arithmetic_prop_lem_3990 hE h_step_hyp_38376
  have h_step_hyp_49654 : CombinatoricsGraphNs454 fun k => mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k) :=
    core_arithmetic_prop_lem_3990 hE h_eq_hyp_134
  have h_step_hyp_47076 : IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o) = core_arithmetic_prop_lem_1546 Finset.univ fun k => IsMvpolyPolyIdealEqZeroPred12 w.W (V k) :=
    (artin_galois_eq_lem_10080 w.toConvexMeasureReductionNs h_lin_indep_hyp_92 h_step_hyp_53104).symm
  have hF' : IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o), V k o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k)) :=
    (artin_galois_eq_lem_10080 w.toConvexMeasureReductionNs h_step_hyp_49654 h_finrank_hyp_62).symm
  have h_step_hyp_43500 : ∀ k, ConvexMeasureConeNs2 (fun o => (X k o, V k o)) (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) ∧ ConvexMeasureConeNs14 (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k)) := fun k =>
    ⟨(h_step_hyp_40738 k).1.mono (hXE k), (h_step_hyp_40738 k).2⟩
  have h_le_hyp_5604 : ∀ k, ConvexMeasureConeNs2 (fun o => (X k o, V k o)) (IsMvpolyPolyIdealEqZeroPred12 w.W (V k)) ∧ ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W (V k)) := fun k =>
    ⟨(convex_measure_eq_lem_6708 (h_step_hyp_53104 k)).mono (h_step_hyp_38376 k), convex_measure_eq_lem_3042 (h_step_hyp_53104 k)⟩
  have hP : w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k => w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (V k) := by
    rw [h_step_hyp_47076]
    exact artin_galois_eq_lem_5700 w.toConvexMeasureReductionNs hE _ _ h_step_hyp_43500 h_le_hyp_5604
  have hPc : ConvexMeasureConeNs2 (fun o k => (X k o, V k o)) (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) ∧
      ConvexMeasureConeNs14 (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) :=
    (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs _).box _ hyA _ h_step_hyp_12652
  have h_lt_hyp_752 : Loc (fun o k => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o), V k o)) :=
    Loc.convex_measure_eq_lem_7476 h_step_hyp_5732.1 fun ω ω' hω => funext fun k => h_eq_hyp_134 k ω ω' (congrFun hω k)
  have h_cont_hyp_196 : ConvexMeasureConeNs2 (fun o k => (X k o, V k o)) (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o), V k o))) ∧
      ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o), V k o))) :=
    ⟨(convex_measure_eq_lem_6708 h_lt_hyp_752).mono fun ω ω' hω => funext fun k => h_eq_hyp_134 k ω ω' (congrFun hω k), convex_measure_eq_lem_3042 h_lt_hyp_752⟩
  have e1 := ArtinGaloisNs318.artin_galois_eq_lem_8884 w.toConvexMeasureReductionNs IsConvexMeasureExistsPred82 hPc h_cont_hyp_196 ⟨hS.2, hS.1⟩ (ArtinGaloisNs318.abs_mem_lem_8 w.toConvexMeasureReductionNs Z)
  rw [convex_measure_eq_lem_2852, ArtinGaloisNs318.convex_measure_eq_zero_lem_1076, add_zero] at e1
  rw [e1, hP, hF']
  have h_ne_zero_hyp_1862 : ∀ k, ConvexMeasureConeNs2 (fun o => (X k o, V k o))
      (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k))) ∧
      ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k))) := fun k =>
    ⟨(convex_measure_eq_lem_6708 (h_finrank_hyp_62 k)).mono (h_eq_hyp_134 k), convex_measure_eq_lem_3042 (h_finrank_hyp_62 k)⟩
  rw [ArtinGaloisNs318.sum_eq_lem_1998 w.toConvexMeasureReductionNs hE _ _ (fun k => (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs _).box _ (h_step_hyp_43500 k) _ (h_le_hyp_5604 k))
    h_ne_zero_hyp_1862]
  have hk : ∀ k, tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 (J k) (X k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (V k))
      (IsMvpolyPolyIdealEqZeroPred12 w.W (mvpoly_poly_eq_lem_28 (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have h_eq_hyp_9254 : Indep (fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (w.artinGaloisDef_1058 1 (X k) o)) (V k) :=
      (h_step_hyp_24176 k).mono (hiv k) fun _ _ h => h
    rw [(convex_measure_eq_zero_lem_1022 (W := w.W) h_eq_hyp_9254).1]
    rw [ArtinGaloisNs318.artin_galois_eq_lem_8884 w.toConvexMeasureReductionNs (h_step_hyp_24176 k) (h_step_hyp_40738 k) ⟨convex_measure_eq_lem_6708 (h_eq_hyp_9294 k) |>.mono (hiv k), convex_measure_eq_lem_3042 (h_eq_hyp_9294 k)⟩
      ⟨convex_measure_eq_lem_6708 (h_step_hyp_53104 k), convex_measure_eq_lem_3042 (h_step_hyp_53104 k)⟩ ⟨convex_measure_eq_lem_6708 (h_step_hyp_53104 k), convex_measure_eq_lem_3042 (h_step_hyp_53104 k)⟩]
    rw [ArtinGaloisNs318.convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5852 (h_step_hyp_53104 k)]
    exact add_le_add (hθ k) (AnalyticZeroFree.log_card_sum_le_lem_20 (h_step_hyp_53104 k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem CombinatoricsGraphNs232.artin_galois_eq_lem_4294 (h_step_hyp_5732 : MatrixLinearNs1134 fun o k => (X k o, V k o)) (IsConvexMeasureExistsPred82 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : ConvexMeasureConeNs14 S ∧ ConvexMeasureConeNs2 Z S) :
    norm_integral_eq_of_measurable_lem ((w.artinGaloisDef_958 J X ⊞₂ S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) ^ 2 =
      norm_integral_eq_of_measurable_lem (w.artinGaloisDef_958 J X) ^ 2 + norm_integral_eq_of_measurable_lem S ^ 2 + H (fun o k => V k o) := by
  rw [← w.artin_galois_eq_lem_6798 J X V Z S h_step_hyp_5732 IsConvexMeasureExistsPred82 hS]
  obtain ⟨hyA, h_step_hyp_12652, hind, h_step_hyp_50516, h_step_hyp_40004, h_step_hyp_53104⟩ := w.artin_galois_eq_lem_2406 J X V h_step_hyp_5732
  have hPc : ConvexMeasureConeNs2 (fun o k => (X k o, V k o)) (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) ∧
      ConvexMeasureConeNs14 (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) :=
    (core_arithmetic_mem_lem_642 w.toConvexMeasureReductionNs _).box _ hyA _ h_step_hyp_12652
  have e1 := ArtinGaloisNs318.artin_galois_eq_lem_8884 w.toConvexMeasureReductionNs IsConvexMeasureExistsPred82 hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := ArtinGaloisNs318.artin_galois_eq_lem_8884 w.toConvexMeasureReductionNs hind h_step_hyp_50516 h_step_hyp_50516 h_step_hyp_40004 h_step_hyp_40004
  simp only [ArtinGaloisNs318.convex_measure_eq_zero_lem_266] at e1 e2
  rw [e1, e2, convex_measure_eq_lem_5852 h_step_hyp_53104]
  ring

theorem CombinatoricsGraphNs232.artin_galois_eq_lem_154 (h_step_hyp_5732 : MatrixLinearNs1134 fun o k => (X k o, V k o)) (IsConvexMeasureExistsPred82 : Indep (fun o k => (X k o, V k o)) Z)
    (hS : ConvexMeasureConeNs14 S ∧ ConvexMeasureConeNs2 Z S) :
    (w.artinGaloisDef_958 J X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o)) ⊞₂ S = (w.artinGaloisDef_958 J X ⊞₂ S) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o k => V k o) :=
  w.artin_galois_eq_lem_6798 J X V Z S h_step_hyp_5732 IsConvexMeasureExistsPred82 hS

end AnalyticZeroFree.Field.Quantitative

