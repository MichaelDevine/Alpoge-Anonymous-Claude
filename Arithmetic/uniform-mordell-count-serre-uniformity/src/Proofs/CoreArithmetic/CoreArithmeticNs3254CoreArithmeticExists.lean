module

public import Proofs.CoreArithmetic.CoreArithmeticNs3254CoreArithmeticNs2402

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J WittSubspaceNs754 T T' : Type} [Fintype J] [Fintype WittSubspaceNs754] [Fintype T] [Fintype T']
  {A : CoreArithmeticNs2606 x w} (PolynomialRingsNs2010 : coreArithmeticDef_1692 J WittSubspaceNs754 T x w) (measurableDef_2 : WittSubspaceNs754 ↪ T) (em : MatrixLinearNs2044 x ↪ Fin w) (e : (Option (PolynomialRingsNs1248 x) ⊕ combinatoricsGraphDef_198 x) ⊕ T ↪ T')

def IsCoreArithmeticExistsPred408 : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ WittSubspaceNs754) → F), convexMeasureDef_100 (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, PolynomialRingsNs2010 κ (Sum.elim (Sum.elim c z) y) * CoreArithmeticInjNs2 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def coreArithmeticDef_1202 (m : J → MatrixLinearNs2044 x → F) (θ : J → PolynomialRingsNs1248 x × Fin w → F) (σ : J × PolynomialRingsNs1658 x w → F) (f : Bool × CoreArithmeticNs2402 J x → F) : CombinatoricsGraphNs6 J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def sumDef_562 (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) (f : Bool × CoreArithmeticNs2402 J x → F) : MatrixLinearNs2 J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_eq_lem_1638 (G : (CombinatoricsGraphNs6 J x w → F) → ConvexMeasureNs1494) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (coreArithmeticDef_1202 m θ σ f) := by
  rw [sum_eq_lem_2646]
  refine (sum_eq_lem_208 fun v : J → MatrixLinearNs192 x w ⊕ PolynomialRingsNs1658 x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [tensor_liouville_eq_of_sum_lem, tensor_liouville_eq_of_sum_lem]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_eq_lem_208 fun σ : J → PolynomialRingsNs1658 x w → F => ∑ θ, ∑ f, G (coreArithmeticDef_1202 m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_eq_lem_1268 (G : (MatrixLinearNs2 J T x w → F) → ConvexMeasureNs1494) : ∑ a, G a = ∑ Y, ∑ f, G (sumDef_562 Y f) := by
  rw [sum_eq_lem_2646]
  exact sum_eq_lem_208 fun Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F => ∑ f, G (sumDef_562 Y f)

lemma matrix_linear_eq_lem_7446 (h1 : CombinatoricsGraphNs422 A) (z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F) : matrixDef_200 A PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z) =
    propIndicator ((fun q => z (.inr (.inr q))) = ArtinGaloisStruct264 fun κ k => z (.inr (.inl (κ, k)))) *
    (coreArithmeticDef_1986 (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (propIndicator (convexMeasureDef_100 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (coreArithmeticDef_2282 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      MatrixLinearNs1182 A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        CoreArithmeticInjNs2 fun k => z (.inr (.inl (κ, k))))) := by
  rw [matrixDef_200, core_arithmetic_eq_lem_13234, mul_assoc, mul_assoc, prod_eq_lem_82 PolynomialRingsNs2010 measurableDef_2 em h1]

structure CoreArithmeticNs1740 (c : J → Bool ⊕ WittSubspaceNs754 → F) (m : J → MatrixLinearNs2044 x → F) (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) (f₁ f₂ : Bool × CoreArithmeticNs2402 J x → F) :
    Prop where
  matrix_det_le_of_prod_lem_2 : convexMeasureDef_100 c
  ok : ∀ j, IsCoreArithmeticIffPred36 (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (coreArithmeticDef_2282 c j)
  one : f₁ = coreArithmeticDef_2308 c m
  two : f₂ = ArtinGaloisStruct264 Y
  tr : ∃ σ, ∀ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c m σ κ (Y κ) * CoreArithmeticInjNs2 (Y κ) ≠ 0

lemma core_arithmetic_eq_lem_23630 (h1 : CombinatoricsGraphNs422 A) {z : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F} (h : matrixDef_200 A PolynomialRingsNs2010 z * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z) ≠ 0) :
    CoreArithmeticNs1740 PolynomialRingsNs2010 (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [matrix_linear_eq_lem_7446 PolynomialRingsNs2010 measurableDef_2 em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(prod_eq_lem_388 c).1, fun j => (core_arithmetic_eq_zero_lem_40 h1 d j).1, fun j => funext fun k => congrFun ((prod_eq_lem_388 c).2 j) (.inl k),
    prod_eq_lem_388 b, prod_eq_lem_388 a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma CoreArithmeticNs1740.core_arithmetic_eq_lem_2886 (h4 : IsCoreArithmeticExistsPred408 PolynomialRingsNs2010) {c : J → Bool ⊕ WittSubspaceNs754 → F} {m : J → MatrixLinearNs2044 x → F} {Y Y' : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F}
    {f₁ f₂} (h : CoreArithmeticNs1740 PolynomialRingsNs2010 c m Y f₁ f₂) {σ} (h' : ∀ κ, CoreArithmeticNs3254.mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c m σ κ (Y' κ) * CoreArithmeticInjNs2 (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = ArtinGaloisStruct264 Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (core_arithmetic_iff_lem_268 (L := Unit) (core_arithmetic_iff_lem_406 c h.matrix_det_le_of_prod_lem_2) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma sum_eq_lem_1182 (h1 : CombinatoricsGraphNs422 A) (h4 : IsCoreArithmeticExistsPred408 PolynomialRingsNs2010) {z₀ : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F} (h : matrixDef_200 A PolynomialRingsNs2010 z₀ * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z₀) ≠ 0)
    (z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F) :
    ∑ a₁, ∑ a₂, propIndicator ((fun q => Sum.elim (Sum.elim z a₁) a₂ (coreArithmeticDef_582 q)) = fun q => z₀ (coreArithmeticDef_582 q)) *
      (matrixDef_200 A PolynomialRingsNs2010 (Sum.elim (Sum.elim z a₁) a₂) * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e (Sum.elim (Sum.elim z a₁) a₂))) =
    propIndicator ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A PolynomialRingsNs2010 (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := core_arithmetic_eq_lem_23630 PolynomialRingsNs2010 measurableDef_2 em e h1 h
  have nm : ∀ m θ σ f₁ (Y : combinatoricsGraphDef_198 x → ConvexMeasureNs1100 J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (coreArithmeticDef_1202 m θ σ f₁)) (sumDef_562 Y f₂) (coreArithmeticDef_582 q)) = fun q => z₀ (coreArithmeticDef_582 q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × MatrixLinearNs2044 x), Sum.forall (α := J × _), Sum.forall (α := combinatoricsGraphDef_198 x × _),
      Sum.forall (α := Bool × CoreArithmeticNs2402 J x), Prod.forall (α := J), Prod.forall (α := combinatoricsGraphDef_198 x), coreArithmeticDef_582, coreArithmeticDef_1202, sumDef_562, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_eq_lem_1638, sum_eq_lem_1268, nm]
  simp only [matrix_linear_eq_lem_7446 PolynomialRingsNs2010 measurableDef_2 em e h1, Sum.elim_inl, Sum.elim_inr, coreArithmeticDef_1202, sumDef_562, coreArithmeticDef_1986]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, core_arithmetic_iff_lem_920, zero_mul, sum_const_zero]
  simp only [hc, ← tensor_liouville_eq_zero_lem_10, mul_assoc, ← mul_sum, sum_exists_lem_338, core_arithmetic_eq_zero_lem_910, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_prod_eq_lem_138, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (coreArithmeticDef_2282 c j)) (θ (coreArithmeticDef_2282 c j))) ↔ ∀ j, θ j = θ (coreArithmeticDef_2282 c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => propIndicator _), prod_eq_lem_438, core_arithmetic_eq_zero_lem_194 L.one, core_arithmetic_eq_zero_lem_194 L.matrix_det_le_of_prod_lem_2, core_arithmetic_eq_lem_7614 e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [core_arithmetic_eq_zero_lem_742 a, zero_mul, mul_zero]
  by_cases n : ∏ κ, mvpoly_poly_eq_lem_4 PolynomialRingsNs2010 c m (fun j k => σ (j, k)) κ (Y κ) * CoreArithmeticInjNs2 (Y κ) = 0
  · simp only [n, mul_zero]
  rw [core_arithmetic_eq_zero_lem_194 (L.core_arithmetic_eq_lem_2886 PolynomialRingsNs2010 h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma sum_eq_lem_1898 (h0 : CombinatoricsGraphNs858 A) (h1 : CombinatoricsGraphNs422 A) (h2 : IsSumProdEqPred2 A) (h3 : IsSumEqPred10 PolynomialRingsNs2010 γ) (h4 : IsCoreArithmeticExistsPred408 PolynomialRingsNs2010) (ν : MatrixLinearNs1586 J WittSubspaceNs754 x → F)
    (h : Bool) : CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, wittSubspaceDef_534 x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F => ∑ a₁, ∑ a₂, propIndicator ((fun q => Sum.elim (Sum.elim z a₁) a₂ (coreArithmeticDef_582 q)) = ν) *
        (matrixDef_200 A PolynomialRingsNs2010 (Sum.elim (Sum.elim z a₁) a₂) * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : complexAnalyticDef_22 J WittSubspaceNs754 T x w → F, (fun q => z₀ (coreArithmeticDef_582 q)) = ν ∧ matrixDef_200 A PolynomialRingsNs2010 z₀ * CoreArithmeticInjNs2 (core_arithmetic_le_lem_14 measurableDef_2 em e z₀) ≠ 0
  swap
  · refine CutOutInWeight.mvpoly_poly_eq_lem_20.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, prod_eq_lem_388 (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := core_arithmetic_eq_lem_23630 PolynomialRingsNs2010 measurableDef_2 em e h1 n
  have loc : CutOutInWeight (Sum.elim (fun _ => false) fun q : Bool × J × CoreArithmeticNs1946 x w => q.1 == h) 0 fun z : coreArithmeticDef_230 J WittSubspaceNs754 x w → F =>
      propIndicator ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    CutOutInWeight.core_arithmetic_eq_lem_236 false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (sum_eq_lem_1574 h0 h2 h3 L.matrix_det_le_of_prod_lem_2 L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (sum_eq_lem_1182 PolynomialRingsNs2010 measurableDef_2 em e h1 h4 n)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
