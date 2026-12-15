module
public import Proofs.MatrixLinear.PlaquetteModelsSumEqPred38Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
variable {S : Type} [Fintype S] {D lo hi : ℕ}

def sumAbsSumDef : {B : ℕ} → (Fin B → S → S → ConvexMeasureNs1494) → (S → ConvexMeasureNs1494) → S → ConvexMeasureNs1494
  | 0, _, v => v
  | _ + 1, WittSubspaceNs282, v => fun s => ∑ s', WittSubspaceNs282 0 s s' * sumAbsSumDef (fun c => WittSubspaceNs282 c.succ) v s'

lemma sum_eq_lem_1992 {B : ℕ} (WittSubspaceNs282 : Fin (B + 1) → S → S → ConvexMeasureNs1494) (v : S → ConvexMeasureNs1494) (s : S) :
    sumAbsSumDef WittSubspaceNs282 v s = ∑ s', WittSubspaceNs282 0 s s' * sumAbsSumDef (fun c => WittSubspaceNs282 c.succ) v s' := rfl

lemma sum_eq_lem_1442 {B : ℕ} (u : S → ConvexMeasureNs1494) (WittSubspaceNs282 : Fin (B + 1) → S → S → ConvexMeasureNs1494) (v : S → ConvexMeasureNs1494) :
    ∑ s, u s * sumAbsSumDef WittSubspaceNs282 v s = ∑ s', (∑ s, u s * WittSubspaceNs282 0 s s') * sumAbsSumDef (fun c => WittSubspaceNs282 c.succ) v s' := by
  simp only [sum_eq_lem_1992, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

lemma core_arithmetic_prop_of_sum_lem_72 {n : ℕ} (G : (Fin (n + 1) → S) → ConvexMeasureNs1494) :
    ∑ sg, G sg = ∑ s, ∑ sg : Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm

lemma sum_prod_eq_lem_52 {B : ℕ} (u : S → ConvexMeasureNs1494) (WittSubspaceNs282 : Fin B → S → S → ConvexMeasureNs1494) (v : S → ConvexMeasureNs1494) :
    ∑ sg : Fin (B + 1) → S, u (sg 0) * v (sg (.last B)) * ∏ c, WittSubspaceNs282 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s * sumAbsSumDef WittSubspaceNs282 v s := by
  induction B generalizing u with
  | zero => rw [core_arithmetic_prop_of_sum_lem_72]; simp [sumAbsSumDef]
  | succ B ih =>
    rw [sum_eq_lem_1442, ← ih, core_arithmetic_prop_of_sum_lem_72, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc]
    ring

lemma core_arithmetic_prop_lem_3884 {B : ℕ} {WittSubspaceNs282 : Fin B → S → S → ConvexMeasureNs1494} {v : S → ConvexMeasureNs1494} (h : ∀ c s s', WittSubspaceNs1200 lo hi (WittSubspaceNs282 c s s'))
    (core_arithmetic_eq_lem_15176 : ∀ s, WittSubspaceNs1200 lo hi (v s)) (s : S) : WittSubspaceNs1200 lo hi (sumAbsSumDef WittSubspaceNs282 v s) := by
  induction B generalizing s with
  | zero => exact core_arithmetic_eq_lem_15176 s
  | succ B ih => exact WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')

lemma core_arithmetic_le_lem_4076 {B g m : ℕ} {WittSubspaceNs282 : Fin B → S → S → ConvexMeasureNs1494} {v : S → ConvexMeasureNs1494} (hS : card S ≤ 2 ^ g)
    (h : ∀ c s s', norm_integral_eq_of_measurable_lem D (WittSubspaceNs282 c s s') ≤ 2 ^ m) (core_arithmetic_eq_lem_15176 : ∀ s, norm_integral_eq_of_measurable_lem D (v s) ≤ 2 ^ m) (s : S) :
    norm_integral_eq_of_measurable_lem D (sumAbsSumDef WittSubspaceNs282 v s) ≤ 2 ^ (B * (g + m) + m) := by
  induction B generalizing s with
  | zero => simpa [sumAbsSumDef] using core_arithmetic_eq_lem_15176 s
  | succ B ih =>
    calc norm_integral_eq_of_measurable_lem D (sumAbsSumDef WittSubspaceNs282 v s)
        ≤ ∑ s', norm_integral_eq_of_measurable_lem D (WittSubspaceNs282 0 s s' * sumAbsSumDef (fun c => WittSubspaceNs282 c.succ) v s') := sum_prod_le_lem_34 _ _
      _ ≤ 2 ^ (g + (m + (B * (g + m) + m))) :=
        sum_le_lem_386 hS fun s' => matrix_linear_le_lem_518 (h 0 s s') (ih (fun c => h c.succ) s')
      _ = 2 ^ ((B + 1) * (g + m) + m) := by congr 1; ring

end
end PlacedTensorLiouville.PlaquetteModels
