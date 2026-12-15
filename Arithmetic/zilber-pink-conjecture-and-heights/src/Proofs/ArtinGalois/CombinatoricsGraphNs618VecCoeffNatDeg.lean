module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumProd20
public import Proofs.CoreArithmetic.AnalyticZeroFreeRingCoeffEq706

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
open PlacedTensorLiouville Polynomial
open AnalyticZeroFree.CoreArithmeticVecNs (coeff_eq_lem_706 coeff_eq_lem_840 nat_deg_sum_prod_le_lem_6 nat_deg_sum_prod_le_lem_4)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

def IsCoeffNatDegLtPred (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem core_arithmetic_eq_of_nat_deg_lem_18 (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    IsCoeffNatDegLtPred (e + 1) (IsNatDegLePred6 p * Q) y = arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixDef_328 p.1 p.2 e) (IsCoeffNatDegLtPred e Q y) := by
  funext ⟨r, hr⟩
  rw [core_arithmetic_lt_lem_628]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [IsCoeffNatDegLtPred, mul_smul, IsNatDegLePred6, he]
  · by_cases hr1 : r + 1 < e
    · simp [IsCoeffNatDegLtPred, coeff_eq_lem_840, add_smul, mul_smul, hr1]
    · simp [IsCoeffNatDegLtPred, coeff_eq_lem_840, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem core_arithmetic_iff_lem_408 (y : h.W.M.W) : IsCoeffNatDegLtPred 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [IsCoeffNatDegLtPred]

variable {k : ℕ} (E : h.ArtinGaloisNs1830 k) (w : Fin k)

theorem core_arithmetic_iff_lem_498 {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    IsCoeffNatDegLtPred e₁ Q y ∈ (artinGaloisDef_416 E w b e₁).1 ↔ IsCoeffNatDegLtPred e₂ Q y ∈ (artinGaloisDef_416 E w b e₂).1 := by
  subst hee
  rfl

theorem core_arithmetic_mem_lem_208 {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    IsCoeffNatDegLtPred 1 (1 : L[X]) y ∈ (artinGaloisDef_416 E w a 1).1 := by
  rw [core_arithmetic_iff_lem_408, artinGaloisDef_416, core_arithmetic_eq_of_matrix_lem_54, CoreArithmeticNs170.Sub.matrix_eq_lem, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  intro j
  fin_cases j
  simpa using hy

theorem core_arithmetic_mem_of_nat_deg_lem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : IsCoeffNatDegLtPred e Q y ∈ (artinGaloisDef_416 E w b e).1) (p : L × L) :
    IsCoeffNatDegLtPred (e + 1) (IsNatDegLePred6 p * Q) y ∈ (artinGaloisDef_416 E w b (e + 1)).1 := by
  rw [core_arithmetic_eq_of_nat_deg_lem_18 p hQ]
  exact CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (artin_galois_le_of_galois_lem_4 E w b e p.1 p.2) (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨_, hx, rfl⟩)

theorem core_arithmetic_mem_of_nat_deg_lem_8 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : IsCoeffNatDegLtPred e Q y ∈ (artinGaloisDef_416 E w b e).1) :
    IsCoeffNatDegLtPred (e + 1) (IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) * Q) y ∈ (artinGaloisDef_416 E w (b + 1) (e + 1)).1 := by
  rw [core_arithmetic_eq_of_nat_deg_lem_18 _ hQ]
  rw [← artin_galois_eq_of_galois_lem_6 E w b e] at hx
  exact CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 hx

theorem core_arithmetic_mem_of_nat_deg_lem_10 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : IsCoeffNatDegLtPred e Q y ∈ (artinGaloisDef_416 E w b e).1) (p : L × L) (j : ℕ) :
    IsCoeffNatDegLtPred (e + j) (IsNatDegLePred6 p ^ j * Q) y ∈ (artinGaloisDef_416 E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (IsNatDegLePred6 p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_deg_sum_prod_le_lem_6 p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (IsNatDegLePred6 p ^ j) (IsNatDegLePred6 p), mul_assoc, ← Nat.add_assoc]
    exact core_arithmetic_mem_of_nat_deg_lem E w hd ih p

theorem core_arithmetic_mem_of_nat_deg_lem_4 {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : IsCoeffNatDegLtPred e Q y ∈ (artinGaloisDef_416 E w b e).1) (j : ℕ) :
    IsCoeffNatDegLtPred (e + j) (IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (artinGaloisDef_416 E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (IsNatDegLePred6 (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_deg_sum_prod_le_lem_6 _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (IsNatDegLePred6 _ ^ j) (IsNatDegLePred6 _), mul_assoc, ← Nat.add_assoc]
    have := core_arithmetic_mem_of_nat_deg_lem_8 E w hd ih
    push_cast
    rwa [← add_assoc]

theorem sum_prod_mem_of_nat_deg_lem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : IsCoeffNatDegLtPred e Q y ∈ (artinGaloisDef_416 E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    IsCoeffNatDegLtPred (e + ∑ u ∈ S, f u) ((∏ u ∈ S, IsNatDegLePred6 (q u) ^ f u) * Q) y ∈ (artinGaloisDef_416 E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (core_arithmetic_iff_lem_498 E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, IsNatDegLePred6 (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_deg_sum_prod_le_lem_4 S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (core_arithmetic_iff_lem_498 E w (by omega)).1 (core_arithmetic_mem_of_nat_deg_lem_10 E w hd ih (q a) (f a))

end Vec

end AnalyticZeroFree.Field.ArtinGaloisNs1896.ArtinGaloisNs2712
