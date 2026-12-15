import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4
import Proofs.CombinatoricsGraph.AbelianHeightsNs202CombinatoricsGraphEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864

open Finset AbelianHeightsNs446.MatrixLinearNs1640.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def IsZmodLtPred8 (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem combinatorics_graph_eq_lem_2460 (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem sum_mem_lem_1472 (D : Derivation ℂ B B) (k : ℕ) (a b : B) : IsZmodLtPred8 D k (a + b) = IsZmodLtPred8 D k a + IsZmodLtPred8 D k b := by
  simp [IsZmodLtPred8, map_add, smul_add]

theorem sum_mem_lem_346 {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    IsZmodLtPred8 D k (∑ i ∈ s, f i) = ∑ i ∈ s, IsZmodLtPred8 D k (f i) := by
  simp [IsZmodLtPred8, map_sum, smul_sum]

theorem combinatorics_graph_eq_lem_6288 (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : IsZmodLtPred8 D k (c • b) = c • IsZmodLtPred8 D k b := by
  simp [IsZmodLtPred8, map_smul, smul_comm c]

theorem combinatorics_graph_eq_lem_5588 (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := AbelianHeightsNs446.G.AbelianHeightsNs202.combinatorics_graph_eq_lem_6256 (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem sum_mem_lem_1754 (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    IsZmodLtPred8 D k (a * b) = ∑ mvpolyPolyAbsDef_78 ∈ antidiagonal k, IsZmodLtPred8 D mvpolyPolyAbsDef_78.1 a * IsZmodLtPred8 D mvpolyPolyAbsDef_78.2 b := by
  unfold IsZmodLtPred8
  rw [← combinatorics_graph_eq_lem_2460, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    AbelianHeightsNs446.G.AbelianHeightsNs202.sum_mem_lem_2194, smul_sum]
  refine sum_congr rfl fun mvpolyPolyAbsDef_78 hij => ?_
  obtain ⟨i, j⟩ := mvpolyPolyAbsDef_78
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← combinatorics_graph_eq_lem_2460, ← combinatorics_graph_eq_lem_2460, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    combinatorics_graph_eq_lem_5588]
  rfl

def prodDef_126 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • matrixLinearDef_680 δ μ b

theorem combinatorics_graph_eq_lem_2178 (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : matrixLinearDef_680 δ μ b = b := rfl

theorem combinatorics_graph_eq_lem_3734 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    matrixLinearDef_680 δ μ b = (⇑(δ 0))^[μ 0] (matrixLinearDef_680 (fun j => δ j.succ) μ.tail b) := by
  unfold matrixLinearDef_680
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem combinatorics_graph_eq_lem_4198 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    prodDef_126 δ μ b = IsZmodLtPred8 (δ 0) (μ 0) (prodDef_126 (fun j => δ j.succ) μ.tail b) := by
  unfold prodDef_126 IsZmodLtPred8
  rw [combinatorics_graph_eq_lem_3734, combinatorics_graph_eq_lem_2460, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem combinatorics_graph_eq_lem_1254 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    prodDef_126 δ μ (a + b) = prodDef_126 δ μ a + prodDef_126 δ μ b := by
  induction n with
  | zero => simp [prodDef_126, combinatorics_graph_eq_lem_2178, smul_add]
  | succ n ih => rw [combinatorics_graph_eq_lem_4198, combinatorics_graph_eq_lem_4198, combinatorics_graph_eq_lem_4198, ih, sum_mem_lem_1472]

theorem combinatorics_graph_eq_lem_6312 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    prodDef_126 δ μ (c • b) = c • prodDef_126 δ μ b := by
  induction n with
  | zero => simp [prodDef_126, combinatorics_graph_eq_lem_2178]
  | succ n ih => rw [combinatorics_graph_eq_lem_4198, combinatorics_graph_eq_lem_4198, ih, combinatorics_graph_eq_lem_6288]

theorem sum_mem_lem_570 {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : prodDef_126 δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, prodDef_126 δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := combinatorics_graph_eq_lem_1254 δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, combinatorics_graph_eq_lem_1254, ih]

theorem combinatorics_graph_eq_zero_lem_358 (D : Derivation ℂ B B) (k : ℕ) : IsZmodLtPred8 D k (0 : B) = 0 := by
  simp [IsZmodLtPred8]

theorem abs_eq_zero_lem_134 (D : Derivation ℂ B B) (k : ℕ) : IsZmodLtPred8 D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [IsZmodLtPred8]
  · simp only [IsZmodLtPred8, ← combinatorics_graph_eq_lem_2460, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [combinatorics_graph_eq_lem_2460, map_zero, smul_zero]
    simp

theorem combinatorics_graph_eq_zero_lem_120 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    prodDef_126 δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [prodDef_126, combinatorics_graph_eq_lem_2178, this]
  | succ n ih =>
    rw [combinatorics_graph_eq_lem_4198, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, abs_eq_zero_lem_134]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, combinatorics_graph_eq_zero_lem_358, if_neg this]

theorem combinatorics_graph_eq_lem_2620 {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem sum_mem_lem_1694 {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem sum_mem_lem_1688 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    prodDef_126 δ μ (a * b) = ∑ p ∈ antidiagonal μ, prodDef_126 δ p.1 a * prodDef_126 δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [prodDef_126, combinatorics_graph_eq_lem_2178]
  | succ n ih =>
    rw [combinatorics_graph_eq_lem_4198, ih, sum_mem_lem_346]
    simp only [sum_mem_lem_1754]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← sum_mem_lem_1694, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, combinatorics_graph_eq_lem_2620, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [combinatorics_graph_eq_lem_4198, combinatorics_graph_eq_lem_4198]

theorem combinatorics_graph_eq_lem_4818 (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem combinatorics_graph_eq_lem_1568 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    matrixLinearDef_488 δ α b μ = α (prodDef_126 δ μ b) := by
  unfold matrixLinearDef_488 prodDef_126
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := combinatorics_graph_eq_lem_4818 α _ hP (matrixLinearDef_680 δ μ b)
  push_cast at this
  rw [this]

theorem coeff_eq_lem_742 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (matrixLinearDef_488 δ α b) = α (prodDef_126 δ μ b) :=
  combinatorics_graph_eq_lem_1568 δ α b μ

def combinatoricsGraphDef_582 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := matrixLinearDef_488 δ α
  map_one' := by
    ext μ
    rw [coeff_eq_lem_742, combinatorics_graph_eq_zero_lem_120, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [coeff_eq_lem_742, sum_mem_lem_1688, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, coeff_eq_lem_742, coeff_eq_lem_742]
  map_zero' := by
    ext μ
    have h := combinatorics_graph_eq_lem_1254 δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [coeff_eq_lem_742, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, coeff_eq_lem_742, coeff_eq_lem_742, coeff_eq_lem_742, combinatorics_graph_eq_lem_1254, map_add]

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864

namespace AbelianHeightsNs446.MatrixLinearNs1640.Z

theorem combinatorics_graph_eq_lem_510 : ArtinGaloisNs2428 := by
  intro B _ _ n δ _ α
  exact ⟨MatrixLinearNs1864.combinatoricsGraphDef_582 δ α, fun _ => rfl⟩

end AbelianHeightsNs446.MatrixLinearNs1640.Z
