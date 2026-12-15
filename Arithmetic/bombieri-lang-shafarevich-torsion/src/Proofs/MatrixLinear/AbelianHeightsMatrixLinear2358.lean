module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart21
public import Proofs.MatrixLinear.AbelianHeightsCardEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem matrix_linear_prop_lem_2358 {M : ℕ} {p : combinatoricsGraphDef_64 g → Prop}
    (root : p (algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M))) (rat : ∀ q : ℚ, p (algebraMap ℚ (combinatoricsGraphDef_64 g) q))
    (theta : ∀ c, p (matrixSumMatrixDef_10 M c)) (gradient : ∀ E, p (matrixDetDef_70 M E))
    (add : ∀ F G, F ∈ IsAbsMemPred30 g M → G ∈ IsAbsMemPred30 g M → p F → p G → p (F + G))
    (mul : ∀ F G, F ∈ IsAbsMemPred30 g M → G ∈ IsAbsMemPred30 g M → p F → p G → p (F * G))
    (jacobian : ∀ F, F ∈ IsAbsMemPred30 g M → p F → ∀ (f : Frame g M) (i : matrixDef_596 g),
      p (cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F))) :
    ∀ F ∈ IsAbsMemPred30 g M, p F := by
  let S : Subalgebra ℚ (combinatoricsGraphDef_64 g) :=
    { carrier := {F | F ∈ IsAbsMemPred30 g M ∧ p F}
      mul_mem' := fun {F G} hF hG => ⟨mul_mem hF.1 hG.1, mul F G hF.1 hG.1 hF.2 hG.2⟩
      add_mem' := fun {F G} hF hG => ⟨add_mem hF.1 hG.1, add F G hF.1 hG.1 hF.2 hG.2⟩
      algebraMap_mem' := fun q => ⟨Subalgebra.algebraMap_mem _ q, rat q⟩ }
  have hS : IsAbsMemPred30 g M ≤ S := by
    refine sInf_le ⟨⟨matrix_linear_mem_lem_1524 M, root⟩, fun c => ⟨matrix_linear_mem_lem_1004 M c, theta c⟩,
      fun E => ⟨matrix_linear_mem_lem_2110 M E, gradient E⟩, fun F hF f i => ?_⟩
    exact ⟨matrix_linear_mem_lem_682 hF.1 f i, jacobian F hF.1 hF.2 f i⟩
  exact fun F hF => (hS hF).2

private def MatrixLinearNs1268 (g M : ℕ) (F : combinatoricsGraphDef_64 g) : Prop :=
  ∃ (D : ℕ) (G : ℕ → combinatoricsGraphDef_64 g),
    (∀ d, G d ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

private theorem matrix_linear_prop_lem_1438 {M k : ℕ} {H : combinatoricsGraphDef_64 g} (hH : H ∈ IsAbsMemPred30 g M)
    (hk : WittSubspaceNs1122 k H) : MatrixLinearNs1268 g M H := by
  refine ⟨k + 1, fun j => if j = k then H else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact ⟨hH, hj ▸ hk⟩
    · exact ⟨zero_mem _, matrix_linear_eq_lem_8462 j⟩
  · rw [Finset.sum_ite_eq']
    simp

private theorem sum_lt_lem_94 (M : ℕ) : MatrixLinearNs1268 g M 0 :=
  matrix_linear_prop_lem_1438 (zero_mem _) (matrix_linear_eq_lem_8462 0)

private theorem sum_lt_lem_56 (D E : ℕ) (G : ℕ → combinatoricsGraphDef_64 g) :
    ∑ d ∈ Finset.range (D + E), (if d < D then G d else 0) = ∑ d ∈ Finset.range D, G d := by
  rw [Finset.sum_range_add]
  have h : ∑ x ∈ Finset.range E, (if D + x < D then G (D + x) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h, add_zero]
  exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]

private theorem deriv_eq_zero_lem_142 {M D : ℕ} {G : ℕ → combinatoricsGraphDef_64 g}
    (h : ∀ d, G d ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (G d)) (d : ℕ) :
    (if d < D then G d else 0) ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d (if d < D then G d else 0) := by
  split_ifs
  · exact h d
  · exact ⟨zero_mem _, matrix_linear_eq_lem_8462 d⟩

private theorem MatrixLinearNs1268.add {M : ℕ} {F G : combinatoricsGraphDef_64 g} (hF : MatrixLinearNs1268 g M F) (hG : MatrixLinearNs1268 g M G) :
    MatrixLinearNs1268 g M (F + G) := by
  obtain ⟨D, A, hA, rfl⟩ := hF
  obtain ⟨E, B, hB, rfl⟩ := hG
  refine ⟨D + E, fun d => (if d < D then A d else 0) + (if d < E then B d else 0), fun d => ?_, ?_⟩
  · exact ⟨add_mem (deriv_eq_zero_lem_142 hA d).1 (deriv_eq_zero_lem_142 hB d).1, (deriv_eq_zero_lem_142 hA d).2.add (deriv_eq_zero_lem_142 hB d).2⟩
  · rw [Finset.sum_add_distrib, sum_lt_lem_56, add_comm D E, sum_lt_lem_56]

private theorem sum_mem_lem_834 {M : ℕ} {ι : Type*} (s : Finset ι) (f : ι → combinatoricsGraphDef_64 g)
    (h : ∀ i ∈ s, MatrixLinearNs1268 g M (f i)) : MatrixLinearNs1268 g M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (MatrixLinearNs1268 g M) (fun _ _ => MatrixLinearNs1268.add) (sum_lt_lem_94 M) h

private theorem matrix_linear_eq_lem_13274 (v : matrixDef_596 g → combinatoricsGraphDef_64 g) (i : matrixDef_596 g)
    (F G : combinatoricsGraphDef_64 g) : cardDef_72 (Function.update v i (F + G)) =
      cardDef_72 (Function.update v i F) + cardDef_72 (Function.update v i G) := by
  have key : ∀ H : combinatoricsGraphDef_64 g, MatrixLinearNs2920.matrixDetDerivDef (Function.update v i H) =
      (Matrix.updateRow (Matrix.of fun s t : matrixDef_596 g => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (v s))
        i (fun t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) H)).det := by
    intro H
    unfold MatrixLinearNs2920.matrixDetDerivDef
    congr 1
    ext s t
    rcases eq_or_ne s i with rfl | hs
    · simp
    · simp [Matrix.updateRow_ne hs, Function.update_of_ne hs]
  have artin_galois_le_lem_3434 : (fun t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) (F + G)) =
      (fun t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) F) +
        fun t => MatrixLinearNs2920.matrixLinearDef_750 (absDef_104 g) (Pi.single t 1) G := by
    ext1 t
    simp
  unfold cardDef_72
  rw [key, key, key, artin_galois_le_lem_3434, Matrix.det_updateRow_add, mul_add, smul_add]

private theorem sum_mem_lem_2172 (v : matrixDef_596 g → combinatoricsGraphDef_64 g) (i : matrixDef_596 g) {ι : Type*}
    (s : Finset ι) (A : ι → combinatoricsGraphDef_64 g) : cardDef_72 (Function.update v i (∑ d ∈ s, A d)) =
      ∑ d ∈ s, cardDef_72 (Function.update v i (A d)) :=
  map_sum (AddMonoidHom.mk' (fun F => cardDef_72 (Function.update v i F))
    (matrix_linear_eq_lem_13274 v i)) A s

private theorem matrix_linear_eq_lem_8696 (q : ℚ) : WittSubspaceNs1122 0 (algebraMap ℚ (combinatoricsGraphDef_64 g) q) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℂ (combinatoricsGraphDef_64 g)]
  exact matrix_linear_eq_lem_11614 _

theorem matrix_linear_eq_lem_878 (g M : ℕ) : IsSumExistsPred138 g M := by
  intro F hF
  refine matrix_linear_prop_lem_2358 (p := MatrixLinearNs1268 g M)
    (matrix_linear_prop_lem_1438 (matrix_linear_mem_lem_1524 M) (matrix_linear_eq_lem_11614 _))
    (fun q => matrix_linear_prop_lem_1438 (Subalgebra.algebraMap_mem _ q) (matrix_linear_eq_lem_8696 q))
    (fun c => matrix_linear_prop_lem_1438 (matrix_linear_mem_lem_1004 M c) (matrix_linear_eq_lem_3666 M c))
    (fun E => matrix_linear_prop_lem_1438 (matrix_linear_mem_lem_2110 M E) (matrix_linear_prop_lem_2076 M E))
    (fun _ _ _ _ hF hG => hF.add hG) ?_ ?_ F hF
  · rintro _ _ _ _ ⟨D, A, hA, rfl⟩ ⟨E, B, hB, rfl⟩
    rw [Finset.sum_mul_sum]
    exact sum_mem_lem_834 _ _ fun d _ => sum_mem_lem_834 _ _ fun e _ =>
      matrix_linear_prop_lem_1438 (mul_mem (hA d).1 (hB e).1) ((hA d).2.mul (hB e).2)
  · rintro _ _ ⟨D, A, hA, rfl⟩ f i
    rw [sum_mem_lem_2172]
    refine sum_mem_lem_834 _ _ fun d _ => matrix_linear_prop_lem_1438 (matrix_linear_mem_lem_682 (hA d).1 f i)
      (sum_prop_lem_68 (d := Function.update (fun _ => 1) i d) fun s => ?_)
    rcases eq_or_ne s i with rfl | hs
    · simpa using (hA d).2
    · simpa [Function.update_of_ne hs] using matrix_linear_eq_lem_3666 M (f s)

def submoduleAbsDef_6 (g M d : ℕ) : Submodule ℂ (combinatoricsGraphDef_64 g) :=
  Submodule.span ℂ {F | F ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 d F}

end Arithmetic2.AbelianHeights
