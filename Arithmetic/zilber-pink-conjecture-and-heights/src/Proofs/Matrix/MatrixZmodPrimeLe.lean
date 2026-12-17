import Proofs.Topology.ZmodFilterDist2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs501

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n} {κ : ℝ}

theorem dist_sum_le_of_matrix_lem (rule : MatrixZmodNnrealStruct ζ ξ κ) {l : ℝ≥0} (one : matrixZmodDistDef_4 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p))
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (hZ' : AuxNs2909 fun ω α => Z' α ω) (hw : AuxNs564 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have aux_sym_9426 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have aux_sym_8036 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne aux_sym_8036 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : AuxNs564 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ aux_sym_5944 hw aux_sym_9426, rule.sub Z' w i _ hZ' hw aux_sym_9426, restrict]
  exact one Z Z' _ x.2 aux_sym_5944 hZ' frame

theorem aux_lem_16921 (rule : MatrixZmodNnrealStruct ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (hY : AuxNs2909 fun ω α => Y α ω) (hw : AuxNs564 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem aux_le_lem_87 (rule : MatrixZmodNnrealStruct ζ ξ κ) {l : ℝ≥0} (one : matrixZmodDistDef_4 ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (a : σ × Fin n → ℝ≥0)
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (hZ' : AuxNs2909 fun ω α => Z' α ω) (hw : AuxNs564 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(aux_sym_1256.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, aux_lem_16921 rule Z w aux_sym_5944 hw, aux_lem_16921 rule Z' w hZ' hw, aux_sym_10020.dist_eq_of_nnreal_lem]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ aux_sym_5944 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ aux_sym_5944 hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_sum_le_of_matrix_lem rule one Z Z' w aux_sym_5944 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end AuxNs501

theorem aux_lem_1041 : AuxNs501 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a aux_sym_5944 hZ' hw
  exact AuxNs501.aux_le_lem_87 rule one Z Z' w a aux_sym_5944 hZ' hw

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
