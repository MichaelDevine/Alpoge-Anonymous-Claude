import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val

namespace MatrixDetNs8

theorem i_sup_le_lem_22 {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : f i j ≤ ⨆ (i : ι) (j : κ i), f i j :=
  (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
    (le_ciSup (Set.finite_range fun i => ⨆ j, f i j).bddAbove i)

theorem i_sup_iff_lem {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ (i : ι) (j : κ i), f i j) ≤ a ↔ ∀ i j, f i j ≤ a := by
  constructor
  · intro h i j
    exact (i_sup_le_lem_22 f i j).trans h
  · intro h
    exact Real.iSup_le (fun i => Real.iSup_le (h i) ha) ha

end MatrixDetNs8

open MatrixDetNs8 in
theorem aux_lem_5445 : auxDef_12630 := by
  intro k _ v s r b u n aux_sym_6589 h1
  set S := ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
    v (Matrix.of fun i j => aux_sym_326 b (u (σ.1 i)) (σ.2 j)).det with h_step_38171
  have h_step_52772 : aux_sym_308 v b u n = Real.log S := rfl
  have hS1 : 1 ≤ S := by
    have h0 : ∀ σ : (Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s),
        v (Matrix.of fun i j => aux_sym_326 b (u (σ.1 i)) (σ.2 j)).det = 1 := by
      intro σ
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      rw [Matrix.det_isEmpty, h1]
    have aux_sym_8036 : Nonempty ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s)) := by
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      infer_instance
    obtain ⟨h_step_6593⟩ := aux_sym_8036
    rw [← h0 h_step_6593]
    exact i_sup_le_lem_22 (fun (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)) =>
      v (Matrix.of fun i j => aux_sym_326 b (u (σ.1 i)) (σ.2 j)).det) 0 h_step_6593
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨h_step_52772 ▸ Real.log_nonneg hS1, fun y => ?_⟩
  rw [h_step_52772, Real.log_le_iff_le_exp hS0, h_step_38171, i_sup_iff_lem _ (Real.exp_pos y).le]
  constructor
  · intro h q hq σ τ
    exact h ⟨q, Nat.lt_succ_of_le hq⟩ (σ, τ)
  · intro h q σ
    exact h q.1 (Nat.lt_succ_iff.mp q.2) σ.1 σ.2

end aux_sym_5167.AuxNs6225.Val
