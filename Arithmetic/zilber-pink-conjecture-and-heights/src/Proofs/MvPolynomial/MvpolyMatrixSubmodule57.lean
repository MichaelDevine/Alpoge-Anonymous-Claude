import Proofs.MvPolynomial.MvpolyPolyMatrixLe29

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix MvPolynomial aux_sym_6671.L aux_sym_6671.aux_sym_2902
variable {D : AuxStruct54} {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_3944 (o : D.aux_sym_5787 V y) {N B : ℕ} (aux_sym_3759 : 0 < N) {v : aux_sym_5046 D.n ℤ} (b : ∀ i j, |v i j| ≤ B)
    (h : ∀ a, aux_sym_7755 (v *ᵥ a) ∈ V ∧ ∀ x ∈ V, ((N : ℚ) • aux_sym_7755 a - aux_sym_7755 (v *ᵥ a)) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) : AuxNs4273 V B := fun a ha => by
  have e1 : (N : ℚ) • a = ∑ j, a j • (N : ℚ) • aux_sym_7755 (Pi.single j 1) :=
    ((congrArg ((N : ℚ) • ·) (pi_eq_sum_univ' a)).trans Finset.smul_sum).trans
      (Finset.sum_congr rfl fun j _ => by rw [aux_eq_lem_6205, smul_comm])
  have z := aux_sym_122.aux_sym_5360 o (sub_mem (V.smul_mem (N : ℚ) ha) (sum_mem fun j (_ : j ∈ Finset.univ) =>
    V.smul_mem (a j) (h (Pi.single j 1)).1)) fun x hx => by
      rw [e1, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (h _).2 x hx, smul_zero]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 aux_sym_3759.ne' : (N : ℚ) ≠ 0) a, sub_eq_zero.1 z]
  exact Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(h _).1, _, rfl, fun i => by
    rw [mulVec_single_one]; exact b i j⟩))

theorem aux_sym_3265 (aux_sym_8719 : auxDef_3471) : ∃ c₁ c₂ : ℕ, ∀ (V : aux_sym_5898 D.n) y (B : ℕ), D.aux_sym_5787 V y → AuxNs4273 V B → ∃ (m : ℕ) (a : Fin m → aux_sym_3583 D.n ℤ), m ≤ D.n ∧
    (∀ l, aux_sym_7755 (a l) ∈ V ∧ (∀ i, |a l i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧ ∃ G q μ, AuxNs4721 D (a l) (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) ∧
    LinearIndependent ℚ (fun l => aux_sym_7755 (a l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => aux_sym_7755 (a l)) := by
  obtain ⟨c₁, h1⟩ := aux_sym_8198 D
  obtain ⟨c₂, h2⟩ := aux_sym_8719 D
  refine ⟨c₁, c₂, fun V y B o sp => aux_decl_33 (fun t => aux_sym_7755 t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AuxNs4721 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (aux_sym_3151 (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [eval_sum_eq_of_mvpoly_lem, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, aux_sym_838, aux_sym_2364⟩ := h1 V y B 1 _ o sp ((mvpoly_le_lem_135 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (aux_sym_2364 i).trans_eq (by push_cast; ring)
  exact aux_sym_838 ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (aux_sym_6513 _))).1 s⟩, rfl⟩))))

end aux_sym_6671.aux_sym_2639.aux_sym_4937
