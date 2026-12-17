module

public import Proofs.Measure.MeasurePolyFilterLe
public import Proofs.Measure.MeasurePolyRingHom

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs560
variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k') {ι : Type}

theorem eq_of_poly_lem_44 (l : OnePoint k) (x y : k[X]) : aux_sym_5435 (l.map φ) (x.map φ) (y.map φ) = (aux_sym_5435 l x y).map φ := by
  cases l <;> simp [aux_sym_5435]

theorem eq_of_poly_lem_43 (b : OnePoint k) (D : ℕ) (q : k[X]) : aux_sym_7900 (b.map φ) D (q.map φ) = aux_sym_7900 b D q := by
  cases b
  · simp [aux_sym_7900]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem of_poly_finset_lem_7 {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D : ℕ} {x y : k[X]} (h : auxDef_8598 n N b l D x y) :
    auxDef_8598 n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v aux_sym_6589 => ?_⟩
  simpa only [eq_of_poly_lem_44, eq_of_poly_lem_43, Polynomial.map_eq_zero] using h.2.2 v aux_sym_6589

theorem eq_of_finset_lem_193 (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    polyProdDef_10 n N (fun v => (b v).map φ) = (polyProdDef_10 n N b).map φ := by
  rw [polyProdDef_10, polyProdDef_10, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp

theorem le_of_poly_finset_lem_7 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : auxDef_13083 (fun v => 2 * n v) N f g) {f' g' : k'[X]} (h' : IsCoprime f' g') :
    auxDef_1133 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ aux_sym_2569 (fun v => 2 * n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := poly_sum_le_of_finset_lem n N id id (Set.injOn_id _)
  have up : auxDef_1133 (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2 * G := by
    have aux_sym_10411 := le_of_poly_finset_lem_9 (Option.map_injective φ.injective).injOn hG (of_poly_finset_lem_7 φ s) (of_poly_finset_lem_7 φ s')
      ((by simp [← hd] : _ = (polyProdDef_10 n N id).map φ).trans (eq_of_finset_lem_193 φ n N id).symm) h'
    by_cases aux_sym_5649 : f' * y.map φ = g' * x.map φ
    · exact (aux_sym_10411.1 aux_sym_5649).le
    · exact (aux_sym_10411.2 aux_sym_5649).trans (by omega)
  obtain ⟨f₀, g₀, aux_sym_9131, nonneg⟩ := aux_lem_23328 (fun v => 2 * n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ aux_sym_9131.1
  have aux_sym_10411 := le_of_poly_finset_lem_9 (Set.injOn_id _) hG s s' hd h.1
  rw [← aux_sym_2569] at aux_sym_10411
  by_cases aux_sym_5649 : f * y = g * x
  · exact up.trans (aux_sym_10411.1 aux_sym_5649).ge
  · have := aux_sym_10411.2 aux_sym_5649
    omega

theorem finset_eq_of_poly_lem (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    auxDef_1133 (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = auxDef_1133 a N b l f g := by
  rw [auxDef_1133, auxDef_1133, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]

variable [DecidableEq k']
theorem aux_eq_lem_4125 [Finite k] [Infinite k'] : ∃ (γ : GL (Fin 2) k') (b : OnePoint k → k'),
    ∀ v, γ • (b v : OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ : GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty : γ • (OnePoint.infty : OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin : ∀ v : OnePoint k, ∃ b : k', γ • (b : OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩

theorem aux_lem_2244 {n : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g : k[X]}
    (h : auxDef_13083 (fun v => 2 * n v) N f g) (γ : GL (Fin 2) k') (b : OnePoint k → OnePoint k')
    (hb : ∀ v, γ • b v = v.map φ) : ∃ F G : k'[X], IsCoprime F G ∧
      auxDef_1133 (fun v => 2 * n v) N b (fun v => v.map φ) F G = aux_sym_2569 (fun v => 2 * n v) N f g ∧
      (∀ s, polyCoeffEvalDef_11 F G (b s) = (polyCoeffEvalDef_11 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        auxDef_1133 (fun v => 2 * n v) N b (fun v => v.map φ) F' G' ≤ aux_sym_2569 (fun v => 2 * n v) N f g := by
  obtain ⟨co, aux_sym_10411, val⟩ := of_poly_finset_lem γ (fun v => 2 * n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨h_step_14889, val'⟩ := eq_of_poly_ring_hom_lem_29 φ (fun v => 2 * n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [aux_sym_10411, hb]
    exact h_step_14889
  · obtain ⟨aux_sym_9011, back, -⟩ := of_poly_finset_lem γ⁻¹ (fun v => 2 * n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move : (fun v : OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact le_of_poly_finset_lem_7 φ h aux_sym_9011

end aux_sym_4249.aux_sym_1256.AuxNs560
