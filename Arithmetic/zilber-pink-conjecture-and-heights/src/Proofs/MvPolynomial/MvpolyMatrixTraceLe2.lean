import Proofs.IntermediateField.IntermediateFieldMvpolyPoly143

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem aux_le_lem_7628 (G : AuxStruct184) (l : aux_sym_3875) {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) {𝔨 : Lie (g + r)} {p p' : aux_sym_3628 (g + r)}
    (h : aux_sym_5787 𝔨 p) (hp' : p' ∈ aux_sym_10858 g r) (h1 : aux_sym_179 𝔨 p ⊆ D.aux_sym_251 p') (h2 : aux_sym_5355 (aux_sym_2974 𝔲 p') p' = aux_sym_5355 (aux_sym_2974 𝔲 p) p) :
    aux_sym_5617 𝔨 p ≤ aux_sym_5617 (aux_sym_2974 𝔲 p) p := by
  have : Countable (AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have m := fun T hT => (((l.fld_1691 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  have t := fun γ : aux_sym_5353 g r M => ((aux_lem_4573 G l (aux_sym_9218 l γ.2) (aux_lem_30314 G l (aux_sym_9218 l γ.2) 𝔲 hp')).2.2 p' hp').2
  obtain ⟨U, Φ, Ξ, ⟨⟨a1, a2, a3, -, aux_sym_6438⟩, aux_sym_6135, -, -, -, -⟩⟩ := l.fld_1393 g r 𝔨 p h
  obtain ⟨_, ⟨γ, rfl⟩, aux_sym_8407⟩ := l.fld_2917 g r _ U Φ (Set.range fun γ : aux_sym_5353 g r M => aux_sym_179 (aux_sym_2974 𝔲 (aux_sym_47 γ.1.1 p')) (aux_sym_47 γ.1.1 p')) a1
    (a2.isConnected ⟨0, a3⟩) aux_sym_6135 (Set.countable_range _) (Set.forall_mem_range.2 fun γ => ⟨_, _, ((t γ).1 (m _ hp')).aux_sym_9307 l, rfl⟩)
    (aux_sym_6438.le.trans fun _ a => a.1) ⟨0, a3, eventually_of_mem (a1.mem_nhds a3) fun w hw =>
      (h1 (aux_sym_6438.le ⟨w, hw, rfl⟩)).elim fun γ ⟨a, T, b, c⟩ => ⟨_, ⟨⟨γ, a⟩, rfl⟩, (t ⟨γ, a⟩).2.1.le ⟨T, b, c.symm⟩⟩⟩
  rw [aux_sym_6438] at aux_sym_8407
  have aux_sym_6691 := (t γ).1 (m _ hp')
  have aux_sym_5404 := aux_sym_6691.aux_lem_26489.1 (aux_sym_8407 (aux_mem_lem_1481 _ h.1))
  have aux_sym_9087 := ((l.fld_256 g r _ _ (aux_sym_5404.aux_sym_9307 l)).2.2.2.1 _ ((m _ h.1).aux_sym_9307 l)).2.2.2.1.2 (((aux_sym_6691.aux_eq_lem_13396 l aux_sym_5404).trans
    ((t γ).2.2.trans h2)).trans_le (aux_le_lem_2017 (le_inf (sup_le (aux_sym_5404.aux_le_lem_7911 l) le_sup_right) le_rfl) p))
  exact (Submodule.eq_of_le_of_finrank_le (aux_le_lem_7238 inf_le_left p) (aux_le_lem_9442 l h ((m _ h.1).aux_sym_9307 l)
    (aux_sym_8407.trans ((aux_sym_6691.aux_eq_lem_15017 aux_sym_5404).ge.trans aux_sym_9087)))).ge.trans (aux_le_lem_7238 inf_le_right p)

theorem complex_dist_eq_lem_5 {n : ℕ} {T : ℂ → aux_sym_3628 n} (h : aux_sym_8435 (aux_sym_6188 T)) {s : aux_sym_3628 n}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, ∃ γ : aux_sym_5458 n, aux_sym_47 γ.1 s = T t) : ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht =>
  have : Countable (AuxNs196 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  Matrix.ext fun i j => (Set.countable_range fun γ : aux_sym_5458 n => aux_sym_47 γ.1 s i j).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t ht => (h1 t ht).imp fun _ e => congrFun (congrFun e i) j)
    ((convex_ball _ _).isPreconnected.image _ (h (i, j)).continuousOn) ⟨t, ht, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩

theorem trace_complex_eq_lem_7 {n : ℕ} (L : AuxNs196 n ℤ) (Δ : aux_sym_3628 n) :
    ∑ j : AuxNs119 n, (L (.inr j.2) (.inl j.1) : ℂ) * aux_sym_261 Δ j = (toC (aux_sym_345 L) * fromBlocks 0 Δ 0 0).trace := by
  rw [Fintype.sum_prod_type_right]
  simp [Matrix.trace, Matrix.mul_apply, toC, aux_sym_345, aux_sym_261]
theorem aux_lem_12023 {n : ℕ} {L : AuxNs196 n ℤ} {Y : AuxNs196 n ℂ} {a b : ℝ} (h : ∀ i j, |(L i j : ℝ)| ≤ a) (h' : ∀ i j, ‖Y i j‖ ≤ b) :
    ‖(toC (aux_sym_345 L) * Y).trace‖ ≤ (n + n) * ((n + n) * (a * b)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine le_of_le_of_eq (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ (n := fun _ => a * b) fun j _ => ?_) (by simp)
  rw [norm_mul]
  exact mul_le_mul (by simpa [toC, aux_sym_345] using h i j) (h' j i) (norm_nonneg _) ((abs_nonneg _).trans (h i j))

end N
end aux_sym_2832
