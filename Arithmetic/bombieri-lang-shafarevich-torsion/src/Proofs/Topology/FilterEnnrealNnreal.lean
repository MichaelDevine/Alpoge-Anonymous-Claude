module

public import Proofs.Matrix.MatrixTendstoEventually6
public import Proofs.Matrix.MatrixEuclideanTendstoLe2
import Proofs.Convex.ConvexMeasureIntegrableDefs
import Proofs.Matrix.MatrixEuclideanTendsto

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65
open AuxNs559

variable {F : Flat} {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs2945 F r)
include h

theorem AuxNs2945.aux_decl_49 (I : Finset auxDef_9505) (x : Bool → aux_sym_1917 auxDef_9505) (hx : ∀ j, (x j).AuxNs423)
    (hc : aux_sym_1917.AuxNs6159 I (x false) (x true)) :
    AuxNs1711 r (fun j => aux_decl_870 (x j)) (fun j => aux_decl_870 (x j)) fun j j' => aux_sym_1917.aux_sym_4755 I (x j) (x j') := by
  have hon : ∀ o, AuxNs2717 I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : AuxNs1512 I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.AuxNs1460 (x o) (ξ o) := by
    obtain ⟨c, ξ, aux_sym_444, h₀, h₁⟩ := aux_exists_lem_456 (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ aux_sym_444, Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := log_lem_15 c
  refine of_matrix_tendsto_lem_2 F n c.e c.aux_sym_1729 hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).aux_sym_4755 (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨aux_decl_870 (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨aux_decl_870 (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).aux_decl_870 _) fun i => (hon _).aux_decl_870 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have aux_sym_1626 : ∀ o (y : ℝ≥0), aux_sym_7859 (aux_sym_10296 I j (aux_decl_870 (x o) y)) ((aux_sym_9899 (n j) j ((y : ℝ) • ξ o)).aux_sym_254 R.e) :=
    fun o y => R.aux_sym_1626 ((hξ o).aux_decl_870 y.2) ((hon o).aux_decl_870 y).1.1
  exact (eq_of_matrix_lem_496 F one_pos (fun k => (aux_sym_1626 _ _).up _) (fun i => (aux_sym_1626 _ _).up _) m).trans
    (eq_of_matrix_lem_353 F R.e 1 1 (fun k => (aux_sym_9899 (n j) j _).up _) (fun i => (aux_sym_9899 (n j) j _).up _) m)

theorem AuxNs2945.add (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505) (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x') (hd : Disjoint I I') :
    AuxNs1711 r (fun j => aux_decl_870 (![x, x', x.add x'] j)) (fun j => aux_decl_870 (![x, x', x.add x'] j))
      !![aux_sym_1917.aux_sym_4755 I x x, 0, aux_sym_1917.aux_sym_4755 I x x;
        0, aux_sym_1917.aux_sym_4755 I' x' x', aux_sym_1917.aux_sym_4755 I' x' x';
        aux_sym_1917.aux_sym_4755 I x x, aux_sym_1917.aux_sym_4755 I' x' x', aux_sym_1917.aux_sym_4755 I x x + aux_sym_1917.aux_sym_4755 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := aux_exists_lem_456 hx hx hx.of_finset_lem_24
  obtain ⟨c', aux_sym_444, -, h_step_26704, -⟩ := aux_exists_lem_456 hx' hx' hx'.of_finset_lem_24
  obtain ⟨n, hR, hn⟩ := log_lem_15 c
  obtain ⟨n', hR', hn'⟩ := log_lem_15 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505 := fun o y => (aux_decl_870 x (y * α o), aux_decl_870 x' (y * α' o))
  have hz : ∀ o y, AuxNs2717 I (z o y).1 ∧ AuxNs2717 I' (z o y).2 := fun o y => ⟨hx.aux_decl_870 _, hx'.aux_decl_870 _⟩
  have aux_sym_1264 : ∀ o y, (z o y).1.add (z o y).2 = aux_decl_870 (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : aux_sym_1917 auxDef_9505, aux_decl_870 w 0 = aux_sym_1917.aux_sym_256 := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, aux_sym_627, aux_sym_8125]
  refine of_matrix_tendsto_lem_2 F (fun j => aux_sym_229 (n j) (n' j)) (aux_sym_229 c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => aux_sym_229 (α o • ξ) (α' o • aux_sym_444)) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [aux_eq_lem_7124]
    exacts [c.aux_sym_1729 p, c'.aux_sym_1729 p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [aux_eq_lem_7124]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [aux_eq_lem_7124]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (h_step_26704.nonneg p)]
  · rw [sum_eq_lem_359, hξ.aux_sym_4755 hξ hx hx, h_step_26704.aux_sym_4755 h_step_26704 hx' hx']
    simp only [aux_eq_lem_7124, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨aux_decl_870 (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aux_decl_870 (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => aux_sym_1264 _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => aux_sym_1264 _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_nhds_of_eventually_lem_16 (by simpa only [aux_sym_1264] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (eventually_filter_of_matrix_lem F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have aux_sym_1626 : ∀ o (y : ℝ≥0), ∃ e, aux_sym_7859 ((aux_sym_10296 I j (z o y).1).mul (aux_sym_10296 I' j (z o y).2)) e ∧
      aux_sym_7859 e ((aux_sym_9899 (aux_sym_229 (n j) (n' j)) j ((y : ℝ) • aux_sym_229 (α o • ξ) (α' o • aux_sym_444))).aux_sym_254
        ((R.e.prodCongr R'.e).trans (auxDef_6712 (n j) (n' j)))) := fun o y => by
    rw [aux_eq_lem_10783, smul_smul, smul_smul]
    exact R.exists_of_finset_lem_12 R' (hξ.aux_decl_870 (mul_nonneg y.2 (hα o).1)) (h_step_26704.aux_decl_870 (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using aux_sym_1626
  exact ((eq_of_matrix_lem_496 F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (eq_of_matrix_lem_496 F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (eq_of_matrix_lem_353 F _ 1 1 (fun k => (aux_sym_9899 _ j _).up _) (fun i => (aux_sym_9899 _ j _).up _) m)

end aux_sym_4249.AuxNs65
