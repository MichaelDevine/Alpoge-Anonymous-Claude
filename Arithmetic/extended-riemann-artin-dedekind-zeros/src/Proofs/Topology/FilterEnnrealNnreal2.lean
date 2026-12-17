module

public import Proofs.Matrix.MatrixTendstoEventually14
public import Proofs.Matrix.MatrixEuclideanTendstoLe4
import Proofs.Convex.ConvexMeasureIntegrableDefs2
import Proofs.Matrix.MatrixTendstoEventually18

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
    AuxNs1711 r (fun j => aux_decl_870 (x j)) (fun j => aux_decl_870 (x j))
      fun j j' => aux_sym_1917.aux_sym_4755 I (x j) (x j') := by
  have hP : ∀ j, AuxNs2717 I (x j) := fun j => ⟨hx j, by cases j; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, h_step_30717, ξ₁, h₀, h₁⟩ := aux_exists_lem_456 (hP false) (hP true) hc
  let ξ : Bool → Fin c.q → ℝ := fun j => bif j then ξ₁ else h_step_30717
  have hL : ∀ j, c.AuxNs1460 (x j) (ξ j) := fun j => by cases j; exacts [h₀, h₁]
  obtain ⟨n, hR, hn⟩ := log_lem_15 c
  refine of_matrix_tendsto_lem_2 F n c.e c.aux_sym_1729 hn ξ (fun j => (hL j).nonneg)
    (fun j j' => ((hL j).aux_sym_4755 (hL j') (hP j) (hP j')).symm) fun b a m => ?_
  refine (h I _ _ m (fun _ => (hP _).aux_decl_870 _) fun _ => (hP _).aux_decl_870 _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have hS : ∀ (p : Bool × ℝ≥0 × ℝ) s, aux_sym_7859 ((aux_sym_10296 I j (aux_decl_870 (x p.1) p.2.1)).up s)
      (((aux_sym_9899 (n j) j ((p.2.1 : ℝ) • ξ p.1)).up s).aux_sym_254 R.e) :=
    fun p => (R.aux_sym_1626 ((hL p.1).aux_decl_870 p.2.1.2) ((hP p.1).aux_decl_870 _).1.1).up
  exact (eq_of_matrix_lem_496 F one_pos (fun k => hS (b k) _) (fun i => hS (a i) _) m).trans
    (eq_of_matrix_lem_353 F R.e 1 1 _ _ m)

theorem AuxNs2945.add (I I' : Finset auxDef_9505) (x x' : aux_sym_1917 auxDef_9505) (hx : AuxNs2717 I x) (hx' : AuxNs2717 I' x')
    (hd : Disjoint I I') :
    AuxNs1711 r (fun j => aux_decl_870 (![x, x', x.add x'] j)) (fun j => aux_decl_870 (![x, x', x.add x'] j))
      !![aux_sym_1917.aux_sym_4755 I x x, 0, aux_sym_1917.aux_sym_4755 I x x;
        0, aux_sym_1917.aux_sym_4755 I' x' x', aux_sym_1917.aux_sym_4755 I' x' x';
        aux_sym_1917.aux_sym_4755 I x x, aux_sym_1917.aux_sym_4755 I' x' x',
        aux_sym_1917.aux_sym_4755 I x x + aux_sym_1917.aux_sym_4755 I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := aux_exists_lem_456 hx hx hx.of_finset_lem_24
  obtain ⟨c', aux_sym_444, -, h_step_26704, -⟩ := aux_exists_lem_456 hx' hx' hx'.of_finset_lem_24
  obtain ⟨n, hR, hn⟩ := log_lem_15 c
  obtain ⟨n', hR', hn'⟩ := log_lem_15 c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ t, 0 ≤ α t ∧ 0 ≤ α' t := by intro t; fin_cases t <;> simp [α, α']
  have hz : ∀ z, aux_decl_870 z 0 = aux_sym_1917.aux_sym_256 := fun _ => ite_eq_left le_rfl
  have h_step_45986 : ∀ t y, aux_decl_870 (![x, x', x.add x'] t) y =
      (aux_decl_870 x (y * α t)).add (aux_decl_870 x' (y * α' t)) := by
    intro t y; fin_cases t <;> simp [α, α', hz, aux_sym_627, aux_sym_8125]
  refine of_matrix_tendsto_lem_2 F (fun j => aux_sym_229 (n j) (n' j)) (aux_sym_229 c.e c'.e) (fun i => ?_)
    (fun i => ?_) (fun t => aux_sym_229 (α t • ξ) (α' t • aux_sym_444)) (fun t i => ?_) (fun t t' => ?_)
    fun b a m => ?_
  any_goals obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp only [aux_eq_lem_7124, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  · exact c.aux_sym_1729 p
  · exact c'.aux_sym_1729 p
  · exact hn p
  · exact hn' p
  · exact mul_nonneg (hα t).1 (hξ.nonneg p)
  · exact mul_nonneg (hα t).2 (h_step_26704.nonneg p)
  · rw [sum_eq_lem_359, hξ.aux_sym_4755 hξ hx hx, h_step_26704.aux_sym_4755 h_step_26704 hx' hx']
    simp only [aux_eq_lem_7124, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    fin_cases t <;> fin_cases t' <;> simp [α, α']
  simp only [h_step_45986]
  refine tendsto_nhds_of_eventually_lem_16 (h (I ∪ I') _ _ m (fun _ => (hx.aux_decl_870 _).add (hx'.aux_decl_870 _))
    fun _ => (hx.aux_decl_870 _).add (hx'.aux_decl_870 _)) fun η hη => ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_filter_of_matrix_lem F hd
    (fun k => ⟨(aux_decl_870 x ((b k).2.1 * α (b k).1), aux_decl_870 x' ((b k).2.1 * α' (b k).1)), (b k).2.2⟩)
    (fun i => ⟨(aux_decl_870 x ((a i).2.1 * α (a i).1), aux_decl_870 x' ((a i).2.1 * α' (a i).1)), (a i).2.2⟩) m
    (fun _ => ⟨hx.aux_decl_870 _, hx'.aux_decl_870 _⟩) (fun _ => ⟨hx.aux_decl_870 _, hx'.aux_decl_870 _⟩) hη),
    Nat.hyperfilter_le_atTop (eventually_ge_atTop (#I + #I'))] with j hj hj'
  obtain ⟨R⟩ := hR j (by omega)
  obtain ⟨R'⟩ := hR' j (by omega)
  have hS : ∀ (p : Fin 3 × ℝ≥0 × ℝ) s, ∃ e, aux_sym_7859 (((aux_sym_10296 I j (aux_decl_870 x (p.2.1 * α p.1))).mul
      (aux_sym_10296 I' j (aux_decl_870 x' (p.2.1 * α' p.1)))).up s) e ∧ aux_sym_7859 e (((aux_sym_9899 (aux_sym_229 (n j) (n' j)) j
      ((p.2.1 : ℝ) • aux_sym_229 (α p.1 • ξ) (α' p.1 • aux_sym_444))).up s).aux_sym_254
      ((R.e.prodCongr R'.e).trans (auxDef_6712 (n j) (n' j)))) := fun p s => by
    rw [aux_eq_lem_10783, smul_smul, smul_smul]
    obtain ⟨e, h₁, h₂⟩ := R.exists_of_finset_lem_12 R' (hξ.aux_decl_870 (mul_nonneg p.2.1.2 (hα p.1).1))
      (h_step_26704.aux_decl_870 (mul_nonneg p.2.1.2 (hα p.1).2)) (hx.aux_decl_870 _).1.1 (hx'.aux_decl_870 _).1.1
    exact ⟨e.up s, h₁.up s, h₂.up s⟩
  choose E hE h_step_42058 using hS
  have hQ := (eq_of_matrix_lem_496 F one_pos (fun k => hE (b k) (-(b k).2.2))
    (fun i => hE (a i) (a i).2.2) m).trans
    ((eq_of_matrix_lem_496 F one_pos (fun k => h_step_42058 (b k) _) (fun i => h_step_42058 (a i) _) m).trans
      (eq_of_matrix_lem_353 F _ 1 1 _ _ m))
  exact ⟨hj.1.trans_eq (congrArg (η * ·) hQ), hQ.symm.trans_le hj.2⟩

end aux_sym_4249.AuxNs65
