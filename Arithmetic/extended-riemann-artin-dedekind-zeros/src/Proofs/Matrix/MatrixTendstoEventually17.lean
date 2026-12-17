module

public import Proofs.Matrix.MatrixTendstoEventually14
public import Proofs.Matrix.MatrixTendstoNhds7
import Proofs.Topology.FilterEnnrealNnreal2
import Proofs.Measure.MeasureEuclideanTendsto2
import Proofs.Finset.LogFinsetEq2
import Proofs.Finset.ExpLogFinset12

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

private theorem eventually_filter_lem_33 {ι : Type} [Finite ι] {x : ι → aux_sym_1917 auxDef_9505}
    (hx : ∀ i, (x i).AuxNs423) : ∀ᶠ I in atTop, ∀ i, AuxNs2717 I (x i) :=
  eventually_all.2 fun i => (hx i).1.elim fun J aux_sym_5952 =>
    (eventually_ge_atTop J).mono fun _ hJI => AuxNs2717.mono ⟨hx i, aux_sym_5952⟩ hJI

variable {F : Flat} {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs2945 F r)
include h

theorem AuxNs2945.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ) (g : Equiv.Perm (auxDef_77 auxDef_9505))
    (hb : ∀ k, (b k).c.AuxNs423) (ha : ∀ i, (a i).c.AuxNs423) (hg : AuxNs4763 g) :
    r.N (Tag.map (aux_sym_1917.move g) ∘ b) (Tag.map (aux_sym_1917.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, aux_sym_5952⟩ := hg
  obtain ⟨I, hJI, h_step_32617, haI⟩ :=
    ((eventually_ge_atTop J).and ((eventually_filter_lem_33 hb).and (eventually_filter_lem_33 ha))).exists
  have hg := aux_lem_29551 aux_sym_5952 hJI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (h_step_32617 k).move hg)
    fun i => (haI i).move hg) ((h I b a m h_step_32617 haI).congr fun j => ?_))
  obtain ⟨e, he⟩ := aux_lem_1187 hg j
  have hp := fun x => AuxNs1314.aux_lem_21655 (I := I) (j := j) he x
  refine Eq.trans (le_antisymm ?_ ?_) (eq_of_matrix_lem_353 F e ..)
  · exact (of_matrix_lem_235 (fun _ => (hp _).2.up le_rfl) (fun _ => (hp _).2.up le_rfl) m).aux_lem_7908 F
      one_pos
  · exact (of_matrix_lem_235 (fun _ => (hp _).1.up le_rfl) (fun _ => (hp _).1.up le_rfl) m).aux_lem_7908 F
      one_pos

private theorem AuxNs2945.lt_of_nnreal_finset_lem {I : Finset auxDef_9505} {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (y : ℝ≥0)
    (β : ℝ) : 0 < r.aux_sym_62 ⟨aux_sym_1917.aux_sym_256, 0⟩ ⟨aux_decl_870 x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.aux_decl_49 I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24
  have hz : aux_decl_870 x ((0 : ℝ≥0) : ℝ) = aux_sym_1917.aux_sym_256 := ite_eq_left le_rfl
  have hcol := hr'.aux_sym_595.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩)
    (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  simp only [Function.comp_def, Tag.up, zero_add] at hcol
  rw [AuxNs1445.aux_sym_62, ← hz, hN (fun _ : Unit => (true, 0, 0)) (fun _ => (true, y, β)) 1, hcol]
  exact mul_pos (Real.exp_pos _)
    ((Real.exp_pos _).trans_eq (hr'.pair ((y : ℝ) • ξ true) ((0 : ℝ≥0) • ξ true)).symm)

private theorem AuxNs2945.lt_of_finset_lem_25 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] {s : aux_sym_10109 auxDef_9505 ρ κ} {I : Finset auxDef_9505} (hs : s.AuxNs91 (AuxNs2717 I)) {a : ℝ} (ha : 0 ≤ a) :
    0 < auxDef_1352 r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  have hpq : (1 : Matrix Unit Unit ℚ) = p * (s.v.map (↑) : Matrix ρ κ ℚ) * q := by
    ext; simp [p, q, Matrix.mul_apply, hi]
  refine (h.lt_of_nnreal_finset_lem (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [AuxNs1445.aux_sym_62, hpq]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨aux_decl_870 (s.x i) a, a * s.β i⟩) _ _ q
    fun i' _ hq => ?_).trans (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  cases (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem AuxNs2945.aux_sym_2084 (hF : F.AuxNs5223) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    [Fintype κ] (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (hs : s.AuxNs91 (aux_sym_141 I E))
    {L : ℝ} (hL : 0 < L) : Tendsto (fun j => (auxDef_11793 F.toAuxStruct18 (finsetDef_206 E j L)).auxDef_2674
      (aux_sym_2084 s I E j) (aux_sym_2735 s I E j) - L * aux_sym_2064 I j) aux_sym_265
      (𝓝 (L * Real.log (auxDef_1352 r s (1 / L)))) := by
  have hon (i) : AuxNs2717 I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.lt_of_finset_lem_25 ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (AuxNs1314.finsetDef_322 s I j L fun i => aux_sym_2134 (s.x i)).ex F L) aux_sym_265
      (𝓝 (auxDef_1352 r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨aux_decl_870 (s.x i) (1 / L), 1 / L * s.β i⟩) _
      (fun _ => of_finset_lem_146 I) fun i => (hon i).aux_decl_870 _).congr
      fun j => (AuxNs1314.aux_lem_8296 I j F hL hF fun i => (hon i).1.1).symm
  have hw : Tendsto (fun j => (∑ e ∈ E, e) * aux_sym_197 j) aux_sym_265 (𝓝 0) := by
    simpa using (AuxNs5422.tendsto_nhds_lem_289.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have aux_sym_10764 := hP.mul ((hw.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at aux_sym_10764
  have hW : Tendsto (fun j => (AuxNs1314.auxDef_635 s I E j L).ex F L) aux_sym_265
      (𝓝 (auxDef_1352 r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP aux_sym_10764
      (fun j => AuxNs1314.aux_le_lem_6774 I j F hL fun i => (hs.1 i).2.2) fun j =>
      AuxNs1314.exp_log_le_lem_75 I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (AuxNs5422.aux_sym_6118 j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he)
          (AuxNs5422.aux_sym_6118 j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [aux_sym_10314.exp_eq_lem_79 F L fun h0 => hj.ne' (aux_sym_10314.aux_eq_zero_lem_2009 F L h0), Real.log_exp,
    mul_div_cancel₀ _ hL.ne']
  rfl

end aux_sym_4249.AuxNs65
