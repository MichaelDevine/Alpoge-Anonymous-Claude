module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureSubgroupEventually2
public import Proofs.Measure.MeasureZmodPrime164
import Proofs.Measure.MeasureZmodPrime153

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Field
variable {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W)

theorem aux_eq_lem_4286 (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.aux_decl_62 (aux_sym_1256.aux_sym_5842 u N) = aux_sym_1256.aux_sym_5842 (fun i => c.aux_decl_62 (u i)) N := by
  induction N with
  | zero => exact c.aux_eq_zero_lem_633
  | succ n ih =>
    show c.aux_decl_62 (aux_sym_1256.aux_sym_5842 u n ⊞₂ u n) = aux_sym_1256.aux_sym_5842 (fun i => c.aux_decl_62 (u i)) n ⊞₂ c.aux_decl_62 (u n)
    rw [c.aux_eq_lem_1073, ih]

theorem eq_of_list_lem_14 {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.aux_decl_62 ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.aux_decl_62 (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.aux_eq_zero_lem_633
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.aux_eq_lem_1073, ih]

theorem aux_eq_lem_10684 (u : ℕ → c.W'.M.F) (N : ℕ) : c.aux_decl_62 (aux_sym_1256.aux_sym_1581 u N) = aux_sym_1581 (fun i => c.aux_decl_62 (u i)) N := by
  unfold aux_sym_1256.aux_sym_1581
  rw [c.eq_of_nnreal_lem_250, aux_eq_lem_4286]

theorem eq_of_finset_lem_235 {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.aux_decl_62 (aux_sym_4518 s u) = aux_sym_4518 s fun i => c.aux_decl_62 (u i) := eq_of_list_lem_14 c s.toList u

theorem eq_of_subgroup_lem_27 {S : Subgroup auxDef_4947} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.aux_decl_62 (Lift.aux_sym_4036 θ u i) = Lift.aux_sym_4036 θ (c.aux_decl_62 u) i := by
  unfold Lift.aux_sym_4036
  by_cases h : i < N <;> simp [h, c.aux_sym_5140]

theorem eq_of_subgroup_lem_33 (S : Subgroup auxDef_4947) [Finite S] (u : c.W'.M.F) : c.aux_decl_62 (Lift.subgroupDef_10 S u) = Lift.subgroupDef_10 S (c.aux_decl_62 u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * aux_sym_2804 u ^ 2 / ε ^ 2)
  have aux_sym_6804 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.dist_le_of_subgroup_lem_2 S (u := u) (R := aux_sym_2804 u) le_rfl aux_sym_6804
  have h2 := Lift.dist_le_of_subgroup_lem_2 S (u := c.aux_decl_62 u) (R := aux_sym_2804 u) (le_of_eq (c.aux_eq_lem_14581 u u).2) aux_sym_6804
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.aux_decl_62 (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ u) N) = aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (c.aux_decl_62 u)) N := by
    rw [aux_eq_lem_10684]
    congr 1
    funext i
    exact eq_of_subgroup_lem_27 c θ u i
  have hd : dist (c.aux_decl_62 (Lift.subgroupDef_10 S u)) (Lift.subgroupDef_10 S (c.aux_decl_62 u)) ≤
      dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ u) N) (Lift.subgroupDef_10 S u) +
        dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (c.aux_decl_62 u)) N) (Lift.subgroupDef_10 S (c.aux_decl_62 u)) := by
    calc _ ≤ dist (c.aux_decl_62 (Lift.subgroupDef_10 S u)) (c.aux_decl_62 (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ u) N)) +
          dist (c.aux_decl_62 (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ u) N)) (Lift.subgroupDef_10 S (c.aux_decl_62 u)) := dist_triangle _ _ _
      _ = _ := by rw [c.aux_lem_6748.dist_eq, dist_comm, hm]
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast aux_sym_6804
  have hb : 4 * aux_sym_2804 u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ h_step_7190]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * aux_sym_2804 u ^ 2 / N = 2 * (aux_sym_2804 u ^ 2 / N + aux_sym_2804 u ^ 2 / N) := by ring
  set a := dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ u) N) (Lift.subgroupDef_10 S u)
  set b := dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (c.aux_decl_62 u)) N) (Lift.subgroupDef_10 S (c.aux_decl_62 u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ aux_sym_2804 u ^ 2 / N + aux_sym_2804 u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem aux_eq_lem_14360 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) (u : c.W'.M.F) : c.aux_decl_62 (aux_decl_921 Z u) = aux_decl_921 Z (c.aux_decl_62 u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.eventually_filter_le_lem_116 aux_sym_5944 u (half_pos hε)).and (Lift.eventually_filter_le_lem_116 aux_sym_5944 (c.aux_decl_62 u) (half_pos hε))).exists
  haveI := Lift.of_finset_lem_45 Z I
  calc dist (c.aux_decl_62 (aux_decl_921 Z u)) (aux_decl_921 Z (c.aux_decl_62 u))
      ≤ dist (c.aux_decl_62 (aux_decl_921 Z u)) (c.aux_decl_62 (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) u)) +
          dist (c.aux_decl_62 (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) u)) (aux_decl_921 Z (c.aux_decl_62 u)) := dist_triangle _ _ _
    _ = dist (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) u) (aux_decl_921 Z u) +
          dist (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (c.aux_decl_62 u)) (aux_decl_921 Z (c.aux_decl_62 u)) := by
        rw [c.aux_lem_6748.dist_eq, dist_comm, eq_of_subgroup_lem_33]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem aux_eq_lem_5036 (u : c.W'.M.F) : c.aux_decl_62 (aux_sym_10645 u) = aux_sym_10645 (c.aux_decl_62 u) := by
  have aux_sym_5944 : Loc (fun _ : aux_sym_1797 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← aux_eq_lem_8332 () u, ← aux_eq_lem_8332 () (c.aux_decl_62 u)]
  exact aux_eq_lem_14360 c aux_sym_5944 u

theorem eq_of_finset_lem_386 (I : Finset aux_sym_247) : c.aux_decl_62 (finsetDef_215 c.W' I) = finsetDef_215 W I := by
  show aux_sym_3844.aux_decl_926 c.φ (c.aux_sym_6360 Unit) (c.W'.F (aux_sym_1917.aux_sym_8411 ⊤ I)) = W.F (aux_sym_1917.aux_sym_8411 ⊤ I)
  exact c.F _ (of_finset_lem_193 I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} (c : Core W)

theorem eq_of_zmod_lem_85 {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.aux_decl_62 (aux_sym_5944 p e z s) = aux_sym_5944 p e (fun v => c.aux_decl_62 (z v)) s := (aux_eq_lem_5917 p he c.φ (c.aux_sym_6360 Unit) z s).symm

end Char

end aux_sym_9833
