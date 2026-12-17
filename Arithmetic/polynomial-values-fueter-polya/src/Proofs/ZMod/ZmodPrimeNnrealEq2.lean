module

public import Proofs.Measure.MeasurableMeasureIntegral5
public import Proofs.Metric.DistNnrealFinsetEq2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}

private theorem eq_of_zmod_lem_284 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v

private theorem mem_of_zmod_lem_13 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ v ∈ C.map (aux_sym_138 (K := aux_sym_7932 p) p), P (Function.invFun (aux_sym_138 p) v) := fun v aux_sym_6589 => by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 aux_sym_6589
  rw [eq_of_zmod_lem_284]
  exact h w hw

theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) : aux_sym_312 p C z s = aux_sym_312 p C z' s :=
  aux_eq_lem_12947 p _ _ _ _ (mem_of_zmod_lem_13 h)

theorem sum_le_lem_237 (u : M.F) : ∑ v ∈ C, aux_sym_6129 u (z v) ≤ aux_sym_6129 u (aux_sym_312 p C z s) := by
  have := sum_le_lem_121 p (C.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) u
  simp only [Finset.sum_map, eq_of_zmod_lem_284, aux_sym_876 _ u] at this
  exact this

open Classical in
theorem aux_eq_lem_8139 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p C z s) ∧
      ∀ a ∈ C, aux_sym_312 p C (fun v => if v = a then z v ⊞₂ n else z v) s = aux_sym_312 p C z s ⊞₂ n := by
  have aux_sym_10934 := mem_of_zmod_lem_13 fun v aux_sym_6589 => (aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).2 (hk v aux_sym_6589)
  refine ⟨(aux_sym_6440.aux_sym_9799.aux_sym_6701 hn _).1 (aux_lem_9654 p _ _ _ hn aux_sym_10934), fun a ha => ?_⟩
  have := sum_eq_of_nnreal_lem_13 p _ _ (aux_sym_138 p s) hn aux_sym_10934 fun v => if Function.invFun (aux_sym_138 p) v = a then 1 else 0
  simp only [Finset.sum_map, eq_of_zmod_lem_284, Finset.sum_ite_eq', ha, ite_true, one_smul] at this
  refine Eq.trans (aux_eq_lem_12947 p _ _ _ _ fun v _ => ?_) this
  split_ifs <;> simp [*]

theorem aux_eq_lem_7484 {P : Set M.F} (hP : AuxNs5943 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, AuxNs2493 P (x v) (φ v)) {y : M.F}
    (hy : AuxNs2493 P y fun u => ∑ v ∈ C, φ v u) : aux_sym_312 p C (fun v => z v ⊞₂ x v) s = aux_sym_312 p C z s ⊞₂ y := by
  classical
  have part : ∀ D ⊆ C, ∃ y, AuxNs2493 P y (fun u => ∑ v ∈ D, φ v u) ∧
      aux_sym_312 p C (fun v => if v ∈ D then z v ⊞₂ x v else z v) s = aux_sym_312 p C z s ⊞₂ y := by
    intro D
    induction D using Finset.induction_on with
    | empty => exact fun _ => ⟨0, AuxNs2493.aux_sym_256 hP, by simp⟩
    | insert a D ha ih =>
      intro hD
      obtain ⟨y, hy, e⟩ := ih ((Finset.subset_insert a D).trans hD)
      obtain ⟨n', aux_sym_2786, par⟩ := (hx a).aux_lem_18324
      have mem : ∀ v ∈ C, (if v ∈ D then z v ⊞₂ x v else z v) ∈ P := fun v aux_sym_6589 => by
        split_ifs
        exacts [hP.box _ (hz v aux_sym_6589) _ (hx v).mem, hz v aux_sym_6589]
      refine ⟨y ⊞₂ x a, (hy.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm], ?_⟩
      rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 (aux_eq_lem_8139 aux_sym_2786 fun v aux_sym_6589 => par _ (hz v aux_sym_6589)).1 (par y hy.mem), ← e,
        ← (aux_eq_lem_8139 aux_sym_2786 fun v aux_sym_6589 => par _ (mem v aux_sym_6589)).2 a (hD (Finset.mem_insert_self a D))]
      refine aux_eq_lem_16612 fun v _ => ?_
      by_cases aux_sym_6589 : v = a
      · simp [aux_sym_6589, ha]
      · simp [aux_sym_6589]
  obtain ⟨y', hy', e⟩ := part C subset_rfl
  rw [hy.aux_lem_392 hy' fun _ _ => rfl, ← e]
  exact aux_eq_lem_16612 fun v aux_sym_6589 => (ite_eq_left aux_sym_6589).symm

end aux_sym_4249.aux_sym_1256.AuxNs1767
