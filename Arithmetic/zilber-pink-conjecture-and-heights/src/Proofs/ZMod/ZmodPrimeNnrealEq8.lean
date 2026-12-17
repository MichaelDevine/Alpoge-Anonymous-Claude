module
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1767
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) : aux_sym_312 p C z s = aux_sym_312 p C z' s :=
  aux_eq_lem_12947 p _ _ _ _ (Finset.forall_mem_map.2 fun v aux_sym_6589 => by simp only [eq_of_zmod_lem_284, h v aux_sym_6589])
theorem sum_le_lem_237 (u : M.F) : ∑ v ∈ C, aux_sym_6129 u (z v) ≤ aux_sym_6129 u (aux_sym_312 p C z s) := by
  simpa [aux_sym_876 u, eq_of_zmod_lem_284, aux_sym_312] using
    sum_le_lem_121 p (C.map (aux_sym_138 p)) (fun w => z (Function.invFun (aux_sym_138 p) w)) (aux_sym_138 p s) u
private theorem sum_eq_of_zmod_nnreal_lem_18 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p C z s) ∧
      aux_sym_312 p C (fun v => z v ⊞₂ b v • n) s = aux_sym_312 p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (aux_sym_138 p), aux_sym_6440.AuxNs5301 n n' (z (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)) :=
    Finset.forall_mem_map.2 fun v aux_sym_6589 => by rw [eq_of_zmod_lem_284]; exact hn.aux_iff_lem_232.2 (hk v aux_sym_6589)
  have e := sum_eq_of_nnreal_lem_13 p _ _ (aux_sym_138 p s) hn hk' fun w => b (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) w)
  simp only [Finset.sum_map, eq_of_zmod_lem_284] at e
  exact ⟨hn.aux_iff_lem_232.1 (aux_lem_9654 p _ _ _ hn hk'), e⟩
open Classical in
theorem aux_eq_lem_8139 {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, aux_sym_10020.aux_sym_5591 n n' (z v)) :
    aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p C z s) ∧
      ∀ a ∈ C, aux_sym_312 p C (fun v => if v = a then z v ⊞₂ n else z v) s = aux_sym_312 p C z s ⊞₂ n := by
  refine ⟨(sum_eq_of_zmod_nnreal_lem_18 hn hk 0).1, fun a ha => ?_⟩
  have e := (sum_eq_of_zmod_nnreal_lem_18 (s := s) hn hk fun v => if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact aux_eq_lem_16612 fun v _ => by split_ifs <;> simp [aux_sym_4274]
theorem aux_eq_lem_7484 {P : Set M.F} (hP : AuxNs5943 P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, AuxNs2493 P (x v) (φ v))
    {y : M.F} (hy : AuxNs2493 P y fun u => ∑ v ∈ C, φ v u) :
    aux_sym_312 p C (fun v => z v ⊞₂ x v) s = aux_sym_312 p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, AuxNs2493 P w (fun u => ∑ v ∈ T, φ v u) ∧
      aux_sym_312 p C (fun v => if v ∈ T then z v ⊞₂ x v else z v) s = aux_sym_312 p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨0, (AuxNs2493.aux_sym_256 hP).congr fun u _ => by simp, by simp [aux_sym_4274]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨h_step_24005, o, k⟩ := (hx a).aux_lem_18324
      have st := (aux_eq_lem_8139 (s := s) (z := fun v => if v ∈ T then z v ⊞₂ x v else z v) o
        fun v aux_sym_6589 => k _ (by split_ifs; exacts [hP.box _ (hz v aux_sym_6589) _ (hx v).mem, hz v aux_sym_6589])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, aux_sym_5591.aux_lem_58 o (aux_eq_lem_8139 o fun v aux_sym_6589 => k _ (hz v aux_sym_6589)).1 (k _ hw.mem), ← aux_eq_lem_16612] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ => by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← AuxNs2493.aux_lem_392 hw hy fun _ _ => rfl, ← e]; exact aux_eq_lem_16612 fun v aux_sym_6589 => by rw [ite_eq_left aux_sym_6589]
end aux_sym_4249.aux_sym_1256.AuxNs1767
