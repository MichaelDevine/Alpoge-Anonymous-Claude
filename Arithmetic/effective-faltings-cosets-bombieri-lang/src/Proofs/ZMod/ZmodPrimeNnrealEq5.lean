module

public import Proofs.Measure.MeasurableMeasureIntegral5

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem eq_of_zmod_lem_241 (v : OnePoint (ZMod p)) : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p v) = v :=
  Function.leftInverse_invFun (aux_sym_138 p).injective v
theorem mem_of_zmod_lem_2 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (aux_sym_138 (K := aux_sym_7932 p) p), P (Function.invFun (aux_sym_138 p) w) := fun w hw => by
  obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_map.1 hw
  rw [eq_of_zmod_lem_241]
  exact h v aux_sym_6589
theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) (s) : aux_sym_312 p C z s = aux_sym_312 p C z' s := aux_eq_lem_12947 p _ _ _ _ (mem_of_zmod_lem_2 h)
theorem sum_le_lem_237 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  simpa only [aux_sym_312, Finset.sum_map, eq_of_zmod_lem_241] using
    sum_le_lem_121 p (C.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) u
theorem eq_zero_of_zmod_lem_6 (z : OnePoint (ZMod p) → M.F) (s) : aux_sym_312 p ∅ z s = 0 :=
  aux_iff_lem_479.1 (le_antisymm (sum_le_lem_265 p _ _ _) (aux_sym_6881 _))
theorem eq_of_zmod_lem_365 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : aux_sym_312 p C z s = z a := by
  rw [aux_sym_312, eq_of_finset_lem_73 p _ _ (N := {aux_sym_138 p a}) (by simpa using ha), aux_eq_lem_1620, eq_of_zmod_lem_241]
  intro w hw aux_sym_8036
  obtain ⟨v, aux_sym_6589, rfl⟩ := Finset.mem_map.1 hw
  rw [eq_of_zmod_lem_241]
  exact h0 v aux_sym_6589 fun e => aux_sym_8036 (by simp [e])

variable {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ C, aux_sym_6440.AuxNs5301 n n' (z v))
include hn hk
theorem aux_lem_1503 (s) : aux_sym_6440.AuxNs5301 n n' (aux_sym_312 p C z s) := aux_lem_9654 p _ _ _ hn (mem_of_zmod_lem_2 hk)
theorem aux_eq_lem_8139 (c : ℝ≥0) (s) : aux_sym_312 p C (fun v => z v ⊞₂ c • n) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [aux_sym_312, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum_eq_of_nnreal_lem_13 p (C.map (aux_sym_138 p)) (fun v => z (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s) hn (mem_of_zmod_lem_2 hk) fun _ => c
theorem sum_eq_lem_458 (s) : aux_sym_6129 n (aux_sym_312 p C z s) = ∑ v ∈ C, aux_sym_6129 n (z v) := by
  have h₁ := sum_le_lem_237 C z s n
  have h₂ := sum_le_lem_237 C z s n'
  have h₃ := (hn.aux_sym_6701 _).1 (aux_lem_1503 hn hk s)
  have h₄ : ∑ v ∈ C, aux_sym_6129 (z v) n + ∑ v ∈ C, aux_sym_6129 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v aux_sym_6589 => (hn.aux_sym_6701 _).1 (hk v aux_sym_6589)
  simp only [aux_sym_876 n]
  linarith

end aux_sym_4249.aux_sym_1256
