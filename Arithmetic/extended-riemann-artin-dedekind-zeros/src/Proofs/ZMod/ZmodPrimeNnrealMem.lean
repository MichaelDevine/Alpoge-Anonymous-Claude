module

public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

theorem mem_of_zmod_lem_2 {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (aux_sym_138 (K := aux_sym_7932 p) p), P (Function.invFun (aux_sym_138 p) w) := by
  simpa [eq_of_zmod_lem_284] using h

theorem aux_eq_lem_16612 (h : ∀ v ∈ C, z v = z' v) (s) : aux_sym_312 p C z s = aux_sym_312 p C z' s :=
  aux_eq_lem_12947 p _ _ _ _ (mem_of_zmod_lem_2 h)

theorem sum_le_lem_237 (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, aux_sym_6129 (z v) u ≤ aux_sym_6129 (aux_sym_312 p C z s) u := by
  simpa [aux_sym_312, eq_of_zmod_lem_284] using sum_le_lem_121 p (C.map (aux_sym_138 (K := aux_sym_7932 p) p))
    (fun w => z (Function.invFun (aux_sym_138 p) w)) (aux_sym_138 p s) u

theorem eq_zero_of_zmod_lem_6 (z : OnePoint (ZMod p) → M.F) (s) : aux_sym_312 p ∅ z s = 0 :=
  (aux_eq_lem_12947 p _ _ (fun _ => 0) _ (by simp)).trans (aux_eq_zero_lem_1539 p _ _)

theorem eq_of_zmod_lem_365 {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) :
    aux_sym_312 p C z s = z a := by
  rw [aux_sym_312, eq_of_finset_lem_73 p _ _ (Finset.singleton_subset_iff.2 (Finset.mem_map_of_mem _ ha)),
    aux_eq_lem_1620, eq_of_zmod_lem_284]
  simpa [eq_of_zmod_lem_284] using h0

private theorem sum_eq_of_finset_lem_96 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') {N : Finset (OnePoint (aux_sym_7932 p))}
    {y : OnePoint (aux_sym_7932 p) → M.F} (hy : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (y v)) (t : OnePoint (aux_sym_7932 p)) :
    aux_sym_6440.AuxNs5301 n n' (aux_sym_10283 p N y t) ∧ aux_sym_6129 (aux_sym_10283 p N y t) n = ∑ v ∈ N, aux_sym_6129 (y v) n := by
  have e : ∑ v ∈ N, (aux_sym_6129 (y v) n + aux_sym_6129 (y v) n') = 0 :=
    Finset.sum_eq_zero fun v aux_sym_6589 => (hn.aux_sym_6701 _).1 (hy v aux_sym_6589)
  rw [Finset.sum_add_distrib] at e
  have := aux_le_lem_7342 hn (aux_sym_10283 p N y t)
  have := sum_le_lem_121 p N y t n
  have := sum_le_lem_121 p N y t n'
  exact ⟨(hn.aux_sym_6701 _).2 (by linarith), by linarith⟩

variable {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ C, aux_sym_6440.AuxNs5301 n n' (z v))
include hn hk

theorem aux_lem_1503 (s) : aux_sym_6440.AuxNs5301 n n' (aux_sym_312 p C z s) :=
  (sum_eq_of_finset_lem_96 hn (mem_of_zmod_lem_2 hk) _).1

theorem aux_eq_lem_8139 (c : ℝ≥0) (s) :
    aux_sym_312 p C (fun v => z v ⊞₂ c • n) s = aux_sym_312 p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  have hy := mem_of_zmod_lem_2 hk
  set N := C.map (aux_sym_138 (K := aux_sym_7932 p) p)
  set y : OnePoint (aux_sym_7932 p) → M.F := fun w => z (Function.invFun (aux_sym_138 p) w)
  set η := aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (((C.card : ℝ≥0) * c) • n)
  have hip (t) :
      aux_sym_6129 ((aux_sym_48 p N y).aux_sym_347 t) (η.aux_sym_347 t) = ((C.card : ℝ≥0) * c : ℝ≥0) * ∑ v ∈ N, aux_sym_6129 (y v) n := by
    rw [aux_eq_lem_14502, aux_sym_10033.AuxNs4528.aux_eq_lem_12057, eq_of_nnreal_lem_359, (sum_eq_of_finset_lem_96 hn hy t).2]
  have hlim := aux_sym_10033.AuxNs4528.tendsto_nhds_lem_252 (aux_sym_48 p N y) η
  simp only [hip] at hlim
  show aux_sym_10283 p N (fun w => y w ⊞₂ c • n) (aux_sym_138 p s) = aux_sym_10283 p N y (aux_sym_138 p s) ⊞₂ _
  rw [← aux_eq_lem_14502, sum_eq_of_nnreal_lem_7 p N y hn hy (fun _ => c), Finset.sum_const, Finset.card_map, nsmul_eq_mul,
    aux_sym_10033.AuxNs4528.aux_eq_lem_11007 _ _ _ ((hip _).trans (tendsto_const_nhds_iff.1 hlim)).le, aux_eq_lem_14502, aux_sym_10033.AuxNs4528.aux_eq_lem_12057]

theorem sum_eq_lem_458 (s) : aux_sym_6129 n (aux_sym_312 p C z s) = ∑ v ∈ C, aux_sym_6129 n (z v) := by
  simpa [aux_sym_312, eq_of_zmod_lem_284, aux_sym_876 n] using
    (sum_eq_of_finset_lem_96 hn (mem_of_zmod_lem_2 hk) (aux_sym_138 p s)).2

end aux_sym_4249.aux_sym_1256
