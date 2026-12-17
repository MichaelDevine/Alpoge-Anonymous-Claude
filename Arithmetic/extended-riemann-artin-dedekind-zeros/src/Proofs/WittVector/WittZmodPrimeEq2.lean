module

public import Proofs.General.AuxLemmas1438
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_253)

namespace AuxNs4152

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem of_list_lem_62 (u v : List (aux_sym_7019 p m × aux_sym_7932 p)) : wittListSumDef (u ++ v) = wittListSumDef u + wittListSumDef v := by
  simp [wittListSumDef, List.map_append, List.sum_append]

theorem sum_eq_of_list_lem_14 {ι : Type} (L : List ι) (f : ι → List (aux_sym_7019 p m × aux_sym_7932 p)) :
    wittListSumDef (L.flatMap f) = (L.map fun i => wittListSumDef (f i)).sum := by
  induction L with
  | nil => simp [wittListSumDef]
  | cons a L ih => simp [List.flatMap_cons, of_list_lem_62, ih]

theorem zmod_finsupp_lem (l c : ℕ) (hc : c < m + 1) :
    auxDef_546 (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c) : aux_sym_7019 p m) = Finsupp.single l ((p : AuxNs265 p) ^ c) := by
  have hlt : p ^ c < p ^ (m + 1) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hc
  unfold auxDef_546
  rw [Finsupp.mapRange_single, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_pow]

def zmodListDef (l : ℕ) (t : ℕ → aux_sym_7932 p) (n : ℕ) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  (List.range n).map fun c => (Finsupp.single l ((p : ZMod (p ^ (m + 1))) ^ c), t c)

theorem witt_finsupp_lem_2 (l : ℕ) (t : ℕ → aux_sym_7932 p) (n : ℕ) (hn : n ≤ m + 1) :
    wittListSumDef (zmodListDef (m := m) l t n) =
      Finsupp.single l (∑ c ∈ Finset.range n, (p : AuxNs265 p) ^ c * WittVector.teichmuller p (t c)) := by
  induction n with
  | zero => simp [zmodListDef, wittListSumDef]
  | succ n ih =>
    have hlast := zmod_finsupp_lem (p := p) (m := m) l n (by omega)
    rw [zmodListDef, List.range_succ, List.map_append, of_list_lem_62, ← zmodListDef, ih (by omega),
      Finset.sum_range_succ, Finsupp.single_add]
    simp only [wittListSumDef, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hlast, Finsupp.smul_single, smul_eq_mul, mul_comm]

end AuxNs4152

open AuxNs4152 in
theorem aux_lem_26814 : AuxNs4152 := by
  intro hD p _ m w hw0
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => zmodListDef l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, zmodListDef, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    have h_step_17229 : l ≠ 0 := fun h => hl (h ▸ hw0)
    simp [h_step_17229]
  · intro l
    rw [sum_eq_of_list_lem_14, Finset.sum_map_toList w.support fun i => wittListSumDef (zmodListDef (m := m) i (t i) (m + 1))]
    simp only [witt_finsupp_lem_2 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
