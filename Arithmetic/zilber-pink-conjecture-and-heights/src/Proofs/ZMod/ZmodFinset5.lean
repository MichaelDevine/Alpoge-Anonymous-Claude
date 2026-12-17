module
public import Proofs.General.Nnreal47
public import Proofs.ZMod.ZmodFinsetCard23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

abbrev finsetDef_292 (H N' : ℕ) : Finset aux_sym_247 := {aux_sym_225 H 0, aux_sym_225 N' 1, aux_sym_225 N' 2}

abbrev auxDef_9358 (H N' : ℕ) : Type := (m : finsetDef_292 H N') → Fin (AuxClass.size (m : aux_sym_247))

theorem aux_eq_lem_10435 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : AuxClass.size (aux_sym_225 q l) = q := by
  show (aux_sym_225 q l).1 + 2 = q
  simp only [aux_sym_225]
  omega

theorem aux_lt_lem_539 (m : aux_sym_247) : 0 < AuxClass.size m := by
  show 0 < m.1 + 2
  omega

variable {H N' : ℕ}

theorem aux_mem_lem_1921 : aux_sym_225 H 0 ∈ finsetDef_292 H N' := Finset.mem_insert_self _ _

theorem aux_mem_lem_2141 : aux_sym_225 N' 1 ∈ finsetDef_292 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem aux_mem_lem_937 : aux_sym_225 N' 2 ∈ finsetDef_292 H N' :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def auxDef_4533 (x : auxDef_9358 H N') : ℤ := ((x ⟨aux_sym_225 H 0, aux_mem_lem_1921⟩ : ℕ) : ℤ)

def auxDef_7242 (x : auxDef_9358 H N') : ℤ := ((x ⟨aux_sym_225 N' 1, aux_mem_lem_2141⟩ : ℕ) : ℤ)

def auxDef_8134 (x : auxDef_9358 H N') : ℤ := ((x ⟨aux_sym_225 N' 2, aux_mem_lem_937⟩ : ℕ) : ℤ)

def auxDef_5674 (x : auxDef_9358 H N') : ℤ := auxDef_4533 x + (H : ℤ) * auxDef_7242 x

def auxDef_6355 (x : auxDef_9358 H N') : ℤ := auxDef_8134 x - auxDef_7242 x

def aux_sym_2083 (v : ℤ) (x : auxDef_9358 H N') : ℤ := auxDef_5674 x + v * auxDef_6355 x

theorem aux_le_lem_8434 (hH : 2 ≤ H) (x : auxDef_9358 H N') : 0 ≤ auxDef_4533 x ∧ auxDef_4533 x < H := by
  have h : ((x ⟨aux_sym_225 H 0, aux_mem_lem_1921⟩ : ℕ)) < H := lt_of_lt_of_eq (x ⟨aux_sym_225 H 0, aux_mem_lem_1921⟩).isLt (aux_eq_lem_10435 hH 0)
  unfold auxDef_4533
  omega

theorem aux_le_lem_1640 (hN : 2 ≤ N') (x : auxDef_9358 H N') : 0 ≤ auxDef_7242 x ∧ auxDef_7242 x < N' := by
  have h : ((x ⟨aux_sym_225 N' 1, aux_mem_lem_2141⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨aux_sym_225 N' 1, aux_mem_lem_2141⟩).isLt (aux_eq_lem_10435 hN 1)
  unfold auxDef_7242
  omega

theorem aux_le_lem_3449 (hN : 2 ≤ N') (x : auxDef_9358 H N') : 0 ≤ auxDef_8134 x ∧ auxDef_8134 x < N' := by
  have h : ((x ⟨aux_sym_225 N' 2, aux_mem_lem_937⟩ : ℕ)) < N' := lt_of_lt_of_eq (x ⟨aux_sym_225 N' 2, aux_mem_lem_937⟩).isLt (aux_eq_lem_10435 hN 2)
  unfold auxDef_8134
  omega

theorem aux_eq_lem_7529 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : aux_sym_1797) : aux_sym_1850 (aux_sym_271 q l) o = ((o (aux_sym_225 q l) : ℕ) : ℤ) := by
  unfold aux_sym_1850 aux_sym_271
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (o (aux_sym_225 q l)).isLt (aux_eq_lem_10435 hq l))]

theorem aux_eq_lem_14223 (hH : 2 ≤ H) (hN : 2 ≤ N') (o : aux_sym_1797) : auxDef_3995 H N' o = auxDef_5674 (aux_sym_9859 (finsetDef_292 H N') o) := by
  unfold auxDef_3995 auxDef_5674 auxDef_4533 auxDef_7242
  rw [aux_eq_lem_7529 hH, aux_eq_lem_7529 hN]
  rfl

theorem aux_eq_lem_10440 (hN : 2 ≤ N') (o : aux_sym_1797) : auxDef_10829 N' o = auxDef_6355 (aux_sym_9859 (finsetDef_292 H N') o) := by
  unfold auxDef_10829 auxDef_6355 auxDef_7242 auxDef_8134
  rw [aux_eq_lem_7529 hN, aux_eq_lem_7529 hN]
  rfl

def auxDef_13086 (H N' : ℕ) (r a a' : ℤ) : auxDef_9358 H N' := fun m =>
  ⟨((if (m : aux_sym_247) = aux_sym_225 H 0 then r else if (m : aux_sym_247) = aux_sym_225 N' 1 then a else a') %
      (AuxClass.size (m : aux_sym_247) : ℤ)).toNat, by
    have h1 := aux_lt_lem_539 (m : aux_sym_247)
    have h2 := Int.emod_nonneg (if (m : aux_sym_247) = aux_sym_225 H 0 then r else if (m : aux_sym_247) = aux_sym_225 N' 1 then a else a')
      (show (AuxClass.size (m : aux_sym_247) : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (if (m : aux_sym_247) = aux_sym_225 H 0 then r else if (m : aux_sym_247) = aux_sym_225 N' 1 then a else a')
      (show (0 : ℤ) < AuxClass.size (m : aux_sym_247) by omega)
    omega⟩

theorem aux_eq_lem_13402 {k s : ℕ} (h : k < s) : (((k : ℤ) % (s : ℤ)).toNat) = k := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast k

theorem aux_eq_lem_1948 (x : auxDef_9358 H N') : auxDef_13086 H N' (auxDef_4533 x) (auxDef_7242 x) (auxDef_8134 x) = x := by
  have h_step_42554 : aux_sym_225 N' 1 ≠ aux_sym_225 H 0 := by
    intro h
    have h' := congrArg (fun n : aux_sym_247 => n.2) h
    simp only [aux_sym_225] at h'
    omega
  have h_step_41701 : aux_sym_225 N' 2 ≠ aux_sym_225 H 0 := by
    intro h
    have h' := congrArg (fun n : aux_sym_247 => n.2) h
    simp only [aux_sym_225] at h'
    omega
  have h21 : aux_sym_225 N' 2 ≠ aux_sym_225 N' 1 := by
    intro h
    have h' := congrArg (fun n : aux_sym_247 => n.2) h
    simp only [aux_sym_225] at h'
    omega
  funext m
  obtain ⟨m, hm⟩ := m
  apply Fin.ext
  have hm' := hm
  simp only [finsetDef_292, Finset.mem_insert, Finset.mem_singleton] at hm'
  have hlt := (x ⟨m, hm⟩).isLt
  rcases hm' with rfl | rfl | rfl
  · dsimp only [auxDef_13086]
    rw [if_pos rfl]
    exact aux_eq_lem_13402 hlt
  · dsimp only [auxDef_13086]
    rw [if_neg h_step_42554, if_pos rfl]
    exact aux_eq_lem_13402 hlt
  · dsimp only [auxDef_13086]
    rw [if_neg h_step_41701, if_neg h21]
    exact aux_eq_lem_13402 hlt

theorem aux_eq_lem_6844 (hH : 2 ≤ H) (x : auxDef_9358 H N') :
    auxDef_13086 H N' (auxDef_5674 x % H) (auxDef_5674 x / H) (auxDef_5674 x / H + auxDef_6355 x) = x := by
  obtain ⟨h0, h1⟩ := aux_le_lem_8434 hH x
  have h_step_8519 : (H : ℤ) ≠ 0 := by omega
  have hr : auxDef_5674 x % H = auxDef_4533 x := by
    unfold auxDef_5674
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have ha : auxDef_5674 x / H = auxDef_7242 x := by
    unfold auxDef_5674
    rw [Int.add_mul_ediv_left _ _ h_step_8519, Int.ediv_eq_zero_of_lt h0 h1, zero_add]
  rw [hr, ha, show auxDef_7242 x + auxDef_6355 x = auxDef_8134 x by unfold auxDef_6355; ring]
  exact aux_eq_lem_1948 x

end aux_sym_9833
