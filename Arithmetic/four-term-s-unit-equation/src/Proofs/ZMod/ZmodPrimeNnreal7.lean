module

public import Proofs.Measure.MeasureSubmoduleZmod

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
open aux_sym_10020 aux_sym_4249.aux_sym_1256
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs1028.AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → aux_sym_1797 → ZMod (p ^ n)}

def aux_sym_2275 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem aux_eq_zero_lem_287 (α : τ) : aux_sym_2275 n α 0 = 0 := funext fun q => by simp [aux_sym_2275]

omit [Fintype τ] in
theorem aux_eq_lem_16338 (α : τ) (i : Fin n) : aux_sym_2275 n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [aux_sym_2275, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : AuxNs1028.ZmodDistNnrealStruct ζ κ κ₁ l) (hE : AuxNs2909 fun ω α => E α ω)
include h hE

theorem aux_eq_zero_lem_1105 : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem sum_eq_of_nnreal_finset_lem_7 {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = aux_sym_4518 s fun k => ζ E (a k) := by
  rw [aux_sym_4518, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact aux_eq_zero_lem_1105 h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem aux_eq_lem_10302 (α : τ) (i : Fin n) : ζ E (aux_sym_2275 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (aux_sym_2275 n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change aux_sym_2275 n α (i + 1) (α, q.2) = _
  simp [aux_sym_2275, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem eq_of_nnreal_lem_14 (a b c : τ × Fin n → ℝ≥0) : aux_sym_6129 (ζ E a) (ζ E (b + c)) = aux_sym_6129 (ζ E a) (ζ E b) + aux_sym_6129 (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_7859 (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    aux_sym_6129 (ζ E (aux_sym_2275 n α i)) (ζ E (aux_sym_2275 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [aux_eq_zero_lem_287, aux_eq_zero_lem_1105 h hE]
  rcases k with _ | k
  · simp [aux_eq_zero_lem_287, aux_eq_zero_lem_1105 h hE]
  rw [aux_eq_lem_16338 α ⟨i, hi⟩, aux_eq_lem_16338 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [AuxNs1028.aux_decl_156, min_add_add_right]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs837
