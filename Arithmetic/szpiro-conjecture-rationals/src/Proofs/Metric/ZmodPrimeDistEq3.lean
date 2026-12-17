module

public import Proofs.Measure.MeasureAlgHomZmod

@[expose] public section

open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs647
open aux_sym_10020

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem aux_eq_lem_15412 {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem aux_lem_5700 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    aux_decl_156 σ n κ x y = aux_decl_156 σ n 1 x y * κ := by
  simp only [aux_decl_156]
  split_ifs <;> simp

theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {E : Unit → aux_sym_1797 → Γ} (h : AuxNs2909 fun ω α => E α ω) : AuxNs2909 (E ()) :=
  (aux_sym_1256.aux_iff_lem_1763.1 h).1 ()

theorem dist_le_of_nnreal_lem_15 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) (A : ℝ≥0) :
    dist x (x.aux_decl_133 A) ≤ 2 * dist x y + dist y (y.aux_decl_133 A) := by
  have short := (aux_sym_6440.of_nnreal_lem_366 A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.aux_decl_133 A) (x.aux_decl_133 A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
  (hE : AuxNs2909 fun ω α => E α ω)
include h hE

theorem aux_eq_zero_lem_1105 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, aux_sym_10020.zero_smul']

theorem aux_eq_lem_7732 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_le_of_nnreal_lem_78 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : aux_sym_10020.aux_sym_2804 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).aux_decl_133 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have h_step_1972 := pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).aux_decl_133 (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end aux_sym_4249.AuxNs1028.AuxNs647
