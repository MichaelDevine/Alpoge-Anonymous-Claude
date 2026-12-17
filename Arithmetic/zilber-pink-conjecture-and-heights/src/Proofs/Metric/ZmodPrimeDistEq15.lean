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
  unfold aux_decl_156
  by_cases hxy : x = y <;> simp [hxy]

theorem aux_lem_29076 {Γ : Type} [Fintype Γ] {E : Unit → aux_sym_1797 → Γ} (h : AuxNs2909 fun ω α => E α ω) : AuxNs2909 (E ()) := by
  have h' := aux_sym_1256.aux_iff_lem_1763.1 h
  exact h'.1 ()

theorem dist_le_of_nnreal_lem_15 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) (A : ℝ≥0) :
    dist x (x.aux_decl_133 A) ≤ 2 * dist x y + dist y (y.aux_decl_133 A) := by
  have hlip : dist (x.aux_decl_133 A) (y.aux_decl_133 A) ≤ dist x y := by
    simpa using (aux_sym_6440.of_nnreal_lem_366 A).dist_le_mul x y
  have t1 := dist_triangle x y (x.aux_decl_133 A)
  have t2 := dist_triangle y (y.aux_decl_133 A) (x.aux_decl_133 A)
  rw [dist_comm (y.aux_decl_133 A) (x.aux_decl_133 A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ζ : AuxNs5297 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : ZmodDistNnrealStruct ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)}
  (hE : AuxNs2909 fun ω α => E α ω)
include h hE

theorem aux_eq_zero_lem_1105 : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, aux_sym_10020.zero_smul']

theorem aux_eq_lem_7732 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_le_of_nnreal_lem_78 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : aux_sym_10020.aux_sym_2804 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).aux_decl_133 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : aux_sym_10020.aux_sym_2804 (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).aux_decl_133 (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end aux_sym_4249.AuxNs1028.AuxNs647
