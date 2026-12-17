module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.ZMod.ZmodFinsetCardLe5

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs6057

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {Φ : Type} {r : ℕ}

theorem aux_le_lem_1004 {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |matrixDef_314 r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases aux_sym_5033 : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm aux_sym_5033] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp aux_sym_5033)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [matrixDef_314]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem sum_le_lem_53 {r : ℕ} (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(auxDef_22 v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [auxDef_22, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [auxDef_22, aux_sym_8814, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((matrixDef_314 r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((matrixDef_314 r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((matrixDef_314 r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast aux_le_lem_1004 (aux_sym_6589 u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem aux_eq_lem_13500 (v : AuxNs269) (x y : Φ × Fin (r + 1) → ℤ) :
    aux_decl_980 v (x + y) = aux_decl_980 v x + aux_decl_980 v y := by
  funext p
  cases v <;> simp [aux_decl_980, auxDef_22, aux_sym_8814, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem aux_le_lem_4289 {A B : aux_sym_1797 → Prop} (h : ∀ ω, A ω → B ω) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem sum_le_lem_134 {ι : Type} [Fintype ι] (E : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun ω => ∃ i, E i ω) ≤ ∑ i, aux_sym_297 (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold aux_sym_297
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem aux_le_lem_6397 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => A ω ∨ B ω) ≤ aux_sym_297 A + aux_sym_297 B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem zmod_le_lem_42 {N : ℕ} [NeZero N] {X : aux_sym_1797 → ZMod N} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    aux_sym_297 (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_4354 hX hi hb

end aux_sym_10207.aux_sym_86.AuxNs6057
