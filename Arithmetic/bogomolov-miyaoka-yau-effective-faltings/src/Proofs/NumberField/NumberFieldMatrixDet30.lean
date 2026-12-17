import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs2
import Proofs.Matrix.MatrixComplex13
import Proofs.Derivation.DerivationMvpolyMatrix65

section

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def matrixSubringComapDef (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure AuxNs186 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  fld_1968 : IsUnit E.det

noncomputable def matrixTraceDef (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def AuxNs5113 (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, AuxNs186 j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ matrixSubringComapDef j, Uᵀ * F a * U = F b

def AuxNs4926 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ matrixSubringComapDef j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ matrixSubringComapDef j ∧ matrixTraceDef E S ≤ t}

def matrixDef_146 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def AuxNs169 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → AuxNs186 j E → AuxNs4926 j E t → ∀ e ∈ matrixSubringComapDef j, e * e = e →
    matrixDef_146 j e (H t).factorial

abbrev matrixComplexDef_84 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def AuxNs5872 (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def AuxNs5040 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, AuxNs628 Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, k • N *ᵥ z ∈ Λ

def AuxNs6634 {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  AuxNs628 Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ auxDef_170 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ auxDef_170 Ω

end AuxNs4304

end

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210 aux_sym_4781.AuxNs5712
namespace AuxNs4304

open Matrix Module NumberField

theorem exists_of_number_field_matrix_lem {K M : intermediateFieldDef_80} [NumberField K] [NumberField M] {A : AuxNs4790 K}
    {e ε g l h}
    {X : MatrixRingHomComplexStruct2 M e ε (Fin g)} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : AuxNs4048.AuxNs6550 X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, AuxNs4048.AuxNs6550 X π (matrixComplexDef_25 W) ψ l ∧ ∀ γ,
      AuxNs4048.linearMapDef_119 ε π φ γ → AuxNs4048.linearMapDef_119 ε π ψ γ := by
  let q := auxDef_5869 h
  have rr : ∀ a, linearMapDef_72 q.symm (linearMapDef_72 q a) = a := aux_eq_lem_4699 q.symm
  have l₁ : matrixComplexDef_184 (matrixComplexDef_25 W) (blockDiagonal' fun _ : Fin 4 =>
    W) (linearMapDef_72 q.symm) := by
    simpa [matrixComplexDef_25, q] using AuxNs4048.of_matrix_complex_lem_27 q.symm (matrixComplexDef_25 W)
  have mem : ∀ a ∈ auxDef_6338 _, ∀ k,
    linearMapDef_21 k (linearMapDef_72 q.symm a) ∈ auxDef_6338 _ :=
    fun a o => aux_iff_lem_824.1 (aux_mem_lem_509 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ linearMapDef_21 x.1 ∘ₗ linearMapDef_72 q.symm,
    ⟨z.aux_sym_8675, aux_lem_26622 q (aux_lem_16229 fun _ => z.sg),
    ⟨fun x => of_matrix_linear_map_lem_9
    (of_matrix_linear_map_lem_9 l₁ (aux_lem_20010 x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← aux_eq_lem_12145 q.symm a b,
      sum_eq_lem_471]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.aux_sym_1139 fun i => x (k, i)
    exact ⟨linearMapDef_72 q (auxDef_7158 a), fun y =>
      (congrArg (fun b => φ y.2 (linearMapDef_21 y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [aux_eq_lem_4699] using aux_mem_lem_509 q
      (aux_iff_lem_824.2 fun k =>
      z.low (linearMapDef_21 k (linearMapDef_72 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, aux_sym_2424⟩ := k N U d u
  refine ⟨linearMapDef_72 q ∘ₗ linearMapDef_40 (fun _ => U') ∘ₗ linearMapDef_72 q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, eq_of_linear_map_lem_35, u₁]
  · have := aux_mem_lem_509 q ((aux_iff_lem_824 (a := linearMapDef_40 (fun _ =>
      U') (linearMapDef_72 q.symm a) - linearMapDef_72 q.symm a)).2 fun k => by
      rw [map_sub, eq_of_linear_map_lem_35]
      exact aux_sym_2424 _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, aux_eq_lem_4699] at this

theorem le_of_log_lem_11 {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end AuxNs4304

end
