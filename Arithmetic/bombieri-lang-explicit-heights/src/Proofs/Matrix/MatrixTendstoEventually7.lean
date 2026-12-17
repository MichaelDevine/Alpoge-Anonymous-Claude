module

public import Proofs.Matrix.MatrixTendstoEventuallyLe
public import Proofs.Convex.ConvexMatrixTendsto
public import Proofs.Topology.FilterEnnrealNnrealNonempty2
import Proofs.Matrix.MatrixEnnrealNnreal2
import Proofs.Matrix.MatrixEventuallyFilterEq2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

def matrixCardDef_4 {C : Type} (r : aux_sym_9784 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open AuxNs2136 in
theorem matrix_le_lem_57 {C C' : Type} {r : aux_sym_9784 C Unit} {r' : aux_sym_9784 C' Unit} {r₂ : aux_sym_9784 (C × C') Unit} {c₀ : C} {h_step_49064 : C'}
    (h₀ : r.aux_sym_62 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.aux_sym_62 ⟨(), 0⟩ ⟨h_step_49064, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ'] [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    matrixCardDef_4 r c₀ a v * matrixCardDef_4 r' h_step_49064 a' v' ≤ matrixCardDef_4 r₂ (c₀, h_step_49064) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨ω⟩ := r₂.aux_nonempty_lem_31
  let e : ρ → Tag C := fun _ => ⟨c₀, 0⟩
  let e' : ρ' → Tag C' := fun _ => ⟨h_step_49064, 0⟩
  let k : Tag Unit := ⟨(), 0⟩
  have he : (r.N (fun _ : ρ => k) e 1 : ℝ) = Fintype.card ρ := by rw [card_eq_lem_192, h₀, mul_one]
  have aux_sym_7719 : (r'.N (fun _ : ρ' => k) e' 1 : ℝ) = Fintype.card ρ' := by rw [card_eq_lem_192, h₀', mul_one]
  have len {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : auxDef_13309 ω.M.toAuxStruct318 (.pow (ρ × ρ') (ω.K k)) (aux_sym_2441 ω k a v a' v') =
        r.N (fun _ => k) a v * r'.N (fun _ => k) a' v' := by
    rw [aux_sym_2441, eq_of_matrix_lem_793, mul, NNReal.coe_mul]
  have fin {ι ι' : Type} [Fintype ι] [Fintype ι'] (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C')
      (v' : Matrix ρ' ι' ℚ) : ω.M.rel (aux_sym_2441 ω k a v a' v') (.pow (ρ × ρ') (ω.K k)) ≠ ∞ :=
    ne_of_matrix_lem_2 ω k _ _
  have meet {ι' : Type} [Fintype ι'] (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
      auxDef_13309 ω.M.toAuxStruct318 (.pow (ρ × ρ') (ω.K k)) (aux_sym_2441 ω k a v a' v' ⊓ aux_sym_2441 ω k e 1 a' v') =
        matrixCardDef_4 r c₀ a v * r'.N (fun _ => k) a' v' := by
    rw [aux_eq_lem_4458 (T := aux_sym_2441 ω k a v a' v' ⊔ aux_sym_2441 ω k e 1 a' v') (by rw [matrix_lem_22]; exact fin _ _ _ _)
      (le_of_matrix_lem_67 ..) (le_of_matrix_lem_67 ..) le_sup_left le_sup_right, matrix_lem_22, len, len, len, he, matrixCardDef_4]
    ring
  have four := aux_le_lem_1214 (le_of_matrix_lem_67 ω k a v a' v') (le_of_matrix_lem_67 ω k a v e' 1) (le_of_matrix_lem_67 ω k e 1 a' v')
    (le_of_matrix_lem_67 ω k e 1 e' 1) (by rw [matrix_lem_38, matrix_lem_38, matrix_lem_22]; exact fin _ _ _ _)
  rw [matrix_lem_38, matrix_lem_38, meet, meet, meet, aux_sym_7719] at four
  have unit : aux_sym_2441 (σ := ρ) (σ' := ρ') ω k e 1 e' 1 =
      aux_decl_369 ω k (fun _ : ρ × ρ' => ⟨(c₀, h_step_49064), 0⟩) (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp only [aux_sym_2441, e, e', Tag.mul, add_zero, Matrix.one_kronecker_one]
  have h_step_34319 := len e 1 e' 1
  rw [unit, eq_of_matrix_lem_793, he, aux_sym_7719] at h_step_34319
  rw [unit, aux_sym_2441, matrix_lem_75, h_step_34319] at four
  rw [matrixCardDef_4.eq_1 r', matrixCardDef_4.eq_1 r₂, Fintype.card_prod, Nat.cast_mul]
  linarith

section powers
variable {F : Flat} (hF : F.AuxNs5223) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem aux_le_lem_8521 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, aux_sym_340 (𝒜 σ)}
    {c₀ : C} {r : aux_sym_9784 C Unit}, AuxNs2136.AuxNs1686 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * matrixCardDef_4 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa only [pow_zero, pow_one, matrixCardDef_4] using W.matrix_card_le_lem hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, mul⟩ := W.aux_lem_396 hF
    have square := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    have aux_sym_6712 := mul (fun i => ⟨(a i).c, l * (a i).h⟩) v (fun i => ⟨(a i).c, l * (a i).h⟩) v
    simp only [Tag.mul, ← mul_add] at aux_sym_6712
    simp only [Tag.mul] at square
    rw [aux_sym_6712, NNReal.coe_mul, ← sq] at square
    have aux_sym_9525 := matrix_le_lem_57 W.aux_eq_lem_117 W.aux_eq_lem_117 mul a v a v
    rw [pow_succ' 2, pow_mul, pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) ?_ _) h0.le) square
    rwa [sq]

private theorem le_of_matrix_lem_191 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {c₀ : C}
    {r : aux_sym_9784 C Unit} (W : AuxNs2136.AuxNs1686 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    matrixCardDef_4 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  set N : ℝ := ↑(r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v)
  have hN : 0 ≤ N := NNReal.coe_nonneg _
  refine le_of_not_gt fun hlt => ?_
  have hα := hN.trans_lt hlt
  have small : Tendsto (fun k : ℕ => (N / matrixCardDef_4 r c₀ a v) ^ 2 ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hN hα.le) ((div_lt_one hα).2 hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine h0.not_ge (ge_of_tendsto' small fun k => ?_)
  rw [div_pow, le_div_iff₀ (pow_pos hα _)]
  exact aux_le_lem_8521 hF h0 h1 k W a v
end powers

theorem matrix_exp_of_eventually_lem {F : Flat} (hF : F.AuxNs5223) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} (hu : AuxNs2510 (𝒱 : Filter S) u)
    (hb : AuxNs6276 F (𝒱 : Filter S) u fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).AuxNs5089) {r : aux_sym_9784 C Unit}
    (hr : AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) 1 (aux_sym_9348 u)
      (fun _ z => aux_sym_340.aux_decl_189 (𝒜 z.2)) r) (hc : ∀ c, r.matrixOptionDef_3 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : AuxNs2136.AuxNs1686 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  refine le_antisymm ?_ ?_
  ·
    have h := AuxNs2136.matrix_le_lem_37 r ⟨(), 0⟩ hc a v h0
    rw [W.exp_eq_of_matrix_lem_5 hF _ a v c, AuxNs2136.card_eq_lem_192, W.aux_eq_lem_117] at h
    linarith
  ·
    have bound : matrixCardDef_4 r c₀ (fun i => ⟨a i, c⟩) v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
      have cont : Continuous fun l : ℝ => Real.exp (l * c) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v := by
        fun_prop
      have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rw [zero_mul, Real.exp_zero, one_mul] at lim
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
      exact (le_of_matrix_lem_191 hF hl.1 hl.2 W _ v).trans_eq (W.exp_eq_of_matrix_lem_5 hF _ a v (l * c))
    rw [matrixCardDef_4, W.exp_eq_of_matrix_lem_5 hF _ a v c] at bound
    linarith

end aux_sym_4249.AuxNs65
