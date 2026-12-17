module

public import Proofs.Matrix.MatrixTendstoEventuallyLe9
public import Proofs.Convex.ConvexMatrixTendsto2
public import Proofs.Topology.FilterEnnrealNnrealNonempty4
import Proofs.Matrix.MatrixEnnrealNnreal14
import Proofs.Matrix.MatrixEventuallyFilterEq4

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65

def matrixCardDef_4 {C : Type} (r : aux_sym_9784 C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open AuxNs2136 in
theorem matrix_le_lem_57 {C C' : Type} {r : aux_sym_9784 C Unit} {r' : aux_sym_9784 C' Unit} {r₂ : aux_sym_9784 (C × C') Unit}
    {c₀ : C} {h_step_49064 : C'}
    (h₀ : r.aux_sym_62 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.aux_sym_62 ⟨(), 0⟩ ⟨h_step_49064, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    matrixCardDef_4 r c₀ a v * matrixCardDef_4 r' h_step_49064 a' v' ≤
      matrixCardDef_4 r₂ (c₀, h_step_49064) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.aux_nonempty_lem_31
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      auxDef_13309 Z.M.toAuxStruct318 (AuxStruct26.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (aux_sym_2441 Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [aux_sym_2441, eq_of_matrix_lem_793]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      auxDef_13309 Z.M.toAuxStruct318 (AuxStruct26.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (aux_sym_2441 Z ⟨(), 0⟩ a v b' w' ⊓
          aux_sym_2441 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        matrixCardDef_4 r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (aux_sym_2441 Z ⟨(), 0⟩ a v b' w' ⊔
        aux_sym_2441 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (AuxStruct26.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [matrix_lem_22]; exact ne_of_matrix_lem_2 _ _ _ _
    rw [aux_eq_lem_4458 hT (le_of_matrix_lem_67 _ _ _ _ _ _) (le_of_matrix_lem_67 _ _ _ _ _ _) le_sup_left
      le_sup_right, matrix_lem_22, hK, hK, hK, card_eq_lem_192 r, h₀, matrixCardDef_4]
    ring
  have hd : aux_sym_2441 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_49064, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      aux_decl_369 Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, h_step_49064), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [aux_sym_2441, Tag.mul, Matrix.one_kronecker_one]
  have h_step_11541 := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_49064, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, eq_of_matrix_lem_793, card_eq_lem_192 r, card_eq_lem_192 r', h₀, h₀'] at h_step_11541
  have h4 := aux_le_lem_1214 (M := Z.M.toAuxStruct318) (le_of_matrix_lem_67 Z ⟨(), 0⟩ a v a' v')
    (le_of_matrix_lem_67 Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨h_step_49064, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (le_of_matrix_lem_67 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (le_of_matrix_lem_67 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨h_step_49064, 0⟩) 1)
    (by rw [matrix_lem_38, matrix_lem_38, matrix_lem_22]; exact ne_of_matrix_lem_2 _ _ _ _)
  rw [hL, hL, matrix_lem_38, matrix_lem_38, hL, hd, aux_sym_2441, matrix_lem_75, h_step_11541, card_eq_lem_192 r', h₀'] at h4
  simp only [matrixCardDef_4, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.AuxNs5223) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem aux_le_lem_8521 (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, aux_sym_340 (𝒜 σ)}
    {c₀ : C} {r : aux_sym_9784 C Unit}, AuxNs2136.AuxNs1686 F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * matrixCardDef_4 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [matrixCardDef_4] using W.matrix_card_le_lem hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.aux_lem_396 hF
    have hα := matrix_le_lem_57 W.aux_eq_lem_117 W.aux_eq_lem_117 hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem le_of_matrix_lem_191 {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {c₀ : C}
    {r : aux_sym_9784 C Unit} (W : AuxNs2136.AuxNs1686 F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    matrixCardDef_4 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [aux_le_lem_8521 hF h0 h1 k W a v]
end powers

theorem matrix_exp_of_eventually_lem {F : Flat} (hF : F.AuxNs5223) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, aux_sym_340 (𝒜 σ)}
    (hu : AuxNs2510 (𝒱 : Filter S) u)
    (hb : AuxNs6276 F (𝒱 : Filter S) u fun (_ : Unit) σ => aux_sym_340.aux_decl_189 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).AuxNs5089) {r : aux_sym_9784 C Unit}
    (hr : AuxNs1708 F (A := fun z : ℕ × S => 𝒜 z.2) (aux_decl_214 aux_sym_265 𝒱 : Filter (ℕ × S)) 1 (aux_sym_9348 u)
      (fun _ z => aux_sym_340.aux_decl_189 (𝒜 z.2)) r) (hc : ∀ c, r.matrixOptionDef_3 c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : AuxNs2136.AuxNs1686 F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := AuxNs2136.matrix_le_lem_37 r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    le_of_matrix_lem_191 hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.exp_eq_of_matrix_lem_5 hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = aux_sym_3759
    at hN hle ⊢
  simp only [matrixCardDef_4, hN] at key
  rw [hN, AuxNs2136.card_eq_lem_192, W.aux_eq_lem_117, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * aux_sym_3759) (𝓝[>] 0) (𝓝 aux_sym_3759) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * aux_sym_3759).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end aux_sym_4249.AuxNs65
