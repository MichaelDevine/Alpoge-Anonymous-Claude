import Proofs.Matrix.MatrixSubmoduleLinearMapIff7
import Proofs.Matrix.MatrixSubgroupComplexEq8
import Proofs.General.AuxLeLemmas198
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1203
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938)
open AuxNs4961 (aux_sym_151 aux_sym_2745 aux_sym_9569 aux_sym_255 aux_sym_3081)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : aux_sym_3583 D.n ℝ}

theorem aux_lem_969 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.AuxNs366.aux_sym_1298 R (α i j) (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem aux_lem_7928 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : aux_sym_6058 R) (c : Fintype.card ι ≤ R) (h : ∀ i, aux_sym_1701 R (f i)) :
    aux_sym_1701 (A 1 R) (∑ i, f i) := aux_lem_7231 (AuxNs924.sum_mem_of_card_lem_2 c fun i _ => h i) (AuxNs924.aux_le_lem_5047 b)
theorem prod_of_card_lem_2 {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : aux_sym_6058 R) (c : Fintype.card ι ≤ R) (h : ∀ i, aux_sym_1701 R (f i)) :
    aux_sym_1701 (A 1 R) (∏ i, f i) := aux_lem_7231 (AuxNs924.prod_lem_103 c fun i _ => h i) (AuxNs924.aux_le_lem_5047 b)
theorem aux_lem_2645 (b : aux_sym_6058 R) (n : D.n ≤ R) (h : AuxNs4330 R α) (s : auxDef_6426 ℝ R y) : auxDef_6426 ℝ (A 2 R) (aux_sym_4062 α *ᵥ y) := fun j =>
  aux_lem_7928 (R := A 1 R) (AuxNs4961.aux_sym_7269 b) (aux_sym_151 ((Fintype.card_fin _).trans_le n)) fun i => aux_lem_7231 (AuxNs924.aux_lem_24486
    (K.AuxNs6209.aux_sym_2284 (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (AuxNs924.aux_le_lem_5047 b)
theorem aux_le_lem_10467 (g : AuxStruct114 F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ aux_sym_8270 F B :=
  (h.trans (aux_le_lem_6523 l _)).trans ((g.le _).trans (aux_lem_14776 g (j := 4) (k := 99) (by omega) B))
theorem toF (g : AuxStruct114 F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (aux_le_lem_6523 l _)).trans (g.le _)
theorem ne_zero_of_complex_lem_58 (aux_sym_6886 : aux_sym_10665.aux_sym_4958) {κ : Type} [Fintype κ] {u : aux_sym_3583 D.n ℝ → κ → ℂ} (h : aux_sym_9049 D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := aux_sym_6886 D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (aux_sym_10665.P.aux_sym_10006 D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end aux_sym_4729.aux_sym_6445.AuxNs1203
