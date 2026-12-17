module
public import Proofs.Measure.MeasurePolySubmodule2
import Proofs.Matrix.MatrixLinearMapNnreal
import Proofs.General.NnrealISup2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

structure AuxNs66 (M : aux_sym_3844.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  aux_sym_2786 : aux_sym_6440.aux_sym_9799 z z'
  int : AuxNs2652 z R
namespace AuxNs66
variable (c : AuxNs66 M)
private theorem aux_lem_13875 : AuxNs3471.AuxNs435 c.z c.z' c.R (AuxNs3471.aux_exists_lem_226 c.aux_sym_2786 c.int).choose :=
  (AuxNs3471.aux_exists_lem_226 c.aux_sym_2786 c.int).choose_spec
theorem aux_sym_3811 : AuxNs2652 c.z' c.R := AuxNs3471.aux_lem_12248 c.aux_sym_2786 c.int
theorem aux_lem_20007 (n : ℕ) : aux_sym_6440.aux_sym_9799 ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.aux_sym_2786.smul n
def smul (n : ℕ) : AuxNs66 M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.aux_lem_20007 n, c.int.smul n⟩
def aux_decl_958 (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ aux_sym_3244 fun _ => c.z.step m) ⊔ aux_sym_3244 fun _ => c.z.step (m + 1)) ⊓ aux_sym_3244 fun _ => c.z'.step (-m)
theorem aux_mono_lem_64 (ι : Type) [Fintype ι] : Monotone (c.aux_decl_958 ι) := fun _ _ h => AuxNs3471.aux_lem_27826 h
theorem aux_eq_lem_15836 (ι : Type) [Fintype ι] (S : M.Sub ι) : aux_sym_3844.aux_sym_6360 (c.aux_decl_958 ι S) = aux_sym_3844.aux_sym_6360 S := c.aux_lem_13875.aux_sym_6370 S
theorem aux_eq_lem_10261 (ι : Type) [Fintype ι] : c.aux_decl_958 ι ⊤ = ⊤ := c.aux_lem_13875.aux_sym_6579
theorem aux_eq_lem_1035 (ι : Type) [Fintype ι] : c.aux_decl_958 ι ⊥ = ⊥ := c.aux_lem_13875.aux_eq_lem_2362
theorem le_of_matrix_lem_118 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.aux_decl_958 ι A).map t ≤ c.aux_decl_958 κ (A.map t) := c.aux_lem_13875.le_of_matrix_lem_162 t A
theorem le_of_matrix_lem_126 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.aux_decl_958 ι (B.aux_sym_254 t) ≤ (c.aux_decl_958 κ B).aux_sym_254 t := c.aux_lem_13875.le_of_matrix_lem_115 t B
theorem aux_eq_lem_1284 {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.aux_decl_958 (ι ⊕ κ) (A.aux_sym_6126 B) = (c.aux_decl_958 ι A).aux_sym_6126 (c.aux_decl_958 κ B) := c.aux_lem_13875.aux_sym_8088 A B
def aux_sym_10573 : aux_sym_3844.AuxStruct334 M M where
  aux_sym_8744 ι _ := ⟨c.aux_decl_958 ι, c.aux_mono_lem_64 ι⟩
  aux_sym_6370 ι _ := c.aux_eq_lem_15836 ι
  aux_sym_6579 ι _ := c.aux_eq_lem_10261 ι
  map_le := c.le_of_matrix_lem_118
  le_comap := c.le_of_matrix_lem_126
  aux_sym_8088 := c.aux_eq_lem_1284
theorem aux_lem_19189 (S : M.Sub Unit) : aux_sym_6440.AuxNs6352 c.z c.z' (c.aux_decl_958 Unit S) := c.aux_lem_13875.aux_lem_15713 S
theorem aux_eq_lem_15472 {S : M.Sub Unit} (h : aux_sym_6440.AuxNs6352 c.z c.z' S) : c.aux_decl_958 Unit S = S := c.aux_lem_13875.aux_eq_lem_12962 h
theorem aux_eq_lem_11726 (x : M.F) : aux_sym_6129 (c.aux_sym_10573.aux_sym_4638 x) c.z = aux_sym_6129 x c.z := by
  have key : ∀ S : M.Sub Unit, aux_sym_6129 (aux_sym_6440.aux_sym_294 (AuxNs3471.aux_sym_8744 c.z c.z' S)) c.z = aux_sym_6129 (aux_sym_6440.aux_sym_294 S) c.z :=
      fun S => by
    have h₁ := c.int.aux_eq_lem_11018 (AuxNs3471.aux_sym_8744 c.z c.z' S)
    rw [c.aux_lem_13875.aux_sym_6370, Finset.sum_congr rfl fun i _ => c.aux_lem_13875.aux_eq_lem_10094 S _] at h₁
    linarith [c.int.aux_eq_lem_11018 S]
  rw [aux_sym_6440.integral_lem_11, aux_sym_6440.integral_lem_11]
  simp only [show ∀ a, (c.aux_sym_10573.aux_sym_4638 x).step a = AuxNs3471.aux_sym_8744 c.z c.z' (x.step a) from fun _ => rfl,
    key]
end AuxNs66

theorem AuxNs66.aux_lem_251 (c : AuxNs66 M) : ∃ π : ℤ → M.toAuxStruct26.subalgebraDef_25, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, AuxStruct26.Sub.linearMapDef_4 (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, AuxStruct26.Sub.linearMapDef_4 (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m, AuxStruct26.Sub.linearMapDef_4 (π i) ⊤) ∧
    ∀ S : M.Sub Unit, aux_sym_6440.AuxNs6352 c.z c.z' S ↔ ∀ m, S.linearMapDef_4 (π m) ≤ S :=
  ⟨AuxNs3471.aux_decl_164 _, c.aux_lem_13875.aux_eq_lem_8188, fun _ _ h => c.aux_lem_13875.aux_eq_zero_lem_2139 h, c.aux_lem_13875.sum_eq_lem_422,
    c.aux_lem_13875.aux_eq_lem_9402, c.aux_lem_13875.i_sup_eq_lem_62, c.aux_lem_13875.i_sup_le_lem_12, c.aux_lem_13875.aux_iff_lem_110⟩
theorem i_sup_le_of_nnreal_lem_3 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : AuxNs66 M, c.R = R ∧ c.z = aux_decl_664 R ((δ⁻¹ • n).aux_sym_366 θ) ∧
      (∀ S, aux_sym_6440.AuxNs6352 n n' S → aux_sym_6440.AuxNs6352 c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have aux_sym_5513 : (0 : ℝ) < δ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)
  have hφ := AuxNs3471.aux_lem_8034 (θ := θ) (R := R) aux_sym_5513
  have hφ' := AuxNs3471.aux_lem_13060 (θ := θ) (R := R) aux_sym_5513
  rw [← AuxNs3471.eq_of_nnreal_lem_344 aux_sym_5513 n]
  have int : AuxNs2652 (aux_sym_6440.comp _ hφ n) R := AuxNs3471.eq_of_nnreal_lem_344 aux_sym_5513 n ▸ aux_lem_6400 R _
  exact ⟨⟨_, _, R, h.comp _ hφ hφ', int⟩, rfl, rfl, fun S hS => h.aux_lem_24368 _ hφ hφ' hS,
    fun m lo hi => AuxNs3471.i_sup_eq_lem_51 aux_sym_5513 n' lo hi⟩
theorem aux_lem_32137 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : AuxNs66 M, c.R = R ∧ c.z = aux_decl_664 R ((δ⁻¹ • n).aux_sym_366 θ) ∧
      ∀ S, aux_sym_6440.AuxNs6352 n n' S → aux_sym_6440.AuxNs6352 c.z c.z' S :=
  (i_sup_le_of_nnreal_lem_3 h hδ θ R).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
end aux_sym_10033
namespace aux_sym_1256
export aux_sym_10033 (AuxNs66)
end aux_sym_1256
end aux_sym_4249
