module

public import Proofs.Polynomial.PolyMatrixSubmodule5
public import Proofs.Polynomial.PolyMatrixSubmodule3
public import Proofs.Measure.MeasurePolyMatrixEq10
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {m : ℕ}

theorem aux_iff_lem_721 {f : M.toAuxStruct26.subalgebraDef_25} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ aux_sym_241 T, f.1 x ∈ aux_sym_241 T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem aux_iff_lem_1848 {f : M.toAuxStruct26.subalgebraDef_25} {T : M.Sub Unit} {y : M.W} :
    y ∈ aux_sym_241 (T.linearMapDef_4 f) ↔ ∃ x ∈ aux_sym_241 T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : AuxStruct56 M}
theorem eq_zero_of_finset_lem_49 (hG : G.AuxNs1071 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem sum_eq_lem_33 (hG : G.AuxNs1071 m) (f : ℤ → K) : G.aux_sym_262 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.aux_eq_lem_1357 fun j => ?_
  rw [G.aux_eq_lem_16435, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.aux_sym_8686 i j hi, _root_.smul_zero]
  · intro hj
    rw [eq_zero_of_finset_lem_49 hG hj, mul_zero]
theorem sum_eq_lem_884 (hG : G.AuxNs1071 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toAuxStruct26.subalgebraDef_25 => f.1 x) ((sum_eq_lem_33 hG 1).symm.trans G.aux_eq_lem_3361)
  simpa [LinearMap.sum_apply] using h
theorem aux_mem_lem_2244 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ aux_sym_241 (G.aux_decl_218 i) :=
  aux_lem_11169 (le_iSup₂ (f := fun l (_ : l ≥ i) => aux_decl_375 (G.π l)) i le_rfl) (aux_iff_lem_1848.2 ⟨x, trivial, rfl⟩)
theorem aux_eq_zero_lem_1413 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ aux_sym_241 (G.aux_decl_218 j)) : (G.π i).1 x = 0 := by
  have : (G.aux_decl_218 j).linearMapDef_4 (G.π i) ≤ ⊥ := by
    rw [G.i_sup_eq_lem_32]
    refine iSup₂_le fun l hl => aux_le_lem_9455 fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := aux_iff_lem_1848.1 hy
    rw [G.aux_sym_8686 i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from aux_lem_11169 this (aux_iff_lem_1848.2 ⟨x, hx, rfl⟩)) ()
theorem nnreal_eq_lem_24 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step a = G.aux_decl_218 ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [aux_sym_6440.aux_sym_10291 (by positivity)]
  push_cast
  rfl
theorem nnreal_mem_lem_4 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [aux_sym_6440.aux_sym_8603, aux_iff_lem_2040]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [nnreal_eq_lem_24 hn, this, Int.ceil_intCast]
    exact aux_mem_lem_2244 i x
theorem le_of_nnreal_lem_18 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, aux_sym_10020.nnreal_eq_zero_lem_2] at ha hx
    rw [aux_sym_6440.aux_sym_8603, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [nnreal_eq_lem_24 hn] at hx
    refine hi (aux_eq_zero_lem_1413 (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : AuxStruct330 M} (hS : S.toAuxStruct56.AuxNs1071 m)
include hS
theorem aux_lem_68 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toAuxStruct56.aux_eq_lem_1357 fun j => S.toAuxStruct56.aux_eq_lem_1455 fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.aux_sym_6619, mul_assoc, S.aux_sym_8686 _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.aux_sym_8579 α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.fld_1121, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.aux_sym_6619, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem aux_eq_lem_12141 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toAuxStruct56.aux_eq_lem_1357 fun j => S.toAuxStruct56.aux_eq_lem_1455 fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.fld_1276, ← mul_assoc, S.aux_sym_8686 _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.fld_998 β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.fld_2204, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.fld_1276,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : AuxNs2888 M)
def auxDef_7882 (hS : S.toAuxStruct56.AuxNs1071 m) : AuxStruct275 K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toAuxStruct26.subalgebraDef_25.val.toRingHom.toMonoidHom).comp S.ρ
  aux_sym_8972 α := (congrArg Subtype.val ((S.aux_sym_8972 α).trans (aux_lem_68 hS α))).trans (by simp)
  aux_sym_6488 β := (congrArg Subtype.val ((S.aux_sym_6488 β).trans (aux_eq_lem_12141 hS β))).trans (by simp)
  fld_561 t := (congrArg Subtype.val ((S.fld_561 t).trans (sum_eq_lem_33 hS _))).trans (by simp)

theorem aux_lem_93 [Infinite K] (hS : S.toAuxStruct56.AuxNs1071 m) : ∃ R : aux_sym_96 K M.W m, R.toAuxStruct275 = auxDef_7882 S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (auxDef_7882 S hS).aux_lem_20466
  exact ⟨⟨auxDef_7882 S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.aux_sym_8686 i j h),
    fun i hi => congrArg Subtype.val (eq_zero_of_finset_lem_49 hS hi), fun i l => congrArg Subtype.val (S.fld_1276 i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem aux_lem_17461 (hS : S.toAuxStruct56.AuxNs1071 m) {T : M.Sub Unit} (hT : S.AuxNs99 T) : (auxDef_7882 S hS).AuxNs99 (aux_sym_241 T) :=
  fun l => ⟨aux_iff_lem_721.1 (hT.2 l).1, aux_iff_lem_721.1 (hT.2 l).2⟩

theorem nnreal_mem_lem (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.AuxNs99 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ aux_sym_241 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine aux_lem_11169 (aux_sym_6440.aux_le_lem_6193 _ _ _ _) ⟨?_, aux_iff_lem_721.1 (S.aux_lem_26669 hy g) _ (aux_iff_lem_721.1 (hy.1 i) x hx)⟩
  rw [← eq_of_nnreal_lem_425, aux_eq_lem_7525]
  exact aux_iff_lem_1848.2 ⟨_, nnreal_mem_lem_4 n i x, rfl⟩

theorem aux_eq_lem_12407 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : (aux_decl_795 u x).aux_sym_181 = x.aux_sym_181 := by
  rw [aux_decl_795, aux_sym_3844.aux_decl_926, aux_sym_6440.aux_eq_lem_4859]
theorem aux_eq_zero_lem_1038 (s : OnePoint K) : (S.aux_sym_1808 s).aux_sym_181 = 0 := by
  have h : S.toAuxStruct56.aux_decl_88.aux_sym_181 + S.toAuxStruct56.w'.aux_sym_181 = 0 := by rw [← aux_sym_6440.aux_eq_lem_2289, S.toAuxStruct56.aux_lem_14833, aux_sym_6440.aux_sym_8397]
  rw [← S.aux_eq_lem_10382, AuxNs2888.aux_sym_1808, aux_eq_lem_12407] at h
  rw [AuxNs2888.aux_sym_1808, aux_eq_lem_12407]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs5370
