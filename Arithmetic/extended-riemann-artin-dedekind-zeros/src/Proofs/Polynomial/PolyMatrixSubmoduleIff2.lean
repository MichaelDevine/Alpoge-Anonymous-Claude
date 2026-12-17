module
public import Proofs.Polynomial.PolyMatrixSubmodule12
public import Proofs.Polynomial.PolyMatrixSubmoduleEq7
public import Proofs.Matrix.MatrixSubgroupEq
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5370
open aux_sym_10033 aux_sym_10020
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {m : ℕ}

theorem aux_iff_lem_721 {f : M.toAuxStruct26.subalgebraDef_25} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ aux_sym_241 T, f.1 x ∈ aux_sym_241 T := by
  simp only [Stab, AuxStruct26.Sub.aux_iff_lem_1027, aux_iff_lem_2040]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem aux_iff_lem_1848 {f : M.toAuxStruct26.subalgebraDef_25} {T : M.Sub Unit} {y : M.W} :
    y ∈ aux_sym_241 (T.linearMapDef_4 f) ↔ ∃ x ∈ aux_sym_241 T, f.1 x = y := by
  rw [aux_iff_lem_2040]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), aux_iff_lem_2040.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, aux_iff_lem_2040.1 hx, funext fun _ => e⟩⟩

private theorem aux_mem_lem_1956 (f : M.toAuxStruct26.subalgebraDef_25) (x : M.W) : f.1 x ∈ aux_sym_241 (aux_decl_375 f) :=
  aux_iff_lem_2040.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : AuxStruct56 M}
theorem eq_zero_of_finset_lem_49 (hG : G.AuxNs1071 m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem sum_eq_lem_33 (hG : G.AuxNs1071 m) (f : ℤ → K) : G.aux_sym_262 f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.aux_eq_lem_1357 fun j => by
    simp only [AuxStruct56.aux_eq_lem_16435, Finset.sum_mul, smul_mul_assoc, AuxStruct56.aux_eq_lem_7251, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [eq_zero_of_finset_lem_49 hG h, _root_.smul_zero]
theorem sum_eq_lem_884 (hG : G.AuxNs1071 m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toAuxStruct26.subalgebraDef_25 => f.1 x) ((sum_eq_lem_33 hG 1).symm.trans G.aux_eq_lem_3361)
theorem aux_mem_lem_2244 (i : ℤ) (x : M.W) : (G.π i).1 x ∈ aux_sym_241 (G.aux_decl_218 i) := aux_lem_11169 (G.aux_le_lem_8385 le_rfl) (aux_mem_lem_1956 _ x)
theorem aux_eq_zero_lem_1413 {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ aux_sym_241 (G.aux_decl_218 j)) : (G.π i).1 x = 0 := by
  rw [AuxStruct56.aux_eq_lem_6705, aux_iff_lem_2040] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.aux_sym_297 (Set.Ici j) = 0 := by
    rw [AuxStruct56.aux_sym_297, AuxStruct56.aux_eq_lem_7838, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.toAuxStruct26.subalgebraDef_25 => z.1 (y ())) e
theorem nnreal_eq_lem_24 {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step a = G.aux_decl_218 ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [aux_sym_6440.aux_sym_10291 (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), AuxStruct56.aux_eq_lem_7741]
  simp
private theorem nnreal_eq_zero_lem_4 : (((2 * 0 : ℕ) : ℝ≥0) • G.aux_decl_88) = 0 := by simp
theorem nnreal_mem_lem_4 (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [nnreal_eq_zero_lem_4, aux_sym_6440.aux_sym_8603]
    split_ifs with h
    · exact aux_iff_lem_2040.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [nnreal_eq_lem_24 hn, e, Int.ceil_intCast]
    exact aux_mem_lem_2244 i x
theorem le_of_nnreal_lem_18 {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • G.aux_decl_88).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [nnreal_eq_zero_lem_4, aux_sym_6440.aux_sym_8603] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (aux_iff_lem_2040.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [nnreal_eq_lem_24 hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (aux_eq_zero_lem_1413 h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : AuxStruct330 M} (hS : S.toAuxStruct56.AuxNs1071 m)
include hS
theorem aux_lem_68 (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toAuxStruct56.aux_eq_lem_1357 fun j => S.toAuxStruct56.aux_eq_lem_1455 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.aux_sym_8579 α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.aux_sym_6619, mul_assoc, S.aux_sym_8686 _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.fld_1121, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.aux_sym_6619, mul_assoc, S.aux_sym_8686 _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.aux_sym_6619, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem aux_eq_lem_12141 (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toAuxStruct56.aux_eq_lem_1357 fun j => S.toAuxStruct56.aux_eq_lem_1455 fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.fld_998 β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.fld_1276, ← mul_assoc, S.aux_sym_8686 _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.fld_2204, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.fld_1276, ← mul_assoc, S.aux_sym_8686 _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.fld_1276, ← mul_assoc, S.idem, S.fld_1276]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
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
  obtain ⟨ϱ, hc, aux_sym_6589, hd, hl, aux_sym_1515⟩ := (auxDef_7882 S hS).aux_lem_20466
  exact ⟨{ auxDef_7882 S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    aux_sym_8686 := fun i j h => congrArg Subtype.val (S.aux_sym_8686 i j h)
    out := fun i hi => congrArg Subtype.val (eq_zero_of_finset_lem_49 hS hi)
    fld_1276 := fun i l => congrArg Subtype.val (S.fld_1276 i l)
    ϱ := ϱ, fld_1309 := hc, finset_sum_fld_2 := aux_sym_6589, fld_2053 := hd
    fld_1396 := fun s g hg => hl s g fun i j => aux_lem_8092.1 (hg i j)
    fld_1264 := aux_sym_1515 }, rfl⟩

theorem aux_lem_17461 (hS : S.toAuxStruct56.AuxNs1071 m) {T : M.Sub Unit} (hT : S.AuxNs99 T) : (auxDef_7882 S hS).AuxNs99 (aux_sym_241 T) :=
  fun l => ⟨aux_iff_lem_721.1 (hT.2 l).1, aux_iff_lem_721.1 (hT.2 l).2⟩

theorem nnreal_mem_lem (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.AuxNs99 (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ aux_sym_241 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88 ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ aux_sym_241 ((((2 * n : ℕ) : ℝ≥0) • aux_decl_795 (S.ρ g) S.toAuxStruct56.aux_decl_88).step (n * (2 * i + 1))) := by
    rw [← eq_of_nnreal_lem_425, aux_eq_lem_7525]
    exact aux_iff_lem_1848.2 ⟨_, nnreal_mem_lem_4 n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ aux_sym_241 (y.step a) := aux_iff_lem_721.1 (S.aux_lem_26669 hy g) _ (aux_iff_lem_721.1 (hy.1 i) x hx)
  exact aux_lem_11169 (aux_sym_6440.aux_le_lem_6193 _ _ _ _) (aux_iff_lem_2040.2 ⟨aux_iff_lem_2040.1 h₁, aux_iff_lem_2040.1 h₂⟩)

theorem aux_eq_lem_12407 (u : M.toAuxStruct26.subalgebraDef_25ˣ) (x : M.F) : (aux_decl_795 u x).aux_sym_181 = x.aux_sym_181 := by
  unfold aux_decl_795 aux_sym_3844.aux_decl_926
  exact aux_sym_6440.aux_eq_lem_4859 _ _ _ x
theorem aux_eq_zero_lem_1038 (s : OnePoint K) : (S.aux_sym_1808 s).aux_sym_181 = 0 := by
  have h := S.toAuxStruct56.aux_lem_14833.aux_sym_181
  rw [← S.aux_eq_lem_10382, AuxNs2888.aux_sym_1808, aux_eq_lem_12407] at h
  rw [AuxNs2888.aux_sym_1808, aux_eq_lem_12407]
  linarith

end aux_sym_4249.aux_sym_1256.AuxNs5370
