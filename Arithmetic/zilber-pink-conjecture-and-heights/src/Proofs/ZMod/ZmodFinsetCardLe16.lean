module

public import Proofs.Measure.MeasureIUnionSumLe
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureZmodNnrealEq12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators
namespace aux_sym_9833.Field.AuxNs4668
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem aux_le_lem_5880 (P Q : aux_sym_1797 → Prop) : aux_sym_297 (fun ω => P ω ∨ Q ω) ≤ aux_sym_297 P + aux_sym_297 Q := by
  have h := sum_le_lem_174 (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem aux_lem_28786 {n : ℕ} [NeZero n] {E : aux_sym_1797 → aux_sym_8728 D n} (hE : AuxNs2909 E) (j : D) :
    AuxNs2909 (fun ω => E ω j) :=
  AuxNs2909.comp hE (aux_lem_30302 (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem zmod_eq_lem_34 (b : Module.Basis D ℤ O) {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186] {z : ZMod q}
    {u : ZMod aux_sym_2186} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < aux_sym_2186)
    (h3 : z.val + aux_sym_2186 < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod aux_sym_2186)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have aux_sym_4074 : s ≤ (B : ℤ) := by omega
  have aux_sym_1384 : u - (s : ZMod aux_sym_2186) = (((u.val : ℤ) - s : ℤ) : ZMod aux_sym_2186) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have aux_sym_4936 : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have h_step_51167 : ((aux_sym_2186 : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos aux_sym_2186
  rw [aux_sym_1384, aux_sym_4936, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem card_le_lem_392 (b : Module.Basis D ℤ O) {q aux_sym_2186 : ℕ} [NeZero q] [NeZero aux_sym_2186]
    {Z X : aux_sym_1797 → aux_sym_8728 D q} {U : aux_sym_1797 → aux_sym_8728 D aux_sym_2186} {t : aux_sym_1797 → O} (aux_sym_5944 : AuxNs2909 Z) (hU : AuxNs2909 U)
    (hX : ∀ ω, X ω = Z ω + zmodDef_268 b q (aux_sym_1850 b (U ω)) - zmodDef_268 b q (t ω)) {B : ℕ}
    (hB : ∀ ω, finsetDef_86 b (t ω) ≤ B) :
    aux_sym_297 (fun ω => aux_sym_1850 b (X ω) ≠ aux_sym_1850 b (Z ω) + aux_sym_1850 b (U ω - zmodDef_268 b aux_sym_2186 (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / aux_sym_2186 + (aux_sym_2186 : ℝ) / q) := by
  classical
  set A : D → aux_sym_1797 → Prop := fun j ω =>
    (U ω j).val < B ∨ (aux_sym_2186 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + aux_sym_2186) with hA
  have hsub : ∀ ω, aux_sym_1850 b (X ω) ≠ aux_sym_1850 b (Z ω) + aux_sym_1850 b (U ω - zmodDef_268 b aux_sym_2186 (t ω)) → ∃ j, A j ω := by
    intro ω h_step_21078
    by_contra hc
    push_neg at hc
    apply h_step_21078
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, aux_sym_8244⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < aux_sym_2186 ∧ (Z ω j).val + aux_sym_2186 < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, aux_eq_lem_9834 b, aux_eq_lem_9834 b, aux_eq_lem_9834 b, hX ω]
    have key := zmod_eq_lem_34 b (z := Z ω j) hs g1 g2 aux_sym_8244
    simpa [zmodDef_268, aux_eq_lem_9834 b, Pi.sub_apply, Pi.add_apply] using key
  have h_step_40667 : ∀ j, aux_sym_297 (A j) ≤ 2 * (B : ℝ) / aux_sym_2186 + (aux_sym_2186 : ℝ) / q := by
    intro j
    have a1 := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_14 (aux_lem_28786 hU j) B
    have a2 := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_6 (aux_lem_28786 hU j) B
    have a3 := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_6 (aux_lem_28786 aux_sym_5944 j) aux_sym_2186
    have aux_sym_9003 := aux_le_lem_5880 (fun ω => (U ω j).val < B) (fun ω => aux_sym_2186 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + aux_sym_2186)
    have aux_sym_6212 := aux_le_lem_5880 (fun ω => aux_sym_2186 ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + aux_sym_2186)
    have e : (2 * (B : ℝ) / aux_sym_2186) = (B : ℝ) / aux_sym_2186 + (B : ℝ) / aux_sym_2186 := by ring
    rw [e]
    exact aux_sym_9003.trans (by linarith)
  calc aux_sym_297 (fun ω => aux_sym_1850 b (X ω) ≠ aux_sym_1850 b (Z ω) + aux_sym_1850 b (U ω - zmodDef_268 b aux_sym_2186 (t ω)))
      ≤ aux_sym_297 (fun ω => ∃ j, A j ω) := aux_sym_4249.aux_sym_1256.AuxNs325.aux_le_lem_3747 hsub
    _ ≤ ∑ j, aux_sym_297 (A j) := sum_le_lem_174 A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / aux_sym_2186 + (aux_sym_2186 : ℝ) / q) := Finset.sum_le_sum fun j _ => h_step_40667 j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / aux_sym_2186 + (aux_sym_2186 : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end aux_sym_9833.Field.AuxNs4668
