module

public import Proofs.Measure.MeasureZmodPrimeEq65
public import Proofs.Measure.MeasureLinearMapZmodEq5
import Proofs.Measure.MeasureIntegralZmodEqZero2
import Proofs.Measure.MeasureZmodPrimeEq35

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]
open AuxNs112
structure AuxNs2746 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p]
    [PerfectRing K p] [Algebra (ZMod p) K] : Type 1 where
  S : AuxNs3481 K (AuxNs6406 p)
  X : AuxNs112 S.src.a
  X' : AuxNs112 S.tgt.a
  aux_sym_1814 : S.d.aux_sym_9908 X X'
  B : AuxNs6157 X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.aux_sym_7052 {S T : AuxNs3481 K (AuxNs6406 p)} (E : Ext S T) {X : AuxNs112 S.src.a}
    {X' : AuxNs112 S.tgt.a} (h : S.d.aux_sym_9908 X X') : T.d.aux_sym_9908 (X.aux_decl_668 E.i) (X'.aux_decl_668 E.i') :=
  ⟨(congrArg E.i'.aux_sym_4638 h.1).trans (E.comm _).symm, (congrArg E.i'.aux_sym_4638 h.2).trans (E.comm _).symm⟩

namespace AuxNs2746
variable (σ : AuxNs2746 K p)
@[reducible] def push {T : AuxNs3481 K (AuxNs6406 p)} (E : Ext σ.S T) : AuxNs2746 K p :=
  ⟨T, σ.X.aux_decl_668 E.i, σ.X'.aux_decl_668 E.i', E.aux_sym_7052 σ.aux_sym_1814, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def aux_decl_343 : AuxNs2746 K p :=
  ⟨σ.S.aux_sym_81 (aux_sym_358 p), σ.X.aux_decl_343, σ.X'.aux_decl_343, σ.aux_sym_1814.aux_decl_343, σ.B.aux_decl_343 σ.S.tgt.one⟩
structure AuxNs346 (Y : AuxNs112 σ.S.src.a) (γ : aux_sym_4209 (p := p)) : Prop where
  compat : AuxNs415 σ.X Y
  aux_sym_1814 : σ.S.d.aux_sym_9908 Y (σ.B.aux_sym_8338 γ)
theorem aux_lem_27231 (l : ℝ≥0) : σ.AuxNs346 (l • σ.X) (.const l) where
  compat := by simpa only [AuxNs112.nnreal_eq_lem] using σ.X.aux_sym_9629.smul 1 l
  aux_sym_1814 := ⟨(σ.B.of_nnreal_lem_358 l).1.trans (by simp [σ.aux_sym_1814.1]; exact (eq_of_nnreal_lem_454 _ l _).symm),
    (σ.B.of_nnreal_lem_358 l).2.trans (by simp [σ.aux_sym_1814.2]; exact (eq_of_nnreal_lem_454 _ l _).symm)⟩

theorem AuxNs346.push {σ : AuxNs2746 K p} {Y γ} (h : σ.AuxNs346 Y γ) {T} (E : Ext σ.S T) :
    (σ.push E).AuxNs346 (Y.aux_decl_668 E.i) γ :=
  ⟨(aux_iff_lem_1316 E.i).2 h.compat, σ.B.aux_eq_lem_7663 σ.S.tgt.one E.i' γ ▸ E.aux_sym_7052 h.aux_sym_1814⟩

theorem AuxNs346.aux_decl_343 {σ : AuxNs2746 K p} {Y γ} (h : σ.AuxNs346 Y γ) : σ.aux_decl_343.AuxNs346 Y.aux_decl_343 γ :=
  ⟨h.compat.aux_decl_343, σ.B.aux_eq_lem_13704 σ.S.tgt.one γ ▸ h.aux_sym_1814.aux_decl_343⟩

private theorem aux_sym_4773 {l : ℝ≥0} (hl : 0 < l) (Φ : AuxNs473 (l • σ.X) 0) : Φ.AuxNs5286 σ.X 0 := by
  intro i hi
  have k := Φ.aux_sym_4773 i hi
  simp only [aux_sym_3781, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359] at k ⊢
  nlinarith [(mod_cast hl : (0 : ℝ) < l)]

theorem aux_lem_551 {Y γ} (h : σ.AuxNs346 Y γ) (Φ : AuxNs473 Y 0)
    (hK : aux_sym_3781 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) : Y.S ^ 2 = γ.measureIntegralDef_2 σ.B.m :=
  AuxNs4995.aux_lem_551 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 σ.B hK h.aux_sym_1814

theorem of_nnreal_lem_215 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0) :
    let P := σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145
    aux_sym_2804 (P.f 1) ^ 2 ≤ aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.H₀) (P.f 1) ∧
      aux_sym_2804 (P.f 1) ^ 2 =
        (p + 1) ^ 2 * aux_sym_2804 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g :=
  AuxNs4995.of_nnreal_lem_215 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 σ.B (σ.aux_sym_4773 hl.1 Φ 2 le_rfl) hl
    (σ.aux_lem_27231 l).aux_sym_1814

theorem aux_lem_5014 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0) :
    let γ : aux_sym_4209 (p := p) := .const l
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.aux_sym_4638 Φ.H₀ = σ.S.d.aux_sym_4638 Φ.b ⊞₂ (σ.B.aux_sym_8338 γ.aux_sym_145).f 1 ∧
      aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.H₀) (σ.S.d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b ∧
      σ.S.d.aux_sym_4638 Φ.sig = σ.S.d.aux_sym_4638 Φ.aux_sym_3452 ⊞₂ σ.B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.aux_sym_8338 δ).auxDef_9106 i (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) ∧
        aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) ((σ.B.aux_sym_8338 δ).f i) = 0 :=
  let ⟨h₁, h₂⟩ := σ.of_nnreal_lem_215 hl Φ
  AuxNs2598.aux_lem_5014 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 (σ.aux_sym_4773 hl.1 Φ) (σ.aux_lem_27231 l).aux_sym_1814 h₁ h₂

end AuxNs2746

end aux_sym_4249.aux_sym_1256
