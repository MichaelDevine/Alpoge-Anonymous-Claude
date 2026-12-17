module

public import Proofs.Measure.MeasureZmodPrimeEq20
public import Proofs.Measure.MeasureLinearMapZmod3
import Proofs.Measure.MeasureLinIndepLinearMapEqZero
import Proofs.Measure.MeasureZmodPrimeEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open AuxNs112
structure AuxNs2746 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : AuxNs3481 K (AuxNs6406 p)
  X : AuxNs112 S.src.a
  X' : AuxNs112 S.tgt.a
  aux_sym_1814 : S.d.aux_sym_9908 X X'
  B : AuxNs6157 X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.aux_sym_7052 {S T : AuxNs3481 K (AuxNs6406 p)} (E : Ext S T) {X : AuxNs112 S.src.a} {X' : AuxNs112 S.tgt.a}
    (h : S.d.aux_sym_9908 X X') : T.d.aux_sym_9908 (X.aux_decl_668 E.i) (X'.aux_decl_668 E.i') :=
  ⟨by rw [f, f, aux_eq_lem_16360, aux_eq_lem_16360, E.comm]; exact congrArg _ h.1,
   by rw [AuxNs112.h, AuxNs112.h, aux_eq_lem_13074, aux_eq_lem_13074, E.comm]; exact congrArg _ h.2⟩
namespace AuxNs2746
variable (σ : AuxNs2746 K p)
@[reducible] def push {T : AuxNs3481 K (AuxNs6406 p)} (E : Ext σ.S T) : AuxNs2746 K p :=
  ⟨T, σ.X.aux_decl_668 E.i, σ.X'.aux_decl_668 E.i', E.aux_sym_7052 σ.aux_sym_1814, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def aux_decl_343 : AuxNs2746 K p := ⟨σ.S.aux_sym_81 (aux_sym_358 p), σ.X.aux_decl_343, σ.X'.aux_decl_343, σ.aux_sym_1814.aux_decl_343, σ.B.aux_decl_343 σ.S.tgt.one⟩
structure AuxNs346 (Y : AuxNs112 σ.S.src.a) (γ : aux_sym_4209 (p := p)) : Prop where
  compat : AuxNs415 σ.X Y
  aux_sym_1814 : σ.S.d.aux_sym_9908 Y (σ.B.aux_sym_8338 γ)
theorem aux_lem_27231 (l : ℝ≥0) : σ.AuxNs346 (l • σ.X) (.const l) :=
  ⟨by simpa only [AuxNs112.nnreal_eq_lem] using σ.X.aux_sym_9629.smul 1 l,
    (σ.aux_sym_1814.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.of_nnreal_lem_358 l).1.symm, (σ.B.of_nnreal_lem_358 l).2.symm⟩⟩
theorem AuxNs346.push {σ : AuxNs2746 K p} {Y γ} (h : σ.AuxNs346 Y γ) {T} (E : Ext σ.S T) : (σ.push E).AuxNs346 (Y.aux_decl_668 E.i) γ :=
  ⟨(aux_iff_lem_1316 E.i).2 h.compat, by rw [AuxNs6157.aux_eq_lem_7663]; exact E.aux_sym_7052 h.aux_sym_1814⟩
theorem AuxNs346.aux_decl_343 {σ : AuxNs2746 K p} {Y γ} (h : σ.AuxNs346 Y γ) : σ.aux_decl_343.AuxNs346 Y.aux_decl_343 γ :=
  ⟨h.compat.aux_decl_343, by rw [AuxNs6157.aux_eq_lem_13704]; exact h.aux_sym_1814.aux_decl_343⟩
theorem aux_lem_551 {Y γ} (h : σ.AuxNs346 Y γ) (Φ : AuxNs473 Y 0) (hK : aux_sym_3781 (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.measureIntegralDef_2 σ.B.m :=
  AuxNs4995.aux_lem_551 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 σ.B hK h.aux_sym_1814
theorem of_nnreal_lem_215 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0) :
    let P := σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145
    aux_sym_2804 (P.f 1) ^ 2 ≤ aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.H₀) (P.f 1) ∧
      aux_sym_2804 (P.f 1) ^ 2 = (p + 1) ^ 2 * aux_sym_2804 ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine AuxNs4995.of_nnreal_lem_215 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 σ.B ?_ hl (σ.aux_lem_27231 l).aux_sym_1814
  have h := Φ.aux_sym_4773 2 le_rfl
  rw [aux_sym_3781, f, AuxNs112.h, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem aux_lem_5014 {l : ℝ≥0} (hl : measureNnrealDef p σ.B.m l) (Φ : AuxNs473 (l • σ.X) 0) :
    let γ : aux_sym_4209 (p := p) := .const l
    aux_sym_2804 Φ.aux_sym_3452 ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.aux_sym_4638 Φ.H₀ = σ.S.d.aux_sym_4638 Φ.b ⊞₂ (σ.B.aux_sym_8338 γ.aux_sym_145).f 1 ∧
      aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.H₀) (σ.S.d.aux_sym_4638 Φ.b) = aux_sym_6129 Φ.H₀ Φ.b ∧
      σ.S.d.aux_sym_4638 Φ.sig = σ.S.d.aux_sym_4638 Φ.aux_sym_3452 ⊞₂ σ.B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.aux_sym_8338 δ).auxDef_9106 i (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) ∧ aux_sym_6129 (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) ((σ.B.aux_sym_8338 δ).f i) = 0 := by
  refine AuxNs2598.aux_lem_5014 Φ σ.S.src.one σ.S.tgt.one σ.aux_sym_1814 (fun i hi => ?_) (σ.aux_lem_27231 l).aux_sym_1814
    (σ.of_nnreal_lem_215 hl Φ).1 (σ.of_nnreal_lem_215 hl Φ).2
  have h := Φ.aux_sym_4773 i hi
  rw [aux_sym_3781, f, AuxNs112.h, eq_of_nnreal_lem_293, eq_of_nnreal_lem_58, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end AuxNs2746

end aux_sym_4249.aux_sym_1256
