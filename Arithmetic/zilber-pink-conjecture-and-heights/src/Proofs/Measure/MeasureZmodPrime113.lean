module

public import Proofs.Measure.MeasureAlgHomZmod5
import Proofs.Measure.MeasureLinIndepLinearMap
import Proofs.Measure.MeasureZmodPrime148

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 AuxNs5992

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
namespace AuxNs112
def aux_sym_2739 (A B Y : AuxNs112 a) : ℝ :=
  -aux_sym_6129 (Y.aux_sym_9018 (1 : ZMod p)) (A.aux_sym_9018 (0 : ZMod p) ⊞₂ B.aux_sym_9018 OnePoint.infty)
variable {X Y Z L A B : AuxNs112 a}
theorem AuxNs415.aux_le_lem_2133 (h : AuxNs415 X Y) : 0 ≤ aux_sym_1324 X Y := by
  linarith [aux_eq_lem_16243 h (AuxNs5992.zero_ne_one' (p := p)).symm, aux_eq_lem_16243 h zmod_ne_lem_13.symm,
    aux_le_lem_7342 (Y.aux_lem_15396 AuxNs5992.zmod_ne_lem_2) (X.aux_sym_9018 ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.aux_le_lem_823 (h : Le X Y) (hX : AuxNs415 X Z) (hY : AuxNs415 Y Z) : aux_sym_1324 X Z ≤ aux_sym_1324 Y Z := by
  obtain ⟨W, hW⟩ := h
  linarith [hW.aux_sym_1324 hX (hW.aux_lem_25335 hX hY), (hW.aux_lem_25335 hX hY).aux_le_lem_2133]

theorem aux_eq_lem_13921 (A B Y : AuxNs112 a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    aux_sym_2739 A B Y = -aux_sym_6129 (Y.aux_sym_9018 u) (A.aux_sym_9018 s ⊞₂ B.aux_sym_9018 t) := by
  obtain ⟨g, hg⟩ := eq_of_zmod_lem_13 (a := a) AuxNs5992.zmod_ne_lem_2
    AuxNs5992.zero_ne_one' zmod_ne_lem_13 h₁ h₂ h₃
  rw [aux_sym_2739, ← AuxNs5992.aux_eq_lem_3255 g, AuxNs5992.aux_eq_lem_15705, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem aux_eq_lem_5881 (A B Y : AuxNs112 a) : aux_sym_2739 A B Y = aux_sym_2739 B A Y := by
  rw [aux_eq_lem_13921 B A Y AuxNs5992.zmod_ne_lem_2.symm zmod_ne_lem_13 AuxNs5992.zero_ne_one', aux_sym_7494]
  rfl

theorem aux_eq_lem_5922 {A' B' C : AuxNs112 a} (hA : AuxNs3724 A C A') (hB : AuxNs3724 B C B')
    (hAB : AuxNs415 A B) (Y) : aux_sym_2739 A' B' Y = aux_sym_2739 A B Y := by
  simp only [aux_sym_2739]
  rw [hA.aux_sym_9018, hB.aux_sym_9018, aux_sym_5591.aux_eq_lem_14498 (C.aux_lem_15396 zmod_ne_lem_2) (aux_lem_21263 hA.1 zmod_ne_lem_2)
    (aux_lem_30185 hB.1 zmod_ne_lem_2)]

theorem eq_of_nnreal_lem_287 (s t : ℝ≥0) (A B Y : AuxNs112 a) : aux_sym_2739 (s • A) (s • B) (t • Y) = s * t * aux_sym_2739 A B Y := by
  simp only [aux_sym_2739, eq_of_nnreal_lem_429, ← aux_sym_7451, aux_sym_3973]
  ring

theorem aux_eq_lem_13723 (h : AuxNs3724 B Z A) (aux_sym_5944 : AuxNs415 Z Y) : aux_sym_2739 A B Y = aux_sym_1324 Z Y / 2 := by
  rw [aux_sym_2739, h.aux_sym_9018, aux_sym_7494 (B.aux_sym_9018 _), aux_sym_5591.aux_lem_114 (B.aux_lem_15396 zmod_ne_lem_2)
    (aux_lem_21263 h.1.symm zmod_ne_lem_2), aux_sym_876, aux_eq_lem_16243 aux_sym_5944 AuxNs5992.zero_ne_one']
  ring

theorem aux_le_lem_4097 {A₁ A₂ B₁ B₂} (hA : AuxNs3724 A₁ A₂ A) (hB : AuxNs3724 B₁ B₂ B)
    (h₁₁ : AuxNs415 A₁ B₁) (h₁₂ : AuxNs415 A₁ B₂) (h₂₁ : AuxNs415 A₂ B₁) (h₂₂ : AuxNs415 A₂ B₂) (Y) :
    aux_sym_2739 A B Y ≤ aux_sym_2739 A₁ B₁ Y + aux_sym_2739 A₂ B₂ Y := by
  simp only [aux_sym_2739]
  rw [hA.aux_sym_9018, hB.aux_sym_9018, aux_sym_5591.aux_eq_lem_10110 (A₂.aux_lem_15396 zmod_ne_lem_2) (B₂.aux_lem_15396 zmod_ne_lem_2.symm)
    (aux_lem_21263 hA.1 zmod_ne_lem_2) (aux_lem_30185 h₂₁.symm zmod_ne_lem_2) (aux_lem_30185 h₁₂ zmod_ne_lem_2.symm)
    (aux_lem_21263 hB.1 zmod_ne_lem_2.symm) (aux_lem_30185 h₂₂ zmod_ne_lem_2.symm)]
  exact (neg_le_neg (aux_lem_27896 _ _ _)).trans_eq (neg_add _ _)

theorem aux_le_lem_9825 {Y₁ Y₂} (h : AuxNs3724 Y₁ Y₂ Y) (A B) : aux_sym_2739 A B Y ≤ aux_sym_2739 A B Y₁ + aux_sym_2739 A B Y₂ := by
  simp only [aux_sym_2739, h.aux_sym_9018, aux_sym_876 _ (A.aux_sym_9018 _ ⊞₂ _)]
  exact (neg_le_neg (aux_lem_27896 _ _ _)).trans_eq (neg_add _ _)

theorem aux_lem_21104 (h : AuxNs415 X Z) (hN : aux_sym_2739 Z X X ≤ (aux_sym_1324 Z X - aux_sym_1324 X X) / 2) : Le X Z := by
  refine AuxNs1288.le (fun s t u hst aux_sym_10045 => ?_) h.symm
  by_cases htu : t = u
  · rw [htu]
  exact aux_eq_lem_11777 h.symm hst aux_sym_10045 (aux_eq_lem_13921 Z X X hst aux_sym_10045 htu ▸ hN)

variable [IsAlgClosed K] (hM : M.aux_sym_127 = 1)
include hM
theorem AuxNs6722.le {P : AuxNs112 a} (h : AuxNs6722 X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hP : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [eq_of_nnreal_lem_3, mul_inv_cancel₀ hp, nnreal_eq_lem]
  have hc : AuxNs415 ((p : ℝ≥0)⁻¹ • P) X := by simpa [nnreal_eq_lem] using h.compat.symm.smul _ 1
  refine ⟨aux_lem_21104 h.compat (le_of_zmod_lem_37 hM h zmod_ne_lem_2 _), ?_⟩
  simpa only [hP] using
    (aux_lem_21104 hc (le_of_zmod_nnreal_lem_41 hM (hP.symm ▸ h) hc zmod_ne_lem_2 _)).smul (p : ℝ≥0)

end AuxNs112

end aux_sym_4249.aux_sym_1256
