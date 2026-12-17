module

public import Proofs.Measure.MeasureZmodPrimeEq65
public import Proofs.Measure.MeasureZmodPrimeEq62
import Proofs.Measure.MeasureMatrixLinIndep
import Proofs.Measure.MeasureAlgHomZmodEq3
import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2635
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
open AuxNs112 AuxNs5423 AuxNs5822

section AuxNs5070
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : AuxNs112 a}
theorem aux_lem_19545 (X : AuxNs112 a) : AuxNs6433 (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.aux_sym_2786, AuxNs5822.aux_lem_22008 X 1, AuxNs5423.aux_lem_15975 X 1, AuxNs5423.aux_lem_4936 X 1⟩
theorem aux_lem_16674 (h : AuxNs415 G X) (i : ℕ) : X.auxDef_9106 0 (G.f i) ∧ X.auxDef_9106 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.of_zmod_lem_89 (aux_lem_23404 0) (by simp) (aux_ne_zero_lem_5 i) (.inl (by simp; omega)),
    h.of_zmod_lem_146 (aux_lem_23404 0) (by simp) (aux_lem_23404 i) (.inl (by simp; omega))⟩
theorem aux_lem_10453 (h : AuxNs415 G X) : X.auxDef_9106 0 G.V ∧ X.auxDef_9106 0 G.V' :=
  ⟨X.aux_sym_2786.aux_lem_29127 (aux_lem_16674 h 0).1 (aux_lem_16674 h 1).1,
    X.aux_sym_2786.aux_lem_29127 (aux_lem_16674 h 0).2 (aux_lem_16674 h 1).2⟩
theorem aux_le_lem_8835 (G : AuxNs112 a) (y : M.F) :
    aux_sym_3781 (G.f 1) (G.h 1) y ≤ aux_sym_3781 (G.f 0) (G.h 0) y + aux_sym_3781 G.V G.V' y := by
  rw [aux_sym_3781, aux_sym_3781, aux_sym_3781, AuxNs5423.aux_eq_lem_5774, AuxNs5423.aux_eq_lem_8932]
  linarith [aux_lem_27896 y (G.h 0) G.V, aux_lem_27896 y (G.f 0) G.V']
theorem aux_eq_lem_12868 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : d.aux_sym_9908 X X') :
    d.aux_sym_4638 X.V = X'.V ∧ d.aux_sym_4638 X.V' = X'.V' := by
  have hf i : d.toAuxStruct334.aux_sym_4638 (X.f i) = X'.f i := (h.F (aux_ne_zero_lem_5 i)).symm
  have hh i : d.toAuxStruct334.aux_sym_4638 (X.h i) = X'.h i := (h.H (aux_lem_23404 i)).symm
  refine ⟨(aux_eq_lem_12456 _ ?_).trans ?_, (aux_eq_lem_12456 _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.aux_sym_4337, X'.aux_sym_4337, X.fld_1046, X'.fld_1046, le_refl] <;> rfl

end AuxNs5070

theorem aux_lem_5823 (X : AuxNs112 a) (t : OnePoint K) :
    aux_sym_6440.AuxNs5301 X.V X.V' ((zmodFinsetDef_13 X.aux_sym_9018).aux_sym_347 t) := by
  rw [aux_eq_lem_12858]
  exact aux_lem_9654 p (zmodFinsetDef_31 p K) (zmodDef_95 p X.aux_sym_9018) t X.aux_lem_27520
    (aux_mem_lem_1245 (P := fun v => aux_sym_6440.AuxNs5301 X.V X.V' (zmodDef_95 p X.aux_sym_9018 v)) fun s => by
      rw [eq_of_zmod_lem_214]; exact (X.aux_sym_9629.aux_lem_11901 s).1)

variable {X G : AuxNs112 a} {ε : ℝ} {Φ : AuxNs473 X ε}
theorem aux_lem_423 {η η' : ℝ} {Z : M.F} (h : Φ.AuxNs11 η Z) (le : η ≤ η') : Φ.AuxNs11 η' Z := fun aux_sym_5944 =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (aux_sym_6881 Z)) _).trans (h aux_sym_5944)
theorem aux_lem_8667 {η η' : ℝ} (h : Φ.AuxNs99 η) (le : η ≤ η') : Φ.AuxNs99 η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (aux_sym_6881 n)) _).trans (h N φ hφ n n' hn hk)
theorem aux_le_lem_7201 (Φ : AuxNs473 X ε) : aux_sym_2804 Φ.H₀ ≤ aux_sym_2804 X.auxDef_10489 + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem aux_le_lem_2266 (Φ : AuxNs473 X ε) : aux_sym_2804 Φ.b ≤ aux_sym_2804 Φ.H₀ := Φ.aux_sym_8974.aux_le_lem_4744
theorem aux_le_lem_8628 (Φ : AuxNs473 X ε) : aux_sym_2804 Φ.aux_sym_3452 ≤ aux_sym_2804 X.auxDef_10489 + ε + (p + 1) / 2 * aux_sym_2804 (X.f 0) := by
  have aux_sym_9805 : aux_sym_2804 Φ.aux_sym_3452 ≤ aux_sym_2804 Φ.b + aux_sym_2804 ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [aux_sym_2804, AuxNs473.aux_sym_3452] using dist_lem_19 Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [aux_eq_lem_14871, X.aux_sym_2786.aux_sym_4301] at aux_sym_9805
  push_cast at aux_sym_9805
  linarith [aux_le_lem_2266 Φ, aux_le_lem_7201 Φ]

section Pos
variable (hΦ : ∀ Z, Φ.AuxNs11 0 Z)
include hΦ
theorem aux_le_lem_8577 {n n' : M.F} (hn : aux_sym_6440.aux_sym_9799 n n') (h : X.auxDef_9106 0 n ∧ X.auxDef_9106 0 n')
    (star : ∀ s, aux_sym_6440.AuxNs5301 n n' (X.F (zmodDef_275 s))) : aux_sym_3781 n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (aux_sym_6129 (X.F (zmodDef_275 s)) n + aux_sym_6129 (X.F (zmodDef_275 s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.aux_sym_6701 _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [aux_sym_3781]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem aux_le_lem_6201 (hc : AuxNs415 X G) : aux_sym_3781 (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  aux_le_lem_8577 hΦ (AuxNs5822.aux_lem_22008 G 2) (aux_lem_16674 hc.symm 2) fun s =>
    hc.of_zmod_lem_89 (aux_lem_23404 2) (by simp) (ne_zero_of_zmod_lem_21 s) (.inl (by cases s <;> simp [zmodDef_275]))
theorem aux_le_lem_6922 (hc : AuxNs415 X G) : aux_sym_3781 G.V G.V' Φ.H₀ ≤ 0 :=
  aux_le_lem_8577 hΦ G.aux_lem_27520 (aux_lem_10453 hc.symm) fun s => (hc.aux_lem_11901 s).2.1

end Pos

theorem aux_lem_28005 {Ψ : AuxNs473 X.aux_decl_343 ε} (hΨ : ∀ Z, Ψ.AuxNs11 0 Z) (hc : AuxNs415 X G) :
    G.auxDef_9106 0 (a.aux_sym_4638 (primeDef_163 p 0 1) Ψ.aux_sym_3452) := by
  have k := (Ψ.aux_lem_28757 hc.aux_decl_343 (aux_le_lem_6201 hΨ hc.aux_decl_343) 0).2
  simp only [AuxNs112.auxDef_9106, zero_add, aux_eq_lem_2885, aux_eq_lem_13608] at k
  have k' := AuxNs5822.aux_lem_16188 a (primeDef_163 p 0 1) k
  rw [AuxNs5423.aux_eq_lem_9467, AuxNs5423.aux_eq_lem_7911, Equiv.swap_apply_right] at k'
  exact k'.symm

end aux_sym_4249.aux_sym_1256.AuxNs2635
