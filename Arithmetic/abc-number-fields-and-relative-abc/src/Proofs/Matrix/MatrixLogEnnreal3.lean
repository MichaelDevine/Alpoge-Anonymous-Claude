module

public import Proofs.Measure.MeasureMatrixFilterLe3
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
open aux_sym_10005
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem AuxNs2679.aux_sym_89 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.AuxNs2679 ι S a 0 X y)
    (e : ι ≃ κ) (hT : aux_sym_279.aux_decl_290 e S = T) (hb : ∀ i, b (e i) = a i) : A.AuxNs2679 κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.aux_decl_290 e
  rwa [hT, hab] at h'

theorem aux_le_lem_7157 (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.auxDef_10820 (aux_sym_2340 ι κ) S ≤
      A.auxDef_10820 (aux_sym_2340 (ι ⊕ μ) (κ ⊕ ν)) (aux_decl_290 (Equiv.sumSumSumComm ι κ μ ν) (aux_decl_764 S (aux_decl_764 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [matrix_eq_lem_273, eq_of_matrix_lem_39, matrix_eq_lem_135]
  exact le_self_add

theorem AuxNs2679.aux_le_lem_7448 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.AuxNs2679 (κ ⊕ ν) (aux_decl_764 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.AuxNs2679 (ι ⊕ μ) (aux_decl_764 (aux_sym_8652 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.auxDef_10820 (aux_sym_2340 ι κ) S + X ≤ X'' ∧ A.AuxNs2679 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (aux_decl_764 S (aux_decl_764 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← aux_lem_3432 (V := T)] at h'
  rw [← aux_eq_lem_12841 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.aux_lem_140 h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact aux_le_lem_7157 S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.aux_sym_89 (Equiv.sumSumSumComm ι κ μ ν).symm (aux_eq_lem_13609 rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def aux_sym_57 (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.AuxNs2679 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.AuxNs2679 κ T b 0 X' y'

namespace aux_sym_57
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.aux_sym_57 S a T b d) (hd : d' ≤ d) : A.aux_sym_57 S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.aux_sym_57 S a T b d) (h' : A.aux_sym_57 T b V c d') : A.aux_sym_57 S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', aux_sym_1661⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, aux_sym_1661⟩

theorem aux_sym_89 (e : ι ≃ κ) (hT : aux_decl_290 e S = T) (hb : ∀ i, b (e i) = a i) : A.aux_sym_57 S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.aux_sym_89 e hT hb⟩

theorem aux_lem_58 : A.aux_sym_57 (aux_decl_764 (aux_decl_764 S T) V) (Sum.elim (Sum.elim a b) c)
    (aux_decl_764 S (aux_decl_764 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  aux_sym_89 (Equiv.sumAssoc ι κ μ) aux_eq_lem_11392 (by rintro ((i | i) | i) <;> rfl)

theorem aux_lem_24480 : A.aux_sym_57 (aux_decl_764 S (aux_decl_764 T V)) (Sum.elim a (Sum.elim b c))
    (aux_decl_764 (aux_decl_764 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  aux_sym_89 (Equiv.sumAssoc ι κ μ).symm (aux_eq_lem_13609 aux_eq_lem_11392) (by rintro (i | i | i) <;> rfl)

theorem swap : A.aux_sym_57 (aux_decl_764 S (aux_decl_764 T V)) (Sum.elim a (Sum.elim b c))
    (aux_decl_764 T (aux_decl_764 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  aux_sym_89 (auxDef_12302 ι κ μ) aux_eq_lem_1702 (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : aux_decl_290 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.aux_sym_57 (aux_decl_764 S V) (Sum.elim a c) (aux_decl_764 T V) (Sum.elim b c) 0 :=
  aux_sym_89 (e.sumCongr (Equiv.refl μ)) (by rw [aux_eq_lem_14011, hT, aux_eq_lem_1975])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : aux_decl_290 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.aux_sym_57 (aux_decl_764 V S) (Sum.elim c a) (aux_decl_764 V T) (Sum.elim c b) 0 :=
  aux_sym_89 ((Equiv.refl μ).sumCongr e) (by rw [aux_eq_lem_14011, hT, aux_eq_lem_1975])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.aux_sym_57 S a S a' (α * aux_sym_3844.aux_sym_6360 S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.aux_sym_57 (aux_decl_764 (aux_sym_4418 g S) V) (Sum.elim b c) (aux_decl_764 (aux_decl_764 S ⊥) V) (Sum.elim (Sum.elim a b) c) (-matrixLogFinsetDef g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.aux_decl_172 hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.aux_sym_57 (aux_decl_764 (flat Q) V) (Sum.elim 0 c) (aux_decl_764 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := AuxNs2679.aux_lem_33068 (aux_decl_764 (aux_sym_8652 Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.aux_le_lem_7448 h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.aux_sym_89
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [aux_eq_lem_14011, aux_eq_lem_1975, aux_eq_lem_8751, aux_eq_lem_11146, aux_eq_lem_12032]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem aux_sym_8652 (Q : A.M.Sub (ι ⊕ κ)) : A.aux_sym_57 (aux_decl_764 (aux_sym_8652 Q) V) (Sum.elim 0 c) (aux_decl_764 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := AuxNs2679.aux_lem_33068 (aux_decl_764 (aux_sym_279.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.aux_le_lem_7448 hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.aux_sym_89
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [aux_eq_lem_14011, aux_eq_lem_1975, aux_eq_lem_12032]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end aux_sym_57

theorem aux_eq_lem_888 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.sumDef_134 (Sum.elim U U') (Sum.elim a a') = A.sumDef_134 U a + A.sumDef_134 U' a' := by
  simp [sumDef_134, Fintype.sum_sum_type]

theorem aux_eq_lem_13822 (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.sumDef_134 (U ∘ e) (a ∘ e) = A.sumDef_134 U a :=
  e.sum_comp fun j => a j * aux_sym_3844.aux_sym_6360 (U j) + Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j))

theorem aux_eq_zero_lem_53 (a : ι → ℝ) : A.sumDef_134 (fun _ => ⊥) a = 0 := by
  simp [sumDef_134, aux_sym_3844.aux_eq_zero_lem_1398]

theorem aux_eq_zero_lem_686 [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.sumDef_134 U a = 0 := by
  simp [sumDef_134]

end aux_sym_279
end aux_sym_4249
