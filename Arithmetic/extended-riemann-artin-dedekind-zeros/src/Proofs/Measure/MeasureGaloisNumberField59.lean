module

public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020 aux_sym_10207.AuxNs214.aux_sym_7961
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def auxDef_12952 (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem aux_eq_lem_13555 {k b : ℕ} (v : Fin k) (i : Fin b) :
    auxDef_12952 k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [auxDef_12952]) (Fin.ext (by simp [auxDef_12952]))

theorem aux_eq_lem_4618 {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    auxDef_12952 k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [auxDef_12952]) (Fin.ext (by simp [auxDef_12952]))

theorem aux_eq_lem_2192 {k b : ℕ} (v : Fin k) (j : Fin b) :
    auxDef_12952 k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [auxDef_12952]) (Fin.ext (by simp [auxDef_12952]))

theorem aux_exists_lem_534 {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, aux_sym_10033.AuxNs2652 (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      aux_decl_228 h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).aux_sym_6126 ((aux_decl_228 h u b).aux_sym_6126 (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (aux_sym_2775 L σ) := by
  refine ⟨auxDef_12952 k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [GaloisNumberFieldNs72.aux_eq_lem_1441]
  ext x
  rw [AuxStruct26.Sub.aux_iff_lem_1537]
  unfold aux_decl_228
  constructor
  · intro hx
    rw [aux_sym_10033.aux_iff_lem_857] at hx
    refine ⟨x ∘ auxDef_12952 k b, ?_, by ext p; simp⟩
    rw [AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_1132]
    refine ⟨?_, ?_, ?_⟩
    · rw [AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (auxDef_12952 k b (Sum.inl (v, i)))
      rw [aux_eq_lem_13555] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [aux_sym_10033.aux_iff_lem_857]
      rintro ⟨v, j⟩
      have hxj := hx (auxDef_12952 k b (Sum.inr (Sum.inl (v, j))))
      rw [aux_eq_lem_4618] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [aux_eq_lem_4618] using hxj
    · rw [AuxStruct26.Sub.aux_eq_lem_252]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, aux_sym_10033.aux_iff_lem_857] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [aux_sym_10033.aux_iff_lem_857]
    intro p
    rcases hs : (auxDef_12952 k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = auxDef_12952 k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = auxDef_12952 k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, aux_eq_lem_4618]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = auxDef_12952 k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, aux_eq_lem_2192]
      simp only
      rw [htop v _ (by push_cast; linarith), AuxStruct26.Sub.aux_eq_lem_252]
      exact Submodule.mem_top

end aux_sym_10207.AuxNs214.aux_sym_7961.AuxNs5982
