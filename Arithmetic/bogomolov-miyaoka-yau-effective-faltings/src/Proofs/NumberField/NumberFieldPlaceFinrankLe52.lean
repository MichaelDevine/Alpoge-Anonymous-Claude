module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe2
public import Proofs.NumberField.NumberFieldFinrankNormEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2419
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem finrank_log_le_of_number_field_lem_16 (hPL : AuxNs1230) (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (hC : auxDef_3752 G)
    (hP : auxDef_4018 g P T) (hD : aux_sym_8946.auxDef_5423 P T) {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F)
    (hz : auxDef_12161 (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      aux_sym_5267 (fun u : frames g P T => z.val (P.aux_sym_10671 u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : aux_sym_9762 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : aux_sym_9762 F, ∃ u : Fin P.n → P.K, (∀ i, aux_sym_9536 g (P.x ∘ T) (u i)) ∧ P.aux_sym_10671 u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) + Real.log (w.bound (aux_decl_18 g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (aux_le_lem_6285 hG hC hP).1.to_subtype
  choose c hc using h
  let c' : aux_sym_9762 F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have aux_sym_1515 := fun β : frames g P T => aux_ne_zero_lem_377 hG hS hP hD β.2 z hz
  have key := finrank_log_le_of_number_field_lem_40 hPL (fun u : frames g P T => z.val (P.aux_sym_10671 u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (aux_sym_1515 β).2) (fun β i => (aux_sym_1515 β).1 i) c'
    (aux_decl_18 g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((aux_decl_18 g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end aux_sym_5167.AuxNs416.AuxNs2419
