module
public import Proofs.ArtinGalois.CoreArithmeticNs1378Frames
public import Proofs.CoreArithmetic.CoreArithmeticNs1378SumEqSupp

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem witt_subspace_prop_of_inf_place_fin_place_lem_12 (hPL : WittSubspaceNs188) (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (hC : NcardAbsStruct10 G)
    (hP : IsWittSubspaceLePred70 g P T) (hD : CoreArithmeticNs3310.IsWittSubspaceEqPred632 P T) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F)
    (hz : IsWittSubspaceMemPred14 (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      infPlaceFinPlaceDef_4 (fun u : frames g P T => z.val (P.matrixDetDef_90 u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : Place F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : Place F, ∃ u : Fin P.n → P.K, (∀ i, AlgOfSize g (P.x ∘ T) (u i)) ∧ P.matrixDetDef_90 u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) + Real.log (w.bound (factorial_2 g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (ncard_le_lem_64 hG hC hP).1.to_subtype
  choose c hc using h
  let c' : Place F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have zmodDef_48 := fun β : frames g P T => artin_galois_ne_zero_lem_272 hG hS hP hD β.2 z hz
  have key := finrank_log_le_of_supp_lem hPL (fun u : frames g P T => z.val (P.matrixDetDef_90 u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (zmodDef_48 β).2) (fun β i => (zmodDef_48 β).1 i) c'
    (factorial_2 g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((factorial_2 g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs1378
