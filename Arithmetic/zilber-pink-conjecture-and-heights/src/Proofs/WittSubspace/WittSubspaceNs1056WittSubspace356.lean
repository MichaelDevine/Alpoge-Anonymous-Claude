import Proofs.MatrixLinear.WittSubspaceNs1056SubmodulePrime10
import Proofs.MatrixLinear.AMatrixLinearLe

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 wittSubspaceDef_242 IsCardLePred44 absDef_218 absDef_384 wittSubspaceDef_902 absDef_528)
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (WittSubspaceNs294)

theorem witt_subspace_prop_lem_356 (h_step_hyp_42678 : WittSubspaceNs294) (h_step_hyp_45034 : WittSubspaceMiscNs) (h_eq_hyp_5814 : WittSubspaceFreeNs) (h_step_hyp_25156 : ArtinGaloisNs2116)
    (h_step_hyp_19804 : WittSubspaceRelationsNs) (h_step_hyp_47012 : IsMvpolyPolyPrimeLePred58) (h_step_hyp_56286 : PolynomialRingsNs470) (h_step_hyp_55878 : MatrixLinearNs1726)
    (h_step_hyp_31798 : PolynomialRingsNs1050) : IsPrimeInjCoeffExistsPred := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1) := by
    unfold absDef_218 absDef_384; positivity
  have hSB : IsCardLePred44 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1)) := rfl
  have norm_le_lem_480 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ absDef_218 1 q s l m κ (1 + 1) := by
      unfold absDef_218 absDef_384
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (wittSubspaceDef_242 q m + wittSubspaceDef_902 s l m + wittSubspaceDef_772 q s l m + absDef_218 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hhom, hδ, hmem⟩ := hC p (MatrixLinearNs370.AlgClosureLoc6 p) θ (r ^ 2) hθ norm_le_lem_480 hκ
  refine ⟨wittSubspaceDef_772 q s l m + δ, ?_⟩
  have h_le_hyp_916 : 2 * (IsCardLePred44 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := h_step_hyp_47012 h_step_hyp_42678 h_step_hyp_45034 h_eq_hyp_5814 h_step_hyp_25156 h_step_hyp_19804 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := h_step_hyp_55878 h_step_hyp_25156 h_step_hyp_56286 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ infPlaceFinPlaceDiscrDef hhom hδ
  obtain ⟨h2, h3⟩ := h_step_hyp_31798 q s l m κ r hq hr p (MatrixLinearNs370.AlgClosureLoc6 p) δ hδ τ hτ
  have key := Arithmetic2.A.matrix_linear_prop_of_submodule_lem_28 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : CoreArithmeticNs2806 r => m + 1) (MatrixLinearNs370.AlgClosureLoc6 p))
      (mvpolyPolyMvpolyDef_270 r (wittSubspaceDef_242 q m) (mvpolyPolyProdDef_22 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := absDef_528 1 q r s l m κ (τ ∘ mvpolyPolyAbsDef_48 r))
    (U := fun j _ => IsPolynomialRingsExistsPred102 p _ _ (X (mvpolyPolyAbsDef_64 r j)) ^ mvpolyPolyAbsDef_62 q s l m κ j)
    (F := fun j => if j = 0 then
      IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ wittSubspaceDef_772 q s l m * aeval ![X CoreArithmeticNs2806.coreArithmeticDef_472, X CoreArithmeticNs2806.mvpolyPolyDerivDef] h)
      else IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (MatrixLinearNs370.AlgClosureLoc6 p) (X CoreArithmeticNs2806.coreArithmeticDef_472 ^ (wittSubspaceDef_772 q s l m + δ)))
    (d := 1) le_rfl h_le_hyp_916 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨Arithmetic2.A.matrix_linear_le_lem_738 (by exact_mod_cast hk) h2, h3⟩

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
