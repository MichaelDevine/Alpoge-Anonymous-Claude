import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart7

namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem abs_eq_lem_1156 : IsCoreArithmeticLePred50 := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.matrix_linear_eq_zero_lem_1696 v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) ∧ y.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) := hx
    have hw' : absDef_456 x + absDef_456 y ≤ w := hw
    have h_step_hyp_7150 : (ArtinGaloisJoinNs.inf x y).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ y.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (ArtinGaloisJoinNs.inf x y) h_step_hyp_7150 hw'
    have hs := L.matrix_linear_le_of_matrix_lem_70 v x y
    have h_le_hyp_2316 := L.prop_fld_1432 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((absDef_456 x + absDef_456 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) ∧ y.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) := hx
    have hw' : absDef_456 x + absDef_456 y ≤ w := hw
    have h_step_hyp_7150 : (ArtinGaloisJoinNs.sup x y).CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ y.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (ArtinGaloisJoinNs.sup x y) h_step_hyp_7150 hw'
    have hs := L.matrix_linear_le_of_matrix_lem_70 v x y
    have h_le_hyp_2316 := L.prop_fld_1432 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((absDef_456 x + absDef_456 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem core_arithmetic_eq_lem_21142 : IsCoreArithmeticEqPred1464 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have h_step_hyp_7150 : ∀ y : ArtinGaloisJoinNs (ArtinGaloisNs1958 T), y.CoreArithmeticNs186 (fun a => ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m a ∧ ArtinGaloisNs1958.absDef_18 T v a) → y.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (ArtinGaloisJoinNs.sup x x') (⟨h_step_hyp_7150 x hx, h_step_hyp_7150 x' hx'⟩ : x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ x'.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (ArtinGaloisJoinNs.inf x x') (⟨h_step_hyp_7150 x hx, h_step_hyp_7150 x' hx'⟩ : x.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m) ∧ x'.CoreArithmeticNs186 (ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) hw
  have hs := L.matrix_linear_le_of_matrix_lem_70 v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((absDef_456 x : ℝ) + (absDef_456 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
