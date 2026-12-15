module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs864
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_4472 {Γ₁ Γ₂ h_step_hyp_48056 h_step_hyp_15500 : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype h_step_hyp_48056] [Fintype h_step_hyp_15500]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup h_step_hyp_48056] [AddCommGroup h_step_hyp_15500] {N : ℕ}
    (A : towerBound → Γ₁) (B : towerBound → Γ₂) (C : towerBound → h_step_hyp_48056) (CoreArithmeticNs286 : ℕ → towerBound → h_step_hyp_48056) (MatrixLinearNs332 : ℕ → towerBound → h_step_hyp_15500)
    (h : MatrixLinearNs1134 fun ω => (A ω, B ω, C ω, fun i : Fin N => (CoreArithmeticNs286 i ω, MatrixLinearNs332 i ω))) (j : ℕ) (hj : j < N) :
    MatrixLinearNs1134 fun ω => (A ω, B ω, CoreArithmeticNs286 j ω, fun i : Fin 0 => (CoreArithmeticNs286 i ω, MatrixLinearNs332 i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × h_step_hyp_48056 × (Fin N → h_step_hyp_48056 × h_step_hyp_15500) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × h_step_hyp_48056 × (Fin 0 → h_step_hyp_48056 × h_step_hyp_15500)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (convex_measure_prop_of_surj_lem_8 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs864

namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem artin_galois_eq_lem_204 (j : ℕ) (hj : j < G.N) :
    MatrixLinearNs1134 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.CoreArithmeticNs286 j ω, fun i : Fin 0 => (G.CoreArithmeticNs286 i ω, G.MatrixLinearNs332 i ω)) :=
  ArtinGaloisNs864.core_arithmetic_eq_lem_4472 _ G.Z G.R G.CoreArithmeticNs286 G.MatrixLinearNs332 G.deriv_norm_eventually_lem j hj

def artinGaloisDef_912 (j : ℕ) (hj : j < G.N) : CoreArithmeticNs3528 b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  val_fld_890 := G.val_fld_890
  val_fld_6126 := G.val_fld_6126
  π := G.π
  val_fld_1494 := G.val_fld_1494
  law := G.law
  abs_le_lem_1178 := G.abs_le_lem_1178
  prop_fld_2388 := G.prop_fld_2388
  inf_place_exp_le_lem_6 := G.inf_place_exp_le_lem_6
  le_u := G.le_u
  prop_fld_1816 := G.prop_fld_1816
  val_fld_4676 := G.val_fld_4676
  X := G.X
  Z := G.Z
  R := G.CoreArithmeticNs286 j
  CoreArithmeticNs286 := G.CoreArithmeticNs286
  MatrixLinearNs332 := G.MatrixLinearNs332
  deriv_norm_eventually_lem := G.artin_galois_eq_lem_204 j hj

theorem galois_eq_lem_12 {k : ℕ} (hk : k < G.n) : MatrixLinearNs1134 (G.X k) :=
  CoreArithmeticNs2550.core_arithmetic_lt_lem_724 G hk

end AnalyticZeroFree.Field.CoreArithmeticNs3528

namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem MatrixLinearNs364.artinGaloisDef_912 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328} {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422}
    {p₀ : CoreArithmeticNs226 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.artinGaloisDef_912 j hj).MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.exp_eventually_lem_18, h.prop_fld_8, h.prop_fld_1742, h.prop_fld_2394, h.inj_le_lem_42, h.card_le, h.card_le_fld_26, h.card_le_fld_20, h.artin_galois_ne_lem_14, h.prop_fld_1504, h.size_le, h.val_fld_4774,
    h.share, h.card_le_fld_24, h.prop_fld_4, h.log_le_fld_8, h.card_le_fld_4, h.card_le_fld_16, h.card_le_fld_6⟩

end AnalyticZeroFree.Field.CoreArithmeticNs3528
