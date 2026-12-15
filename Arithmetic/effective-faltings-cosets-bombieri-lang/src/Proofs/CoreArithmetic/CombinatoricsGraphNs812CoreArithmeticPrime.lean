import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
open PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_prop_of_prime_zmod_lem_6 (h_step_hyp_61088 : IsPrimeZmodEqZeroPred) (h_eq_hyp_8942 : IsCoreArithmeticLePred392) (h_step_hyp_58062 : AbsStruct56) {T : Arithmetic2.WittSubspaceNs848} {s : CoreArithmeticNs3364} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : CoreArithmeticNs940 T s m dp w ε) (hH : MatrixLinearNs104 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} (ζ : Heights.SchemesCurvesNs758 W T.n)
    (σ : ℝ) (E : G.MatrixLinearNs1586 T.dep → MatrixLinearNs370.towerBound → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_step_hyp_24732 : L.IsAbsExistsPred308 T (IsCombinatoricsGraphIffPred16 T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 T.ι T.V)) (h₁ : up T s b u ∈ IsCombinatoricsGraphIffPred16 T s)
    (h₂ : (up T s b u ⊓ up T s b' u') ∈ IsCombinatoricsGraphIffPred16 T s) :
    |ConvexMeasureNs2062.rel (L.ev T b u) (L.ev T b' u') - ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' u) (G.zmodDef_250 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have zmodZmodDef_176 := (h_eq_hyp_8942 T s m hH).1
  have log_height_finrank_log_le_lem_8 : ∀ x ∈ IsCombinatoricsGraphIffPred16 T s, (absDef_456 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast le_trans (zmodZmodDef_176 x hx).2 hw) hε
  have e₁ := le_trans (h_step_hyp_24732 _ h₁) (log_height_finrank_log_le_lem_8 _ h₁)
  have e₂ := le_trans (h_step_hyp_24732 _ h₂) (log_height_finrank_log_le_lem_8 _ h₂)
  rw [h_step_hyp_61088 T s p W ζ σ E y' hy b u, h_step_hyp_61088 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (h_step_hyp_58062 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm

theorem core_arithmetic_eq_lem_18320 : IsCoreArithmeticEqPred2516 := by
  intro h_step_hyp_61088 h_eq_hyp_8942 h_step_hyp_58062 T s m dp w ε L hH hε hw p _ _ W ζ σ E y' hy h_step_hyp_24732 r hr
  have hmem := (h_eq_hyp_8942 T s m hH).2.2 r hr
  have key := core_arithmetic_prop_of_prime_zmod_lem_6 h_step_hyp_61088 h_eq_hyp_8942 h_step_hyp_58062 L hH hε hw ζ σ E y' hy h_step_hyp_24732
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end Arithmetic2.E.CoreArithmeticNs2322.CombinatoricsGraphNs812
