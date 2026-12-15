import Proofs.ComplexAnalytic.CombinatoricsGraphNs334ComplexAnalyticExists
import Proofs.PolynomialRings.CombinatoricsGraphNs334PolynomialRingsEqPart2
import Proofs.PolynomialRings.CoreArithmeticNs2522SumSumMem
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart9
import Proofs.MatrixLinear.CoreArithmeticNs2522CardLe518
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

private theorem mvpoly_poly_ne_zero_lem_32 {g M : ℕ} (h : coreArithmeticDef_1530 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) h).ne'

private theorem mvpoly_poly_eq_lem_1590 {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem polynomial_rings_eq_lem_5624 : IsMvpolyPolyIffPred10 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 (mvpoly_poly_ne_zero_lem_32 hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [core_arithmetic_eq_lem_9660 hτ.1]
    exact mul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, core_arithmetic_eq_lem_19028, proper, -⟩ := AbsStruct98 hL h₄
    rw [← cone] at h ⊢
    exact X.abs_mem_lem_404 core_arithmetic_eq_lem_19028 (proper χ hχ) h₀ h

theorem polynomial_rings_eq_lem_5836 : IsMvpolyPolyCoeffIffPred8 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := AbsStruct98 hL h₄
  rw [← cone]
  refine X.coeff_deg_eq_zero_of_mvpoly_poly_lem_2 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact abs_eq_lem_654 (mvpoly_poly_ne_zero_lem_32 hL) b

theorem polynomial_rings_eq_lem_2706 : IsPolynomialRingsExistsPred494 := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := mvpoly_poly_ne_zero_lem_32 hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := polynomial_rings_ne_zero_lem_234 hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, IsAbsExistsPred210, twist⟩ := polynomial_rings_exists_lem_830 hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (polynomial_rings_eq_lem_5624 g M hL h₄ _).1 hy
  refine (polynomial_rings_eq_lem_5624 g M hL h₄ _).2 ⟨⟨σ ∘ χ, IsAbsExistsPred210 χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (abelianHeightsDef_650 (polynomialRingsDef_148 g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := polynomial_rings_eq_zero_of_mvpoly_poly_lem_236 s (a := polynomialRingsDef_376 M (ζ ^ n)) (y := y)
    (n := polynomialRingsDef_148 g M ^ 3 * abelianHeightsDef_650 (polynomialRingsDef_148 g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (polynomial_rings_eq_lem_5836 g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (polynomial_rings_eq_lem_6828 i _), mvpoly_poly_eq_lem_1590, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (polynomial_rings_eq_lem_5836 g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, polynomial_rings_eq_lem_6828, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computable_eq_lem_74 {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => polynomialRingsDef_148 (g x) (M x) := by
  unfold polynomialRingsDef_148
  fun_prop

theorem computable_eq_lem_104 : Computable₂ polynomialRingsDef_148 :=
  computable_eq_lem_74 Computable.fst Computable.snd

end CoreArithmeticNs2522
