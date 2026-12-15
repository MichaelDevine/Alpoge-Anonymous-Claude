module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsNs1086
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs764CoeffNeZero

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm PolynomialRingsNs764

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section ComplexAnalyticNs64

private lemma polynomial_rings_prop_lem_158 (o : Fin (r + 1)) :
    (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B) ∉ absDef_38 o := by
  simp [absDef_38, PolynomialRingsNs1086.matrixLinearDef_20, PolynomialRingsNs1086.artinGaloisDef_50]

private lemma polynomial_rings_iff_lem_144 (o l : Fin (r + 1)) :
    (PolynomialRingsNs1086.artinGaloisDef_50 l : PolynomialRingsNs1086 r B) ∈ absDef_38 o ↔ l ≠ o := by
  simp [absDef_38, PolynomialRingsNs1086.artinGaloisDef_50]

private lemma polynomial_rings_prop_lem_1262 (o l : Fin (r + 1)) (b : B) :
    PolynomialRingsNs1086.coreArithmeticDef_68 l b ∉ absDef_38 o := by
  simp [absDef_38, PolynomialRingsNs1086.coreArithmeticDef_68, PolynomialRingsNs1086.artinGaloisDef_50]

private lemma polynomial_rings_prop_lem_1038 (o l : Fin (r + 1)) (b : B) :
    PolynomialRingsNs1086.shift l b ∉ absDef_38 o := by
  simp [absDef_38, PolynomialRingsNs1086.shift, PolynomialRingsNs1086.artinGaloisDef_50]

private lemma polynomial_rings_prop_lem_1232 (o : Fin (r + 1)) (b : B) :
    PolynomialRingsNs1086.mvpolyPolyDef_38 b ∉ absDef_38 o := by
  simp [absDef_38, PolynomialRingsNs1086.mvpolyPolyDef_38, PolynomialRingsNs1086.artinGaloisDef_50]

end ComplexAnalyticNs64

theorem mvpoly_poly_eq_lem_2606 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded2 g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded2 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      IsMvpolyPolyPropPred238 (absDef_38 o) (mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o)
        (wittSubspaceDef_616 (algebraMap k F θ) ζ e (aeval ζ (specialise θ qs))) ∧
      (∀ i ∉ absDef_38 o, Bounded2 (G g) (mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o i)) ∧
      Fintype.card (PolynomialRingsNs1086 r B) ≤ G g := by
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hμ
  obtain ⟨μ', ⟨⟩, h_step_hyp_17520, h0, h1⟩ := h_step_hyp_38966.mvpoly_poly_deriv_exists_lem_8 hμ0 h_step_hyp_47262 (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have h_le_hyp_724 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : PolynomialRingsNs1086 r B → F := wittSubspaceDef_616 (algebraMap k F θ) ζ e (aeval ζ (specialise θ qs))
    with hx
  have h_le_hyp_8698 : aeval x (rename (fun _ : Unit => (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have h_eq_hyp_7786 : aeval x (rename (fun _ : Unit => (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', h_step_hyp_17520, h0, ⟨fun i _ => ?_, fun v core_arithmetic_eq_lem_15176 det_exists_lem_30 => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact h_le_hyp_8698
    · change aeval x (if l = o then X (PolynomialRingsNs1086.artinGaloisDef_50 l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (PolynomialRingsNs1086.coreArithmeticDef_68 l b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) - X (PolynomialRingsNs1086.artinGaloisDef_50 l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (PolynomialRingsNs1086.shift l b) - 1 - X (PolynomialRingsNs1086.coreArithmeticDef_68 l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (PolynomialRingsNs1086.mvpolyPolyDef_38 b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) ^ e - mvpolyPolyCardDef_18 qs) = 0
      have hs : aeval x (mvpolyPolyCardDef_18 (B := B) qs) = aeval ζ (specialise θ qs) := by
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_1102, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (specialise θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (specialise θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ absDef_38 o, mvpolyPolyDerivDef_32 x v (mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o i) = 0 := det_exists_lem_30
    have hc : ∀ l, v (PolynomialRingsNs1086.artinGaloisDef_50 l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (PolynomialRingsNs1086.artinGaloisDef_50 o) fun h => (polynomial_rings_iff_lem_144 o o).mp h rfl
        have hrel : mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o (PolynomialRingsNs1086.artinGaloisDef_50 o) = X (PolynomialRingsNs1086.artinGaloisDef_50 o) - 1 := by
          simp [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.artinGaloisDef_50]
        rw [hrel, polynomial_rings_eq_of_mvpoly_poly_lem_490, deriv_eq_zero_lem_12, mvpoly_poly_eq_zero_lem_292, sub_zero] at h
        rw [hl]
        exact h
      · exact core_arithmetic_eq_lem_15176 _ ((polynomial_rings_iff_lem_144 o l).mpr hl)
    have hθ : v PolynomialRingsNs1086.matrixLinearDef_20 = 0 := by
      have h := key _ (polynomial_rings_prop_lem_158 o)
      have hrel : mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o PolynomialRingsNs1086.matrixLinearDef_20 =
          rename (fun _ : Unit => (PolynomialRingsNs1086.matrixLinearDef_20 : PolynomialRingsNs1086 r B)) μ' := rfl
      rw [hrel, deriv_eq_of_mvpoly_poly_lem_206] at h
      exact (mul_eq_zero.mp h).resolve_right h_eq_hyp_7786
    have core_arithmetic_prop_lem_2620 : mvpolyPolyDerivDef_32 x v (mvpolyPolyCardDef_18 qs) = 0 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_30 x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim PolynomialRingsNs1086.matrixLinearDef_20 PolynomialRingsNs1086.artinGaloisDef_50) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (PolynomialRingsNs1086.coreArithmeticDef_68 l b) = 0 := by
      intro l b
      have h := key _ (polynomial_rings_prop_lem_1262 o l b)
      have hrel : mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o (PolynomialRingsNs1086.coreArithmeticDef_68 l b) =
          X (PolynomialRingsNs1086.coreArithmeticDef_68 l b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) - X (PolynomialRingsNs1086.artinGaloisDef_50 l) := rfl
      simp only [hrel, polynomial_rings_eq_of_mvpoly_poly_lem_490, polynomial_rings_eq_of_mvpoly_poly_lem_902, deriv_eq_zero_lem_12, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (PolynomialRingsNs1086.shift l b) = 0 := by
      intro l b
      have h := key _ (polynomial_rings_prop_lem_1038 o l b)
      have hrel : mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o (PolynomialRingsNs1086.shift l b) =
          X (PolynomialRingsNs1086.shift l b) - 1 - X (PolynomialRingsNs1086.coreArithmeticDef_68 l b) := rfl
      simpa only [hrel, polynomial_rings_eq_of_mvpoly_poly_lem_490, deriv_eq_zero_lem_12, mvpoly_poly_eq_zero_lem_292, hq, sub_zero] using h
    have hd : ∀ b : B, v (PolynomialRingsNs1086.mvpolyPolyDef_38 b) = 0 := by
      intro b
      have h := key _ (polynomial_rings_prop_lem_1232 o b)
      have hrel : mvpolyPolyMvpolyDef_160 (B := B) μ' qs e o (PolynomialRingsNs1086.mvpolyPolyDef_38 b) =
          X (PolynomialRingsNs1086.mvpolyPolyDef_38 b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) ^ e - mvpolyPolyCardDef_18 qs := rfl
      have deriv_coeff_nat_deg_le_lem_6 : mvpolyPolyDerivDef_32 x v (X (PolynomialRingsNs1086.artinGaloisDef_50 (B := B) b.1) ^ e) = 0 :=
        polynomial_rings_eq_zero_of_mvpoly_poly_lem_30 x v fun l hl => by
          have h' := vars_pow (X (PolynomialRingsNs1086.artinGaloisDef_50 (B := B) b.1) : MvPolynomial (PolynomialRingsNs1086 r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, polynomial_rings_eq_of_mvpoly_poly_lem_490, polynomial_rings_eq_of_mvpoly_poly_lem_902, deriv_eq_zero_lem_12, deriv_coeff_nat_deg_le_lem_6, core_arithmetic_prop_lem_2620, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact Bounded2.rename _ h_step_hyp_17520
    · change Bounded2 (G g) (if l = o then X (PolynomialRingsNs1086.artinGaloisDef_50 l) - 1 else 0)
      split_ifs
      · exact Bounded2.mono (by omega) (Bounded2.core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_eq_lem_34 1))
      · exact mvpoly_poly_le_lem_90 _
    · change Bounded2 (G g) (X (PolynomialRingsNs1086.coreArithmeticDef_68 l b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) - X (PolynomialRingsNs1086.artinGaloisDef_50 l))
      exact Bounded2.mono (by omega) (Bounded2.core_arithmetic_prop_lem_12 (Bounded2.mul (mvpoly_poly_inj_le_lem_8 _) (mvpoly_poly_inj_le_lem_8 _))
        (Bounded2.mono (by norm_num) (mvpoly_poly_inj_le_lem_8 _)))
    · change Bounded2 (G g) (X (PolynomialRingsNs1086.shift l b) - 1 - X (PolynomialRingsNs1086.coreArithmeticDef_68 l b))
      exact Bounded2.mono (by omega) (Bounded2.core_arithmetic_prop_lem_12 (Bounded2.core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _)
        (mvpoly_poly_eq_lem_34 1)) (Bounded2.mono (by norm_num) (mvpoly_poly_inj_le_lem_8 _)))
    · change Bounded2 (G g) (X (PolynomialRingsNs1086.mvpolyPolyDef_38 b) * X (PolynomialRingsNs1086.artinGaloisDef_50 b.1) ^ e - mvpolyPolyCardDef_18 qs)
      have h1 := Bounded2.mul (mvpoly_poly_inj_le_lem_8 (PolynomialRingsNs1086.mvpolyPolyDef_38 b))
        (mvpoly_poly_prop_lem_302 (PolynomialRingsNs1086.artinGaloisDef_50 (B := B) b.1) e)
      have h2 : Bounded2 g (mvpolyPolyCardDef_18 (B := B) qs) := Bounded2.rename _ hq
      exact Bounded2.mono (by omega)
        (Bounded2.core_arithmetic_prop_lem_12 (Bounded2.mono (by omega) h1) (Bounded2.mono (Nat.le_succ g) h2))
  · exact card_le_lem_1000 hG hr

end EffectiveForm

end Corollaries.GeneratedCotangent
