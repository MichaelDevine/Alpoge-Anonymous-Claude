import Proofs.PolynomialRings.RelativeFormDefsMvpolyPolyPred234
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open AbcStatement (ht)

namespace AbelianHeightsNs42
variable {k γ ι : Type} [Field k]

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 hg hP

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ τ g 0 P 0
  exact h hP f

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ g 0 0 0
  exact h R hR

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mvpoly_poly_le_lem_62 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height_2 c := by
  unfold height_2
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)
  linarith

theorem abelian_heights_le_lem_120 {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have deriv_coeff_nat_deg_le_lem_6 : (b + n + 2) ^ 2 ≤ coreArithmeticDef_1626 b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 n)), hlt.trans_le (deriv_coeff_nat_deg_le_lem_6.trans (hG.2 n))⟩

theorem core_arithmetic_le_lem_262 {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (abelian_heights_le_lem_120 hG _).1

theorem val_iff_lem_104 [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 b G) (witt_subspace_prop_of_mvpoly_poly_lem_138 : Lang.AbelianHeightsNs158 G)
    (coreArithmeticDef_1500 : PolynomialRingsNs1758 b G) {d g : ℕ} {𝓛 : PolynomialRingsNs116 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.PolynomialRingsNs10 g) (hst : IsMvpolyPolyPropPred234 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height_2 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < coreArithmeticDef_1626 b g := by unfold coreArithmeticDef_1626; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := coreArithmeticDef_1500 (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (abelian_heights_le_lem_120 hG g).1 (hsize.2.1 i))
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hg (mvpoly_poly_inj_le_lem_8 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_666, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]; conv_lhs => rw [hunique f]
  have hbound := witt_subspace_prop_of_mvpoly_poly_lem_138 (G (G g)) k 𝓛.γ c (a l) _ (combinatorics_graph_prop_of_mvpoly_poly_lem_118 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hPb e))
    (by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [core_arithmetic_eq_lem_7230])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height_2] using hbound

end AbelianHeightsNs42

open AbelianHeightsNs42 in
theorem abelian_heights_eq_lem_380 : AbelianHeightsNs42 := by
  intro b G G' core_arithmetic_exists_lem_630 witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := core_arithmetic_exists_lem_630.1
  set N := G (G (G g))
  have hH := mvpoly_poly_le_lem_62 c
  have h_step_hyp_46074 : ∑ l, ht (a l) ≤ d * (N * height_2 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height_2 c :=
          Finset.sum_le_sum fun l _ => val_iff_lem_104 hG witt_subspace_prop_of_mvpoly_poly_lem_138 coreArithmeticDef_1500 hd hsize hst hs l
      _ = d * (N * height_2 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (abelian_heights_le_lem_120 hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h_eq_hyp_32 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact core_arithmetic_le_lem_262 hG 5 _
    exact h1.trans_le ((h4 ▸ h_eq_hyp_32).trans (core_arithmetic_exists_lem_630.2 g))
  have h_lt_hyp_1068 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height_2 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height_2 c) + d * height_2 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height_2 c := by push_cast; ring
    _ < G' g * height_2 c := mul_lt_mul_of_pos_right h_lt_hyp_1068 hpos

end Arithmetic2.RelativeForm
