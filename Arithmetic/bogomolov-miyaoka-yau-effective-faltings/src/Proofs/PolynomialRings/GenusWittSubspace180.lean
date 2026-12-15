import Proofs.CoreArithmetic.GenusPolynomialRingsEq
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

open NumberField Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.Genus
open Cone

theorem witt_subspace_prop_lem_180 (sums : MatrixLinearNs110.FinPlaceInjStruct4) {g r r' : ℕ} {ε ε' B B' : ℝ} (h : PointHeightAt g r ε B)
    (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : PointHeightAt g r' ε' B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A S hA hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sums.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem polynomial_rings_le_lem_1326 {Q : System} {s s' : ℕ} (h : Q.PolynomialRingsNs10 s) (hs : s ≤ s') : Q.PolynomialRingsNs10 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded2 s P → Bounded2 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

theorem artin_galois_le_lem_2796 {H : ℕ → ℕ} (hH : CoreArithmeticNs3170 H) {g s : ℕ} (hg : g ≤ s) :
    2 ^ (4 * g + 4) ^ 2 ≤ H^[6] s ∧ small g ≤ H^[6] s := by
  have four : 4 ≤ H^[2] s := le_trans (by norm_num) (hH.core_arithmetic_le_lem_2840 s)
  have a : 4 * g ≤ H^[3] s := hH.tensor_liouville_le_lem_8 four (hg.trans (hH.core_arithmetic_le_lem_262 2 s))
  have b : 4 * g + 4 ≤ H^[4] s := hH.log_le_lem_14 a (hH.up four (by norm_num))
  have c : 4 ≤ H^[4] s := hH.up four (by norm_num)
  exact ⟨hH.core_arithmetic_le_lem_770 (hH.artin_galois_le_of_nat_deg_lem b (by omega)), hH.core_arithmetic_le_lem_62 (hH.artin_galois_le_of_nat_deg_lem (x := 4 * g + 2) (by omega) c)⟩

theorem polynomial_rings_prop_lem_42 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (mvpolyPolyDef_1390 : IsWittSubmoduleMatrixLePred) (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLtPred120 System.CoreArithmeticNs134)
    (forms : IsPolynomialRingsLtPred120 System.WittSubspaceWeightsNs4) (h_step_hyp_25238 : IsPolynomialRingsExistsPred390) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (height : IsArtinGaloisEqPred2244 G)
    {s g : ℕ} (pos : 0 < g) (hg : g ≤ s) : PointHeightAt g s (1 / (s + 1)) (jump (jump G) s) := by
  have hH := hG.jump
  have le : s ≤ jump G s := (hH.core_arithmetic_le_lem_36 s).le
  have h := h_step_hyp_25238 g (jump G s) (1 / ((jump G s : ℕ) + 1)) (G (jump G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := mvpolyPolyDef_1390 G (jump G) ⟨hG, fun _ => le_rfl⟩ g S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (polynomial_rings_le_lem_1326 size (hH.1 hg)) (witt_subspace_eq_of_mvpoly_poly_lem_350 g S Q co cell pos hQ) (forms g S Q co cell pos hQ)⟩
  refine witt_subspace_prop_lem_180 sums h le (by gcongr) ?_
  obtain ⟨c₁, c₂⟩ := artin_galois_le_lem_2796 hH hg
  have one : jump G s ≤ (jump G)^[1] s := le_rfl
  have a : G (jump G s) ≤ (jump G)^[2] s := (hG.core_arithmetic_le_lem_3312 _).trans (hH.abelian_heights_le_lem_2 one)
  have b : 2 ^ (4 * g + 4) ^ 2 + (small g + small g) ≤ (jump G)^[8] s :=
    hH.log_le_lem_14 (hH.up c₁ (by norm_num)) (hH.log_le_lem_14 c₂ c₂)
  have c := hH.log_le_lem_14 (hH.up a (by norm_num : 2 ≤ 9)) (hH.tensor_liouville_le_lem_8 (hH.up one (by norm_num)) b)
  have d := (hH.up c (by norm_num : 9 + 1 ≤ 99 ^ 1)).trans (hH.core_arithmetic_le_lem_926 (by norm_num) s)
  rw [← two_mul] at d
  exact_mod_cast d

theorem polynomial_rings_prop_lem_126 (sums : MatrixLinearNs110.FinPlaceInjStruct4) {H : ℕ → ℕ}
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (H s)) : IsWittSubspaceExistsPred38 := by
  intro g r pos ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, witt_subspace_prop_lem_180 sums (h (g + r + n) g pos (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end Arithmetic2.MilnorWood.Genus
