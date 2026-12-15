import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.MatrixLinear.VWittSubspaceNs304
import Proofs.ArtinGalois.VTensorLiouville6
import Proofs.MatrixLinear.UniformBoundsPolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs1494.V
open ArtinGaloisNs3042 Submodule Set Filter UniformBounds UniformBounds.MatrixLinearNs2064
open Fintype (card)
open UniformPoints2.V (polynomial_rings_eq_lem_74 PolynomialRingsNs1066)
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs240 CombinatoricsGraphNs812 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_536)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (abs_iff_lem_128)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (prime_eventually_lem_2)
open DynamicalSetting (ArtinGaloisStruct462)
def sum_eq_lem_416 {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : ArtinGaloisNs2824 (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (MatrixLinearNs2160.MatrixLinearNs718.PolynomialRingsNs1156 (W Ω p)) (MatrixLinearNs2160.MatrixLinearNs718.PolynomialRingsNs1156 (W R p))), MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V ∧ UniformBounds.CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (span _ (matrixLinearDef_666 (W R p) '' F₀ p) ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (matrixLinearDef_666 (W R p) ∘ z)), h * x ∈ F) ∧ G = UniformBounds.matrix_linear_eq_lem_78 W V p F
theorem artin_galois_prop_lem_526 (core_arithmetic_eq_lem_4338 : UniformPoints2.V.IsPolynomialRingsExistsPred452) (artin_galois_eq_lem_5126 : UniformPoints2.V.IsAbsMemPred40) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_iff_lem_120 : UniformBounds.MvpolyPolyStruct108) (pow : UniformBounds.ArtinGaloisStruct596) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) (cert : UniformBounds.IsCardLePred120) (init : UniformBounds.IsCardProdExistsPred2) (matrix_linear_eq_lem_10280 : UniformBounds.IsSubmoduleCardProdMemPred)
    (lim : UniformBounds.CombinatoricsGraphNs804) : UniformPoints2.V.IsPolynomialRingsEventuallyPred2 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW z l convexMeasureDef_642 g matrixLinearDef_936 MatrixLinearSizeNs hg
  have := submoduleDef_248 ArtinGaloisStruct462 Ω
  have artinGaloisDef_1580 := ArtinGaloisNs.trans h_step_hyp_28236 polynomial_rings_eq_lem_7266.fg
  have := polynomial_rings_eq_lem_3886 h_step_hyp_28236
  have := polynomial_rings_eq_lem_3886 artinGaloisDef_1580
  obtain ⟨D₀, f₀, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 Ω h_step_hyp_28236 τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ (artin_galois_prop_lem_1352 tb polynomial_rings_eq_lem_7266.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (matrixLinearDef_1116 ArtinGaloisStruct462 R artinGaloisDef_1580 _ _ MatrixLinearSizeNs).1
  have rel := (matrix_linear_iff_lem_120 ArtinGaloisStruct462 Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ polynomial_rings_eq_lem_7266 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have IsMvpolyPolyCoeffNeZeroPred : range (polynomial_rings_eq_lem_74 t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (range (polynomial_rings_eq_lem_74 t))) Ω := IsMvpolyPolyCoeffNeZeroPred ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := core_arithmetic_eq_lem_4338 Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 (Option κ) z l convexMeasureDef_642 g matrixLinearDef_936 gt hg
  obtain ⟨M, x, θ, N₀, finrankDef_12, polynomial_rings_eq_lem_4492⟩ := h (e + 1)
  have matrix_eq_zero_lem_168 := convexMeasureDef_668 (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at matrix_eq_zero_lem_168 ⊢
  generalize e + l * (e + 1) = e' at matrix_eq_zero_lem_168 finrankDef_12
  obtain ⟨s, hs, F₀, ⟨diffOnDiffProdDef, subsetLogPrice⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, PolynomialRingsNs1066 W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * coreArithmeticDef_62 Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, artin_galois_eq_lem_5126 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt W hW M x θ e' N₀ finrankDef_12⟩
  rw [← hs] at matrix_eq_zero_lem_168
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos finrankDef_12.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le matrix_eq_zero_lem_168)
  have fU := (matrix_linear_eq_lem_10882 Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 s).1
  have polynomial_rings_eq_lem_1896 := (matrix_linear_eq_lem_10882 Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (CombinatoricsGraphNs470 D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := mvpoly_poly_deriv_eq_lem_24 polynomial_rings_eq_lem_7266 finrankDef_12 (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.ArtinGaloisStruct12 f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have artinGaloisDef_710 : ∀ i : Fin (n + 1), (K i).FG := fun i => (artin_galois_eq_lem_2874 _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), ConvexMeasureGenNs W t y s (s * (e' * l' + i)) a (CombinatoricsGraphNs470 D s) (K i) (CombinatoricsGraphNs470 D (a + 1)) := fun i => tac_step_34 lim hW f₀ f₁ rel s0 fU (artinGaloisDef_710 i) le_rfl fun g q => by
    rw [← wt]
    exact submodule_iff_lem_122.2 ((cert Ω R polynomial_rings_eq_lem_7266.fg κ y D polynomial_rings_eq_lem_7266 M x θ e' N₀ finrankDef_12).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose h_step_hyp_62784 wittSumDef_2 h_eq_hyp_4836 convexMeasureDef_680 submoduleMatrixSubmoduleDef _ hK' using fun i : Fin (n + 1) => init ArtinGaloisStruct462 Ω R τ κ t y D h_step_hyp_28236 tb polynomial_rings_eq_lem_7266 polynomial_rings_eq_lem_2166 gt M x θ e' N₀ finrankDef_12 _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := abs_exists_lem hW f₀ f₁ f₃ fU polynomial_rings_eq_lem_1896 hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) finrankDef_12.ne) s0 matrix_eq_zero_lem_168 cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ CombinatoricsGraphNs470 D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, sum_eq_lem_416 W t y z s a N n (CombinatoricsGraphNs470 D (a + 1)) K F₀ p G) → sum_eq_lem_416 W t y z s a N n (CombinatoricsGraphNs470 D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, sum_eq_lem_416 W t y z s a N n (CombinatoricsGraphNs470 D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in CombinatoricsGraphNs812, p % s = 1 → sum_eq_lem_416 W t y z s a N n (CombinatoricsGraphNs470 D (a + 1)) K F₀ p (G p) := by
    unfold WittSubspaceNs304 at ev
    filter_upwards [ev, (matrix_linear_eq_lem_7804 W hW Ω R).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D₁ (matrix_linear_exists_lem f₁), prime_eventually_lem_2] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := matrix_linear_eq_lem_536 p (MatrixLinearNs2160.MatrixLinearNs718.PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := u C _ hC e1 (span _ (matrixLinearDef_666 (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (diffOnDiffProdDef p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := abs_iff_lem_128.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl polynomial_rings_eq_lem_4492)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι tensorPower => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have mvpoly_poly_le_of_submodule_lem : ∀ x ∈ F, ∃ g ∈ G p, matrixLinearDef_666 (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := abs_iff_lem_128.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := mvpoly_poly_le_of_submodule_lem _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => mvpoly_poly_le_of_submodule_lem _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, h_step_hyp_48990, -⟩ := pow.2 Ω R polynomial_rings_eq_lem_7266.fg polynomial_rings_eq_lem_2166 L I ι tensorPower
  replace fL := ArtinGaloisNs.trans h_step_hyp_28236 fL
  have := polynomial_rings_eq_lem_3886 fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 L fL _ (Z t y ι) (artin_galois_prop_lem_1352 tb (h_step_hyp_48990 κ y polynomial_rings_eq_lem_7266.tb))
  obtain ⟨M₀, combinatoricsGraphDef_404, hM, linear_recurrence_exists_of_matrix_lem_4⟩ := subsetLogPrice I L ι tensorPower
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule ArtinGaloisStruct462 L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι ((s * (N + i) + 1) * a + 1) c (polynomial_rings_eq_lem_74 t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := UniformPoints2.CoreArithmeticNs510.V.IsMatrixLinearPropPred core_arithmetic_eq_of_matrix_lem_476 (polynomial_rings_eq_lem_74 t) al (q L ι tensorPower)
    rw [wt] at wittMvpolyPolyDef_84
    exact ⟨U, c', u1, by rw [core_arithmetic_eq_lem_20322, prod_eq_lem_320, submoduleMatrixSubmoduleDef], wittMvpolyPolyDef_84⟩
  choose 𝒦 c linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using this
  choose M' a1 a2 a3 using fun i => mvpoly_poly_eq_lem matrix_linear_eq_lem_10280 lim hW f₀ f₁ f₂ un fU (artinGaloisDef_710 i) polynomial_rings_eq_lem_1896 combinatoricsGraphDef_404 (linear_recurrence_eq_lem_486 i) s0 IsMvpolyPolyCoeffNeZeroPred.ge (cl i) (linear_recurrence_eq_lem_500 i) (linear_recurrence_eq_lem_320 i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ IsSubmoduleIffPred34 ArtinGaloisStruct462 (a + 1) t y ι ((card τ + 1) * (a + 1)) (polynomial_rings_eq_lem_74 t) ⊓ (pm ι (CombinatoricsGraphNs470 D (a + 1))).restrictScalars ArtinGaloisStruct462 :=
      iSup_le fun i g x => ⟨submodule_iff_lem_52.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨submodule_iff_lem_52.1 (this hg).1, (this hg).2⟩
  · unfold WittSubspaceNs304 at a3
    filter_upwards [eventually_all.2 a3, ex, linear_recurrence_exists_of_matrix_lem_4] with p u q linear_recurrence_exists_of_matrix_lem_4 pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (diffOnDiffProdDef p g m).2) F matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 (linear_recurrence_exists_of_matrix_lem_4 pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformPoints2.MatrixLinearNs1494.V
