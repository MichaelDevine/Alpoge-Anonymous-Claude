import Proofs.MatrixLinear.VMatrixLinearLe
import Proofs.MatrixLinear.PolynomialRingsNs886SumProdLe
import Proofs.CoreArithmetic.CoreArithmeticNs3646PolynomialRingsMvpoly

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs1494.V
open ArtinGaloisNs3042 Submodule Set Filter UniformBounds UniformBounds.MatrixLinearNs2064
open Fintype (card)
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_536)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (abs_iff_lem_128 matrix_linear_mem_lem_1366 abs_prod_exists_lem)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (submodule_prod_eventually_lem prod_eventually_of_submodule_lem matrix_linear_eventually_of_submodule_lem_2 prime_eventually_lem_2 submodule_val_prod_le_lem matrix_linear_mem_lem_1402)
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs800.PolynomialRingsNs886 (nz artin_galois_le_of_submodule_lem_4 submoduleDef_244)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def WittSubspaceNs304 (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [ArtinGaloisNs2824 (W Ω p) (W R p)], (PolynomialRingsNs1156 (W R p) →+ PolynomialRingsNs1156 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] C j, MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def ConvexMeasureGenNs (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  WittSubspaceNs304 W t y s r fun p _ C j => ∀ g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ H, C g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V
variable {W : CoreArithmeticNs2910 ArtinGaloisStruct462} {ι : I → R →ₐ[Ω] L} [IsScalarTower ArtinGaloisStruct462 Ω R] [IsScalarTower ArtinGaloisStruct462 Ω L] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 R] [PolynomialRingsNs1660 ArtinGaloisStruct462 L] {t : τ → Ω} {y : κ → R}
theorem tac_step_34 (lim : CombinatoricsGraphNs804) (hW : PolynomialRingsNs6 W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, MatrixLinearRingNs4 Ω O → ∀ m g γ, ArtinGaloisNs1958 D₁ O m g γ ↔ ArtinGaloisNs1958 D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (IsAbsSumIffPred2 : H.FG) (h_eq_hyp_106 : U ≤ CombinatoricsGraphNs470 D s)
    (coreArithmeticDef_2504 : H ≤ CombinatoricsGraphNs470 D ((r + 1) * a + 1)) : ConvexMeasureGenNs W t y s r a U H (CombinatoricsGraphNs470 D (a + 1)) := by
  obtain ⟨v, integralDef_28, rfl⟩ := fg_def.1 fU
  obtain ⟨h, sum_exists_lem_330, rfl⟩ := fg_def.1 IsAbsSumIffPred2
  have artinGaloisDef_540 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := ArtinGaloisStruct462) artinGaloisDef_540).pow n
  have f2 := (fg_span (R := ArtinGaloisStruct462) integralDef_28).pow a
  obtain ⟨M, -, tac_step_4, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span sum_exists_lem_330)) D₁ f₁
  have MatrixLinearNs2048 : ∀ g ∈ M, g ∈ CombinatoricsGraphNs470 D (a + 1) := fun g hg => submodule_iff_lem_122.2 fun O o => (rel O o _ _ _).1 (by
    have o' : MatrixLinearRingNs4 ArtinGaloisStruct462 O := o.ideal_prime_eq_zero_lem
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨matrix_linear_mem_lem_514 t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (submodule_iff_lem_122.1 (h_eq_hyp_106 (subset_span hx)) O o),
        submoduleDef_244 t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (submodule_iff_lem_122.1 (coreArithmeticDef_2504 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold ConvexMeasureGenNs WittSubspaceNs304
  unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 at tac_step_4
  filter_upwards [tac_step_4, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem f₀), prime_eventually_lem_2, ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span sum_exists_lem_330)).1, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (card τ * s), matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (card τ * (r + 1)),
    matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 integralDef_28 a, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.1 _ sum_exists_lem_330, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ integralDef_28, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ sum_exists_lem_330] with p tac_step_4 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 f2 hp mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := matrix_linear_eq_lem_536 p _ _ τ _ E hp f2
  have e1 : matrixLinearDef_666 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 _ ∘ t)) := by
    rw [image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (submodule_prod_eventually_lem _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds.CoreArithmeticNs3646.matrix_linear_mem_of_submodule_card_lem (k := PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) p C hC.lin (matrixLinearDef_666 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := tac_step_4 C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [mvpoly_poly_eq_lem_1986.1, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500.1, matrix_linear_le_lem_506, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', MatrixLinearNs2048 x' hx', e⟩
theorem matrix_linear_eventually_of_submodule_lem_4 (hW : PolynomialRingsNs6 W) (t : τ → Ω) {M 𝒦 B : Submodule ArtinGaloisStruct462 L} (combinatoricsGraphDef_404 : M.FG) (h_step_hyp_8558 : 𝒦.FG) (hB : B = span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)] [ArtinGaloisNs2824 (W Ω p) (W L p)] j, p = s * j + (r + 1) → IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) (M ^ a * B ^ (q * s)) ^ j * IsPolynomialRingsExistsPred102 _ _ (𝒦 * B ^ (q * r)) =
      span (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) ∘ matrixLinearDef_666 _ ∘ t))) ^ (q * (p - 1)) * (IsPolynomialRingsExistsPred102 _ _ M ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have schemesCurvesDef_832 : B.FG := hB ▸ fg_span f
  filter_upwards [((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.2 _ _ (combinatoricsGraphDef_404.pow a) (schemesCurvesDef_832.pow (q * s))).1, ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.2 _ _ h_step_hyp_8558 (schemesCurvesDef_832.pow (q * r))).1, artin_galois_eventually_of_submodule_lem hW combinatoricsGraphDef_404 a, artin_galois_eventually_of_submodule_lem hW schemesCurvesDef_832 (q * s),
    artin_galois_eventually_of_submodule_lem hW schemesCurvesDef_832 (q * r), (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.1 _ f] with p a1 a2 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have matrix_linear_eq_lem_9940 : IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) B = span (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) ∘ matrixLinearDef_666 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (submodule_prod_eventually_lem _ _).symm)
  rw [e1, a1.1, a2.1, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, matrix_linear_eq_lem_9940]
  exact matrixLinearDef_1088 _ _ _ _ _ _ _ _
theorem mvpoly_poly_eq_lem (matrix_linear_eq_lem_10280 : IsSubmoduleCardProdMemPred) (lim : CombinatoricsGraphNs804) (hW : PolynomialRingsNs6 W) {D₀ D₁ D₂} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D₂) (un : ∀ D, ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule ArtinGaloisStruct462 L} (fU : U.FG) (artinGaloisDef_710 : K.FG) (polynomial_rings_eq_lem_1896 : V.FG)
    (combinatoricsGraphDef_404 : M.FG) (h_step_hyp_8558 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : ConvexMeasureGenNs W t y s r a U K V) (h_step_hyp_51388 : span Ω (𝒦 : Set L) = pm ι K)
    (h_mem_hyp_2210 : ∀ g ∈ 𝒦, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule ArtinGaloisStruct462 L, M'.FG ∧
      (∀ g ∈ M', CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ WittSubspaceNs304 W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (span _ (matrixLinearDef_666 (W R p) '' G) ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ K) F → MatrixLinearNs1724 W ι p G M → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have schemesCurvesDef_832 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := matrix_linear_eventually_of_submodule_lem_4 hW t combinatoricsGraphDef_404 h_step_hyp_8558 hB s (card τ) r a
  have cr := matrix_linear_le_lem_378 matrix_linear_eq_lem_10280 hW f₀ f₁ f₂
  obtain ⟨M', h_eq_hyp_4888, h_step_hyp_38528, mvpolyPolySumDef_62, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((combinatoricsGraphDef_404.pow a).mul (schemesCurvesDef_832.pow (card τ * s))) (h_step_hyp_8558.mul (schemesCurvesDef_832.pow (card τ * r))) D₂ f₂
  unfold ConvexMeasureGenNs WittSubspaceNs304 at cl
  unfold WittSubspaceNs304
  have h_eq_hyp_106 := mvpolyPolySumDef_62 Ω (pm ι V) (submodule_val_prod_le_lem Finset.univ fun i => polynomial_rings_eq_lem_1896.map (ι i).toLinearMap) (by
    unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170
    filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, ke, cl, artin_galois_eventually_of_submodule_lem_4 ι hW polynomial_rings_eq_lem_1896, artin_galois_eventually_of_submodule_lem_4 ι hW fU, artin_galois_eventually_of_submodule_lem_4 ι hW artinGaloisDef_710, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558] with p o hm cr ke cl bV h_step_hyp_5776 wittSumDef_2 artin_galois_eq_lem_2998 _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (matrix_linear_prop_of_matrix_lem ι' (matrixLinearDef_666 _ ∘ t) (M := IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := abs_iff_lem_128.1 x
        exact abs_iff_lem_128.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (h_step_hyp_5776 ι' h).le) (Eq.trans artin_galois_eq_lem_2998 (by rw [h_step_hyp_51388]; exact wittSumDef_2 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := abs_iff_lem_128.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', h_eq_hyp_4888, fun g hg => ⟨fun D mvpolyPolyDerivDef_68 O IsConvexMeasureLePred102 => ?_, h_eq_hyp_106 hg⟩, ?_⟩
  · rw [un D mvpolyPolyDerivDef_68]
    refine matrix_linear_eq_of_mvpoly_poly_lem_274 IsConvexMeasureLePred102.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O IsConvexMeasureLePred102) (fun g x => h_mem_hyp_2210 g x D₂ f₂ O IsConvexMeasureLePred102) fun β matrix_linear_eq_lem_4104 h => val O IsConvexMeasureLePred102 a β matrix_linear_eq_lem_4104 h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 at h_step_hyp_38528
    filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, ke, artin_galois_eventually_of_submodule_lem_4 ι hW artinGaloisDef_710, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558, h_step_hyp_38528] with p o hm cr ke wittSumDef_2 artin_galois_eq_lem_2998 artinGaloisDef_1108 _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (abs_prod_exists_of_submodule_lem_2 h h' lF)
    have h_le_hyp_10430 := abs_prod_exists_lem_2 ι' (matrixLinearDef_666 (W R p)) (fun g => matrixLinearDef_666 (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (abs_prod_exists_lem _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (PolynomialRingsNs1156 (W Ω p)) (matrixLinearDef_666 (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on h_le_hyp_10430
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) M, span (PolynomialRingsNs1156 (W Ω p)) (M₀ : Set (PolynomialRingsNs1156 (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ IsPolynomialRingsExistsPred102 _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) h_le_hyp_10430.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ 𝒦) on.2 (by rw [submodule_le_lem_154, e₀, artin_galois_eq_lem_2998, h_step_hyp_51388, wittSumDef_2 ι' h, submodule_abs_prod_exists_lem_2])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), artinGaloisDef_1108 C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem abs_exists_lem (hW : PolynomialRingsNs6 W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (polynomial_rings_eq_lem_1896 : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (artinGaloisDef_710 : ∀ i ≤ n, K i ≠ ⊥) (ch : Chain2 (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (matrix_eq_zero_lem_168 : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), ConvexMeasureGenNs W t y s (s * (N + i)) a U (K i) V) : WittSubspaceNs304 W t y s 0 fun p _ C _ => ∀ G ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U,
      IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V,
        CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (G ^ (a * j) * IsPolynomialRingsExistsPred102 _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (matrixLinearDef_666 (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 polynomial_rings_eq_lem_1896
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_norm_le_hyp_56 h_norm_le_hyp_86 using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (artinGaloisDef_710 i i.is_le)
  have artinGaloisDef_670 := (finite_range z).insert 1
  unfold ConvexMeasureGenNs WittSubspaceNs304 at cl
  unfold WittSubspaceNs304
  filter_upwards [eventually_all.2 cl, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, prime_eventually_lem_2, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem f₀), (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D₁ (matrix_linear_exists_lem f₁),
    (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D₃ (matrix_linear_exists_lem f₃), (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_range g), prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (h_norm_le_hyp_86 i), nz hW r,
    artin_galois_le_of_submodule_lem_4 hW (fg_span (R := Ω) artinGaloisDef_670) (fg_span_singleton ρ) J, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ artinGaloisDef_670, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : CombinatoricsGraphNs812 ≤ atTop)] with p c1 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 pp linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 submoduleDef_184 h_step_hyp_5776 h_step_hyp_62738 h_norm_hyp_54 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 matrixLinearDef_900 _ C j hC hp G prop_fld_1360 h_step_hyp_51214
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E₀, g₀, -⟩ := linear_recurrence_eq_lem_486
  obtain ⟨Δ, f, hΔ⟩ := linear_recurrence_eq_lem_500
  obtain ⟨h_step_hyp_23270, g₃, -⟩ := linear_recurrence_eq_lem_320
  obtain ⟨C₃, h_lt_hyp_1176⟩ := matrix_linear_eq_lem_536 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) _ _ _ h_step_hyp_23270 pp g₃
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W R p)
  have complexAnalyticDef_58 : ∀ y : κ → R, matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 (W Ω p) ∘ t) (matrixLinearDef_666 (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(submodule_prod_eventually_lem _ _).symm, rfl]
  rw [complexAnalyticDef_58] at f hC h_lt_hyp_1176
  have coreArithmeticDef_2818 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V = span _ (range (matrixLinearDef_666 (W R p) ∘ g)) :=
    (congrArg (IsPolynomialRingsExistsPred102 (W Ω p) (W R p)) hg.symm).trans (submoduleDef_184.1.trans (congrArg (span _) (range_comp _ _).symm))
  have coreArithmeticDef_2492 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → matrixLinearDef_666 _ a * matrixLinearDef_666 _ b ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, matrix_linear_mem_lem_1366 p q⟩
  have h_eq_hyp_4538 := h_step_hyp_5776
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at h_eq_hyp_4538
  rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_3516.1, image_singleton, image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp] at h_step_hyp_51214
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans matrixLinearDef_900).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := MatrixLinearNs800.CoreArithmeticNs3646.polynomial_rings_prop_of_mvpoly_poly_lem_336 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := core_arithmetic_le_lem_5742 (G ^ a) (IsPolynomialRingsExistsPred102 _ _ V) (fun i => IsPolynomialRingsExistsPred102 _ _ (K i)) n (j + n) (by rw [coreArithmeticDef_2818]; exact fg_span (finite_range _))
    (by rw [coreArithmeticDef_2818]; exact ((finrank_range_le_card (matrixLinearDef_666 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v core_arithmetic_eq_lem_15176 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := abs_iff_lem_128.1 (h_eq_hyp_4538.ge (pow_le_pow_left' prop_fld_1360 a core_arithmetic_eq_lem_15176))
      obtain ⟨η, e1, e2, rfl⟩ := abs_iff_lem_128.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨coreArithmeticDef_2492 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨coreArithmeticDef_2492 (hΔ _ v v2).1 e2 (a2 a).1, coreArithmeticDef_2492 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' prop_fld_1360 _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := prod_exists_of_sum_lem C lin h_lt_hyp_1176.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) h_norm_hyp_54) (h_step_hyp_62738 ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, complexAnalyticDef_2 C lin _ h_step_hyp_51214 (matrix_linear_le_lem_1324 (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans matrixLinearDef_900) matrix_eq_zero_lem_168) (show _ ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (K i) from subset_span ⟨_, h_norm_le_hyp_56 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end UniformPoints2.MatrixLinearNs1494.V
