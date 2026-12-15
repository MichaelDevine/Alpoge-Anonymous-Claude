import Proofs.ArtinGalois.MatrixLinearNs800CardAbsLe
import Proofs.MatrixLinear.PolynomialRingsNs886CoeffTotDeg
import Proofs.ArtinGalois.MatrixLinearNs2064PolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs3646CoeffTotDeg

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs800.PolynomialRingsNs886
open ArtinGaloisNs3042 Submodule Set Filter UniformBounds UniformBounds.MatrixLinearNs2064 Pointwise
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs240 CombinatoricsGraphNs812 PolynomialRingsNs1156 matrixLinearDef_666 ArtinGaloisNs2824 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_536)
open MatrixLinearNs2160.MatrixLinearNs2412 (PolynomialRingsNs1660 CoreArithmeticNs2910 PolynomialRingsNs6 matrix_linear_eq_lem_7804 matrix_linear_eq_lem_8648)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs2844 (abs_iff_lem_128 matrix_linear_mem_lem_1366)
open MatrixLinearNs2160.MatrixLinearNs2412.MatrixLinearNs996 (submodule_prod_eventually_lem val_iff_lem_400 prod_eventually_of_submodule_lem matrix_linear_eventually_of_submodule_lem_2 prime_eventually_lem_2 submodule_val_prod_le_lem matrix_linear_mem_lem_1402)
open DynamicalSetting (ArtinGaloisStruct462)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def IsSumProdLePred2 (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [ArtinGaloisNs2824 (W Ω p) (W R p)], (PolynomialRingsNs1156 (W R p) →+ PolynomialRingsNs1156 (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] C j, MatrixLinearNs240 p (matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def ConvexMeasureGenNs (W : CoreArithmeticNs2910 ArtinGaloisStruct462) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  IsSumProdLePred2 W t y m fun p _ C j => ∀ g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U ^ j * IsPolynomialRingsExistsPred102 _ _ H, C g ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V
variable {W : CoreArithmeticNs2910 ArtinGaloisStruct462} {ι : I → R →ₐ[Ω] L} [IsScalarTower ArtinGaloisStruct462 Ω R] [IsScalarTower ArtinGaloisStruct462 Ω L] [PolynomialRingsNs1660 ArtinGaloisStruct462 Ω] [PolynomialRingsNs1660 ArtinGaloisStruct462 R] [PolynomialRingsNs1660 ArtinGaloisStruct462 L] {t : τ → Ω} {y : κ → R}
theorem tac_step_34 (lim : CombinatoricsGraphNs804) (hW : PolynomialRingsNs6 W) {D₀ D₁} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (integralDef_28 : v.Finite)
    (sum_exists_lem_330 : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, MatrixLinearRingNs4 ArtinGaloisStruct462 O → MatrixLinearNs2280 D₁ O m (span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span ArtinGaloisStruct462 v)
      (span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span ArtinGaloisStruct462 h) g) → g ∈ V) : ConvexMeasureGenNs W t y m (span Ω v) (span Ω h) V := by
  have artinGaloisDef_540 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := ArtinGaloisStruct462) artinGaloisDef_540).pow n
  obtain ⟨M, -, tac_step_4, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span integralDef_28)) ((f1 (Fintype.card τ)).mul (fg_span sum_exists_lem_330)) D₁ f₁
  have MatrixLinearNs2048 : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold ConvexMeasureGenNs IsSumProdLePred2
  unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 at tac_step_4
  filter_upwards [tac_step_4, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem f₀), prime_eventually_lem_2, ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span integralDef_28)).1,
    ((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span sum_exists_lem_330)).1, matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (Fintype.card τ * m), matrix_linear_eventually_of_submodule_lem_2 matrix_linear_eq_lem_7804 hW ArtinGaloisStruct462 artinGaloisDef_540 (Fintype.card τ),
    (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.1 _ integralDef_28, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).2.2.1 _ sum_exists_lem_330, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ integralDef_28, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ sum_exists_lem_330] with p tac_step_4 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 f2 hp mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := matrix_linear_eq_lem_536 p _ _ τ _ E hp f2
  have e1 : matrixLinearDef_666 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 _ ∘ t)) := by
    rw [image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (submodule_prod_eventually_lem _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds.CoreArithmeticNs3646.matrix_linear_mem_of_submodule_card_lem (k := PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) p C hC.lin (matrixLinearDef_666 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := tac_step_4 C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [mvpoly_poly_eq_lem_1986.1, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402.1, val_fld_2500.1, coeff_tot_deg_le_of_abs_lem, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', MatrixLinearNs2048 x' hx', e⟩
theorem matrix_linear_eventually_of_submodule_lem_4 (hW : PolynomialRingsNs6 W) (t : τ → Ω) {M B : Submodule ArtinGaloisStruct462 L} (𝒦 : Submodule ArtinGaloisStruct462 L) (combinatoricsGraphDef_404 : M.FG) (hB : B = span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ArtinGaloisStruct462 p) (W L p)] [ArtinGaloisNs2824 (W Ω p) (W L p)] j, p = m * j + 1 → IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) (M * B ^ (q * m)) ^ j * IsPolynomialRingsExistsPred102 _ _ 𝒦 =
      span (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) ∘ matrixLinearDef_666 _ ∘ t))) ^ (q * (p - 1)) * (IsPolynomialRingsExistsPred102 _ _ M ^ j * IsPolynomialRingsExistsPred102 _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have schemesCurvesDef_832 : B.FG := hB ▸ fg_span f
  filter_upwards [((matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.2 _ _ combinatoricsGraphDef_404 (schemesCurvesDef_832.pow (q * m))).1, artin_galois_eventually_of_submodule_lem hW schemesCurvesDef_832 (q * m), (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have matrix_linear_eq_lem_9940 : IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) B = span (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (insert 1 (range (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W L p)) ∘ matrixLinearDef_666 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (submodule_prod_eventually_lem _ _).symm)
  rw [e1, a.1, b, matrix_linear_eq_lem_9940]
  exact matrixLinearDef_1088 _ _ _ _ _ _
theorem mvpoly_poly_eq_lem (matrix_linear_eq_lem_10280 : IsSubmoduleCardProdMemPred) (lim : CombinatoricsGraphNs804) (hW : PolynomialRingsNs6 W) {D₀ D₁ D₂} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule ArtinGaloisStruct462 L} (fU : U.FG) (IsAbsSumIffPred2 : H.FG) (polynomial_rings_eq_lem_1896 : V.FG) (h_step_hyp_12732 : 𝒰.FG) (h_step_hyp_8558 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (h_step_hyp_42700 : span Ω (𝒰 : Set L) = pm ι U) (h_step_hyp_51388 : span Ω (𝒦 : Set L) = pm ι H) (cl : ConvexMeasureGenNs W t y m U H V) : ∃ M : Submodule ArtinGaloisStruct462 L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, MatrixLinearRingNs4 ArtinGaloisStruct462 O → MatrixLinearNs2280 D₂ O m (𝒰 * span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      IsSumProdLePred2 W t y m fun p _ C j => ∀ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (IsPolynomialRingsExistsPred102 _ _ U ^ j * IsPolynomialRingsExistsPred102 _ _ H) F → MatrixLinearNs1724 W ι p (matrix_linear_eq_lem_78 W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span ArtinGaloisStruct462 (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have schemesCurvesDef_832 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := matrix_linear_eventually_of_submodule_lem_4 hW t 𝒦 h_step_hyp_12732 hB m (Fintype.card τ)
  have cr := matrix_linear_le_lem_378 matrix_linear_eq_lem_10280 hW f₀ f₁ f₂
  obtain ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, mvpolyPolySumDef_62, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (h_step_hyp_12732.mul (schemesCurvesDef_832.pow (Fintype.card τ * m))) h_step_hyp_8558 D₂ f₂
  unfold ConvexMeasureGenNs IsSumProdLePred2 at cl
  unfold IsSumProdLePred2
  have h_eq_hyp_106 := mvpolyPolySumDef_62 Ω (pm ι V) (submodule_val_prod_le_lem Finset.univ fun i => polynomial_rings_eq_lem_1896.map (ι i).toLinearMap) (by
    unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170
    filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, ke, cl, artin_galois_eventually_of_submodule_lem_4 ι hW polynomial_rings_eq_lem_1896, artin_galois_eventually_of_submodule_lem_4 ι hW fU, artin_galois_eventually_of_submodule_lem_4 ι hW IsAbsSumIffPred2, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_12732, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558] with p o hm cr ke cl bV h_step_hyp_5776 complexAnalyticDef_48 bu artin_galois_eq_lem_2998 _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (matrix_linear_prop_of_matrix_lem ι' (matrixLinearDef_666 _ ∘ t) (M := IsPolynomialRingsExistsPred102 (W ArtinGaloisStruct462 p) (W L p) 𝒰)
      (Eq.trans bu (by rw [h_step_hyp_42700]; exact h_step_hyp_5776 ι' h)).le (Eq.trans artin_galois_eq_lem_2998 (by rw [h_step_hyp_51388]; exact complexAnalyticDef_48 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := abs_iff_lem_128.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, combinatoricsGraphDef_404, fun g hg => ⟨h_eq_hyp_106 hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 at polynomialRingsDef_390
  filter_upwards [artin_galois_eventually_lem_32 Ω R L hW, hom ι hW, cr, ke, artin_galois_eventually_of_submodule_lem_4 ι hW fU, artin_galois_eventually_of_submodule_lem_4 ι hW IsAbsSumIffPred2, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_12732, artin_galois_eventually_of_submodule_lem_2 Ω hW h_step_hyp_8558, polynomialRingsDef_390] with p o hm cr ke h_step_hyp_5776 complexAnalyticDef_48 bu artin_galois_eq_lem_2998 artinGaloisDef_1108 _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (abs_prod_exists_of_submodule_lem_2 h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (IsPolynomialRingsExistsPred102 _ _ 𝒰 ^ j * IsPolynomialRingsExistsPred102 _ _ 𝒦) on.2 (by rw [submodule_le_lem_154, bu, artin_galois_eq_lem_2998, h_step_hyp_42700, h_step_hyp_51388, h_step_hyp_5776 ι' h, complexAnalyticDef_48 ι' h, submodule_abs_prod_exists_lem_2])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), artinGaloisDef_1108 C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : PolynomialRingsNs6 W) {a : R} (h : a ≠ 0) : ∀ᶠ p in CombinatoricsGraphNs812, matrixLinearDef_666 (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := matrix_linear_mem_lem_1366 m m'
  rw [mul_inv_cancel₀ h, matrix_linear_mem_lem_1402] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem artin_galois_le_of_submodule_lem_4 (hW : PolynomialRingsNs6 W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)], IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (U ^ j * K) = IsPolynomialRingsExistsPred102 _ _ U ^ j * IsPolynomialRingsExistsPred102 _ _ K := by
  filter_upwards [prod_eventually_of_submodule_lem matrix_linear_eq_lem_7804 hW (Finset.range j) fun _ => f, ((matrix_linear_eq_lem_7804 W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem abs_exists_lem (polynomial_rings_prop_of_mvpoly_poly_lem_336 : IsFinrankSubmoduleAbsExistsPred2) (hW : PolynomialRingsNs6 W) {D₀ D₁} (f₀ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) t D₀) (f₁ : ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (polynomial_rings_eq_lem_1896 : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (artinGaloisDef_710 : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : Chain2 (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), ConvexMeasureGenNs W t y m U (U ^ (n - i) * K i) V) :
    IsSumProdLePred2 W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V, CoreArithmeticEvalNs p (matrixLinearDef_666 _ ∘ y) C (IsPolynomialRingsExistsPred102 _ _ U ^ j * IsPolynomialRingsExistsPred102 _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (matrixLinearDef_666 (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 polynomial_rings_eq_lem_1896
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η h_norm_le_hyp_56 h_norm_le_hyp_86 using fun i : Fin (n + 1) => absDef y r hρ (artinGaloisDef_710 i i.is_le).2 (n - i)
  have artinGaloisDef_670 := (finite_range y).insert 1
  unfold ConvexMeasureGenNs IsSumProdLePred2 at cl
  unfold IsSumProdLePred2
  filter_upwards [eventually_all.2 cl, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 Ω).1, (matrix_linear_eq_lem_7804 W hW ArtinGaloisStruct462 R).1, prime_eventually_lem_2, (matrix_linear_eq_lem_8648 W hW Ω R).2 τ t D₀ (matrix_linear_exists_lem f₀), (matrix_linear_eq_lem_8648 W hW R R).2 _ _ D₁ (matrix_linear_exists_lem f₁),
    (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => artin_galois_le_of_submodule_lem_4 hW fU (artinGaloisDef_710 i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (h_norm_le_hyp_86 i), nz hW r,
    artin_galois_le_of_submodule_lem_4 hW (fg_span (R := Ω) artinGaloisDef_670) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ artinGaloisDef_670, (matrix_linear_eq_lem_7804 W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 pp linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 submoduleDef_184 wittSumDef_2 h_step_hyp_62738 h_norm_hyp_54 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := matrix_linear_le_lem_2040
  obtain ⟨⟨_⟩, -⟩ := polynomial_rings_le_lem_1078
  obtain ⟨E₀, g₀, -⟩ := linear_recurrence_eq_lem_486
  obtain ⟨Δ, f, hΔ⟩ := linear_recurrence_eq_lem_500
  have := absDef_436 (W ArtinGaloisStruct462 p) (W Ω p) (W R p)
  have complexAnalyticDef_58 : matrixLinearDef_666 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) ∘ matrixLinearDef_666 (W Ω p) ∘ t) (matrixLinearDef_666 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(submodule_prod_eventually_lem _ _).symm, rfl]
  rw [complexAnalyticDef_58] at f hC
  have coreArithmeticDef_2818 : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) V = span _ (range (matrixLinearDef_666 (W R p) ∘ g)) :=
    (congrArg (IsPolynomialRingsExistsPred102 (W Ω p) (W R p)) hg.symm).trans (submoduleDef_184.1.trans (congrArg (span _) (range_comp _ _).symm))
  have coreArithmeticDef_2492 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → matrixLinearDef_666 _ a * matrixLinearDef_666 _ b ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, matrix_linear_mem_lem_1366 p q⟩
  have e : ∀ i : Fin (n + 1), IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U ^ (j + n - i) * IsPolynomialRingsExistsPred102 _ _ (K i) = IsPolynomialRingsExistsPred102 _ _ U ^ j * IsPolynomialRingsExistsPred102 _ _ (U ^ (n - i) * K i) := fun i => by
    rw [wittSumDef_2 i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have h_step_hyp_51214 : span (PolynomialRingsNs1156 (W Ω p)) {matrixLinearDef_666 (W R p) ρ} * span _ (insert 1 (range (matrixLinearDef_666 (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U := by
    have : IsPolynomialRingsExistsPred102 (W Ω p) (W R p) _ ≤ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_3516.1, image_singleton, image_insert_eq, matrix_linear_mem_lem_1402, ← range_comp, mul_comm] at this
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_336 p (PolynomialRingsNs1156 (W ArtinGaloisStruct462 p)) (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := core_arithmetic_le_lem_5742 (IsPolynomialRingsExistsPred102 _ _ U) (IsPolynomialRingsExistsPred102 _ _ V) (fun i => IsPolynomialRingsExistsPred102 _ _ (K i)) n (j + n) (by rw [coreArithmeticDef_2818]; exact fg_span (finite_range _))
    (by rw [coreArithmeticDef_2818]; exact ((finrank_range_le_card (matrixLinearDef_666 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v core_arithmetic_eq_lem_15176 η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := abs_iff_lem_128.1 core_arithmetic_eq_lem_15176
      obtain ⟨η, e1, e2, rfl⟩ := abs_iff_lem_128.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨coreArithmeticDef_2492 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨coreArithmeticDef_2492 (hΔ _ v v2).1 e2 (a2 a).1, coreArithmeticDef_2492 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j h_norm_hyp_54) (h_step_hyp_62738 i))
  exact ⟨i, F, lF, on, _, h0, complexAnalyticDef_2 C lin _ h_step_hyp_51214 hp pp.two_le (show _ ∈ IsPolynomialRingsExistsPred102 (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, h_norm_le_hyp_56 i, rfl⟩) on.1 c α⟩
end MatrixLinearNs800.PolynomialRingsNs886
