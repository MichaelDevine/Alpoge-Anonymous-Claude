import Proofs.ArtinGalois.MatrixLinearNs2802CoreArithmeticStruct168
import Proofs.CoreArithmetic.CoreArithmeticNs3696CoreArithmeticExists
import Proofs.MatrixLinear.MixedShimuraBoundsMatrixLinearExists
import Proofs.ArtinGalois.MixedShimuraBoundsFinrankSumLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2802
open PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.ArtinGaloisNs1916
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4 polynomial_rings_iff_lem_218 CoreArithmeticNs78)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 IsAbelianHeightsExistsPred94 ConvexMeasureNs1494 PolynomialRingsNs1702 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 WittSubspaceNs24 CoreArithmeticNs3204 ArtinGaloisNs1728 hasDerivDef_8 artin_galois_eq_lem_1958 artin_galois_iff_lem_850 matrix_linear_eq_lem_8806 log_height_le_lem_88 finrank_lt_lem_86 artin_galois_le_lem_1782 artin_galois_prop_lem_2656)
open ArtinGaloisNs298 (ArtinGaloisNs1916 CoreArithmeticNs1386 TensorLiouvilleUltraNs)
open ArtinGaloisNs298.P (complexAnalyticDef_2 artin_galois_le_lem_1020 artin_galois_eq_of_card_lem_6 artin_galois_eq_lem_8114 matrix_linear_eq_lem_14054)
open CoreArithmeticNs1418 (E Le matrix_linear_prop_of_surj_lem_4)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open PureShimuraBounds (PolynomialRingsNs410 PolynomialRingsNs712 IsCombinatoricsGraphLePred60)

theorem mvpoly_poly_iff_lem_96 {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : CoreArithmeticNs1386 R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), CoreArithmeticNs1386 (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (IsMvpolyPolyCoeffNeZeroPred y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← ArtinGaloisNs298.P.artin_galois_iff_of_mvpoly_poly_lem_18 a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, IsMvpolyPolyCoeffNeZeroPred, div_eq_inv_mul, mul_left_comm]

theorem artin_galois_eq_lem_5532 {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : AlgClosureLoc10} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem val_le_lem_22 {c R r : ℕ} (b : CoreArithmeticNs1418.ContainsSpecialLinear c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨matrix_linear_prop_of_surj_lem_4 b ?_, matrix_linear_prop_of_surj_lem_4 b ?_, matrix_linear_prop_of_surj_lem_4 b ?_, matrix_linear_prop_of_surj_lem_4 b ?_, matrix_linear_prop_of_surj_lem_4 b ?_, (Nat.factorial_le_pow c).trans (matrix_linear_prop_of_surj_lem_4 b ?_)⟩ <;>
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] CoreArithmeticNs1418.E in
theorem artin_galois_prop_lem_814 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (val_lt_lem_128 : IsFinrankExistsPred106) (l1 : IsFinrankIffPred4) (fl : PureShimuraBounds.K.IsPolyDiscrFinrankExistsPred2) (complexAnalyticDef_130 : IsCardExistsPred26) (go : OptimalSubvarieties.IsMatrixExistsPred246 8) (al : WittSubspaceNs918.IsMatrixLinearEqPred1630 8)
    (val_fld_6344 : WittSubspaceNs918.IsAbsMemPred60 8) (li : OptimalSubvarieties.MatrixLinearNs1842.IsNcardExistsPred50) (hb : ArtinGaloisNs298.IsMvpolyPolyFinrankLePred4) (sum_mem_of_ideal_lem_10 : ArtinGaloisNs298.IsWittSubspaceExistsPred94) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (matrixLinearDef_1292 : PolynomialRingsNs712 F) (nm : PureShimuraBounds.ExplicitInequalities F S)
    (mk : IsCoreArithmeticExistsPred296 F S) (polynomial_rings_le_lem_124 : IsValExistsPred28 F S) (core_arithmetic_eq_lem_18220 : IsWittSubspaceExistsPred30 F S) (coreArithmeticDef_1350 : IsWittSubspaceExistsPred94 F S) (combinatorics_graph_eq_lem_5898 : IsAbelianHeightsEqPred618 F S) (artin_galois_eq_lem_2710 : IsFinrankLePred74 F S) : IsMvpolyPolyExistsPred232 (IsCombinatoricsGraphLePred60 F) S := by
  intro g M lv i f R scheme_eq_lem_284 μ hμ 𝒢 pr α d H t p hp A1 A2 IsAbsExistsPred342
  have LinearRecurrenceNs110 := CoreArithmeticNs3696.norm_abs_le_lem_8 lv
  have core_arithmetic_le_lem_1406 : ArtinGaloisNs298.ConvexMeasureSitesNs 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := CoreArithmeticNs3696.core_arithmetic_prop_lem_3690 matrixLinearDef_1292 nm a y val_lt_lem_128 l1 fl go al lv f
  replace z' := z' R scheme_eq_lem_284
  have h_le_hyp_9428 := scheme_eq_lem_284.2.1.1
  have IsMatrixLinearExistsPred124 : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1.1.1
  have CombinatoricsGraphNs392 : PureShimuraBounds.ConvexMeasureSitesNs M R := ⟨lv.1, LinearRecurrenceNs110, IsMatrixLinearExistsPred124⟩
  have ArtinGaloisNs1838 : PureShimuraBounds.ConvexMeasureSitesNs 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) h_le_hyp_9428⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => core_arithmetic_le_lem_5572 matrixLinearDef_1292 h R
  have abs_lt_lem_418 : ∀ n, PureShimuraBounds.ContainsSpecialLinear (F^[n] R) := fun n => h_le_hyp_9428.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R scheme_eq_lem_284.2.1 CombinatoricsGraphNs392).r
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := val_le_lem_22 (abs_lt_lem_418 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := core_arithmetic_le_lem_354 matrixLinearDef_1292 (abs_lt_lem_418 1) le_rfl
  replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans E2
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500.trans E2
  replace linear_recurrence_eq_lem_320 := linear_recurrence_eq_lem_320.trans E2
  replace linear_recurrence_eq_lem_844 := linear_recurrence_eq_lem_844.trans E2
  replace linear_recurrence_eq_lem_372 := (linear_recurrence_eq_lem_372.trans E2).trans (up 2 5 (by norm_num))
  replace core_arithmetic_le_of_matrix_zmod_lem := (core_arithmetic_le_of_matrix_zmod_lem.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, h_step_hyp_60880, h_step_hyp_63054, -⟩ := complexAnalyticDef_130 _ (abs_lt_lem_418 2)
  have h_step_hyp_1982 : PureShimuraBounds.A 20 (F^[2] R) ≤ F^[5] R := (core_arithmetic_le_lem_4240 (show 20 ≤ 9 * 3 by norm_num) _).trans (artin_galois_le_lem_1066 matrixLinearDef_1292 3 _)
  obtain ⟨c1, IsSumEqPred54, sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10 g M lv i.r R scheme_eq_lem_284.1.1
  have h_eq_hyp_4894 := matrix_linear_lt_lem_134 scheme_eq_lem_284 (up 0 2 zero_le_two)
  have cut := ArtinGaloisNs298.P.artin_galois_prop_of_mvpoly_poly_lem_344 f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 LinearRecurrenceNs110).1
  have nb : NumberField (⊥ : AlgClosureLoc10) := NumberField.of_module_finite ℚ _
  have J : CoreArithmeticStruct168 i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (TensorLiouvilleUltraNs f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ 𝒢 α) := by
    refine ⟨abs_lt_lem_418 5, ⟨IsSumEqPred54.trans (core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 h_le_hyp_9428 le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 core_arithmetic_le_of_matrix_zmod_lem), Nat.factorial_pos _, fun j => (scheme_eq_lem_284.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ linear_recurrence_eq_lem_372⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => sum_mem_of_ideal_lem_10 A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      coreArithmeticDef_1350 _ R scheme_eq_lem_284.2.1, artin_galois_eq_lem_2710 _ R scheme_eq_lem_284.2.2.2.1, combinatorics_graph_eq_lem_5898 _ R scheme_eq_lem_284.2.1, polynomial_rings_le_lem_124 _ M R scheme_eq_lem_284.2.1 CombinatoricsGraphNs392, fun s u k N T WittSubspaceWeightNs10 v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) scheme_eq_lem_284.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (artin_galois_le_lem_1020 a.h0 h_step_hyp_60880).1
      have := artin_galois_prop_lem_2656 ⊥ fun j => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k₀ (m0 j)
      have m := artin_galois_le_lem_1782 ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : AlgClosureLoc10, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : PolynomialRingsNs410 (F^[2] R) x) => artin_galois_mem_lem_684 a.G _ fun σ s => h_step_hyp_63054 σ (s _ m) x u
      have abelianHeightsDef_260 := fun x (u : PolynomialRingsNs410 (F R) x) => artin_galois_le_lem_3056 u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, LinearRecurrenceNs110, hg.galois_mem_lem_4, w _ ?_, w _ (abelianHeightsDef_260 _ (nm.nm _ 3 R scheme_eq_lem_284.2.1 ArtinGaloisNs1838).ζ),
        w _ (abelianHeightsDef_260 _ (nm.nm _ M R scheme_eq_lem_284.2.1 CombinatoricsGraphNs392).ζ), w _ (abelianHeightsDef_260 _ (nm.nm _ 3 R scheme_eq_lem_284.2.2.2.1 ArtinGaloisNs1838).ζ),
        fun σ s => mk g M lv i f R scheme_eq_lem_284 σ fun x u => h_step_hyp_63054 σ (s _ m) x (abelianHeightsDef_260 x u)⟩
      have := matrix_linear_ne_zero_lem_228 (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show MatrixLinearNs2372.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = hasDerivDef_8 M by rw [hasDerivDef_8]; push_cast; rfl] at this
      exact artin_galois_le_lem_3056 this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left IsMatrixLinearExistsPred124 2)).trans linear_recurrence_eq_lem_486)
    · obtain ⟨k, n, x, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := h_step_hyp_60880
      exact ⟨k, n, x, mvpoly_poly_eq_lem_1986.trans h_step_hyp_1982, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.trans (Nat.cast_le.2 h_step_hyp_1982)⟩
    · obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((a.G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (h_step_hyp_63054 σ s _ z')).2 q q' c
      obtain ⟨prop_fld_68, prop_fld_1064⟩ := (core_arithmetic_eq_lem_9840 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((ArtinGaloisNs298.P.artin_galois_prop_of_mvpoly_poly_lem_344 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').submodule_mem_lem_6 subset_rfl)
      exact ⟨prop_fld_68.1 m, mvpolyPolyDef_950, fun k => n (prop_fld_1064 k)⟩
    · obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R scheme_eq_lem_284.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (matrix_linear_le_lem_2088 k v w).imp_right fun o => o.trans ((core_arithmetic_le_lem_354 (m := 0) matrixLinearDef_1292 h_le_hyp_9428 le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (core_arithmetic_eq_lem_18220 g M core_arithmetic_le_lem_1406 i f _ h_eq_hyp_4894).2 _ _ (by omega) linear_recurrence_eq_lem_500 cut s u k N T WittSubspaceWeightNs10 v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := mvpoly_poly_iff_lem_96 pr c e
      have matrix_linear_eq_lem_9940 : (TensorLiouvilleUltraNs (OptimalSubvarieties.absDef_574 g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ TensorLiouvilleUltraNs f.coreArithmeticDef_62.X f.coreArithmeticDef_62.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (IsMvpolyPolyCoeffNeZeroPred ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M core_arithmetic_le_lem_1406 _ _ _ _ h_eq_hyp_4894.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans linear_recurrence_eq_lem_844) 𝒢'
        (fun G o => ⟨ArtinGaloisNs298.P.artin_galois_prop_of_mvpoly_poly_lem_40 (g1 G o).1 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_320, (g1 G o).2⟩) k k₁ _ x.1 (matrix_linear_eq_lem_9940.ge u) z t v1 v2 v3 matrix_linear_le_lem_1238
        (matrix_linear_eq_lem_9940 ▸ val_fld_6344 g M lv _ _ _ LinearRecurrenceNs110 _ _ _ _ bs _ (cut.submodule_mem_lem_6 (Set.subset_univ _)) x u n) primeSpectrumIdealPrimeDef_4
      rw [artin_galois_eq_lem_5532] at this
      have := log_le_lem_464 k
      have := log_height_le_lem_88 α'
      have := log_height_le_lem_88 ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((core_arithmetic_le_lem_354 matrixLinearDef_1292 (abs_lt_lem_418 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have CoreArithmeticNs1878 : E 1 (F^[5] R) ≤ F^[6] R := core_arithmetic_le_lem_354 matrixLinearDef_1292 (abs_lt_lem_418 5) le_rfl
  have IsValProdExistsPred : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ IsCombinatoricsGraphLePred60 F R := fun k o => (core_arithmetic_le_lem_354 matrixLinearDef_1292 (CoreArithmeticNs1418.ContainsSpecialLinear.E (abs_lt_lem_418 5) 1) CoreArithmeticNs1878 o).trans (up 7 99 (by norm_num))
  refine (matrix_linear_prop_of_matrix_lem a J hp A1 A2 IsAbsExistsPred342).imp (fun ⟨k, n, x, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨k, n, x, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.trans (pow_le_pow_right₀ ?_ (IsValProdExistsPred 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ => ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, OptimalSubvarieties.convex_measure_eventually_lem_94 polynomial_rings_le_lem_1608 (IsValProdExistsPred 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ => ⟨U, Y, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756.trans (Nat.cast_le.2 (CoreArithmeticNs1878.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(artin_galois_le_lem_1020 a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end MixedShimuraBounds.MatrixLinearNs2802
