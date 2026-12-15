import Proofs.AbelianHeights.MatrixLinearNs1842AbelianHeightsExists
import Proofs.ArtinGalois.ArtinGaloisNs88ArtinGalois14
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex MatrixLinearNs2372 NumberField
open ArtinGaloisNs298 (ConvexMeasureSitesNs CombinatoricsGraphNs938 ArtinGaloisNs1154 IsWittSubspaceEqPred1076 ArtinGaloisNs1916 CoreArithmeticNs1386 TensorLiouvilleUltraNs IsWittSubspaceEqPred1548)
open ArtinGaloisNs298.P (complexAnalyticDef_2 PolynomialRingsNs64 CoreArithmeticNs2000 artin_galois_le_lem_1020 artin_galois_eq_of_card_lem_6 artin_galois_eq_lem_8114 matrix_linear_exists_of_poly_lem artin_galois_prop_of_mvpoly_poly_lem_344 artin_galois_prop_of_mvpoly_poly_lem_40 mvpoly_poly_iff_lem_150)
open CoreArithmeticNs1418 (E ContainsSpecialLinear Le matrix_linear_eq_lem_192 matrix_linear_prop_of_surj_lem_4 core_arithmetic_le_lem_4468 up abs_le_lem_1444)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsNcardExistsPred50 : Prop := IsWittSubspaceEqPred1076 6 fun g r M 𝔲 D R => ∀ p ∈ absDef_574 g r, ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, MatrixLinearNs1586 M 𝔲 T ∧
  ∀ (k : AlgClosureLoc10) [NumberField k], MatrixLinearNs1842.hasDerivDef_8 M ∈ k → (∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k) →
    (∀ i, IsAlgebraic ℚ (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)) ∧ (CoreArithmeticNs3204 k (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T))).ncard ≤ E 9 R
def IsSubmoduleAbsLePred2 : Prop := ∀ g r (𝔲 : Sub r) R, MatrixLinearNs1724 𝔲 R → ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → MatrixLinearNs466 𝔩 N →
  MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ 𝔩) (N + R)

lemma submodule_le_lem_28 {g r M R R' : ℕ} {𝔲 : Sub r} {D : TensorLiouvilleNs16 g r M 𝔲} (h : ArtinGaloisNs1154 D R) (l : R ≤ R') : ArtinGaloisNs1154 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
lemma artin_galois_le_lem_250 {R c : ℕ} (h_le_hyp_9428 : ContainsSpecialLinear R) (h : c ≤ E 130 R) : 2 * (c + 1) ≤ E 131 R ∧ E 130 R ≤ E 30 (E 131 R) ∧
    E 170 (E 1 (E 30 (E 131 R))) + R ≤ E 350 R ∧ E 1 (E 1 (E 30 (E 131 R))) ≤ E 350 R := by
  simp only [abs_le_lem_1444, Nat.reduceAdd]
  exact ⟨matrix_linear_eq_lem_192 h_le_hyp_9428 (Le.mul Le.abelian_heights_le_lem_14 (Le.add (Le.coreArithmeticDef_56 h) Le.abelian_heights_le_lem_14)), up le_rfl,
    up (matrix_linear_eq_lem_192 h_le_hyp_9428 (Le.add (Le.coreArithmeticDef_56 le_rfl) (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_4468 _ _)))), up le_rfl⟩
lemma artin_galois_le_lem_526 {U c M μ n B : ℕ} (h_step_hyp_5776 : ContainsSpecialLinear U) (h1 : c ≤ U) (h2 : M ≤ U) (h3 : μ ≤ U) (h4 : n ≤ U)
    (hB : B = 2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U)) : B ^ 2 ≤ E 1 U ∧ 8 * M ^ 2 ≤ E 1 U ∧ 2 * c + 2 + 1 ≤ E 1 U ∧
      μ + n * n ≤ E 1 U ∧ U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ E 1 U := by
  subst hB
  have h5 := le_refl U
  refine ⟨matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_, matrix_linear_prop_of_surj_lem_4 h_step_hyp_5776 ?_⟩ <;>
  repeat' first | exact Le.coreArithmeticDef_56 (by assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow

set_option maxHeartbeats 600000 in
attribute [local irreducible] CoreArithmeticNs1418.E in
theorem artin_galois_prop_lem_3052 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (gc : IsComplexAnalyticExistsPred40) (wt : CoreArithmeticNs3752) (h0 : CardStruct) (go : IsMatrixExistsPred246 8) (al : IsMvpolyPolyFinrankLePred10 8) (val_fld_6344 : IsMatrixExistsPred72 8)
    (li : IsNcardExistsPred50) (matrix_linear_prop_lem_1622 : IsSubmoduleAbsLePred2) : IsWittSubspaceEqPred1548 := by
  classical
  intro core_arithmetic_eq_lem_18220 hb sum_mem_of_ideal_lem_10 g M lv r 𝔲 D R scheme_eq_lem_284 μ hμ 𝒢 pr a d H t p hp A1 A2 IsAbsExistsPred342
  have M0 := lv.1
  have core_arithmetic_le_lem_1406 : ConvexMeasureSitesNs 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  have IsMatrixLinearExistsPred124 : M ≤ R := (core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1.1
  have h_le_hyp_9428 : ContainsSpecialLinear R := lv.absProdDef_2.mono IsMatrixLinearExistsPred124
  have A := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3544 G.f.val_fld_3218
  have hu : PolynomialRingsNs2078 𝔲 := D.symm
  have cut := artin_galois_prop_of_mvpoly_poly_lem_344 (absDef_574 g r) D.θ pr (core_arithmetic_le_lem_4468 131 R) (a := a) (K := ⊤) fun _ => trivial
  have hV' : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) := cut.submodule_mem_lem_6 (Set.subset_univ _)
  let a' : Option (Fin μ) → ℂ := fun o => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) a
  have h_step_hyp_478 : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → σ (ex (1 / (2 * M ^ 2))) = ex (1 / (2 * M ^ 2)) := fun σ h => by
    rw [matrix_linear_ne_zero_lem_36 M0, map_zpow₀]; exact congrArg (· ^ (4 : ℤ)) (h none)
  have cf : ∀ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) → ∀ q q', F.ArtinGaloisNs4 (absDef_574 g r) D.θ σ q q' → q ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a →
      ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) q → q' ∈ TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a ∧ D.matrixLinearDef_510 (D.coreArithmeticDef_62 q') = D.matrixLinearDef_510 (D.coreArithmeticDef_62 q) ∧
        ¬ D.CoreArithmeticNs78 (TensorLiouvilleUltraNs (absDef_574 g r) D.θ 𝒢 a) q' := fun σ s q q' c m n => by
    obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((G.f.val_fld_6206 _ _ _ D.θ D.𝒯 _ _ _ _ D.model (al g M lv r 𝔲 D).1).2.2 σ (h_step_hyp_478 σ s)).2 q q' c
    obtain ⟨prop_fld_68, prop_fld_1064⟩ := (core_arithmetic_eq_lem_9840 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
      ((artin_galois_prop_of_mvpoly_poly_lem_344 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun i => s (some i)).submodule_mem_lem_6 subset_rfl)
    exact ⟨prop_fld_68.1 m, mvpolyPolyDef_950, fun k => n (prop_fld_1064 k)⟩
  obtain ⟨c, IsSumEqPred54, sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10 g M lv r R scheme_eq_lem_284.1
  obtain ⟨linear_recurrence_eq_lem_96, f1, f2, linear_recurrence_eq_lem_228⟩ := artin_galois_le_lem_250 h_le_hyp_9428 IsSumEqPred54
  have core_arithmetic_eq_lem_18220 := core_arithmetic_eq_lem_18220 g M core_arithmetic_le_lem_1406 r 𝔲 D _ (submodule_le_lem_28 scheme_eq_lem_284 (core_arithmetic_le_lem_4468 131 R)) g r (2 * (c + 1)) _ le_rfl le_rfl (by omega) linear_recurrence_eq_lem_96 cut
  have hb := hb g M core_arithmetic_le_lem_1406 r 𝔲 D _ (submodule_le_lem_28 scheme_eq_lem_284 (core_arithmetic_le_lem_4468 131 R)) μ (hμ.trans (core_arithmetic_le_lem_4468 131 R)) 𝒢
    fun F h => ⟨artin_galois_prop_of_mvpoly_poly_lem_40 (pr F h).1 (core_arithmetic_le_lem_4468 131 R) (core_arithmetic_le_lem_4468 131 R), (pr F h).2⟩
  have pm : p ∈ absDef_574 g r := hp.1
  obtain ⟨T, CombinatoricsGraphNs618, nm, hn⟩ := li g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R scheme_eq_lem_284 p pm
  have wittSubspaceDef_592 : E 9 R ≤ E 30 (E 131 R) := (up le_rfl).trans f1
  have MatrixLinearNs646 := (core_arithmetic_le_lem_4468 130 R).trans f1
  have h_le_hyp_6934 := IsSumEqPred54.trans f1
  clear linear_recurrence_eq_lem_96 f1 IsSumEqPred54 cut
  generalize E 30 (E 131 R) = U at *
  have h_step_hyp_5776 := h_le_hyp_9428.mono MatrixLinearNs646
  obtain ⟨q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := artin_galois_le_lem_526 h_step_hyp_5776 h_le_hyp_6934 (IsMatrixLinearExistsPred124.trans MatrixLinearNs646) (hμ.trans MatrixLinearNs646) (scheme_eq_lem_284.2.1.trans MatrixLinearNs646) rfl
  have SubmoduleMatrixStruct := MatrixLinearNs646.trans (core_arithmetic_le_lem_4468 1 U)
  have bQ := h_step_hyp_5776.E 1
  generalize E 1 U = Q at *
  obtain ⟨B, SchemesCurvesNs650, hB, q0, core_arithmetic_exists_lem_1208⟩ : ∃ B : ℝ, 2 ≤ B ∧ 2 * |(U : ℝ)| * (U ^ 3 * (1 + 4 * |(U : ℝ)|) + U) ≤ B ∧ (B * 2 ^ 0) ^ 2 ≤ Q ∧
      U + 2 * U * (5 + ((U ^ 3 + U) * ((2 * B) ^ 2) ^ c + 1)) + 2 ≤ Q :=
    ⟨2 + 2 * U * (U ^ 3 * (1 + 4 * U) + U), le_add_of_nonneg_right (by positivity), by rw [Nat.abs_cast]; linarith,
      by rw [pow_zero, mul_one]; exact_mod_cast q0, by exact_mod_cast core_arithmetic_exists_lem_1208⟩
  have h_step_hyp_23706 : ∀ i : ℕ, 2 ≤ B * 2 ^ i ∧ 2 ≤ (B * 2 ^ i) ^ 2 := fun i => by
    have : B ≤ B * 2 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
    exact ⟨by linarith, by nlinarith⟩
  have h_eq_hyp_5966 := sum_mem_of_ideal_lem_10 _ (h_step_hyp_23706 0).2 Q SubmoduleMatrixStruct q0
  refine or_iff_not_imp_right.2 fun h_step_hyp_16910 => ?_
  have hT := CombinatoricsGraphNs618.1
  have mvpolyPolyIdealDef_116 : ConvexMeasureNs1122 (D.θ p) (D.θ T) := (D.sep p pm T hT).2 (artin_galois_mem_lem_1248 _ CombinatoricsGraphNs618)
  obtain ⟨IsPolynomialRingsEqPred1002, -, artinGaloisDef_534⟩ := cf (RingEquiv.refl ℂ) (fun _ => rfl) p T ⟨pm, hT, mvpolyPolyIdealDef_116⟩ hp IsAbsExistsPred342
  obtain ⟨dg, -, -⟩ := artin_galois_le_lem_1020 h0 A2
  obtain ⟨-, Ha, H0⟩ := artin_galois_le_lem_1020 h0 A1
  rw [← artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116] at dg ⊢
  have separable_eq_lem_16 := matrix_linear_exists_of_poly_lem h0 (n := 8 * M ^ 2) (by positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = MatrixLinearNs1842.hasDerivDef_8 M by rw [MatrixLinearNs1842.hasDerivDef_8]; push_cast; rfl] at separable_eq_lem_16
  have h_step_hyp_28904 : ∀ o, complexAnalyticDef_2 (a' o) ≤ H := by
    rintro (_ | i)
    exacts [separable_eq_lem_16.2.trans_le H0, Ha i]
  let ξ := Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred (D.θ T))
  let η := IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T)
  have nb : NumberField (⊥ : AlgClosureLoc10) := NumberField.of_module_finite ℚ _
  obtain ⟨k, _, hk, IsHasSumEqPred⟩ : ∃ (k : AlgClosureLoc10) (_ : NumberField k), k = ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ξ) ∧
      Module.finrank ℚ k ≤ Q * d := by
    obtain ⟨k₀, _, d0, m0⟩ := separable_eq_lem_16.1.elim dg
    have h_step_hyp_62758 : ∀ i, ξ i ∈ k₀ := by
      rintro ((_ | i) | i)
      exacts [m0 (.inl ()), m0 (.inr (.inl i)), m0 (.inr (.inr i))]
    exact ⟨_, artin_galois_prop_lem_2656 ⊥ fun i => MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_exists_lem_354 k₀ (h_step_hyp_62758 i), rfl, (IntermediateField.finrank_le_of_le_right (sup_le bot_le
      (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_hyp_62758)))).trans (d0.trans (Nat.mul_le_mul_right d witt_subspace_eq_lem_336))⟩
  have polynomial_rings_eventually_lem_36 : ∀ (O : ValuationSubring ℂ) σ, O.valuation ((1 : ℕ) : ℂ) = 1 → ArtinGaloisNs1728 O σ → ∀ a ∈ (⊥ : AlgClosureLoc10), σ a = a :=
    fun O σ _ _ x hx => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      simp
  have mk : ∀ i, ξ i ∈ k := fun i => hk ▸ artin_galois_le_lem_1782 ⊥ ξ i
  have abs_mem_lem_412 : MatrixLinearNs1842.hasDerivDef_8 M ∈ k := mk (.inl none)
  obtain ⟨h_eq_hyp_9032, core_arithmetic_eq_lem_13336⟩ := hn k abs_mem_lem_412 fun i => mk (.inr i)
  replace core_arithmetic_eq_lem_13336 := core_arithmetic_eq_lem_13336.trans wittSubspaceDef_592
  obtain ⟨k₁, _, h_step_hyp_62300, h_mem_hyp_1502, h_step_hyp_6176⟩ : ∃ (k₁ : AlgClosureLoc10) (_ : NumberField k₁), k ≤ k₁ ∧ (∀ i, η i ∈ k₁) ∧
      Module.finrank ℚ k₁ ≤ U * Module.finrank ℚ k := ⟨_, artin_galois_prop_lem_2656 k h_eq_hyp_9032, le_sup_left, artin_galois_le_lem_1782 k η, mvpoly_poly_tot_deg_iff_lem_8 A k h_eq_hyp_9032 core_arithmetic_eq_lem_13336⟩
  obtain ⟨y, matrix_linear_nonempty_lem_12⟩ : ∃ y, PolynomialRingsNs1702 M T k₁ y := ⟨fun i => ⟨η i, h_mem_hyp_1502 i⟩, hT, h_step_hyp_62300 abs_mem_lem_412, fun _ => rfl⟩
  have h_step_hyp_16592 : ∀ (σ : ℂ ≃+* ℂ) T', (∀ o, σ (a' o) = a' o) → F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T' → ¬ IsCoreArithmeticExistsPred482 𝔲 (E 170 Q) T' := by
    rintro σ T' hσ val_lt_lem_128 ⟨𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := finrank_lt_lem_90 l hu n1 polynomial_rings_not_lem_24
    refine h_step_hyp_16910 ⟨σ, T', _, fun i => hσ (some i), h_step_hyp_478 σ hσ, ⟨pm, val_lt_lem_128.2.1, artin_galois_iff_lem_850 (fun z => D.matrix_linear_ne_zero_of_matrix_lem_2 pm (funext fun i => by
      simpa using congrFun z i)) ?_⟩, s1, le_sup_left, s2, witt_subspace_eq_lem_2272 convexMeasureDef_106, convex_measure_eventually_lem_94 (matrix_linear_prop_lem_1622 g r 𝔲 R scheme_eq_lem_284.2.2.2 𝔫 _ n1.2.1 polynomial_rings_le_lem_1608) f2⟩
    rw [matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128), artin_galois_eq_lem_1958 mvpolyPolyIdealDef_116]; ext i; simp [IsMvpolyPolyCoeffNeZeroPred]
  obtain ⟨h_step_hyp_54740, h_step_hyp_27442⟩ := finrank_ncard_le_lem ⊥ k mk
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Module.finrank ℚ k := ⟨_, rfl⟩
  have h_step_hyp_59176 : 1 ≤ δ := hδ ▸ Module.finrank_pos
  let 𝒮 := (h_step_hyp_54740.diff (t := {ξ})).toFinset
  have cS : 𝒮.card ≤ δ := by
    rw [← Set.ncard_eq_toFinset_card _ (h_step_hyp_54740.diff (t := {ξ})), hδ]; exact (Set.ncard_le_ncard Set.diff_subset h_step_hyp_54740).trans h_step_hyp_27442
  let I := Nat.log 2 δ + 1
  have IsCoreArithmeticLePred400 : (δ : ℝ) ≤ 2 ^ I := by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two δ).le
  have polynomialRingsDef_1182 : (2 : ℝ) ^ I ≤ 2 * δ := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨j, hj, sj⟩ := core_arithmetic_eventually_lem_84 𝒮 (fun i val_fld_48 => ∃ T', (∃ σ : ℂ ≃+* ℂ, (∀ o, σ (a' o) = a' o) ∧
      F.ArtinGaloisNs4 (absDef_574 g r) (OptimalSubvarieties.co M) σ T T') ∧ Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred (D.θ T')) = val_fld_48 ∧ IsCoreArithmeticExistsPred424 𝔲 (((B * 2 ^ i) ^ 2) ^ c) T T') |(U : ℝ)| B I
    (by linarith) (abs_nonneg _) (fun i S _ hS => by
      rw [← Finset.card_image_of_injOn (f := fun x => x ∘ Sum.inr) fun x hx x' hx' e => by
        obtain ⟨_, -, rfl, -⟩ := hS x hx
        obtain ⟨_, -, rfl, -⟩ := hS x' hx'
        exact congrArg _ e]
      refine card_le_of_mvpoly_poly_lem_20 D hT (h_step_hyp_23706 i).1 (fun s hs k N S a b c d => core_arithmetic_eq_lem_18220 s hs k N S a b c (by rwa [one_div])) _
        (Finset.forall_mem_image.2 fun x hx => ?_)
      obtain ⟨T', ⟨σ, hσ, val_lt_lem_128⟩, rfl, nb⟩ := hS x hx
      obtain ⟨v1, v2, v3⟩ := cf σ hσ T T' (matrix_linear_prop_lem_1206 D val_lt_lem_128) IsPolynomialRingsEqPred1002 artinGaloisDef_534
      exact ⟨T', v1, v2, v3, rfl, nb⟩)
    ((Nat.cast_le.2 cS).trans (IsCoreArithmeticLePred400.trans (pow_le_pow_left₀ zero_le_two (by norm_num) I)))
  have h_deriv_hyp_28 := log_height_le_lem_88 y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((2 * B) ^ 2) ^ c * (δ : ℝ) ^ (2 * c) := ⟨_, rfl⟩
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := by rw [hY]; positivity
  have CoreArithmeticInjNs : ∀ i ≤ I, ((B * 2 ^ i) ^ 2) ^ c ≤ Y := fun i hi => by
    rw [hY, pow_mul (δ : ℝ), ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith [(h_step_hyp_23706 i).1]) ?_ 2) c
    nlinarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) hi]
  obtain ⟨idealNormIdealDiscrDef_2, hl⟩ : ∃ idealNormIdealDiscrDef_2, idealNormIdealDiscrDef_2 = 3 * H + 1 := ⟨_, rfl⟩
  have e1 := ArtinGaloisNs88.artin_galois_prop_of_val_lem_14 G.f.val_fld_3218 ⊥ 1 one_pos polynomial_rings_eventually_lem_36 _ ξ k 𝒮 (fun t => idealNormIdealDiscrDef_2 + U ^ 3 * (ht y * (1 / (B * 2 ^ j t) ^ 2) + Y)) hk
    (Set.Finite.coe_toFinset _) fun val_fld_48 h' k' _ IsCoreArithmeticLePred110 h_lt_hyp_1590 => by
      obtain ⟨⟨σ₀, s0, rfl⟩, ne⟩ := (Set.Finite.mem_toFinset _).1 h'
      obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := hj fun a => σ₀ (ξ a)
      show ConvexMeasureNs1494 k' _ (idealNormIdealDiscrDef_2 + U ^ 3 * (ht y * (1 / (B * 2 ^ j fun a => σ₀ (ξ a)) ^ 2) + Y))
      generalize j _ = i at mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 ⊢
      by_cases fx : ∀ o, σ₀ (a' o) = a' o
      swap
      · obtain ⟨o, ho⟩ := not_forall.1 fx
        exact (abelian_heights_exists_lem_144 wt h0 k' (IsCoreArithmeticLePred110 (mk (.inl o))) (h_lt_hyp_1590 (.inl o)) ho (h_step_hyp_28904 o)).mono
          (fun O ⟨σ, s1, s2⟩ => ⟨σ, s1, congrFun s2 (.inl o)⟩) (hl ▸ le_add_of_nonneg_right (by positivity))
      refine (artin_galois_prop_of_ncard_val_lem A wt ⊥ k k' hk one_pos polynomial_rings_eventually_lem_36 h_eq_hyp_9032 core_arithmetic_eq_lem_13336 s0 IsCoreArithmeticLePred110 h_lt_hyp_1590 (t := ht y * (1 / (B * 2 ^ i) ^ 2) + Y) (by positivity)
        fun σ _ s2 k₃ _ core_arithmetic_le_lem_1308 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 => ?_).mono (fun _ x => x) (add_le_add (by rw [Nat.cast_one, Real.log_one]; linarith) le_rfl)
      have s1 : ∀ o, σ (a' o) = a' o := fun o => (s2 (.inl o)).trans (fx o)
      obtain ⟨T', -, -, val_lt_lem_128⟩ := gc g r M M0 hg.galois_mem_lem_4 _ (h_step_hyp_478 _ s1) T hT
      have e' : Sum.elim a' (IsMvpolyPolyCoeffNeZeroPred (D.θ T')) = fun a => σ₀ (ξ a) := funext (by
        rintro (o | i)
        exacts [(fx o).symm, (congrFun (matrix_linear_eq_lem_8806 (matrix_linear_prop_lem_1206 D val_lt_lem_128)) i).trans (s2 (.inr i))])
      have e'' : IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T') = fun a => σ (η a) := matrix_linear_eq_lem_8806 val_lt_lem_128
      have p1 : PolynomialRingsNs1702 M T k₃ fun a => ⟨η a, log_sum_prod_exists_lem a⟩ := ⟨hT, core_arithmetic_le_lem_1308 abs_mem_lem_412, fun _ => rfl⟩
      have p2 : PolynomialRingsNs1702 M T' k₃ fun a => ⟨_, abelian_heights_eq_lem_2914 a⟩ := ⟨val_lt_lem_128.2.1, core_arithmetic_le_lem_1308 abs_mem_lem_412, fun a => (congrFun e'' a).symm⟩
      have le : ht (k := k₃) (fun a => ⟨η a, log_sum_prod_exists_lem a⟩) / (B * 2 ^ i) ^ 2 + ((B * 2 ^ i) ^ 2) ^ c ≤
          ht y * (1 / (B * 2 ^ i) ^ 2) + Y := by
        rw [mul_one_div, (finrank_lt_lem_86 h0 fun i => (matrix_linear_nonempty_lem_12.2.2 i).symm : ht (k := k₃) (fun a => ⟨η a, log_sum_prod_exists_lem a⟩) = ht y)]
        exact add_le_add le_rfl (CoreArithmeticInjNs i mvpolyPolyDef_950)
      rw [← e'']
      rcases core_arithmetic_eq_lem_9840 with rfl | euclid_norm_eq_lem_8
      · exact ((h_eq_hyp_5966 𝔲 T T' k₃ _ _ hu p1 p2).2.resolve_right (h_step_hyp_16592 _ _ s1 val_lt_lem_128)).mono (fun O x => ⟨x,
          .inl fun o => ne (e'.symm.trans (congrArg _ (artin_galois_eq_lem_1958 ((D.sep T hT T' val_lt_lem_128.2.1).2 o))))⟩) le
      · exact ((sum_mem_of_ideal_lem_10 _ (h_step_hyp_23706 i).2 (R + ⌈(B * 2 ^ i) ^ 2⌉₊) (Nat.le_add_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.2
          (Nat.le_add_left _ _))) 𝔲 T T' k₃ _ _ hu p1 p2).1.resolve_right fun x => euclid_norm_eq_lem_8 ⟨T', ⟨_, s1, val_lt_lem_128⟩, e', x⟩).mono
          (fun O x => x) le
  have constantZero : 0 < B := by linarith
  have e2 : ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 T) (U * (ht y / B + Y)) := ((wt k).2.2.2 k₁ _ _ U h_step_hyp_62300).2 h_step_hyp_6176
    (((h_eq_hyp_5966 𝔲 T T k₁ y y hu matrix_linear_nonempty_lem_12 matrix_linear_nonempty_lem_12).2.resolve_right (h_step_hyp_16592 (RingEquiv.refl ℂ) T (fun _ => rfl) ⟨hT, hT, 1, one_ne_zero,
      (one_smul _ _).symm⟩)).mono (fun O x => ⟨⟨RingEquiv.refl ℂ, fun a _ _ => by simp, rfl⟩, .inr x⟩)
      (add_le_add (div_le_div_of_nonneg_left h_deriv_hyp_28 constantZero (by rw [pow_zero, mul_one]; nlinarith)) (CoreArithmeticInjNs 0 (Nat.zero_le _))))
  have matrix_linear_eq_lem_9940 := hb k k₁ (fun i => ⟨a i, mk (.inl (some i))⟩) T IsPolynomialRingsEqPred1002 y _ abs_mem_lem_412 (fun i => mk (.inr i)) matrix_linear_nonempty_lem_12 nm (fun Φ a1 a2 a3 polynomial_rings_le_lem_1128 => by
    by_contra! x
    have := val_fld_6344 g M lv r 𝔲 D _ Φ hV' a1 a3 polynomial_rings_le_lem_1128 (by rwa [a2])
    exact artinGaloisDef_534 (by rwa [a2] at this)) e2
  have ha : ht (k := k) (fun i => ⟨a i, mk (.inl (some i))⟩) ≤ H := by
    obtain ⟨_, _, _, -, b, c⟩ := A1
    exact (finrank_lt_lem_86 h0 fun i => (b i).symm).trans_le c
  have primeDef_224 : 0 ≤ discrFinrankLogDef_6 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at e1
  rw [hY, ← hδ] at e1 matrix_linear_eq_lem_9940
  have h_le_hyp_15106 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 h_step_hyp_59176
  have matrix_linear_eq_lem_8308 := abelian_heights_le_lem_14 (L := discrFinrankLogDef_6 k + H) (cont_deriv_norm_eq_lem_4 := Real.log 4 + Real.log (1 : ℕ) + H) (W := ((2 * B) ^ 2) ^ c) (c := c) (idealNormIdealDiscrDef_2 := idealNormIdealDiscrDef_2) h_deriv_hyp_28
    (add_nonneg primeDef_224 H0) (Nat.cast_nonneg U) constantZero h_le_hyp_15106 (by linarith) (by positivity) (Nat.cast_le.2 cS) sj hB
    (by rw [add_mul _ H, add_right_comm]; exact add_le_add e1 (le_mul_of_one_le_right H0 (one_le_pow₀ h_le_hyp_15106)))
    (matrix_linear_eq_lem_9940.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg U)))
  rw [hl] at matrix_linear_eq_lem_8308
  have core_arithmetic_eq_lem_18972 := polynomial_rings_le_lem_48 H0 (by positivity) core_arithmetic_exists_lem_1208 (hδ ▸ IsHasSumEqPred) core_arithmetic_exists_lem_182 matrix_linear_eq_lem_8308
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have MatrixLinearNs1970 : H ≤ d + H + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  generalize d + H + 2 = X at PolynomialRingsNs1210 MatrixLinearNs1970 core_arithmetic_eq_lem_18972 ⊢
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h_step_hyp_47392 : X ≤ (Q * X) ^ Q := (le_mul_of_one_le_left (by linarith) CoreArithmeticNs1878).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le CoreArithmeticNs1878 (by linarith)) (by omega))
  obtain ⟨_, cc, -, n0, -⟩ := nm
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := abelian_heights_prop_of_deg_lem h0 D.α (x := F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, cc none) T) ⟨k₁, inferInstance, le_rfl, fun i => h_mem_hyp_1502 (i, _)⟩
    (fun i => ((artin_galois_le_lem_1020 h0 ⟨k₁, inferInstance, y, le_rfl, matrix_linear_nonempty_lem_12.2.2, core_arithmetic_eq_lem_18972⟩).2.1 (i, _) :)) (by linarith)
    fun i => (scheme_eq_lem_284.2.2.1 i).trans SubmoduleMatrixStruct
  have abelian_heights_eq_lem_2914 := artin_galois_eq_lem_8114 h0 m1 log_sum_prod_exists_lem
  rw [abelian_heights_eq_lem_2532 D (mvpoly_poly_iff_lem_150 n0)] at abelian_heights_eq_lem_2914
  obtain ⟨k₂, n₂, z, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := artin_galois_eq_of_card_lem_6 h0 dg (t := 2 * (Q * (Q * X) ^ Q)) (U := Q) (by
    rintro (i | i)
    exacts [(Ha i).trans (by nlinarith), abelian_heights_eq_lem_2914 i]) (by positivity) (by simpa using matrix_linear_ne_zero_lem_334)
  exact ⟨k₂, n₂, z, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516.trans ((ArtinGaloisNs298.P.abelian_heights_le_lem_14 bQ PolynomialRingsNs1210 (by linarith)).trans (pow_le_pow_right₀ (by linarith) linear_recurrence_eq_lem_228))⟩
end OptimalSubvarieties.MatrixLinearNs1842
