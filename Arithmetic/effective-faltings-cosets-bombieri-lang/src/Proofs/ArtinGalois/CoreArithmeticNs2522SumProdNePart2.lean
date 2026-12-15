import Proofs.AbelianHeights.CoreArithmeticNs2522SubmoduleMem432Part2
import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart3

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : CombinatoricsGraphNs30 g k C Γ} {ω : ℂ}
  {ψ : ι → MatrixStruct42 (Fin g) → ℂ}

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.sum_prod_ne_zero_lem_8 [Fintype ι] [DecidableEq ι] (s : X.SchemesCurvesNs554 ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.CombinatoricsGraphNs2 M B ω) (low : ∀ i,
      X.MatrixLinearNs2268 M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {w y : (Fin r → ι) → ℂ} (zero : ∀ x, ∑ μ, w μ * ∏ j, ψ (μ j) x = 0) (ne : ∑ μ, w μ * y μ ≠ 0) :
    ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧ ∑ μ, e (v μ) * y μ ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (abelianHeightsDef_662 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨n, hn, a, ha⟩ := SubmoduleSumNcardStruct h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := CombinatoricsGraphNs30.supp_exists_of_mvpoly_poly_lem_22 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.matrix_linear_eq_lem_2868 _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.matrix_linear_eq_lem_2868 σ _).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have h_step_hyp_3218 : ∀ l μ, ArtinGaloisNs2078 (abelianHeightsDef_662 B (r * B')) (t l μ) := fun l μ =>
    ArtinGaloisNs2078.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ ArtinGaloisNs2078.sum_prod_mem_of_mvpoly_poly_lem fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (h_step_hyp_3218 l μ).polynomial_rings_eq_lem_8 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := MatrixLinearNs122.log_height_finrank_exists_of_sum_lem e ρ (by positivity)
    (fun l => log_height_finrank_card_le_lem_2 (i := e) fun μ => hρ l μ ▸ h_step_hyp_3218 l μ) y w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (CombinatoricsGraphNs30.matrix_linear_eq_zero_lem_1394 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

open IntermediateField in
theorem finrank_exists_of_ncard_lem {K : schemesCurvesDef_174} [NumberField K] (e : ArtinGaloisStruct462 →+* ℂ)
    (alg : IsAlgebraic ℚ ω)
    (orbit : (Set.range fun σ : schemesCurvesDef_498 (e '' K) => σ.1 ω).encard ≤ B) :
      ∃ (L : schemesCurvesDef_174) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ finrank ℚ K * B ∧ ∀ z, IsAlgebraic ℚ z → (∀ σ : schemesCurvesDef_498 (e '' K),
        σ.1 ω = ω → σ.1 z = z) →
        ∃ y ∈ L, e y = z := by
  classical
  obtain ⟨a, rfl⟩ := PolynomialRingsNs24.matrix_linear_exists_lem_1038 e alg
  have := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K ArtinGaloisStruct462 := .tower_top (K := ℚ) K
  have int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have := adjoin.finiteDimensional int
  have num : NumberField K⟮a⟯ := .of_module_finite K _
  have le : K ≤ K⟮a⟯.restrictScalars ℚ := fun z m => K⟮a⟯.algebraMap_mem ⟨z, m⟩
  refine ⟨K⟮a⟯.restrictScalars ℚ, num, le, (finrank_mul_finrank ℚ K K⟮a⟯).symm.trans_le
    (Nat.mul_le_mul_left _ ?_), fun z hz h => ?_⟩
  · rw [adjoin.finrank int, ← Polynomial.card_rootSet_eq_natDegree (K := ArtinGaloisStruct462)
      (minpoly.irreducible int).separable
      (IsAlgClosed.splits _), ← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard,
        ← e.injective.encard_image]
    refine (Set.encard_le_encard ?_).trans orbit
    rintro _ ⟨z, m, rfl⟩
    have : Normal K ArtinGaloisStruct462 := (IsAlgClosure.mk inferInstance inferInstance).normal
    obtain ⟨γ, rfl⟩ :=
      minpoly.exists_algEquiv_of_root' int.isAlgebraic (Polynomial.aeval_eq_zero_of_mem_rootSet m)
    obtain ⟨σ, hσ⟩ := artin_galois_eq_lem_7670 e γ.toRingEquiv
    exact ⟨⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact (hσ x).trans (congrArg e (γ.commutes ⟨x, hx⟩))⟩,
      hσ a⟩
  · obtain ⟨y, hy⟩ := @abelian_heights_mem_lem_104 (K⟮a⟯.restrictScalars ℚ) num e z hz fun σ =>
      h ⟨σ.1, fun x ⟨u, m, q⟩ => σ.2 x ⟨u, le m, q⟩⟩ (σ.2 _ ⟨a, mem_adjoin_simple_self K a, rfl⟩)
    exact ⟨y, y.2, hy⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module NumberField Height MvPolynomial

variable {K : schemesCurvesDef_174} [NumberField K] {A : SchemesCurvesStruct128 K} {e : ArtinGaloisStruct462 →+* ℂ} {g k m n B : ℕ}
    {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K ArtinGaloisStruct462))) (schemesCurvesDef_498 (e '' K))} {ω c : ℂ}
    {ψ : Fin m → MatrixStruct42 (Fin g) → ℂ}

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.mvpoly_poly_exists_lem_122 (s : X.SchemesCurvesNs554 ψ) {r M B' : ℕ} (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (h : X.CombinatoricsGraphNs2 M B ω) (low : ∀ i, X.MatrixLinearNs2268 M B' (ψ i)) :
      ∃ S : List ((Fin r → Fin m) → ArtinGaloisStruct462), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (abelianHeightsDef_662 B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span ArtinGaloisStruct462 {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent ArtinGaloisStruct462 {Q : (Fin r → Fin m) → ArtinGaloisStruct462 |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (abelianHeightsDef_662 B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span ArtinGaloisStruct462 {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, tensorLiouvilleDef_56⟩ := s.sum_prod_ne_zero_lem_8 M₀ hM h low (e.comp (algebraMap K ArtinGaloisStruct462))
      (fun _ => abelian_heights_mem_lem_104 e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at tensorLiouvilleDef_56
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, tensorLiouvilleDef_56 μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem CombinatoricsGraphNs30.abs_le_lem_1108 {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : schemesCurvesDef_174) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.matrix_linear_prop_lem_16 b x ∧ ArtinGaloisNs2078 B (e y)) :
    ∃ (L' : schemesCurvesDef_174) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * core_arithmetic_nonempty_lem (16 * k) X.Ω (core_arithmetic_eq_lem_118 M l) b ∧ ArtinGaloisNs2078 B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := ArtinGaloisNs1422.matrix_linear_eq_lem_8518 e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = wittSubspaceDef_304 (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← matrix_exists_lem_98,
      core_arithmetic_eq_lem_5658 (t := 0) 1 (by push_cast; field_simp; ring), matrix_linear_ne_zero_lem_794])
  obtain ⟨L', _, le, mem, deg, -⟩ := ArtinGaloisNs2628.artin_galois_mem_of_finrank_lem (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := abelian_heights_exists_of_matrix_lem X.absDef_314 M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (matrixDef_680 r) (by
    rw [core_arithmetic_eq_lem_22874, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : matrixDef_680 (0 : CoreArithmeticStruct10 (Fin g) (16 * k)) = 0 := by
    ext <;> simp [matrixDef_680]
  have root : ArtinGaloisNs2078 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' ArtinGaloisStruct462), ⟨ζ, mem⟩ ^ j, by
    simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by
        positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by
    simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, CombinatoricsGraphNs30.matrix_linear_prop_lem_16, p0,
    ite_eq_left (show TorusFourierNs6 _ _ from fun _ _ => ⟨0, by simp [wittSubspaceDef_82]⟩)]
  simp [complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794, matrixMatrixDef_44]

theorem CombinatoricsGraphNs30.abelian_heights_eq_zero_lem_90 (b : CoreArithmeticStruct10 (Fin g) (16 * k)) :
    TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b) ↔ ∀ a : CoreArithmeticStruct10 (Fin g) k,
    X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0 →
      (k : ℤ) ∣ (coreArithmeticDef_2590 b).1 ⬝ᵥ (coreArithmeticDef_2590 a).2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ
      (coreArithmeticDef_2590 a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 b) (wittSubspaceDef_170 l) = n) ↔
    (k : ℤ) ∣ (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 := by
    rw [core_arithmetic_eq_lem_22874, smul_smul, core_arithmetic_eq_lem_12668,
      core_arithmetic_eq_lem_18276, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by
        push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_252 (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
    Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
    dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def ArtinGaloisNs2698.IsAbelianHeightsExistsPred36 (C : ArtinGaloisNs2698 g k m) (A : SchemesCurvesStruct128 K) : Prop :=
  (∃ (e : _) (F : SchemesCurvesNs684 A e g) (Ω : _),
  CombinatoricsGraphNs90 F.exp.ker Ω k ∧ PolynomialRingsRepresentsNs e C.matrixMatrixDef_44 (CoreArithmeticNs2522.matrixMatrixDef_44 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes,
    ∀ t,
    coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t) → ∀ i j (s : primeDef_36 K),
      (∀ P : SchemesCurvesStruct194 A, 4 ^ 2 • P = 0 → s • P = P) →
        s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem core_arithmetic_prop_of_discr_finrank_lem (frames : IsSchemesCurvesExistsPred94) (linear : SchemesCurvesNs18) (convex_measure_prop_lem_264 : IsArtinGaloisIffPred42)
    (IsConvexMeasureLePred50 : IsSubmoduleMemPred6) (cover : F.AbelianHeightsNs8 X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (polynomial_rings_eq_zero_of_inj_lem_4 : ∀ z ∈ K, IsPrimeLtPred12 n z) (good : IsArtinGaloisLePred30 g n A) (c₀ : c ≠ 0)
      (h : X.CombinatoricsGraphNs2 (abelianHeightsDef_582 g k) B ω)
    (low : ∀ b, X.MatrixLinearNs2268 (abelianHeightsDef_582 g k) B (c • X.matrix_linear_prop_lem_16 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (abelianHeightsDef_582 g k • x) = 0 → σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x)
    (hD : IsAbelianHeightsNeZeroPred42 b n k B + n * B * (2 * abelianHeightsDef_582 b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : ArtinGaloisNs2698 g k m, C.CoreArithmeticModelNs K n ∧
      C.ConvexMeasurePermNs ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.ArtinGaloisNs138 A ∧ C.IsAbelianHeightsExistsPred36 A := by
  have k₀ := X.ne_zero
  have M₀ : abelianHeightsDef_582 g k ≠ 0 := by
    unfold abelianHeightsDef_582 wittSubspaceDef_174
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    CombinatoricsGraphNs30.matrix_linear_prop_lem_998 M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.matrix_linear_exists_lem_94
  obtain ⟨A', ch, iso, origin, points⟩ :=
    abelian_heights_exists_lem_34 frames linear cover s model fun i => (hψ i).core_arithmetic_prop_lem_1492
  have zero : X.map (abelianHeightsDef_582 g k • 0) = 0 := by simp
  choose o ho using fun i =>
    abelian_heights_mem_lem_104 (K := K) e ((hψ i).low 0 zero).polynomial_rings_eq_lem_8 fun σ => by
    simpa using s.matrix_linear_eq_lem_2868 σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := abelian_heights_le_lem_1034 (N := 16 * k) (by omega) hg
  have T₀ : artinGaloisDef_112 g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (abelianHeightsDef_582 g k • core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) l) = 0 := by
    rw [core_arithmetic_eq_lem_118, show abelianHeightsDef_582 g k = k * artinGaloisDef_112 g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (artinGaloisDef_112 g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, convexMeasureDef_172, mem⟩ := finrank_exists_of_ncard_lem e h.low.polynomial_rings_eq_lem_8 h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.abs_le_lem_1108 (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).polynomial_rings_eq_lem_8 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).polynomial_rings_eq_lem_8 fun σ q =>
    ((s.matrix_linear_eq_lem_2868 σ i).core_arithmetic_eq_lem_7988 M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.mvpoly_poly_exists_lem_122 M₀ dvd_rfl h hψ
  have t0 : core_arithmetic_eq_lem_118 (ν := Fin g) (artinGaloisDef_112 g k) 0 = 0 := by ext <;> simp [core_arithmetic_eq_lem_118, wittSubspaceDef_170]
  have matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (a : CoreArithmeticStruct10 (Fin g) 8) (a') (q : coreArithmeticDef_2590 a' = (2 * k) • coreArithmeticDef_2590 a) :
    e (w 0 a') = c * matrixMatrixDef_44 8 X.Ω a := by
    have : matrixDef_680 a' = matrixDef_680 a := by
      rw [core_arithmetic_eq_lem_22874, core_arithmetic_eq_lem_22874, q,
        ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, witt_subspace_eq_lem_3402 X.absDef_314, complex_analytic_prop_lem_48, wittSubspaceDef_82, matrix_linear_ne_zero_lem_794,
      matrixMatrixDef_44, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : CoreArithmeticStruct10 (Fin g) 8 =>
    (⟨_, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [coreArithmeticDef_2590])⟩ : ∃ y, e y = c * matrixMatrixDef_44 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k) =>
    core_arithmetic_eq_lem_118 (artinGaloisDef_112 g k) (coreArithmeticDef_2590 l)
  have col (a) (d : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 a)) :
    (e ∘ fun l => w (coreArithmeticDef_2590 l) a) = c • R (X.matrix_linear_prop_lem_16 a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [witt_subspace_eq_lem_3402 X.absDef_314, CombinatoricsGraphNs30.matrix_linear_prop_lem_16, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (coreArithmeticDef_2590 l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → ArtinGaloisStruct462) (z : Fin m → ArtinGaloisStruct462) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : PolynomialRingsRepresentsNs e y (matrixMatrixDef_44 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : CoreArithmeticStruct10 (Fin g) (16 * k * artinGaloisDef_112 g k)) (a : CoreArithmeticStruct10 (Fin g) k)
    (ha : X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0) (t)
      (q : coreArithmeticDef_2590 l = (4 * artinGaloisDef_112 g k) • (coreArithmeticDef_2590 a + k • t)) (i j)
        (γ : primeDef_36 K)
      (p : ∀ P : SchemesCurvesStruct194 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (coreArithmeticDef_2590 l) / v j (coreArithmeticDef_2590 l)) = v i (coreArithmeticDef_2590 l) / v j
        (coreArithmeticDef_2590 l) := by
    have z (i) := cover.finrank_abs_zmod_ne_zero_lem (s.matrix_linear_eq_lem_2868 · i) (x := wittSubspaceDef_170 (coreArithmeticDef_2590 a + k • t)) (by
      rw [core_arithmetic_lt_lem_298, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (coreArithmeticDef_2590 l)).trans (congrArg _ (by
        rw [q, core_arithmetic_eq_lem_118, ← natCast_zsmul, core_arithmetic_eq_zero_lem_986, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (wittSubspaceDef_170 (coreArithmeticDef_2590 a)) = 0}, fun l => w (coreArithmeticDef_2590 l), y,
    fun i l => v i (coreArithmeticDef_2590 l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [wittSubspaceDef_170, coreArithmeticDef_2590])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.absDef_314, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((convex_measure_prop_lem_264 K A e g F _ k n y hn k₀ cover.abelian_heights_eq_lem_2338 rep).1 good).1, fun l a ha t q i j =>
        abelian_heights_prop_lem_610 hn polynomial_rings_eq_zero_of_inj_lem_4 good.2 (fix l a ha t q i j)⟩, ?_, ?_,
          ⟨e, F, _, cover.abelian_heights_eq_lem_2338, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine submodule_mem_lem_432 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (IsConvexMeasureLePred50 _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.abelian_heights_eq_zero_lem_90 a).1 d, rfl⟩, col a d⟩))
    · rw [CombinatoricsGraphNs30.matrix_linear_prop_lem_16, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine submodule_mem_lem_432 e (col a ((X.abelian_heights_eq_zero_lem_90 a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.matrix_linear_eq_zero_of_matrix_sum_lem a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.matrix_linear_eq_zero_of_card_lem_4 X.absDef_314 (.mul_right (by decide) _) T₀ (by
      simp [artinGaloisDef_112]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : (m ^ wittSubspaceDef_174 g (16 * k)) ^ 2 *
      (abelianHeightsDef_662 B (wittSubspaceDef_174 g (16 * k) * abelianHeightsDef_662 B B) + 1) *
        finrank ℚ K ≤ IsAbelianHeightsNeZeroPred42 b n k B := by
      rw [IsAbelianHeightsNeZeroPred42, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold abelianHeightsDef_662
        gcongr
    have small : m ≤ IsAbelianHeightsNeZeroPred42 b n k B ∧ n ≤ IsAbelianHeightsNeZeroPred42 b n k B ∧
      abelianHeightsDef_662 B B ≤ IsAbelianHeightsNeZeroPred42 b n k B := by
      have := Nat.le_mul_of_pos_right (abelianHeightsDef_662 B B) (two_pos.trans_le hn)
      unfold IsAbelianHeightsNeZeroPred42
      omega
    have core_arithmetic_eq_of_matrix_lem_476 : artinGaloisDef_112 g k ≤ abelianHeightsDef_582 b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (convexMeasureDef_172.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left core_arithmetic_eq_of_matrix_lem_476 _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans matrix_linear_mem_of_mvpoly_poly_lem_134)))
    have hB : IsAbelianHeightsNeZeroPred42 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : ArtinGaloisNs2078 D (e z)) := artin_galois_exists_lem_144 (algebraMap L ArtinGaloisStruct462) ⟨z, p⟩ deg
      ((ArtinGaloisNs2078.log_height_finrank_le_lem_36 (i := e.comp (algebraMap L ArtinGaloisStruct462)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ artin_galois_exists_lem_144 (algebraMap K ArtinGaloisStruct462) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((matrix_linear_mem_of_mvpoly_poly_lem_134.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_350 ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.sum_exists_lem_64 s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.sum_prod_eq_zero_of_mvpoly_poly_lem M₀ dvd_rfl h hψ (e.comp (algebraMap K ArtinGaloisStruct462))
      (fun _ => abelian_heights_mem_lem_104 e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination ArtinGaloisStruct462 fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end CoreArithmeticNs2522

end
