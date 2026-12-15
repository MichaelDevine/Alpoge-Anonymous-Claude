import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart5
import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs2522MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs2522MvpolyPolyEq

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Module NumberField Height

theorem submodule_mem_lem_432 (e : artinGaloisDef_782 →+* ℂ) {ι : Type} {v : ι → artinGaloisDef_782} {S : Set (ι →
    artinGaloisDef_782)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span artinGaloisDef_782 S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap artinGaloisDef_782 ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → artinGaloisDef_782) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span artinGaloisDef_782 S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem artin_galois_exists_lem_144 {K : Type} [Field K] [NumberField K] (i : K →+* artinGaloisDef_782) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact log_height_finrank_ne_zero_lem_10 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_diff_on_diff_hyp_44, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (h_diff_on_diff_hyp_44.trans hx) ((fin_place_norm_prod_le_lem φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_on_diff_hyp_44.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem AbelianHeightsNs520.matrix_linear_eq_zero_of_card_lem_4 {g N M r : ℕ} {Ω} {F : MatrixStruct42 (Fin g) →
    ℂ} (hF : AbelianHeightsNs520 N Ω r F) (h : ComplexAnalyticNs12 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : CoreArithmeticStruct10 (Fin g) (N * M),
      F (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_252 (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 a))
  rw [z, complex_analytic_prop_lem_48, show core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 a) + _ = core_arithmetic_eq_lem_118 M l by
    rw [hq, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : artinGaloisDef_1604} {A : SchemesCurvesStruct128 K} {e : artinGaloisDef_782 →+* ℂ} {g k : ℕ}
    {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs2 A (e.comp (algebraMap K artinGaloisDef_782))) (schemesCurvesDef_498 (e '' K))}

theorem SchemesCurvesNs684.AbelianHeightsNs8.abelian_heights_eq_lem_2338 (c : F.AbelianHeightsNs8 X) : CombinatoricsGraphNs90 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 g → ℤ) :
      matrixDef_640 X.Ω (wittSubspaceDef_170 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, matrixDef_640]
    rfl
  refine ⟨X.absDef_314, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (schemes_curves_exists_of_inj_lem m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem SchemesCurvesNs684.AbelianHeightsNs8.abelian_heights_eq_lem_2238 (c : F.AbelianHeightsNs8 X) {σ : schemesCurvesDef_498 (e '' K)}
    {γ : primeDef_36 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : SchemesCurvesStruct194 A) :
    X.action σ (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl P) = SchemesCurvesGaloisNs2.schemesCurvesDef_528 A e rfl (γ • P) := by
  refine SchemesCurvesGaloisNs2.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (schemesCurvesDef_142 e) P.schemesCurvesDef) =
    CategoryTheory.CategoryStruct.comp (schemesCurvesDef_142 e)
      (CategoryTheory.CategoryStruct.comp (schemesCurvesDef_142 (γ.1 : artinGaloisDef_782 →+* artinGaloisDef_782))
        P.schemesCurvesDef)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : artinGaloisDef_782 →+* artinGaloisDef_782) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem SchemesCurvesNs684.AbelianHeightsNs8.finrank_abs_zmod_ne_zero_lem (c : F.AbelianHeightsNs8 X) {ψ} (h : ∀ σ,
    X.MatrixLinearNs944 σ ψ ψ) {x} (hx : X.map x = 0) {z : artinGaloisDef_782}
    (hz : e z = ψ (4 • x)) (s : primeDef_36 K) (fix : ∀ P : SchemesCurvesStruct194 A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := artin_galois_eq_lem_7670 e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.convex_measure_le_lem_3732 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : schemesCurvesDef_498 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.abelian_heights_eq_lem_2238 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem abelian_heights_prop_lem_610 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    IsPrimeLtPred12 n z)
    (good : ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p →
      IsSchemesCurvesPropPred20 A w) {z : artinGaloisDef_782}
    (h : ∀ s : primeDef_36 K, (∀ P : SchemesCurvesStruct194 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      IsPrimeLtPred12 n z := by
  intro p _ ι γ lt fr
  let E : SchemesCurvesPointsNs4 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K artinGaloisDef_782))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : primeDef_36 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ IsSubmodulePrimeLePred2 (Place.primeSpectrumIdealDef_10 (ι.comp (algebraMap K artinGaloisDef_782)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.artin_galois_iff_lem_444 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_350 {m : ℕ} {C : ArtinGaloisNs2698 g k m} {A' : SchemesCurvesStruct128 K}
    (h : C.ArtinGaloisNs138 A')
    (i : Isomorphic A A') : C.ArtinGaloisNs138 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : SchemesCurvesStruct194 A, (φ P).schemesCurvesDef = P.schemesCurvesDef ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.schemesCurvesDef_356 ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.schemesCurvesDef = ((P.schemesCurvesDef_356 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : ArtinGaloisStruct462 →+* ℂ}

def IsMatrixLinearNeZeroPred10 (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ MatrixStruct42 (Fin g) :=
  .mk' wittSubspaceDef_170 core_arithmetic_lt_lem_298

noncomputable def matrixLinearDef_746 (h : ComplexAnalyticNs12 Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : CombinatoricsGraphNs30 g k (MatrixStruct42 (Fin g) ⧸ L.map (IsMatrixLinearNeZeroPred10 g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  absDef_314 := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (IsMatrixLinearNeZeroPred10 g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨matrixDef_518 Ω, h.complex_analytic_prop_lem_72, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.complex_analytic_eq_lem_76 _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem matrix_linear_prop_lem_1432 (h : ComplexAnalyticNs12 Ω) (inf_place_fld_8 : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (matrixMatrixDef_44 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : CoreArithmeticStruct10 (Fin g) N) :
      IsAlgebraic ℚ (core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := abelian_heights_exists_of_matrix_lem h M₀ hM l b
  rw [q, mul_div_assoc, ← matrix_exists_lem_98]
  refine IsAlgebraic.mul (by simpa using core_arithmetic_eq_lem_13028 (n * (1 / M ^ (2 : ℕ))))
    (core_arithmetic_prop_of_sum_lem_98 (α := CoreArithmeticStruct10 (Fin g) 2) (y := fun s => matrixMatrixDef_44 M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := sum_exists_lem_96 h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (matrixSumMatrixDef_10 Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (matrix_linear_ne_zero_lem_250 _)).2 (sum_eq_lem_86 h (t d)), mul_div_assoc]
    exact (core_arithmetic_eq_lem_13028 _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (matrixMatrixDef_44 M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace CombinatoricsGraphNs30

variable {C : Type} [AddCommGroup C] {X : CombinatoricsGraphNs30 g k C ⊥}

theorem CoreArithmeticNs218.matrix_linear_eq_lem_2868 {F : MatrixStruct42 (Fin g) → ℂ} (h : X.CoreArithmeticNs218 F) (σ) :
    X.MatrixLinearNs944 σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := CombinatoricsGraphNs30.core_arithmetic_exists_lem_1272 e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.core_arithmetic_eq_lem_7818 (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [matrix_linear_eq_lem_7806] at hz
  rw [matrix_linear_eq_lem_13300, matrix_linear_eq_lem_7806]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem matrix_linear_prop_of_submodule_abs_lem_6 (inf_place_fld_8 : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (matrixMatrixDef_44 8 X.Ω b / κ)) {w : CoreArithmeticStruct10 (Fin g) (16 * k * M) →
      CoreArithmeticStruct10 (Fin g) (16 * k) → ArtinGaloisStruct462}
    (hw : ∀ l b, core_arithmetic_nonempty_lem (16 * k) X.Ω (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) b = κ * e (w l b)) {v : Fin m → _ →
      ArtinGaloisStruct462}
    (span : Submodule.span ArtinGaloisStruct462 (Set.range v) =
      Submodule.span ArtinGaloisStruct462 ((fun b l =>
        w l b) '' {b | TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b)})) :
    ∃ ψ : Fin m → MatrixStruct42 (Fin g) → ℂ, X.SchemesCurvesNs554 ψ ∧
      (∀ i l, ψ i (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.CoreArithmeticNs218 F) (h' : X.CoreArithmeticNs218 G) : X.CoreArithmeticNs218 (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.CoreArithmeticNs218 0 := by simpa using (CombinatoricsGraphNs30.matrix_linear_eq_lem_3704 (X := X)).smul 0
  have value {b} (hb : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b)) (x) :
    X.matrix_linear_prop_lem_16 b x = core_arithmetic_nonempty_lem (16 * k) X.Ω x b := by
    rw [matrix_linear_prop_lem_16, ite_eq_left hb, witt_subspace_eq_lem_3402 X.absDef_314]
  have lift : ∀ u ∈ Submodule.span ArtinGaloisStruct462 (Set.range v), ∃ F, X.CoreArithmeticNs218 F ∧
    (∀ l, F (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (core_arithmetic_eq_lem_11064 b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ inf_place_fld_8]
      · obtain ⟨l, hl⟩ := X.integral _ (core_arithmetic_eq_zero_lem_350 hx (dvd_mul_left n M))
        obtain rfl : x = core_arithmetic_eq_lem_118 (M * n) l := by
          rw [core_arithmetic_eq_lem_118, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact matrix_linear_prop_lem_1432 X.absDef_314 inf_place_fld_8 alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).matrix_linear_eq_lem_2868 σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : TorusFourierNs6 X.map.ker ((16 : ℝ) • matrixDef_680 b)
  swap
  · rw [matrix_linear_prop_lem_16, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (core_arithmetic_eq_lem_11064 b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).matrix_linear_iff_lem_10.matrix_linear_eq_zero_of_card_lem_4 X.absDef_314
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem IsModel.sum_prod_iff_of_submodule_lem {ψ : Fin m → MatrixStruct42 (Fin g) → ℂ} {f Λ} (h : X.IsModel ψ f Λ)
    (s : X.SchemesCurvesNs554 ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * wittSubspaceDef_174 g (16 * k) ∣ M) {v : Fin m → CoreArithmeticStruct10 (Fin g) (16 * k * M) →
      ArtinGaloisStruct462}
    (val : ∀ i l, ψ i (core_arithmetic_eq_lem_118 M (coreArithmeticDef_2590 l)) = e (v i l))
      {S : Set ((Fin (wittSubspaceDef_174 g (16 * k)) → Fin m) → ArtinGaloisStruct462)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span ArtinGaloisStruct462 S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (wittSubspaceDef_174 g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := AbelianHeightsNs520.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).matrix_linear_iff_lem_10) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.matrix_linear_eq_zero_of_card_lem_4 X.absDef_314 (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.sum_exists_lem_64 s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := MatrixLinearNs122.sum_prod_eq_of_mvpoly_poly_lem_2 _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize wittSubspaceDef_174 g (16 * k) = d at *
    refine ne ((ArtinGaloisNs1422.sum_eq_zero_lem_28 e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end CombinatoricsGraphNs30

end CoreArithmeticNs2522

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

variable {g k m n : ℕ} {K : schemesCurvesDef_174}

theorem abelian_heights_iff_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, matrixDef_640 Ω (wittSubspaceDef_170 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      matrixDef_640 Ω (wittSubspaceDef_170 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [matrixDef_640, wittSubspaceDef_170, matrixDef_856, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem abelian_heights_eq_lem_2820 {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : CoreArithmeticStruct10 (Fin g) r) :
    ∃ b' : CoreArithmeticStruct10 (Fin g) t, coreArithmeticDef_2590 b' = s • coreArithmeticDef_2590 b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [coreArithmeticDef_2590, f]⟩

namespace ArtinGaloisNs2698

variable (c : ArtinGaloisNs2698 g k m)

def submodule_eq_lem_8 : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = coreArithmeticDef_2590 a + k • t}

theorem matrix_linear_iff_lem_524 (k₀ : k ≠ 0) (b : CoreArithmeticStruct10 (Fin g) (16 * k)) :
    c.IsArtinGaloisMemPred54 b ↔ TorusFourierNs6 (c.submodule_eq_lem_8.map (IsMatrixLinearNeZeroPred10 g)) ((16 : ℝ) • matrixDef_680 b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, wittSubspaceDef_82 ((16 : ℝ) • matrixDef_680 b) (IsMatrixLinearNeZeroPred10 g l) = z) ↔
    (k : ℤ) ∣ (coreArithmeticDef_2590 b).1 ⬝ᵥ l.2 - (coreArithmeticDef_2590 b).2 ⬝ᵥ l.1 := by
    rw [core_arithmetic_eq_lem_22874, smul_smul, core_arithmetic_eq_lem_12668,
      show IsMatrixLinearNeZeroPred10 g l = wittSubspaceDef_170 l from rfl, core_arithmetic_eq_lem_18276,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end ArtinGaloisNs2698

end CoreArithmeticNs2522

end
