import Proofs.ArtinGalois.CoreArithmeticNs2522SumProdNe
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112

namespace CoreArithmeticNs2522

open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K Matrix Module NumberField Height

theorem submodule_mem_lem_432 (e : AlgebraicNumbers →+* ℂ) {ι : Type} {v : ι → AlgebraicNumbers} {S : Set (ι → AlgebraicNumbers)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span AlgebraicNumbers S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ := (Algebra.linearMap AlgebraicNumbers ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → AlgebraicNumbers) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span AlgebraicNumbers S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h => exact fun c => h.elim fun y q => q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem artin_galois_exists_lem_144 {K : Type} [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) : ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H := hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact log_height_finrank_ne_zero_lem_10 (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, h_diff_on_diff_hyp_44, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_, natDegree_comp_le.trans ((Nat.mul_le_mul deg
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
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (h_diff_on_diff_hyp_44.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem AbelianHeightsNs520.matrix_linear_eq_zero_of_card_lem_4 {g N M r : ℕ} {Ω} {F : V (Fin g) → ℂ} (hF : AbelianHeightsNs520 N Ω r F) (h : MatrixLinearNs1282 Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : MatrixLinearNs1568 (Fin g) (N * M), F (core_arithmetic_eq_lem_118 M (PolynomialRingsNs1402.up l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := PolynomialRingsNs1402.zmodZmodDef (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show PolynomialRingsNs1402.up (0 : MatrixLinearNs1568 (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (core_arithmetic_eq_lem_118 M (PolynomialRingsNs1402.up a))
  rw [z, mvpoly_poly_eq_lem_4, show core_arithmetic_eq_lem_118 M (PolynomialRingsNs1402.up a) + _ = core_arithmetic_eq_lem_118 M l by
    rw [hq, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_lt_lem_124, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : AlgClosureLoc10} {A : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g k : ℕ} {F : SchemesCurvesNs684 A e g}
  {X : CombinatoricsGraphNs30 g k (SchemesCurvesGaloisNs4.ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K))}

theorem SchemesCurvesNs684.AbelianHeightsNs8.abelian_heights_eq_lem_2338 (c : F.AbelianHeightsNs8 X) : CombinatoricsGraphNs90 F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 g → ℤ) :
      convex_measure_exists_lem_240 X.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
    rfl
  refine ⟨X.absDef_314, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (schemes_curves_exists_of_inj_lem m)).symm.trans ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem SchemesCurvesNs684.AbelianHeightsNs8.abelian_heights_eq_lem_2238 (c : F.AbelianHeightsNs8 X) {σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)} {γ : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A) :
    X.action σ (SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map A e rfl P) = SchemesCurvesGaloisNs4.ArtinGaloisNs1088.map A e rfl (γ • P) := by
  refine SchemesCurvesGaloisNs4.ArtinGaloisNs1088.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap e) P.artinGaloisDef_16) =
    CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap e)
      (CategoryTheory.CategoryStruct.comp (SchemesCurvesGaloisNs4.specMap (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers)) P.artinGaloisDef_16)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (h z).symm]

theorem SchemesCurvesNs684.AbelianHeightsNs8.finrank_abs_zmod_ne_zero_lem (c : F.AbelianHeightsNs8 X) {ψ} (h : ∀ σ, X.MatrixLinearNs944 σ ψ ψ) {x} (hx : X.map x = 0) {z : AlgebraicNumbers}
    (hz : e z = ψ (4 • x)) (s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K) (fix : ∀ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A, 4 ^ 2 • P = 0 → s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := SchemesCurvesNs286.T.prime_spectrum_ideal_prop_lem e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.convex_measure_le_lem_3732 (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by rw [← map_nsmul, o, hx])
  let τ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.abelian_heights_eq_lem_2238 (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem abelian_heights_prop_lem_610 [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K, IsPrimeLtPred12 n z)
    (good : ∀ (w : SchemesCurvesGaloisNs4.ArtinGaloisNs2550 K) (E : SchemesCurvesGaloisNs4.CoreArithmeticNs40 w), n < E.p → SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A w) {z : AlgebraicNumbers}
    (h : ∀ s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K, (∀ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) : IsPrimeLtPred12 n z := by
  intro p _ ι γ lt fr
  let E : CoreArithmeticNs40 (ArtinGaloisNs2322.prime_eventually_lem (ι.comp (algebraMap K AlgebraicNumbers))) := ⟨p, ι, fun _ => Iff.rfl⟩
  let s : SchemesCurvesGaloisNs4.CoreArithmeticNs92 K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ CoreArithmeticNs1746 (ArtinGaloisNs2322.prime_eventually_lem (ι.comp (algebraMap K AlgebraicNumbers))) (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.val_iff_lem_74 _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open private WittSubspaceNs1084.tensorLiouvilleDef_10 WittSubspaceNs1084.schemes_curves_iff_lem_212 from Proofs.SchemesCurves.CoreArithmeticNs2522MatrixEq1502 in
open CategoryTheory in
theorem ArtinGaloisNs2698.ArtinGaloisNs138.schemes_curves_prop_lem_350 {m : ℕ} {C : ArtinGaloisNs2698 g k m} {A' : SchemesCurvesGaloisNs4.SchemesCurvesNs602 K} (h : C.ArtinGaloisNs138 A')
    (i : Isomorphic A A') : C.ArtinGaloisNs138 A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : SchemesCurvesGaloisNs4.CoreArithmeticNs1034 A, (φ P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f.hom.left := fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨WittSubspaceNs1084.tensorLiouvilleDef_10 c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [WittSubspaceNs1084.schemes_curves_iff_lem_212 c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (WittSubspaceNs1084.schemes_curves_iff_lem_212 c f _ y).2 ?_⟩
    have : P.artinGaloisDef_16 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end CoreArithmeticNs2522
