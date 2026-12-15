import Proofs.CoreArithmetic.CoreArithmeticUnitPart3
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSchemesCurvesNs918
import Proofs.PolynomialRings.SchemesCurvesNs536PolynomialRings1264
import Proofs.ArtinGalois.KArtinGaloisEqPart3
import Proofs.PolynomialRings.KConvexMeasureEq
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesEq
import Proofs.SchemesCurves.ArtinGaloisNs1956AddSchemesCurvesEq
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesMem
import Proofs.SchemesCurves.SchemesCurvesNs536ComplexAnalyticNs154
import Proofs.SchemesCurves.SchemesCurvesNs36AbsExistsMatrix
import Proofs.SchemesCurves.ArtinGaloisNs1956AddPolynomialRingsExists
import Proofs.SchemesCurves.SchemesCurvesNs36ComplexAnalyticNs64
import Proofs.CoreArithmetic.CoreArithmeticNs2300CoreArithmeticNs40

namespace CoreArithmeticNs1650.SchemesCurvesNs450

open CoreArithmeticNs1462
open ArtinGaloisNs790 SchemesCurvesNs36 Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem schemes_curves_eq_lem_1958 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : ArtinGaloisNs1088 A i) :
    ArtinGaloisNs1088.map A ψ' h' (ArtinGaloisNs1088.map A ψ h P) = ArtinGaloisNs1088.map A χ h'' P := by
  subst w
  apply ArtinGaloisNs1088.ext
  show CategoryTheory.CategoryStruct.comp (specMap ψ')
    (CategoryTheory.CategoryStruct.comp (specMap ψ) P.artinGaloisDef_16) = _
  rw [← CategoryTheory.Category.assoc, SchemesCurvesNs34.schemes_curves_eq_lem_1962]
  rfl

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits SchemesCurvesNs456 SchemesCurvesNs92 TensorProduct SchemesCurvesNs536
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem matrix_eq_lem_2392 {F : AlgClosureLoc10} {B : SchemesCurvesNs602 F} {φ : SchemesCurvesNs36.CoreArithmeticNs1034 A →+ SchemesCurvesNs36.CoreArithmeticNs1034 B} (h : SchemesCurvesNs918 φ) (a : ComplexAnalyticNs64 A) (b : ComplexAnalyticNs64 B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) AlgebraicNumbers, ∀ (e : AlgebraicNumbers →+* ℂ) σ σ' (p : e.comp (algebraMap K AlgebraicNumbers) = σ)
      (p' : e.comp (algebraMap F AlgebraicNumbers) = σ') (u : _ →+ ArtinGaloisNs1088 A σ) (v : _ →+ ArtinGaloisNs1088 B σ'), SchemesCurvesStruct78 a.t u → SchemesCurvesStruct78 b.t v →
        ∀ z, ArtinGaloisNs1956.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := schemes_curves_eq_lem_954 A
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ := a.exp (e₀.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F AlgebraicNumbers))
  obtain ⟨c, hc⟩ := C.matrix_linear_eq_lem_128 (C.schemes_curves_iff_lem_2.1 (u₀.map_zero ▸ h_ne_zero_hyp_810.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] AlgebraicNumbers)) ⟶ ArtinGaloisNs1956.IsPolynomialRingsExistsPred102 A := pullback.lift
    (coreArithmeticDef_62 (includeLeft (R := K) (S := K) (B := AlgebraicNumbers)).toRingHom ≫ mvpoly_poly_le_of_submodule_lem C.θ)
    (coreArithmeticDef_62 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show mvpoly_poly_le_of_submodule_lem C.θ ≫ A.X.hom = coreArithmeticDef_62 (algebraMap K C.S) from Over.w C.θ,
        ← schemes_curves_eq_lem_3266, ← schemes_curves_eq_lem_3266]
      exact congrArg coreArithmeticDef_62 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : AlgebraicNumbers →+* Ω) (P : ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers)))
      (w : C.S ⊗[K] AlgebraicNumbers →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.artinGaloisDef_16 = coreArithmeticDef_62 z ≫ mvpoly_poly_le_of_submodule_lem C.θ → (ArtinGaloisNs1956.ext h e rfl rfl P).artinGaloisDef_16 = coreArithmeticDef_62 w ≫ j ≫ ArtinGaloisNs1956.artinGaloisDef_16 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ ArtinGaloisNs1956.artinGaloisDef_16 h) (pullback.hom_ext ?_ ?_)
    · rw [ArtinGaloisNs1956.schemes_curves_eq_lem_216, Category.assoc, pullback.lift_fst, ← Category.assoc, ← schemes_curves_eq_lem_3266, h3]
      exact congrArg (coreArithmeticDef_62 · ≫ _) (RingHom.ext h1).symm
    · rw [ArtinGaloisNs1956.schemes_curves_eq_lem_1148, Category.assoc, pullback.lift_snd, ← schemes_curves_eq_lem_3266]
      exact congrArg coreArithmeticDef_62 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (coreArithmeticDef_62 (productMap ((Algebra.ofId K AlgebraicNumbers).comp C.o) (AlgHom.id K AlgebraicNumbers)).toRingHom ≫
      j ≫ ArtinGaloisNs1956.artinGaloisDef_16 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id AlgebraicNumbers) 0 _ ((Algebra.ofId K AlgebraicNumbers).comp C.o).toRingHom (by simp) (by simp)
      (congrArg mvpoly_poly_le_of_submodule_lem C.exp_norm_eq_lem), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (ArtinGaloisNs1088.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (coreArithmeticDef_62 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    diff_deriv_sum_eq_lem_2 (polynomial_rings_prop_lem_1264 C.o fun a => mvpoly_poly_eq_lem_2042 (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K AlgebraicNumbers), ?_⟩
  rintro e _ _ rfl rfl u v hu core_arithmetic_eq_lem_15176 z
  obtain ⟨L, M, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := hc _ _ u (schemes_curves_prop_lem_94 hu)
  obtain rfl := hu.deriv.unique sqrtNormIntegralDef
  obtain ⟨-, c2⟩ := val_mem_lem_76 core_arithmetic_le_lem_1308
  obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.diff_eventually_lem_4 (schemes_curves_prop_lem_94 hu)
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2⟩ : ∃ Y : _ → C.S ⊗[K] AlgebraicNumbers →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K AlgebraicNumbers)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, matrix_linear_mem_lem_1776 x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have h_val_hyp_172 : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← core_arithmetic_le_lem_1694, ← y2 x, ← map_mul]
    simp
  have IsWittSubspaceLtPred50 : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [h_val_hyp_172] using (matrix_linear_ne_zero_lem_38 a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have sumDef_200 : Y 0 = e.comp (productMap ((Algebra.ofId K AlgebraicNumbers).comp C.o) (AlgHom.id K AlgebraicNumbers)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [h_val_hyp_172, z0]
      | add a b h k => simp only [map_add, h, k]
  have h_eventually_hyp_96 : ∀ᶠ x in 𝓝 0, (((ArtinGaloisNs1956.ext h e rfl rfl).comp u) x).artinGaloisDef_16 = coreArithmeticDef_62 (Y x) ≫ j ≫ ArtinGaloisNs1956.artinGaloisDef_16 h :=
    matrix_linear_mem_lem_616.mono fun x hx => key e _ _ _ (core_arithmetic_le_lem_1694 x) (y2 x) hx
  have hw : ComplexAnalyticNs154 ((ArtinGaloisNs1956.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := diff_eventually_lem_8 _ IsWittSubspaceLtPred50 (h_eventually_hyp_96.self_of_nhds ▸ hs) s
    exact ⟨(linear_recurrence_eq_lem_486.and h_eventually_hyp_96).mono fun x hx => hx.2 ▸ hx.1,
      linear_recurrence_eq_lem_500.congr_of_eventuallyEq (h_eventually_hyp_96.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.artin_galois_prop_lem_1672 _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact core_arithmetic_eq_lem_15176.mem)).2.hasFDerivAt
  refine ((SchemesCurvesNs536.ideal_exists_of_prime_lem core_arithmetic_eq_lem_15176).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx, C.schemes_curves_eq_lem_1672])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (h_eventually_hyp_96.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y sumDef_200 y2 IsWittSubspaceLtPred50, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, core_arithmetic_le_lem_1694, ← k, SchemesCurvesNs856.t]

theorem schemes_curves_eq_zero_of_submodule_lem {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : CoreArithmeticNs2300.IsSubmoduleSubmoduleExistsPred2 u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end CoreArithmeticNs1650.SchemesCurvesNs450
