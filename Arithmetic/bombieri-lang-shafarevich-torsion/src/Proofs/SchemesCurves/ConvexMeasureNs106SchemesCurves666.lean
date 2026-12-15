import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.SchemesCurves.SchemesCurvesNs954SchemesCurvesEq
import Proofs.WittSubspace.ConvexMeasureNs106ConvexMeasure42
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758
import Proofs.ArtinGalois.PolynomialRingsNs410ArtinGaloisEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ConvexMeasureNs106
open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 PolynomialRingsNs410 Additive
open Arithmetic2.AbelianHeights (AbelianVariety)
open Arithmetic2.AbelianHeights.AbelianVariety (sectionValue)
theorem schemesCurvesDef_666 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : sectionValue P U s = SchemesCurvesNs36.ev P U s := rfl
variable {K : Ground} {A : AbelianVariety K} {ι G : Type} (c : SchemesCurvesNs6 A.toOver ι)
theorem val_iff_lem_392 {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.ArtinGaloisNs1958 P fun i => SchemesCurvesNs36.ev P (c.U j) (c.t j i) :=
  have o : SchemesCurvesNs36.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← schemesCurvesDef_666, SchemesCurvesNs954.schemes_curves_eq_zero_lem_168 P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * SchemesCurvesNs36.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def IsCoreArithmeticEqPred10 {m : ℕ} (σ : Fin m ≃ ι) : AbelianHeightsNs2 A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => SchemesCurvesNs36.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => SchemesCurvesNs36.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact SchemesCurvesNs6.ArtinGaloisNs1958.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (val_iff_lem_392 c h) ((congrArg (c.ArtinGaloisNs1958 (toMul P').left) w).mpr (val_iff_lem_392 c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : CoreArithmeticNs1034 A ≃+ G) (co : ∀ P : CoreArithmeticNs1034 A, c.ArtinGaloisNs1958 P.artinGaloisDef_16 (x (θ P)))
include co
theorem matrix_linear_eq_of_matrix_lem_4 {m : ℕ} (σ : Fin m ≃ ι) (y : CoreArithmeticNs1034 A → Fin m → Q) (hy : SchemesCurvesNs954 (IsCoreArithmeticEqPred10 c σ) y) (P : CoreArithmeticNs1034 A) : ConvexMeasureNs1122 (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem linear_recurrence_le_lem (a : G) (h : ArtinGaloisNs2824 K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, h_step_hyp_48574, r, abelianHeightsDef_526, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (SchemesCurvesNs6.ArtinGaloisNs1958.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r abelianHeightsDef_526)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, h_step_hyp_48574 i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (SchemesCurvesNs36.ArtinGaloisNs1088.ext w)⟩
theorem den [Fintype ι] (S : Set (WittSubspaceNs42 A)) (hS : ∀ b, b ∈ core_arithmetic_eq_lem_154 x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, IsSumExistsPred2 P O := by
  obtain ⟨z, matrix_linear_mem_lem_1936⟩ := n
  obtain ⟨j, mvpoly_poly_mem_lem_158⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, IsSchemesCurvesNeZeroPred10⟩ := (c.mvpolyPolyIdealDef_66 j).exists_basicOpen_le (V := O) ⟨z, matrix_linear_mem_lem_1936⟩ mvpoly_poly_mem_lem_158
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := ideal_mem_of_mvpoly_poly_lem (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, IsSchemesCurvesNeZeroPred10⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := sum_eq_lem_32 (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : CoreArithmeticNs1034 A, q ⬝ᵥ prod_eq_lem_2 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 (c := c) (co P) j
    have w : ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.U j → (q ⬝ᵥ prod_eq_lem_2 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (SchemesCurvesNs836.mvpoly_poly_tot_deg_iff_lem_10 m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (SchemesCurvesNs954.mono P.artinGaloisDef_16 (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (SchemesCurvesNs954.schemes_curves_iff_lem_34 P O).1 (SchemesCurvesNs954.mono (up A P).artinGaloisDef_16 le ((key _).1 n))⟩
end CanonicalHeights.P.ConvexMeasureNs106

open CanonicalHeights.P.ConvexMeasureNs106 in
theorem CanonicalHeights.P.polynomialRingsDef_42 : CanonicalHeights.IsSchemesCurvesExistsPred78 := by
  intro k _ ι G _ _ x L matrix_linear_eq_lem_2250 iL inj tac_step_34 complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ex
  obtain ⟨_, matrix_linear_le_lem_2338⟩ := arithmeticAction (L := L) matrix_linear_eq_lem_2250.ne matrix_linear_eq_lem_2250.add (ArtinGaloisNs790.CoreArithmeticNs92 k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := PolynomialRingsNs410.SchemesCurvesNs44.artin_galois_exists_lem_20 (k := k) (x := x) ⟨⟨0⟩, matrix_linear_eq_lem_2250.ne, fun a b r e => inj a b ⟨r, fun z => matrix_linear_eq_lem_2250.ne a (by rw [e, z, zero_smul]), e⟩, matrix_linear_le_lem_2338,
    fun y n h => (tac_step_34 y n h).imp fun a u => u.imp fun _ v => v.2, complex_analytic_eq_zero_of_mvpoly_poly_lem_12⟩ (witt_subspace_eq_of_mvpoly_poly_lem_350 (L := L) matrix_linear_eq_lem_2250.ne matrix_linear_eq_lem_2250.add)
  let A : Arithmetic2.AbelianHeights.AbelianVariety k := ⟨X, g, p, i⟩
  exact ⟨A, IsCoreArithmeticEqPred10 (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, matrix_linear_eq_of_matrix_lem_4 (A := A) c θ co _, linear_recurrence_le_lem (A := A) c θ co, den (A := A) c θ co⟩
