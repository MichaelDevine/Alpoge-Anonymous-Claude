import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves836

namespace SchemesCurvesNs936
namespace SchemesCurvesNs770

open SchemesCurvesNs228

private theorem schemes_curves_mem_of_mvpoly_poly_lem_8 {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, schemesCurvesDef_188 k ι S i x ∈ K)
    (D : Derivation k S S) {x : S} (hx : x ∈ X) : D x ∈ K := by
  classical
  let N : Submodule S (Derivation k S S) :=
    { carrier := {D : Derivation k S S | ∀ y ∈ X, D y ∈ K}
      add_mem' := by
        intro a b ha hb
        show ∀ y ∈ X, (a + b) y ∈ K
        intro y hy
        have hab : (a + b) y = a y + b y := rfl
        rw [hab]
        exact Ideal.add_mem K (ha y hy) (hb y hy)
      zero_mem' := by
        show ∀ y ∈ X, (0 : Derivation k S S) y ∈ K
        intro y _
        have h0 : (0 : Derivation k S S) y = 0 := rfl
        rw [h0]
        exact Ideal.zero_mem K
      smul_mem' := by
        intro c a ha
        show ∀ y ∈ X, (c • a) y ∈ K
        intro y hy
        have hc : (c • a) y = c * a y := rfl
        rw [hc]
        exact Ideal.mul_mem_left K _ (ha y hy) }
  have h_mem_hyp_2074 : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← submodule_eq_lem_246 k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := h_mem_hyp_2074 Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem schemes_curves_eq_lem_164 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (i : ι) (f : S) :
    schemesCurvesDef_188 L ι S' i (φ f) = φ (schemesCurvesDef_188 k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have h_step_hyp_6498 : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have supp_deg_mem_lem : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have h_step_hyp_25388 : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have h_step_hyp_44994 : ∀ x y : S', schemesCurvesDef_188 L ι S' i (x + y)
      = schemesCurvesDef_188 L ι S' i x + schemesCurvesDef_188 L ι S' i y :=
    fun x y => (schemesCurvesDef_188 L ι S' i).toLinearMap.map_add x y
  have h_eq_hyp_2612 : ∀ x y : S, schemesCurvesDef_188 k ι S i (x + y)
      = schemesCurvesDef_188 k ι S i x + schemesCurvesDef_188 k ι S i y :=
    fun x y => (schemesCurvesDef_188 k ι S i).toLinearMap.map_add x y
  have h_eq_hyp_7920 : ∀ (c : L) (y : S'), schemesCurvesDef_188 L ι S' i (c • y) = c • schemesCurvesDef_188 L ι S' i y :=
    fun c y => (schemesCurvesDef_188 L ι S' i).toLinearMap.map_smul c y
  have h_step_hyp_45354 : ∀ (c : k) (x : S), schemesCurvesDef_188 k ι S i (c • x) = c • schemesCurvesDef_188 k ι S i x :=
    fun c x => (schemesCurvesDef_188 k ι S i).toLinearMap.map_smul c x
  have h_step_hyp_12774 : ∀ (c : k) (y : S'),
      schemesCurvesDef_188 L ι S' i (c • y) = c • schemesCurvesDef_188 L ι S' i y := by
    intro c y
    rw [hcomp c y, h_eq_hyp_7920, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => schemesCurvesDef_188 L ι S' i (φ s)
      map_add' := by
        intro x y
        show schemesCurvesDef_188 L ι S' i (φ (x + y))
            = schemesCurvesDef_188 L ι S' i (φ x) + schemesCurvesDef_188 L ι S' i (φ y)
        rw [map_add, h_step_hyp_44994]
      map_smul' := by
        intro c x
        show schemesCurvesDef_188 L ι S' i (φ (c • x)) = c • schemesCurvesDef_188 L ι S' i (φ x)
        rw [h_step_hyp_25388, h_step_hyp_12774] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (schemesCurvesDef_188 k ι S i s)
      map_add' := by
        intro x y
        show φ (schemesCurvesDef_188 k ι S i (x + y))
            = φ (schemesCurvesDef_188 k ι S i x) + φ (schemesCurvesDef_188 k ι S i y)
        rw [h_eq_hyp_2612, map_add]
      map_smul' := by
        intro c x
        show φ (schemesCurvesDef_188 k ι S i (c • x)) = c • φ (schemesCurvesDef_188 k ι S i x)
        rw [h_step_hyp_45354, h_step_hyp_25388] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show schemesCurvesDef_188 L ι S' i (φ (a * b))
        = a • schemesCurvesDef_188 L ι S' i (φ b) + b • schemesCurvesDef_188 L ι S' i (φ a)
    rw [map_mul, (schemesCurvesDef_188 L ι S' i).leibniz]
    simp only [supp_deg_mem_lem, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (schemesCurvesDef_188 k ι S i (a * b))
        = a • φ (schemesCurvesDef_188 k ι S i b) + b • φ (schemesCurvesDef_188 k ι S i a)
    rw [(schemesCurvesDef_188 k ι S i).leibniz]
    simp only [supp_deg_mem_lem, smul_eq_mul, map_add, map_mul])
  have h_step_hyp_10212 : ∀ j : ι, D₁ (artinGaloisDef_50 k ι S j) = D₂ (artinGaloisDef_50 k ι S j) := by
    intro j
    show schemesCurvesDef_188 L ι S' i (φ (artinGaloisDef_50 k ι S j)) = φ (schemesCurvesDef_188 k ι S i (artinGaloisDef_50 k ι S j))
    rw [hφ j, schemes_curves_eq_lem_1696, schemes_curves_eq_lem_1696]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S S' D₁ D₂ h_step_hyp_10212
  exact DFunLike.congr_fun hD f

theorem ideal_le_lem_82 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (J : Ideal S) :
    Ideal.map φ (idealIdealDef_28 k J) ≤ idealIdealDef_28 L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, schemes_curves_mem_of_ideal_lem_114]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact schemes_curves_le_of_ideal_lem_54 L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        schemesCurvesDef_188 k ι S i y ∈ Ideal.comap φ (idealIdealDef_28 L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← schemes_curves_eq_lem_164 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact schemes_curves_mem_of_ideal_lem_52 L (Ideal.map φ J) (schemesCurvesDef_188 L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact schemes_curves_mem_of_mvpoly_poly_lem_8 (ι := ι) (J : Set S)
      (Ideal.comap φ (idealIdealDef_28 L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem ideal_mem_lem_182 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    schemesCurvesDef_188 L ι S' i g ∈ Ideal.map φ (idealIdealDef_28 k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have h_step_hyp_14776 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (idealIdealDef_28 k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (schemes_curves_le_of_ideal_lem_54 k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      schemesCurvesDef_188 L ι S' i z ∈ Ideal.map φ (idealIdealDef_28 k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [schemes_curves_eq_lem_164 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (schemes_curves_mem_of_ideal_lem_52 k J (schemesCurvesDef_188 k ι S i) (show y ∈ J from hy))
  exact schemes_curves_mem_of_ideal_lem_112 (schemesCurvesDef_188 L ι S' i) h_step_hyp_14776 hD (hle hg)

theorem ideal_le_lem_118 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (J : Ideal S) :
    idealIdealDef_28 L (Ideal.map φ J) ≤ Ideal.map φ (idealIdealDef_28 k J) := by
  rw [schemes_curves_mem_of_ideal_lem_114]
  refine ⟨Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      schemesCurvesDef_188 L ι S' i y ∈ Ideal.map φ (idealIdealDef_28 k J) := by
    intro i y hy
    exact ideal_mem_lem_182 (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact schemes_curves_mem_of_mvpoly_poly_lem_8 (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (idealIdealDef_28 k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem schemes_curves_prop_of_mvpoly_poly_lem_40 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (J : Ideal S) :
    Ideal.map φ (idealIdealDef_28 k J) = idealIdealDef_28 L (Ideal.map φ J) :=
  le_antisymm
    (ideal_le_lem_82 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (ideal_le_lem_118 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem schemes_curves_prop_of_mvpoly_poly_lem_66 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (idealAbsDef_12 k r J) = idealAbsDef_12 L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148, ← ih,
        SchemesCurvesNs770.schemes_curves_prop_of_mvpoly_poly_lem_40 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end SchemesCurvesNs770
end SchemesCurvesNs936
