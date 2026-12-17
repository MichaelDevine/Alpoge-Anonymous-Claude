import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Derivation.DerivationMvpolySubmodule

namespace AuxNs6572
namespace DerivationMvpolyNs37

open AuxNs1605

private theorem mem_of_derivation_mvpoly_lem_2 {k : Type*} [CommRing k] {ι : Type*} [Finite ι]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (X : Set S) (K : Ideal S)
    (h : ∀ i : ι, ∀ x ∈ X, derivationDef_29 k ι S i x ∈ K)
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
  have h_step_26873 : (⊤ : Submodule S (Derivation k S S)) ≤ N := by
    rw [← derivation_submodule_eq_lem_2 k ι S, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hDN : D ∈ N := h_step_26873 Submodule.mem_top
  exact hDN x hx

section

variable (k : Type*) [CommRing k] (L : Type*) [CommRing L] [Algebra k L]
  (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S' : Type*) [CommRing S'] [Algebra L S'] [Algebra (MvPolynomial ι L) S']
  [IsScalarTower L (MvPolynomial ι L) S'] [Algebra.FormallyEtale (MvPolynomial ι L) S']
  [Algebra k S'] [IsScalarTower k L S']

theorem eq_of_alg_hom_lem_11 (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (i : ι) (f : S) :
    derivationDef_29 L ι S' i (φ f) = φ (derivationDef_29 k ι S i f) := by
  let _ : Algebra S S' := φ.toRingHom.toAlgebra
  have h_step_5677 : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have aux_sym_2955 : ∀ (s : S) (x : S'), s • x = φ s * x := fun _ _ => rfl
  have h_step_22456 : ∀ (c : k) (x : S), φ (c • x) = c • φ x := by
    intro c x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, φ.commutes]
  have hcomp : ∀ (c : k) (y : S'), c • y = (algebraMap k L c) • y := by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k L S']
  have h_step_39724 : ∀ x y : S', derivationDef_29 L ι S' i (x + y)
      = derivationDef_29 L ι S' i x + derivationDef_29 L ι S' i y :=
    fun x y => (derivationDef_29 L ι S' i).toLinearMap.map_add x y
  have h_step_15008 : ∀ x y : S, derivationDef_29 k ι S i (x + y)
      = derivationDef_29 k ι S i x + derivationDef_29 k ι S i y :=
    fun x y => (derivationDef_29 k ι S i).toLinearMap.map_add x y
  have h_step_45552 : ∀ (c : L) (y : S'), derivationDef_29 L ι S' i (c • y) = c • derivationDef_29 L ι S' i y :=
    fun c y => (derivationDef_29 L ι S' i).toLinearMap.map_smul c y
  have h_step_40036 : ∀ (c : k) (x : S), derivationDef_29 k ι S i (c • x) = c • derivationDef_29 k ι S i x :=
    fun c x => (derivationDef_29 k ι S i).toLinearMap.map_smul c x
  have h_step_11289 : ∀ (c : k) (y : S'),
      derivationDef_29 L ι S' i (c • y) = c • derivationDef_29 L ι S' i y := by
    intro c y
    rw [hcomp c y, h_step_45552, ← hcomp]
  let F₁ : S →ₗ[k] S' :=
    { toFun := fun s => derivationDef_29 L ι S' i (φ s)
      map_add' := by
        intro x y
        show derivationDef_29 L ι S' i (φ (x + y))
            = derivationDef_29 L ι S' i (φ x) + derivationDef_29 L ι S' i (φ y)
        rw [map_add, h_step_39724]
      map_smul' := by
        intro c x
        show derivationDef_29 L ι S' i (φ (c • x)) = c • derivationDef_29 L ι S' i (φ x)
        rw [h_step_22456, h_step_11289] }
  let F₂ : S →ₗ[k] S' :=
    { toFun := fun s => φ (derivationDef_29 k ι S i s)
      map_add' := by
        intro x y
        show φ (derivationDef_29 k ι S i (x + y))
            = φ (derivationDef_29 k ι S i x) + φ (derivationDef_29 k ι S i y)
        rw [h_step_15008, map_add]
      map_smul' := by
        intro c x
        show φ (derivationDef_29 k ι S i (c • x)) = c • φ (derivationDef_29 k ι S i x)
        rw [h_step_40036, h_step_22456] }
  let D₁ : Derivation k S S' := Derivation.mk' F₁ (by
    intro a b
    show derivationDef_29 L ι S' i (φ (a * b))
        = a • derivationDef_29 L ι S' i (φ b) + b • derivationDef_29 L ι S' i (φ a)
    rw [map_mul, (derivationDef_29 L ι S' i).leibniz]
    simp only [aux_sym_2955, smul_eq_mul])
  let D₂ : Derivation k S S' := Derivation.mk' F₂ (by
    intro a b
    show φ (derivationDef_29 k ι S i (a * b))
        = a • φ (derivationDef_29 k ι S i b) + b • φ (derivationDef_29 k ι S i a)
    rw [(derivationDef_29 k ι S i).leibniz]
    simp only [aux_sym_2955, smul_eq_mul, map_add, map_mul])
  have h_step_8983 : ∀ j : ι, D₁ (aux_sym_271 k ι S j) = D₂ (aux_sym_271 k ι S j) := by
    intro j
    show derivationDef_29 L ι S' i (φ (aux_sym_271 k ι S j)) = φ (derivationDef_29 k ι S i (aux_sym_271 k ι S j))
    rw [hφ j, aux_eq_lem_6856, aux_eq_lem_6856]
    split_ifs with hij
    · exact (map_one φ).symm
    · exact (map_zero φ).symm
  have hD : D₁ = D₂ := eq_of_derivation_mvpoly_lem_13 k ι S S' D₁ D₂ h_step_8983
  exact DFunLike.congr_fun hD f

theorem ideal_le_lem_29 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (J : Ideal S) :
    Ideal.map φ (idealDef_67 k J) ≤ idealDef_67 L (Ideal.map φ J) := by
  rw [Ideal.map_le_iff_le_comap, derivation_iff_of_ideal_lem]
  constructor
  · intro y hy
    rw [Ideal.mem_comap]
    exact le_of_ideal_lem_43 L (Ideal.map φ J) (Ideal.mem_map_of_mem φ hy)
  · intro D x hx
    have key : ∀ i : ι, ∀ y ∈ (J : Set S),
        derivationDef_29 k ι S i y ∈ Ideal.comap φ (idealDef_67 L (Ideal.map φ J)) := by
      intro i y hy
      rw [Ideal.mem_comap,
        ← eq_of_alg_hom_lem_11 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
      exact mem_of_derivation_ideal_lem_9 L (Ideal.map φ J) (derivationDef_29 L ι S' i)
        (Ideal.mem_map_of_mem φ (show y ∈ J from hy))
    exact mem_of_derivation_mvpoly_lem_2 (ι := ι) (J : Set S)
      (Ideal.comap φ (idealDef_67 L (Ideal.map φ J))) key D (show x ∈ (J : Set S) from hx)

theorem ideal_mem_of_alg_hom_lem (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (i : ι) (J : Ideal S)
    {g : S'} (hg : g ∈ Ideal.map φ J) :
    derivationDef_29 L ι S' i g ∈ Ideal.map φ (idealDef_67 k J) := by
  have hle : Ideal.map φ J ≤ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap]
    exact Ideal.subset_span ⟨y, hy, rfl⟩
  have h_step_13020 : Ideal.span (⇑φ '' (J : Set S)) ≤ Ideal.map φ (idealDef_67 k J) := by
    rw [Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact Ideal.mem_map_of_mem φ (le_of_ideal_lem_43 k J (show y ∈ J from hy))
  have hD : ∀ z ∈ (⇑φ '' (J : Set S)),
      derivationDef_29 L ι S' i z ∈ Ideal.map φ (idealDef_67 k J) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [eq_of_alg_hom_lem_11 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ i y]
    exact Ideal.mem_map_of_mem φ
      (mem_of_derivation_ideal_lem_9 k J (derivationDef_29 k ι S i) (show y ∈ J from hy))
  exact mem_of_derivation_ideal_lem_21 (derivationDef_29 L ι S' i) h_step_13020 hD (hle hg)

theorem ideal_le_lem_40 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (J : Ideal S) :
    idealDef_67 L (Ideal.map φ J) ≤ Ideal.map φ (idealDef_67 k J) := by
  rw [derivation_iff_of_ideal_lem]
  refine ⟨Ideal.map_mono (le_of_ideal_lem_43 k J), ?_⟩
  intro D g hg
  have key : ∀ i : ι, ∀ y ∈ ((Ideal.map φ J : Ideal S') : Set S'),
      derivationDef_29 L ι S' i y ∈ Ideal.map φ (idealDef_67 k J) := by
    intro i y hy
    exact ideal_mem_of_alg_hom_lem (k := k) (L := L) (ι := ι) (S := S) (S' := S')
      φ hφ i J (show y ∈ Ideal.map φ J from hy)
  exact mem_of_derivation_mvpoly_lem_2 (ι := ι) ((Ideal.map φ J : Ideal S') : Set S')
    (Ideal.map φ (idealDef_67 k J)) key D
    (show g ∈ ((Ideal.map φ J : Ideal S') : Set S') from hg)

theorem ideal_eq_lem_30 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (J : Ideal S) :
    Ideal.map φ (idealDef_67 k J) = idealDef_67 L (Ideal.map φ J) :=
  le_antisymm
    (ideal_le_lem_29 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)
    (ideal_le_lem_40 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ J)

theorem ideal_lem_20 [Fintype ι] (φ : S →ₐ[k] S')
    (hφ : ∀ i : ι, φ (aux_sym_271 k ι S i) = aux_sym_271 L ι S' i) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (idealDef_43 k r J) = idealDef_43 L r (Ideal.map φ J) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29, ← ih,
        DerivationMvpolyNs37.ideal_eq_lem_30 (k := k) (L := L) (ι := ι) (S := S) (S' := S') φ hφ]

end

end DerivationMvpolyNs37
end AuxNs6572
