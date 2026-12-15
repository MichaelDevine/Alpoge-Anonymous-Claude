module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace ArtinGaloisLinearNs

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def artinGaloisDef_1012 : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.value_2 a o ξ D
  map_add' D D' := by
    funext a
    simp [PolynomialRingsNs1216.value_2, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [PolynomialRingsNs1216.value_2, Finset.mul_sum, mul_left_comm]

theorem artin_galois_eq_lem_5058 (D : Derivation E K K) (a : Fin ω.g) : artinGaloisDef_1012 ω o ξ D a = ω.value_2 a o ξ D := rfl

variable {ω o ξ}

theorem combinatorics_graph_eq_lem_2070 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value_2 a o ξ ⇑(D - D') = ω.value_2 a o ξ D - ω.value_2 a o ξ D' :=
  congrFun (map_sub (artinGaloisDef_1012 (E := E) ω o ξ) D D') a

theorem schemes_curves_eq_lem_556 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value_2 a o ξ ⇑(D + D') = ω.value_2 a o ξ D + ω.value_2 a o ξ D' :=
  congrFun (map_add (artinGaloisDef_1012 (E := E) ω o ξ) D D') a

theorem artin_galois_eq_lem_422 (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.value_2 a o ξ u) - u (ω.value_2 a o ξ t) = ω.value_2 a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem artin_galois_eq_lem_772 (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (artinGaloisDef_1012 ω o ξ u a)) = artinGaloisDef_1012 ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (artinGaloisDef_1012 ω o ξ D a)) = artinGaloisDef_1012 ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := artin_galois_eq_lem_422 hC h D u a
  have h2 := congrFun hs a
  simp only [artin_galois_eq_lem_5058] at h1 h2 ⊢
  rw [combinatorics_graph_eq_lem_2070, ← h1, ← h2]
  ring

theorem artin_galois_eq_lem_1200 (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) {D : Derivation E K K} :
    MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (artinGaloisDef_1012 ω o ξ D a)) = artinGaloisDef_1012 ω o ξ s :=
  ⟨fun hD t => artin_galois_eq_lem_772 hC h (hD t), fun hD u => artin_galois_eq_lem_772 hC h (hD u)⟩

theorem artin_galois_prop_lem_2464 (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) {D u s : Derivation E K K}
    (hD : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D) (hu : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) u)
    (hs : (fun a => D (artinGaloisDef_1012 ω o ξ u a)) = artinGaloisDef_1012 ω o ξ s) : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) s := by
  rw [artin_galois_eq_lem_1200 hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨witt_subspace_eq_lem_2272, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + witt_subspace_eq_lem_2272, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have matrix_linear_eq_lem_9940 := congrFun h3 a
  have sum_eq_lem_1098 := congrFun hs a
  simp only [artin_galois_eq_lem_5058] at e1 e2 matrix_linear_eq_lem_9940 sum_eq_lem_1098 ⊢
  rw [schemes_curves_eq_lem_556, ← sum_eq_lem_1098, ← e2, ← e1, ← matrix_linear_eq_lem_9940, Derivation.commutator_apply]
  ring

def submoduleDef_16 (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem artin_galois_mem_of_sum_lem (he : ∀ s, e s ∈ V) (h_mem_hyp_2074 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [h_mem_hyp_2074 x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem artin_galois_eq_zero_of_sum_lem_2 (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (h_mem_hyp_2074 : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [h_mem_hyp_2074 _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem matrix_linear_eq_lem_11204 [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem matrix_linear_prop_of_finrank_submodule_lem_2 [CharZero E] (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, h_mem_hyp_2074⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (LinearMap.range (artinGaloisDef_1012 (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine artin_galois_eq_zero_of_sum_lem_2 he hδ h_mem_hyp_2074 D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := artin_galois_mem_of_sum_lem he h_mem_hyp_2074 D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine MatrixLinearNs1930.matrix_linear_prop_lem_2136 fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem artin_galois_eq_lem_10110 (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem artin_galois_prop_of_sum_lem_18 [CharZero k] (h_step_hyp_62672 : PolynomialRingsNs430) (hρ : Homogeneous2 ρ) (hC : ω.Closed2) [IsAlgClosed E]
    (h : ω.IsAbelianHeightsEqZeroPred8 o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (h_step_hyp_22746 : ∀ f, (∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    IsSubmoduleIffPred24 (artinGaloisDef_1012 (E := E) ω o ξ) (MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (submoduleDef_16 hC h).map (artinGaloisDef_1012 (E := E) ω o ξ) := ⟨_, rfl⟩
  have h_iff_hyp_44 : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_iff_hyp_44 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_iff_hyp_44 _).2 ⟨s, artin_galois_prop_lem_2464 hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, h_mem_hyp_2074⟩ := MatrixLinearNs1930.submodule_exists_lem_8 W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    h_step_hyp_22746 _ fun D hD => artin_galois_eq_zero_of_sum_lem_2 he hδ h_mem_hyp_2074 D (hstab D hD) s a
  have h_step_hyp_14332 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨PolynomialRingsNs280, h_step_hyp_24056⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) D'
    obtain ⟨sumDef_628, h_norm_ne_zero_hyp_4⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have h_step_hyp_30784 : ∀ a, D' (sumDef_628 a) = -μ a := by
      intro a
      rw [h_norm_ne_zero_hyp_4, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_submodule_eq_hyp_12 : ∀ x ∈ W, ∑ a, algebraMap C K (sumDef_628 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (h_mem_hyp_2074 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_norm_ne_zero_hyp_4, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (sumDef_628 a) * ω.value_2 a o ξ PolynomialRingsNs280 := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.value_2 a o ξ v := by
      intro v
      obtain ⟨zmodDef_278, h_le_hyp_5604⟩ : ∃ zmodDef_278 : Derivation E K K, ⇑zmodDef_278 = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have h_step_hyp_25646 : ∀ f ∈ C, zmodDef_278 f = 0 := fun f hf => by
        rw [h_le_hyp_5604]
        exact v.map_algebraMap ⟨f, hf⟩
      have h_card_hyp_180 : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) zmodDef_278 := (hN zmodDef_278).2 h_step_hyp_25646
      have h_step_hyp_47926 : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) ⁅zmodDef_278, PolynomialRingsNs280⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_step_hyp_25646 f hf, map_zero, sub_zero]
        have : PolynomialRingsNs280 f = algebraMap C K (D' ⟨f, hf⟩) := h_step_hyp_24056 ⟨f, hf⟩
        rw [this]
        exact h_step_hyp_25646 _ (SetLike.coe_mem _)
      have hw1 := h_submodule_eq_hyp_12 _ ((h_iff_hyp_44 _).2 ⟨zmodDef_278, h_card_hyp_180, rfl⟩)
      have core_arithmetic_exists_lem_718 := h_submodule_eq_hyp_12 _ ((h_iff_hyp_44 _).2 ⟨_, h_step_hyp_47926, rfl⟩)
      simp only [artin_galois_eq_lem_5058] at hw1 core_arithmetic_exists_lem_718
      have matrix_linear_exists_lem_288 : ∀ a, v (algebraMap C K (sumDef_628 a) * ω.value_2 a o ξ PolynomialRingsNs280) =
          PolynomialRingsNs280 (algebraMap C K (sumDef_628 a) * ω.value_2 a o ξ zmodDef_278) + μ a • ω.value_2 a o ξ zmodDef_278 +
            algebraMap C K (sumDef_628 a) * ω.value_2 a o ξ ⇑(⁅zmodDef_278, PolynomialRingsNs280⁆ : Derivation E K K) := by
        intro a
        have hc := artin_galois_eq_lem_422 hC h zmodDef_278 PolynomialRingsNs280 a
        have hl : PolynomialRingsNs280 (algebraMap C K (sumDef_628 a)) = -algebraMap C K (μ a) := by rw [h_step_hyp_24056, h_step_hyp_30784, map_neg]
        rw [h_le_hyp_5604] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have zmodDef_48 : ∀ a, ω.value_2 a o ξ zmodDef_278 = ω.value_2 a o ξ v := fun a => by rw [h_le_hyp_5604]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => matrix_linear_exists_lem_288 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, core_arithmetic_exists_lem_718, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [zmodDef_48]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := h_step_hyp_62672 k r ι ρ hρ ω C K o ξ h (artin_galois_eq_lem_10110 C hξ) s0 μ key
    obtain ⟨D, hD, h_step_hyp_47186⟩ := (h_iff_hyp_44 _).1 (he t)
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := MatrixLinearNs1930.prime_spectrum_ideal_prop_lem (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext core_arithmetic_eq_lem_15176
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.value_2 a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have matrix_linear_eq_zero_lem_1192 : ∀ a, ω.value_2 a o ξ D = e t a := fun a => congrFun h_step_hyp_47186 a
      simp only [matrix_linear_eq_zero_lem_1192, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' matrix_linear_eq_zero_lem_1192 using fun s a => matrix_linear_eq_lem_11204 (C := C)
    (MatrixLinearNs1930.matrix_linear_prop_lem_2136 (K := C) fun D' => h_step_hyp_14332 D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, matrix_linear_eq_zero_lem_1192]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := h_mem_hyp_2074 _ ((h_iff_hyp_44 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (h_iff_hyp_44 t).1 (hle ht)

end Main

end ArtinGaloisLinearNs

theorem artin_galois_eq_lem_6642 : ArtinGaloisLinearNs := by
  intro h_step_hyp_62672 k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, h_step_hyp_22746⟩ := ArtinGaloisLinearNs.matrix_linear_prop_of_finrank_submodule_lem_2 (E := E) hC h
  exact ⟨ArtinGaloisLinearNs.artin_galois_prop_of_sum_lem_18 h_step_hyp_62672 hρ hC h hξ C hN h_step_hyp_22746, C, hN, h_step_hyp_22746⟩

end Corollaries.LogCotangent
