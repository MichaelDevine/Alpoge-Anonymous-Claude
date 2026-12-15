import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8
import Proofs.MatrixLinear.MatrixLinearNs2PolynomialRingsEq

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ProjectiveVarieties
namespace MatrixLinearNs2
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → CombinatoricsGraphNs8 N A}
theorem convex_measure_mem_lem_12 (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem ideal_iff_lem_104 : ArtinGaloisNs2186 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (convex_measure_mem_lem_12 j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem deriv_sum_iff_lem (o : ArtinGaloisNs2186 (gen G) φ x) (w : Fin N → k) : w ∈ tangent_2 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (convex_measure_mem_lem_12 j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem det_eq_lem_316 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (mvpolyPolyMvpolyDef G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : CombinatoricsGraphNs8 N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → CombinatoricsGraphNs8 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => IsPolyCoeffNatDegNeZeroPred _ (h j) k
theorem matrix_linear_mem_lem_18 {f : CombinatoricsGraphNs8 N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (convex_measure_mem_lem_12 j)
theorem matrix_linear_mem_lem_724 {f : CombinatoricsGraphNs8 N A} (hf : f ∈ IsAbsExistsPred10 (gen G)) (k : ℕ) : homogeneousComponent k f ∈ IsAbsExistsPred10 (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := matrix_linear_mem_lem_18 h he (k + e)
  rw [mul_comm, IsPolyCoeffNatDegNeZeroPred f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem ideal_iff_lem_110 : gen (complexAnalyticDef_134 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem matrix_det_deriv_iff_lem {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : mvpolyPolyMvpolyDef (complexAnalyticDef_134 ψ G) ι κ = map ψ (mvpolyPolyMvpolyDef G ι κ) := by
  rw [mvpolyPolyMvpolyDef, mvpolyPolyMvpolyDef, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem ideal_iff_lem_28 {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 ψ G)) φ x ↔ ArtinGaloisNs2186 (gen G) (φ.comp ψ) x := by
  simp only [ideal_iff_lem_104, complexAnalyticDef_134, eval₂_map]
theorem matrix_linear_eq_lem_9038 {c : ℕ} (h : IdealStruct78 c G) : IdealStruct78 c (complexAnalyticDef_134 ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((ideal_iff_lem_28 ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (ideal_iff_lem_110 (G := G ∘ ι) ψ).ge ?_, by rwa [matrix_det_deriv_iff_lem, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end MatrixLinearNs2
open MatrixLinearNs2 in
theorem deriv_eq_lem_156 : IsDerivSumIffPred := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨ideal_iff_lem_104, fun o => ⟨deriv_sum_iff_lem o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => matrix_linear_mem_lem_18 h hf, fun f hf => matrix_linear_mem_lem_724 h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => det_eq_of_mvpoly_poly_lem_10 _ fun i j => (h _).pderiv, fun B _ ψ => ⟨ideal_iff_lem_110 ψ, fun c => matrix_det_deriv_iff_lem ψ, fun c => ⟨fun h k _ φ x o => ?_, matrix_linear_eq_lem_9038 ψ⟩, ?_⟩⟩
  · have r := artinGaloisDef_56 (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (deriv_sum_iff_lem o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [det_eq_lem_316]
    exact ⟨by omega, det_exists_lem_36 _ r', det_eq_zero_lem _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((ideal_iff_lem_28 ψ).1 o)
    exact ⟨ι, κ, by rwa [matrix_det_deriv_iff_lem, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, matrix_linear_eq_lem_9038 ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : ArtinGaloisNs2186 (gen (complexAnalyticDef_134 ψ G)) φ x := ⟨x0, hx⟩
    have o' := (ideal_iff_lem_28 ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [deriv_sum_iff_lem o, deriv_sum_iff_lem o']
    simp only [complexAnalyticDef_134, pderiv_map, eval₂_map]
end ProjectiveVarieties
