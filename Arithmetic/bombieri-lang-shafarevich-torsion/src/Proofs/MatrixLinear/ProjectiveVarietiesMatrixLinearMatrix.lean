import Proofs.MatrixLinear.ProjectiveVarietiesDefsCombinatoricsGraphNs8

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem MatrixLinearNs880.matrix_linear_prop_of_matrix_lem (lp : IsIdealPrimeIffPred2) {N c : ℕ} {K J : Type} [Field K] [IsAlgClosed K] (G : J → CombinatoricsGraphNs8 N K) (hG : IdealStruct78 c G)
    (f : CombinatoricsGraphNs8 N K) (h : ∀ x : Fin N → K, x ≠ 0 → (∀ j, eval x (G j) = 0) → eval x f = 0) : IsSaturated (gen G) f := by
  intro l
  have m : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  have r : X l * f ∈ (gen G).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    show eval x (X l * f) = 0
    rw [map_mul, eval_X]
    by_cases z : x = 0
    · rw [z, Pi.zero_apply, zero_mul]
    · rw [h x z fun j => hx _ (m j), mul_zero]
  let Q : Ideal (CombinatoricsGraphNs8 N K) := Submodule.comap (LinearMap.mulRight (CombinatoricsGraphNs8 N K) f) (gen G)
  have q : X l ∈ Q.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hx' : ∀ p : CombinatoricsGraphNs8 N K, p * f ∈ gen G → eval x p = 0 := fun p a => hx p a
    have on : ∀ p ∈ gen G, eval x p = 0 := fun p a => hx' p (Ideal.mul_mem_right _ _ a)
    show eval x (X l) = 0
    by_contra n
    obtain ⟨ι, κ, u, h1, h2⟩ := hG K (RingHom.id K) x ⟨fun z => n (by rw [z, eval_X, Pi.zero_apply]), on⟩
    replace h2 : eval x (u * mvpolyPolyMvpolyDef G ι κ) ≠ 0 := h2
    rw [map_mul] at h2
    obtain ⟨P, hP, e⟩ := lp N c K (G ∘ ι) κ x (fun i => on _ (m _)) (right_ne_zero_of_mul h2)
    have l1 : gen G ≤ P := Ideal.span_le.2 (Set.range_subset_iff.2 fun j => (e _).2 ⟨u, left_ne_zero_of_mul h2, h1 j⟩)
    have sqrtNormIntegralDef : gen (G ∘ ι) ≤ gen G := Ideal.span_mono (Set.range_comp_subset_range ι G)
    obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := (e _).1 (hP.radical_le_iff.2 l1 r)
    have z := hx' (v * X l) (by rw [mul_assoc]; exact sqrtNormIntegralDef core_arithmetic_eq_lem_15176)
    rw [map_mul] at z
    exact mul_ne_zero v0 n z
  exact q

theorem matrix_linear_eq_lem_998 : IsIdealIffPred12 → IsDerivSumIffPred → IsIdealCoeffSumExistsPred → IsIdealPrimeIffPred2 → PolynomialRingsDerivativeNs := by
  intro _ gb fb lp N c k J _ _ G hG f K _ _ φ h l
  let _ : Algebra k K := φ.toAlgebra
  obtain ⟨g1, -, -, artin_galois_eq_lem_10278⟩ := gb N k J G
  obtain ⟨e, he⟩ := MatrixLinearNs880.matrix_linear_prop_of_matrix_lem lp (complexAnalyticDef_134 φ G) (((artin_galois_eq_lem_10278 K φ).2.2.1 c).2 hG) (map φ f) (fun x z a => (eval_map φ x f).trans
    (h x ((g1 K φ x).1.2 ⟨z, fun j => (eval_map φ x (G j)).symm.trans (a j)⟩))) l
  refine ⟨e, (fb N k K (gen G)).1.le ?_⟩
  rw [(artin_galois_eq_lem_10278 K φ).1] at he
  show map φ (X l ^ e * f) ∈ (gen G).map (map φ)
  rwa [map_mul, map_pow, map_X]

end ProjectiveVarieties
