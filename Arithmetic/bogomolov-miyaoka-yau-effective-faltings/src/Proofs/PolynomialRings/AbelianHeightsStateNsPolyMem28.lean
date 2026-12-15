module
public import Proofs.PolynomialRings.AbelianHeightsStateNsSumMem590
public import Proofs.PolynomialRings.CoreArithmeticNs190ValueMatrixLinearEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190

private theorem poly_mem_lem_28 {K σ : Type} [Field K] (A : Subring K) (u : σ → K) (hu : ∀ i, u i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval u P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hu i)

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : AbelianHeightsStateNs r p γ K)
  {F : Type} [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F) {c : γ → F} {x : Fin (r + 1) → F}
  (hA : ∀ i, X.W i ∈ z.A) (h_submodule_hyp_62 : ∀ i, (X.W i)⁻¹ ∈ z.A) (zmodDef_48 : ∀ i, z.val (X.W i) = Sum.elim c x i)
include hA h_submodule_hyp_62 zmodDef_48

theorem polynomial_rings_mem_lem_140 (l : Fin (r + 1)) : z.val (X.polynomialRingsDef_44 l) = x l := zmodDef_48 (.inr l)

theorem polynomial_rings_mem_of_val_lem_8 (b l : Fin (r + 1)) : X.artin_galois_eq_lem_56 b l ∈ z.A := by
  rw [artin_galois_eq_lem_56, div_eq_mul_inv]; exact mul_mem (hA _) (h_submodule_hyp_62 _)

theorem artin_galois_mem_lem_1264 (b l : Fin (r + 1)) : z.val (X.artin_galois_eq_lem_56 b l) = polynomialRingsDef_758 x b l := by
  rw [artin_galois_eq_lem_56, div_eq_mul_inv, polynomialRingsDef_44, polynomialRingsDef_44, artin_galois_mem_lem_24 z (hA (.inr l)) (h_submodule_hyp_62 (.inr b)), zmodDef_48 (.inr l), polynomialRingsDef_758, div_eq_mul_inv]
  show _ = x l * (x b)⁻¹
  by_cases hb : X.polynomialRingsDef_44 b = 0
  · have hxb : x b = 0 := by rw [← X.polynomial_rings_mem_lem_140 z hA h_submodule_hyp_62 zmodDef_48, hb, artin_galois_eq_zero_lem_6]
    rw [show X.W (.inr b) = 0 from hb, inv_zero, artin_galois_eq_zero_lem_6, hxb, inv_zero]
    rfl
  · rw [(abs_ne_zero_lem z (hA _) (h_submodule_hyp_62 _) hb).1, zmodDef_48 (.inr b)]
    rfl

theorem coeff_mem_lem_180 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.coreArithmeticDef_646 b ε l ∈ z.A := by
  unfold coreArithmeticDef_646; split_ifs
  · exact add_mem (one_mem _) (X.polynomial_rings_mem_of_val_lem_8 z hA h_submodule_hyp_62 zmodDef_48 b l)
  · exact X.polynomial_rings_mem_of_val_lem_8 z hA h_submodule_hyp_62 zmodDef_48 b l

theorem polynomial_rings_eq_lem_5072 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.coreArithmeticDef_646 b ε l) = X.polynomialRingsDef_1056 x b ε l := by
  unfold coreArithmeticDef_646 polynomialRingsDef_1056; split_ifs
  · rw [artin_galois_mem_lem_22 z (one_mem _) (X.polynomial_rings_mem_of_val_lem_8 z hA h_submodule_hyp_62 zmodDef_48 b l), tensor_liouville_eq_zero_lem_2, X.artin_galois_mem_lem_1264 z hA h_submodule_hyp_62 zmodDef_48]
  · exact X.artin_galois_mem_lem_1264 z hA h_submodule_hyp_62 zmodDef_48 b l

theorem polynomial_rings_mem_lem_542 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : X.mvpolyPolyIdealDef b ε l ∈ z.A := by
  unfold mvpolyPolyIdealDef; split_ifs
  · exact one_mem _
  · exact X.coeff_mem_lem_180 z hA h_submodule_hyp_62 zmodDef_48 b ε l

theorem polynomial_rings_eq_lem_4122 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    z.val (X.mvpolyPolyIdealDef b ε l) = X.primeValDef x b ε l := by
  unfold mvpolyPolyIdealDef primeValDef; split_ifs
  · exact tensor_liouville_eq_zero_lem_2 z
  · exact X.polynomial_rings_eq_lem_5072 z hA h_submodule_hyp_62 zmodDef_48 b ε l

theorem witt_subspace_mem_of_submodule_lem (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) : X.coeff b i l ∈ z.A := by
  refine poly_mem_lem_28 z.A _ (fun a => ?_) _
  rcases a with j | j
  · exact hA _
  · exact X.polynomial_rings_mem_of_val_lem_8 z hA h_submodule_hyp_62 zmodDef_48 b j

theorem coeff_eq_lem_296 (b : Fin (r + 1)) (i : Fin p) (l : Fin (r + 1)) :
    z.val (X.coeff b i l) = X.polynomialRingsDef_182 c x b i l := by
  have hm : ∀ a, Sum.elim (fun j => X.W (.inl j)) (X.artin_galois_eq_lem_56 b) a ∈ z.A := fun a => by
    rcases a with j | j
    · exact hA _
    · exact X.polynomial_rings_mem_of_val_lem_8 z hA h_submodule_hyp_62 zmodDef_48 b j
  have he : (fun a => z.val (Sum.elim (fun j => X.W (.inl j)) (X.artin_galois_eq_lem_56 b) a)) = Sum.elim c (polynomialRingsDef_758 x b) := by
    funext a
    rcases a with j | j
    · exact zmodDef_48 (.inl j)
    · exact X.artin_galois_mem_lem_1264 z hA h_submodule_hyp_62 zmodDef_48 b j
  rw [coeff, (mvpoly_poly_mem_lem_304 z _ hm _).2, polynomialRingsDef_182, he]

theorem polynomial_rings_eq_lem_6396 (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    z.val (X.matrixDef_10 b ε φ a) = X.artinGaloisDef_1526 c x b ε φ a := by
  rcases a with j | t
  · exact zmodDef_48 (.inl j)
  · exact X.polynomial_rings_eq_lem_5072 z hA h_submodule_hyp_62 zmodDef_48 b ε (φ t)

theorem prod_eq_of_sum_lem_32 (hX : X.MatrixLinearNs104 g) {deriv_sum_eq_of_coeff_lem : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (diff_deriv_eq_lem_12 : X.AbelianHeightsStruct226 deriv_sum_eq_of_coeff_lem)
    (matrix_eq_zero_lem_168 : ∀ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 β.1 β.2.1 β.2.2) ∈ z.A)
    (b : Fin (r + 1)) (hb : x b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    z.val (X.f s) = ∑ φ : X.T → Fin (r + 1), (∏ t, X.polynomialRingsDef_182 c x b (X.J s t) (φ t) * X.primeValDef x b ε (φ t)) *
      (∏ j : X.U, c j) * z.val (Arithmetic2.V.abelianHeightsDef_608 (fun a => deriv_sum_eq_of_coeff_lem a) (X.matrixDef_10 b ε φ)) := by
  have h_mem_hyp_2296 : X.polynomialRingsDef_44 b ≠ 0 := fun h => hb (by rw [← X.polynomial_rings_mem_lem_140 z hA h_submodule_hyp_62 zmodDef_48, h, artin_galois_eq_zero_lem_6])
  have hP : ∀ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.mvpolyPolyIdealDef b ε (φ t)) ∈ z.A := fun φ =>
    prod_mem fun t _ => mul_mem (X.witt_subspace_mem_of_submodule_lem z hA h_submodule_hyp_62 zmodDef_48 _ _ _) (X.polynomial_rings_mem_lem_542 z hA h_submodule_hyp_62 zmodDef_48 _ _ _)
  have hU : (∏ j : X.U, X.W (.inl j)) ∈ z.A := prod_mem fun j _ => hA _
  rw [X.coeff_prod_eq_of_sum_lem_2 hX diff_deriv_eq_lem_12 b h_mem_hyp_2296 ε s, sum_mem_lem_4 z _ _ fun φ => mul_mem (mul_mem (hP φ) hU) (matrix_eq_zero_lem_168 (b, ε, φ))]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [artin_galois_mem_lem_24 z (mul_mem (hP φ) hU) (matrix_eq_zero_lem_168 (b, ε, φ)), artin_galois_mem_lem_24 z (hP φ) hU,
    prod_mem_lem_162 z _ _ fun t => mul_mem (X.witt_subspace_mem_of_submodule_lem z hA h_submodule_hyp_62 zmodDef_48 _ _ _) (X.polynomial_rings_mem_lem_542 z hA h_submodule_hyp_62 zmodDef_48 _ _ _),
    prod_mem_lem_162 z _ _ fun j => hA _]
  congr 2
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [artin_galois_mem_lem_24 z (X.witt_subspace_mem_of_submodule_lem z hA h_submodule_hyp_62 zmodDef_48 _ _ _) (X.polynomial_rings_mem_lem_542 z hA h_submodule_hyp_62 zmodDef_48 _ _ _),
      X.coeff_eq_lem_296 z hA h_submodule_hyp_62 zmodDef_48, X.polynomial_rings_eq_lem_4122 z hA h_submodule_hyp_62 zmodDef_48]
  · exact Finset.prod_congr rfl fun j _ => zmodDef_48 _

end Corollaries.LogCotangent.WittSubspaceNs874.AbelianHeightsStateNs
