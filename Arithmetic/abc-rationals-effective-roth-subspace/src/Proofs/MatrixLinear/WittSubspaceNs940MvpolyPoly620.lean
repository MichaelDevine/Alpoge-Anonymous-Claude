import Proofs.WittSubspace.WittSubspaceNs940CoreArithmeticNs1198

noncomputable section

namespace ExplicitBounds.WittSubspaceNs940

open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def mvpolyPolyDef_620 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) : primeDef_282 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 +
    Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

private def mvpolyPolyDef_722 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (primeDef_282 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

private theorem mvpoly_poly_eq_lem_2198 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (v : Fin s × Fin m) :
    (mvpolyPolyDef_722 p v : MvPolynomial (primeDef_282 s m) R) =
      monomial (mvpolyPolyDef_620 p v) 1 := by
  simp [mvpolyPolyDef_722, mvpolyPolyDef_620, X, monomial_pow, monomial_mul_monomial]

private theorem matrix_linear_eq_lem_11292 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (logDef_18 p) (mvpolyPolyDef_620 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [mvpolyPolyDef_620, logDef_18, Finsupp.weight_single]
  ring

private theorem supp_coeff_sum_mem_lem_28 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (q : mvpolyPolyDef_128 R s m) :
    bind₁ (mvpolyPolyDef_722 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • mvpolyPolyDef_620 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, bind₁_monomial, mvpoly_poly_eq_lem_2198, monomial_pow, one_pow,
    ← monomial_sum_one, C_mul_monomial, mul_one]

theorem prime_prop_lem_24 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    IsWittSubspaceEqPred870 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨bind₁ (mvpolyPolyDef_722 p) q, fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [supp_coeff_sum_mem_lem_28, coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [coeff_monomial]
    split_ifs
    exacts [hq b, V.zero_mem]
  · rw [supp_coeff_sum_mem_lem_28] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
    rw [Finset.mem_singleton.mp (support_monomial_subset hab)]
    calc _ = ∑ v ∈ b.support, b v * (2 * p ^ (v.2 + 1 : ℕ)) := by
          simp [map_sum, map_nsmul, matrix_linear_eq_lem_11292]
      _ ≤ 2 * ∑ v ∈ b.support, b v * wittSubspaceDef_150 p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
            _ ≤ _ := by rw [wittSubspaceDef_150]; gcongr; omega
      _ ≤ 2 * W := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using Nat.mul_le_mul_left 2 (hW b hb)
  · intro A _ _ f x u' u x' t hx' _ ht hxu
    have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by simpa using hxu
    have hinv : ∀ i, x' i = t i := fun i => by
      have h := hx' i
      rw [hcoeff i 0 (Nat.zero_le m)] at h
      linear_combination t i * h - x' i * (by simpa using ht i : t i * (u' i).coeff 0 = 1)
    rw [pow_zero, one_mul, ← coe_eval₂Hom, ← coe_eval₂Hom, eval₂Hom_bind₁]
    congr 2
    funext v
    simp [mvpolyPolyDef_722, logValue, hinv, hcoeff v.1 (v.2 + 1) v.2.isLt]

end ExplicitBounds.WittSubspaceNs940
