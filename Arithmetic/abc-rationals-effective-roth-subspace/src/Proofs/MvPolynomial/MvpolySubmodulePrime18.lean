import Proofs.WittVector.WittMvpolySubmoduleDefs3

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

private def finsuppDef_25 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) : optionDef_147 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 +
    Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

private def mvpolyDef_162 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (optionDef_147 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

private theorem mvpoly_lem_266 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (v : Fin s × Fin m) :
    (mvpolyDef_162 p v : MvPolynomial (optionDef_147 s m) R) =
      monomial (finsuppDef_25 p v) 1 := by
  simp [mvpolyDef_162, finsuppDef_25, X, monomial_pow, monomial_mul_monomial]

private theorem finsupp_eq_lem_144 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (aux_sym_1565 p) (finsuppDef_25 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppDef_25, aux_sym_1565, Finsupp.weight_single]
  ring

private theorem coeff_sum_mem_lem_6 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (q : mvpolyDef_24 R s m) :
    bind₁ (mvpolyDef_162 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppDef_25 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, bind₁_monomial, mvpoly_lem_266, monomial_pow, one_pow,
    ← monomial_sum_one, C_mul_monomial, mul_one]

theorem prime_lem_18 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    auxDef_7571 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨bind₁ (mvpolyDef_162 p) q, fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [coeff_sum_mem_lem_6, coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [coeff_monomial]
    split_ifs
    exacts [hq b, V.zero_mem]
  · rw [coeff_sum_mem_lem_6] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
    rw [Finset.mem_singleton.mp (support_monomial_subset hab)]
    calc _ = ∑ v ∈ b.support, b v * (2 * p ^ (v.2 + 1 : ℕ)) := by
          simp [map_sum, map_nsmul, finsupp_eq_lem_144]
      _ ≤ 2 * ∑ v ∈ b.support, b v * auxDef_1566 p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
            _ ≤ _ := by rw [auxDef_1566]; gcongr; omega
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
    simp [mvpolyDef_162, auxDef_5937, hinv, hcoeff v.1 (v.2 + 1) v.2.isLt]

end aux_sym_4781.aux_sym_8528
