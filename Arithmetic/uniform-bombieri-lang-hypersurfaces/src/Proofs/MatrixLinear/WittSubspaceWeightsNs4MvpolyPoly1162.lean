module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4SubmodulePred8

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

variable (p : ℕ)

def mvpolyPolyDef_1162 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) : MvPolynomial (primeDef_180 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def mvpolyPolyDef_924 {s m : ℕ} (v : Fin s × Fin m) : primeDef_180 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem mvpoly_poly_eq_lem_1092 {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (mvpolyPolyDef_1162 p v : MvPolynomial (primeDef_180 s m) R) = monomial (mvpolyPolyDef_924 p v) 1 := by
  simp only [mvpolyPolyDef_1162, mvpolyPolyDef_924, X, monomial_pow, one_pow, Finsupp.smul_single_one, monomial_mul_monomial,
    mul_one]

theorem matrix_linear_eq_lem_8426 {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (logDef_18 p) (mvpolyPolyDef_924 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [mvpolyPolyDef_924, map_add, Finsupp.weight_apply, logDef_18, Fin.val_succ]
  ring

theorem supp_coeff_sum_mem_lem_16 {R : Type} [CommRing R] {s m : ℕ} (q : ArtinGaloisNs2104 R s m) :
    bind₁ (mvpolyPolyDef_1162 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • mvpolyPolyDef_924 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, mvpoly_poly_eq_lem_1092, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem coeff_mem_of_submodule_lem_4 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : ArtinGaloisNs2104 R s m) (hq : ∀ b, q.coeff b ∈ V) (a : primeDef_180 s m →₀ ℕ) :
    (bind₁ (mvpolyPolyDef_1162 p) q).coeff a ∈ V := by
  rw [supp_coeff_sum_mem_lem_16, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem matrix_linear_prop_lem_210 {R : Type} [CommRing R] {s m W : ℕ} (q : ArtinGaloisNs2104 R s m) (hW : PolynomialRingsNs1934 (wittMvpolyPolyDef_78 p) W q) :
    PolynomialRingsNs1934 (logDef_18 p) (2 * W) (bind₁ (mvpolyPolyDef_1162 p) q) := by
  intro a ha
  rw [supp_coeff_sum_mem_lem_16] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, matrix_linear_eq_lem_8426, smul_eq_mul, smul_eq_mul, wittMvpolyPolyDef_78]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4

theorem Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.prime_prop_lem_24 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittSubspaceEqPred870 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.mvpolyPolyDef_1162 p) q,
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.coeff_mem_of_submodule_lem_4 p V q hq,
    Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.matrix_linear_prop_lem_210 p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.mvpolyPolyDef_1162, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.wittDef_70, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]
