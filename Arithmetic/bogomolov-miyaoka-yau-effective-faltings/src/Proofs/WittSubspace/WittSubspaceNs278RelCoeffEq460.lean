import Proofs.WittSubspace.CoreArithmeticNs6DefsSum32

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (AlgClosureLoc6 p) S]

theorem coeff_eq_lem_460 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem coeff_eq_of_witt_prime_lem_8 (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem witt_coeff_eq_lem_94 (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem coeff_eq_of_witt_prime_lem_12 (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : WittSubspaceNs846) (hp : p ≠ 2)
include hs hp

theorem coeff_eq_of_witt_prime_lem_2 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (sumDef_32 p) :=
  ((hs p hp).2 S x y).1

theorem coeff_eq_lem_14 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem coeff_eq_of_witt_lem_34 (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (sumDef_32 p) := by
  rw [sub_eq_add_neg, coeff_eq_of_witt_prime_lem_2 hs hp, ((hs p hp).2 S y y).2.2, witt_coeff_eq_lem_94, ← sub_eq_add_neg]

theorem coeff_eq_lem_12 (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, coeff_eq_lem_14 hs hp, ih, coeff_eq_of_witt_prime_lem_8, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem primeDef_174 [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * matrix_linear_eq_lem_8932 L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (sumDef_32 p) := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [coeff_eq_of_witt_lem_34 hs hp, coeff_eq_lem_14 hs hp, coeff_eq_lem_14 hs hp, coeff_eq_lem_12 hs hp, coeff_eq_lem_12 hs hp]
  simp only [coeff_eq_of_witt_prime_lem_12, coeff_eq_lem_460, coeff_eq_of_witt_prime_lem_8]
  rw [sub_pow_char, mul_pow, mul_pow, deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6]
  simp only [matrix_linear_eq_lem_8932]
  ring

section ConvexMeasureNs280
variable {ι : Type}
omit hs hp

instance h_step_hyp_2250 : CharP (ConvexMeasureNs280 p 2 ι) p := inferInstance

theorem mvpoly_poly_coeff_eq_lem_180 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : ConvexMeasureNs106 fun _ : ι => 2) := by
  simp [symbol, threeSiteGhzOrWittVar]; rfl

theorem mvpoly_poly_coeff_eq_lem_40 (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : ConvexMeasureNs106 fun _ : ι => 2) := by
  simp [symbol, threeSiteGhzOrWittVar]; rfl

theorem coeff_eq_of_mvpoly_poly_lem_136 (f : MvPolynomial ι ℤ) : mvpolyPolySubmoduleDef_26 p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (ConvexMeasureNs280 p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (ConvexMeasureNs280 p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : ConvexMeasureNs280 p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := ConvexMeasureNs280 p 2 ι)) z
    rw [hw, h1]
    simp [mvpolyPolySubmoduleDef_26, IsPolynomialRingsExistsPred102]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [mvpolyPolySubmoduleDef_26, map_add, map_add, ← mvpolyPolySubmoduleDef_26, ← mvpolyPolySubmoduleDef_26, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [mvpolyPolySubmoduleDef_26, map_mul, map_mul, ← mvpolyPolySubmoduleDef_26, hf, hs, coeff_eq_lem_460, mul_pow, mvpoly_poly_coeff_eq_lem_180]
    congr 1
    rw [map_X, IsPolynomialRingsExistsPred102, aeval_X]
    simp [threeSiteGhzOrWittVar]
    rfl

theorem polynomial_rings_eq_lem_1690 (ω : ι → ℝ) (v : ConvexMeasureNs106 fun _ : ι => 2) (k : ℕ) :
    deg_ne_lem p ω (Finsupp.single v k) = k * (ω v.1.1 * val_iff_lem_160 p v) := by
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mvpoly_poly_mem_of_prime_lem_2 {ω : ι → ℝ} {γ : ℝ} (v : ConvexMeasureNs106 fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * val_iff_lem_160 p v) ≤ γ) :
    (X v ^ k : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) ω γ := by
  rw [supp_iff_lem_50]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]; exact h

theorem witt_subspace_mem_lem_122 {ω : ι → ℝ} {γ : ℝ} (v : ConvexMeasureNs106 fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * val_iff_lem_160 p v)) :
    (X v ^ k : ConvexMeasureNs280 p 2 ι) ∈ IsSubmoduleAbsLePred4 p _ (AlgClosureLoc6 p) ω γ := by
  rw [supp_iff_lem_72]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]; exact h

theorem ideal_submodule_eq_zero_lem_2 (v : ConvexMeasureNs106 fun _ : ι => 2) (h : v.1.2 = 0) : val_iff_lem_160 p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, h]; field_simp; ring

theorem witt_subspace_ne_zero_lem_182 (v : ConvexMeasureNs106 fun _ : ι => 2) (h : v.1.2 = 1) : val_iff_lem_160 p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, h]; field_simp

end ConvexMeasureNs280

section Rel
variable {ι κ : Type}
omit hs hp

theorem coeff_mem_of_mvpoly_poly_lem_34 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ConvexMeasureNs280 p 2 ι}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ submodulePrimeDef_6 p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : ConvexMeasureNs106 fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * val_iff_lem_160 p v) = 1 := by
    rw [ideal_submodule_eq_zero_lem_2 v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨witt_subspace_mem_lem_122 v p hd.ge, mvpoly_poly_mem_of_prime_lem_2 v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem coeff_mem_of_mvpoly_poly_lem_2 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : ConvexMeasureNs280 p 2 ι}
    (hQ : Q ∈ IsSubmoduleAbsLePred p _ (AlgClosureLoc6 p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ submodulePrimeDef_6 p 2 k ρ := by
  let v : ConvexMeasureNs106 fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * val_iff_lem_160 p v) = 1 := by rw [witt_subspace_ne_zero_lem_182 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨witt_subspace_mem_lem_122 v 1 hd.ge, mvpoly_poly_mem_of_prime_lem_2 v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end Arithmetic2.Flat.CoreArithmeticNs6.WittSubspaceNs278
