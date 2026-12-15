module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338
public import Foundations.WittJets.WittJetPolynomialsWittSubspace328

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core

section eval
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem witt_subspace_eq_of_mvpoly_poly_lem_22 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mvpolyPolyDef_454 c x F) = mvpolyPolyDef_454 c (fun v => φ (x v)) F := by
  simp only [mvpolyPolyDef_454, coe_eval₂Hom]
  rw [eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext v
    cases v <;> simp

theorem witt_subspace_eq_of_mvpoly_poly_lem_356 (φ : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (zmodDef_250 c x Θ a) = zmodDef_250 c (fun v => φ (x v)) (φ Θ) a := by
  simp only [zmodDef_250]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun F => witt_subspace_eq_of_mvpoly_poly_lem_22 φ c x F

variable {s : ℕ} {ν : Type}

theorem witt_subspace_eq_of_mvpoly_poly_lem_436 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (F : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mvpolyPolyDef_454 c x (rename (Sum.map id Sum.inl) F) = mvpolyPolyDef_454 c (fun i => x (.inl i)) F := by
  simp only [mvpolyPolyDef_454, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem mvpoly_poly_eq_lem_1184 (c : γ → ℤ) (x : Fin s ⊕ ν → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    zmodDef_250 c x Θ (a.map (rename (Sum.map id Sum.inl) : MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ]
      MvPolynomial (γ ⊕ (Fin s ⊕ ν)) ℤ).toRingHom) = zmodDef_250 c (fun i => x (.inl i)) Θ a := by
  simp only [zmodDef_250, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun F => witt_subspace_eq_of_mvpoly_poly_lem_436 c x F

end eval

section level
variable {p : ℕ} [Fact p.Prime] {γ ι S : Type} [CommRing S]

theorem coeff_eq_of_witt_mvpoly_lem_22 (c : γ → ℤ) (x : ι → WittVector p S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyDef_454 c x F).coeff 0 = mvpolyPolyDef_454 c (fun v => (x v).coeff 0) F :=
  witt_subspace_eq_of_mvpoly_poly_lem_22 WittVector.constantCoeff c x F

theorem coeff_eq_of_witt_mvpoly_lem_20 (c : γ → ℤ) (x : ι → WittVector p S) (Θ : WittVector p S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : (zmodDef_250 c x Θ a).coeff 0 = zmodDef_250 c (fun v => (x v).coeff 0) (Θ.coeff 0) a :=
  witt_subspace_eq_of_mvpoly_poly_lem_356 WittVector.constantCoeff c x Θ a

theorem witt_coeff_eq_lem_116 {n j : ℕ} (y : WittVector p S) (hj : j < n) :
    (WittVector.truncate n y).out.coeff j = y.coeff j := by
  have h := TruncatedWittVector.coeff_out (WittVector.truncate n y) ⟨j, hj⟩
  rw [WittVector.coeff_truncate] at h
  exact h

end level

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_eq_lem_152 {n : ℕ} {a b : WittVector p S} (h : PolynomialRingsNs1582 n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

theorem coeff_eq_of_witt_lem_86 {m : ℕ} (x y : TruncatedWittVector p (m + 1) S) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective (p := p) (R := S) (m + 1) y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero]
  exact WittVector.mul_coeff_zero a b

theorem witt_coeff_eq_lem_112 {m : ℕ} (a : WittVector p S) : (WittVector.truncate (m + 1) a).coeff 0 = a.coeff 0 := by
  simp only [WittVector.coeff_truncate, Fin.val_zero]

theorem witt_prop_of_coeff_lem_6 {K : Type} [Field K] [CharP K p] [Algebra K S] (m : ℕ) {a : WittVector p S}
    (ha : IsUnit (a.coeff 0)) : IsUnit (WittVector.truncate (m + 1) a) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact IsUnit.of_mul_eq_one 1 (TruncatedWittVector.ext fun _ => Subsingleton.elim _ _)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : (WittVector.teichmuller p b * a).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hb]
  have h2 : IsUnit (WittVector.truncate (m + 1) (WittVector.teichmuller p b * a)) := by
    refine IsUnit.of_pow_eq_one (n := p ^ m) ?_ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [← map_pow]
    exact WittJetPolynomials.witt_eq_of_coeff_lem_6 h1
  have h3 : WittVector.teichmuller p (a.coeff 0) * WittVector.teichmuller p b = 1 := by
    rw [← map_mul, hb, map_one]
  have h4 : a = WittVector.teichmuller p (a.coeff 0) * (WittVector.teichmuller p b * a) := by
    rw [← mul_assoc, h3, one_mul]
  rw [h4, map_mul]
  exact ((IsUnit.of_mul_eq_one _ h3).map (WittVector.truncate (m + 1))).mul h2

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_coeff_lem_2 {K : Type} [CommRing K] [Algebra K S] {ι : Type} {n : ℕ} {z z' : ArtinGaloisNs1088 p ι S}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : CoreArithmeticNs16 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  simp only [ev]
  exact congrArg (fun f => aeval f Q) (funext fun v => h _ _ v.2)

end primeDef_188

section IsMvpolyPolySuppLePred16
variable {Φ : Type} {s m : ℕ}

def wittSubspaceDef_930 : Φ ⊕ primeDef_180 s m → ConvexMeasureNs106 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  Sum.elim (fun a => ⟨(.inl (.inl a), 0), Nat.succ_pos m⟩)
    (Sum.elim (fun v => ⟨(.inr v.1, (v.2 : ℕ)), v.2.isLt⟩) fun i => ⟨(.inl (.inr (.inr i)), 0), Nat.succ_pos m⟩)

def wittSubspaceDef_188 : ConvexMeasureNs106 fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ⟨(.inl (.inr (.inl ())), 0), Nat.succ_pos m⟩

theorem witt_subspace_eq_lem_3570 (a : Φ) : (wittSubspaceDef_930 (s := s) (m := m) (.inl a)).1 = (.inl (.inl a), 0) := rfl

theorem witt_subspace_prop_lem_964 (v : Option (Fin s) × Fin (m + 1)) :
    (wittSubspaceDef_930 (Φ := Φ) (s := s) (m := m) (.inr (.inl v))).1 = (.inr v.1, (v.2 : ℕ)) := rfl

theorem witt_subspace_prop_lem_630 (i : Fin s) :
    (wittSubspaceDef_930 (Φ := Φ) (s := s) (m := m) (.inr (.inr i))).1 = (.inl (.inr (.inr i)), 0) := rfl

variable {K : Type} [Field K]

def mvpolyPolyDef_796 (D : ℕ) (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K) :
    CoreArithmeticNs16 K fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1 :=
  ∑ b ∈ R.support, monomial (Finsupp.single wittSubspaceDef_188 (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b) +
    Finsupp.mapDomain wittSubspaceDef_930 b) (R.coeff b)

theorem witt_subspace_eq_lem_2880 {A : Type} [CommRing A] (ϖ : A) (v : Φ → A) (L : primeDef_180 s m → A)
    (b : Φ ⊕ primeDef_180 s m →₀ ℕ) :
    (b.prod fun i k => Sum.elim (fun a => ϖ * v a) L i ^ k) =
      ϖ ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b * b.prod fun i k => Sum.elim v L i ^ k := by
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i <;> simp [mul_pow]

theorem witt_subspace_eq_of_mvpoly_poly_lem_404 {A : Type} [CommRing A] [Algebra K A] (D : ℕ) (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K)
    (hR : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) D R)
    (g : ConvexMeasureNs106 (fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1) → A) (v : Φ → A) (L : primeDef_180 s m → A)
    (hg : ∀ i, g (wittSubspaceDef_930 i) = Sum.elim (fun a => g wittSubspaceDef_188 * v a) L i) :
    aeval g (mvpolyPolyDef_796 D R) = g wittSubspaceDef_188 ^ D * aeval (Sum.elim v L) R := by
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  rw [mvpolyPolyDef_796, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun x k => g x ^ k) (pow_zero _),
    Finsupp.prod_mapDomain_index (h := fun x k => g x ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [hg]
  have hD : g wittSubspaceDef_188 ^ D = g wittSubspaceDef_188 ^ (D - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b) *
      g wittSubspaceDef_188 ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b := by
    rw [← pow_add, Nat.sub_add_cancel (hR b hb)]
  rw [witt_subspace_eq_lem_2880, hD]
  ring

theorem witt_subspace_eq_of_prime_lem_140 (p : ℕ) [Fact p.Prime] {ι : Type} (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    val_iff_lem_160 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1) = _
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem witt_subspace_le_of_prime_lem_44 (p : ℕ) [Fact p.Prime] (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (polynomial_rings_lt_lem_106 : a ≤ 1)
    (h_step_hyp_30160 : ∀ y, ω (.inl y) = a) (h_le_hyp_8598 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) (i : Φ ⊕ primeDef_180 s m) :
    ω (wittSubspaceDef_930 i).1.1 * val_iff_lem_160 p (wittSubspaceDef_930 i) ≤
      (a * ((Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) i : ℝ) + (Sum.elim 0 (logDef_18 p) i : ℕ)) / (p : ℝ) ^ m := by
  have matrix_linear_eq_lem_7668 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [witt_subspace_eq_of_prime_lem_140]
  rcases i with a' | v | i
  · rw [witt_subspace_eq_lem_3570]
    simp [h_step_hyp_30160, div_eq_mul_inv]
  · rw [witt_subspace_prop_lem_964]
    simp only [Sum.elim_inr, Sum.elim_inl, logDef_18, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_pow]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) (h_le_hyp_8598 _).2) matrix_linear_eq_lem_7668.le
  · rw [witt_subspace_prop_lem_630]
    simp only [Sum.elim_inr, h_step_hyp_30160, logDef_18, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      Nat.cast_one, pow_zero]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right polynomial_rings_lt_lem_106 matrix_linear_eq_lem_7668.le

theorem witt_subspace_mem_of_mvpoly_poly_lem_72 (p : ℕ) [Fact p.Prime] (D κ : ℕ) (R : MvPolynomial (Φ ⊕ primeDef_180 s m) K)
    (hD : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) D R) (hκ : WittJetPolynomials.PolynomialRingsNs1934 (Sum.elim 0 (logDef_18 p)) κ R)
    (ω : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) → ℝ) (a : ℝ) (polynomial_rings_lt_lem_106 : a ≤ 1) (h_step_hyp_30160 : ∀ y, ω (.inl y) = a)
    (h_le_hyp_8598 : ∀ z, 0 ≤ ω (.inr z) ∧ ω (.inr z) ≤ 1) :
    mvpolyPolyDef_796 D R ∈ IsSubmoduleAbsLePred p _ K ω ((a * D + κ) / (p : ℝ) ^ m) := by
  classical
  have matrix_linear_eq_lem_7668 : 0 < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine supp_iff_lem_50.2 fun e he => ?_
  rw [mvpolyPolyDef_796, mem_support_iff, coeff_sum] at he
  obtain ⟨b, hb, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have matrix_linear_eq_zero_lem_1192 := mem_support_iff.2 coeff_ne_zero_of_val_lem
  rw [Finset.mem_singleton.1 (support_monomial_subset matrix_linear_eq_zero_lem_1192), witt_subspace_le_lem_1044]
  set W₁ := Finsupp.weight (Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) b
  set IsCoreArithmeticLePred120 := Finsupp.weight (Sum.elim 0 (logDef_18 p) : Φ ⊕ primeDef_180 s m → ℕ) b
  have h_eq_hyp_2502 : deg_ne_lem p ω (Finsupp.single (wittSubspaceDef_188 (Φ := Φ) (s := s) (m := m)) (D - W₁)) =
      ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) := by
    rw [deg_ne_lem, Finsupp.weight_single, witt_subspace_eq_of_prime_lem_140]
    show ((D - W₁ : ℕ) • (ω (.inl (.inr (.inl ()))) * ((p : ℝ) ^ 0 / (p : ℝ) ^ m))) = _
    rw [h_step_hyp_30160, nsmul_eq_mul, pow_zero]
    ring
  have mvpoly_poly_coeff_eq_lem_106 : deg_ne_lem p ω (Finsupp.mapDomain wittSubspaceDef_930 b) ≤ (a * W₁ + IsCoreArithmeticLePred120) / (p : ℝ) ^ m := by
    simp only [deg_ne_lem, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • (ω v.1.1 * val_iff_lem_160 p v))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    have hW : (a * W₁ + IsCoreArithmeticLePred120) / (p : ℝ) ^ m = ∑ i ∈ b.support, (b i : ℝ) *
        ((a * ((Sum.elim 1 0 : Φ ⊕ primeDef_180 s m → ℕ) i : ℝ) + (Sum.elim 0 (logDef_18 p) i : ℕ)) / (p : ℝ) ^ m) := by
      simp only [W₁, IsCoreArithmeticLePred120, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hW, Finsupp.sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (witt_subspace_le_of_prime_lem_44 p ω a polynomial_rings_lt_lem_106 h_step_hyp_30160 h_le_hyp_8598 i) (Nat.cast_nonneg _)
  rw [h_eq_hyp_2502]
  have hk : ((D - W₁ : ℕ) : ℝ) + W₁ = D := by rw [← Nat.cast_add, Nat.sub_add_cancel (hD b hb)]
  have hL : (IsCoreArithmeticLePred120 : ℝ) ≤ κ := Nat.cast_le.2 (hκ b hb)
  calc ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + deg_ne_lem p ω (Finsupp.mapDomain wittSubspaceDef_930 b)
      ≤ ((D - W₁ : ℕ) : ℝ) * (a / (p : ℝ) ^ m) + (a * W₁ + IsCoreArithmeticLePred120) / (p : ℝ) ^ m := by linarith
    _ = (a * (((D - W₁ : ℕ) : ℝ) + W₁) + IsCoreArithmeticLePred120) / (p : ℝ) ^ m := by ring
    _ ≤ (a * D + κ) / (p : ℝ) ^ m := by
      rw [hk]
      exact div_le_div_of_nonneg_right (by linarith) matrix_linear_eq_lem_7668.le

end IsMvpolyPolySuppLePred16

section algebra
variable {R : Type} [CommRing R]

theorem poly_eq_zero_lem_38 {γ ι : Type} (c : γ → ℤ) (x : ι → R) (Θ : R) : zmodDef_250 c x Θ 0 = 0 :=
  Polynomial.eval₂_zero _ _

theorem witt_subspace_eq_lem_3106 {D Y y P : R} (hD : IsUnit D) (h : D * Y = y) (h' : y = D * P) : Y = P :=
  hD.mul_left_cancel (h.trans h')

theorem witt_subspace_eq_lem_2252 {D dl Y y P el G : R} (hD : IsUnit D) (hdl : IsUnit dl) (hY : D * Y = y)
    (hy : dl * y = D * P * el) (hG : dl * G = el) : Y = P * G :=
  (hD.mul hdl).mul_left_cancel (by linear_combination dl * hY + hy - D * P * hG)

theorem witt_subspace_eq_lem_2254 {D dl U t y Z z ArtinGaloisNs1534 MatrixLinearNs1836 h_lin_indep_hyp_142 h_step_hyp_61234 : R} {a b tensor_liouville_eq_lem en ε : ℕ} (hab : b + en = a + tensor_liouville_eq_lem + ε)
    (hD : IsUnit D) (hdl : IsUnit dl) (hU : IsUnit U) (hy : D * t = y) (h3 : dl * U ^ a * y = D * U ^ b * h_lin_indep_hyp_142)
    (hz : D * Z = z) (core_arithmetic_eq_lem_23628 : dl * U ^ tensor_liouville_eq_lem * z = D * U ^ en * h_step_hyp_61234) (h_step_hyp_31806 : dl * ArtinGaloisNs1534 = h_lin_indep_hyp_142) (hGf : dl * MatrixLinearNs1836 = h_step_hyp_61234)
    (hinv : MatrixLinearNs1836 * ArtinGaloisNs1534 = 1) : t * Z = U ^ ε := by
  have e1 : U ^ a * t = U ^ b * ArtinGaloisNs1534 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ a * hy + h3 - D * U ^ b * h_step_hyp_31806)
  have e2 : U ^ tensor_liouville_eq_lem * Z = U ^ en * MatrixLinearNs1836 :=
    (hD.mul hdl).mul_left_cancel (by linear_combination dl * U ^ tensor_liouville_eq_lem * hz + core_arithmetic_eq_lem_23628 - D * U ^ en * hGf)
  refine (hU.pow (a + tensor_liouville_eq_lem)).mul_left_cancel ?_
  rw [← pow_add, ← hab]
  linear_combination (U ^ tensor_liouville_eq_lem * Z) * e1 + U ^ b * ArtinGaloisNs1534 * e2 + U ^ b * U ^ en * hinv

theorem witt_subspace_eq_lem_822 {D dl P U β be G el : R} {l D₀ N : ℕ} (hD : IsUnit D) (hdl : IsUnit dl)
    (hβ : D * β = be) (h4 : dl ^ l * P ^ D₀ * U ^ N * be = D * el ^ l) (hG : dl * G = el) :
    P ^ D₀ * U ^ N * β = G ^ l := by
  rw [← hG] at h4
  exact (hD.mul (hdl.pow l)).mul_left_cancel (by linear_combination dl ^ l * P ^ D₀ * U ^ N * hβ + h4)

theorem witt_subspace_eq_lem_3340 {D dl U Z z Ξ h_step_hyp_23922 : R} {tensor_liouville_eq_lem en : ℕ} (hD : IsUnit D) (hdl : IsUnit dl) (hz : D * Z = z)
    (core_arithmetic_eq_lem_23628 : dl * U ^ tensor_liouville_eq_lem * z = D * U ^ en * Ξ) (hχ : dl * h_step_hyp_23922 = Ξ) : h_step_hyp_23922 * U ^ en = U ^ tensor_liouville_eq_lem * Z :=
  (hD.mul hdl).mul_left_cancel (by linear_combination -(dl * U ^ tensor_liouville_eq_lem) * hz - core_arithmetic_eq_lem_23628 + D * U ^ en * hχ)

theorem witt_subspace_eq_lem_422 {U h_mvpoly_poly_eq_hyp_28 β P E G : R} {l D₀ N q : ℕ} (hU : IsUnit U) (h_eq_hyp_1326 : U ^ (N * q) * h_mvpoly_poly_eq_hyp_28 = G ^ (l * q) * E)
    (hβ : P ^ D₀ * U ^ N * β = G ^ l) : h_mvpoly_poly_eq_hyp_28 = β ^ q * (P ^ (D₀ * q) * E) := by
  refine (hU.pow (N * q)).mul_left_cancel ?_
  rw [h_eq_hyp_1326, pow_mul G, ← hβ]
  ring

end algebra

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4
