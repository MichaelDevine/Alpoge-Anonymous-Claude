module
public import Proofs.AbelianHeights.LogCotangentHomogeneous2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem artin_galois_eq_of_mvpoly_poly_lem_32 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1156 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, artin_galois_eq_of_mvpoly_poly_lem_32]

private theorem deriv_eq_of_mvpoly_poly_lem_214 (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm, mul_assoc]

private theorem polynomial_rings_eq_lem_7244 {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : Arithmetic2.AmpleCotangent.Tangent2 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← deriv_eq_of_mvpoly_poly_lem_214, h i, map_zero]⟩⟩

theorem mvpoly_poly_eq_lem_2184 {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have h_le_hyp_8252 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel h_le_hyp_8252] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace PolynomialRingsNs1216

theorem CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (P : ω.CoreArithmeticNs62 L) : P.ConvexMeasureNs74 P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem CoreArithmeticNs62.ConvexMeasureNs74.matrix_linear_ne_zero_lem_18 {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) : x ≠ 0 := h.1
theorem CoreArithmeticNs62.ConvexMeasureNs74.smul {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) {u : L} (hu : u ≠ 0) : P.ConvexMeasureNs74 (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 {P : ω.CoreArithmeticNs62 L} {x y} (h : P.ConvexMeasureNs74 x) (h' : P.ConvexMeasureNs74 y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem CoreArithmeticNs62.ConvexMeasureNs74.ext {P Q : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) (h' : Q.ConvexMeasureNs74 x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) : Interior ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 [Algebra E L] {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 (hρ : Homogeneous2 ρ) {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (tensor_liouville_iff_of_mvpoly_poly_lem_6 h he).1 (P.2.1 i)
theorem CoreArithmeticNs62.polynomial_rings_prop_lem_754 (hρ : Homogeneous2 ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : Interior ω.Λ x) : ∃ P : ω.CoreArithmeticNs62 L, P.ConvexMeasureNs74 x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem CoreArithmeticNs62.polynomial_rings_exists_lem_808 (hρ : Homogeneous2 ρ) (P : ω.CoreArithmeticNs62 L) : ∃ o x, ω.IsAbelianHeightsEqZeroPred8 o x ∧ P.ConvexMeasureNs74 x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := CoreArithmeticNs62.ConvexMeasureNs74.smul (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ h⟩, h⟩
omit [Algebra k E] in
theorem CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : Homogeneous2 σ)
    {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) : P.ArtinGaloisNs2186 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => tensor_liouville_iff_of_mvpoly_poly_lem_6 h (hσ i).choose_spec

private theorem polynomial_rings_eq_lem_3032 (hρ : Homogeneous2 ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.IsAbelianHeightsEqZeroPred8 o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value_2 a o x D = logValue ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 he, ho.2.2 i, mul_zero]
  have hyI : Interior ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (polynomial_rings_eq_lem_7244 (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have h_integral_hyp_2 := ω.polynomialRingsDef_106 L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    polynomial_rings_eq_of_mvpoly_poly_lem_662 (ω.homogeneous a o l) u x
  simp only [logValue, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at h_integral_hyp_2
  simp only [logValue, PolynomialRingsNs1216.value_2, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, h_integral_hyp_2, mul_zero, add_zero]
  ring

theorem polynomial_rings_eq_lem_2036 (hρ : Homogeneous2 ρ) {P : ω.CoreArithmeticNs62 L} {x y o o'} (hx : P.ConvexMeasureNs74 x) (hy : P.ConvexMeasureNs74 y)
    (ho : ω.IsAbelianHeightsEqZeroPred8 o x) (ho' : ω.IsAbelianHeightsEqZeroPred8 o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value_2 a o x D = ω.value_2 a o' y D := by
  obtain ⟨u, hu, hyx⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hx hy
  rw [polynomial_rings_eq_lem_3032 hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [logValue, PolynomialRingsNs1216.value_2, ho'.1, ho'.2.1]

theorem sum_mem_lem_1618 (hρ : Homogeneous2 ρ) {o} {x : Fin (r + 1) → L} (ho : ω.IsAbelianHeightsEqZeroPred8 o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.value_2 a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [polynomial_rings_eq_lem_3032 hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [logValue, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def CoreArithmeticNs62.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.CoreArithmeticNs62 K) (p : ω.CoreArithmeticNs62 L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 [Algebra E K] [Algebra E L] {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L} {ξ x b} (hP : P.ConvexMeasureNs74 ξ)
    (hp : p.ConvexMeasureNs74 x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.Specialises E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 q b _ le_rfl
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 L x hx]
    refine (tensor_liouville_iff_of_mvpoly_poly_lem_6 hp hq').1 (h q' _ hq' ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hP hq').2 ?_))
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 K ξ hξ, hq]
  · intro h q e hq h0
    exact (tensor_liouville_iff_of_mvpoly_poly_lem_6 hp hq).2 (h q ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hP hq).1 h0))

omit [Algebra k E] in
theorem CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 [Algebra E K] [Algebra E L] {P : ω.CoreArithmeticNs62 K} {p : ω.CoreArithmeticNs62 L} {ξ x b}
    (h : P.Specialises E p) (hP : P.ConvexMeasureNs74 ξ) (hp : p.ConvexMeasureNs74 x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (tensor_liouville_iff_of_mvpoly_poly_lem_6 hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem CoreArithmeticNs62.polynomial_rings_eq_lem_4838 (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') {P : ω.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) :
    ∃ Q : ω.CoreArithmeticNs62 L', Q.ConvexMeasureNs74 fun l => f (x l) := by
  refine CoreArithmeticNs62.polynomial_rings_prop_lem_754 hρ (fun i => ?_) ?_
  · rw [artin_galois_eq_of_mvpoly_poly_lem_32, CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def CoreArithmeticNs62.artin_galois_eq_lem_7100 (hρ : Homogeneous2 ρ) (P : ω.CoreArithmeticNs62 L) : Fin (r + 1) :=
  Classical.choose (CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P)

def CoreArithmeticNs62.contMatrixMatrixDef (hρ : Homogeneous2 ρ) (P : ω.CoreArithmeticNs62 L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P))

theorem CoreArithmeticNs62.polynomial_rings_prop_lem_968 (hρ : Homogeneous2 ρ) (P : ω.CoreArithmeticNs62 L) :
    ω.IsAbelianHeightsEqZeroPred8 (P.artin_galois_eq_lem_7100 hρ) (P.contMatrixMatrixDef hρ) ∧ P.ConvexMeasureNs74 (P.contMatrixMatrixDef hρ) :=
  Classical.choose_spec (Classical.choose_spec (CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P))

namespace PolynomialRingsNs1508
variable (G : ω.PolynomialRingsNs1508) (hρ : Homogeneous2 ρ)

def polynomialRingsDef_1096 (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') (P : G.CoreArithmeticNs62 L) : G.CoreArithmeticNs62 L' :=
  Classical.choose (CoreArithmeticNs62.polynomial_rings_eq_lem_4838 hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))

theorem polynomial_rings_eq_lem_3996 (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') {P : G.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) :
    (polynomialRingsDef_1096 G hρ f P).ConvexMeasureNs74 fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) h
  have := CoreArithmeticNs62.ConvexMeasureNs74.smul (Classical.choose_spec (CoreArithmeticNs62.polynomial_rings_eq_lem_4838 hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)))
    ((map_ne_zero f).2 hu)
  have h_eq_hyp_9734 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [h_eq_hyp_9734]
  exact this

theorem polynomial_rings_eq_lem_232 (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') (P Q : G.CoreArithmeticNs62 L) :
    polynomialRingsDef_1096 G hρ f (P - Q) = polynomialRingsDef_1096 G hρ f P - polynomialRingsDef_1096 G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q)
  have h1 := polynomial_rings_eq_lem_3996 G hρ f (G.sound L P Q _ _ (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q) j l hjl)
  have coeff_ne_zero_of_val_lem : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1156]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (polynomialRingsDef_1096 G hρ f P) (polynomialRingsDef_1096 G hρ f Q) _ _ (polynomial_rings_eq_lem_3996 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))
    (polynomial_rings_eq_lem_3996 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q)) j l coeff_ne_zero_of_val_lem
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1156] at h2
  exact CoreArithmeticNs62.ConvexMeasureNs74.ext h1 h2


def map (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') : G.CoreArithmeticNs62 L →+ G.CoreArithmeticNs62 L' :=
  AddMonoidHom.ofMapSub (G.polynomialRingsDef_1096 hρ f) (G.polynomial_rings_eq_lem_232 hρ f)
theorem polynomial_rings_eq_lem_3870 (f : L →ₐ[k] L') {P : G.CoreArithmeticNs62 L} {x} (h : P.ConvexMeasureNs74 x) : (G.map hρ f P).ConvexMeasureNs74 fun l => f (x l) :=
  polynomial_rings_eq_lem_3996 G hρ f h
theorem matrix_eq_lem_46 (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.CoreArithmeticNs62 L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  CoreArithmeticNs62.ConvexMeasureNs74.ext (polynomial_rings_eq_lem_3870 G hρ f' (polynomial_rings_eq_lem_3870 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))) (polynomial_rings_eq_lem_3870 G hρ (f'.comp f) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P))
theorem matrix_linear_eq_lem_104 (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := polynomial_rings_eq_lem_3870 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  have h2 := polynomial_rings_eq_lem_3870 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 h2 h1
  obtain ⟨o, -, ho⟩ := CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact CoreArithmeticNs62.ConvexMeasureNs74.ext (by rw [← hc]; exact CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (CoreArithmeticNs62.ConvexMeasureNs74.smul (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q) hc0)
theorem witt_mem_lem (f : L →ₐ[k] L') {P : G.CoreArithmeticNs62 L'} {x b} (h : P.ConvexMeasureNs74 x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 (polynomial_rings_eq_lem_3870 G hρ f (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← artin_galois_eq_of_mvpoly_poly_lem_32, hxw, CoreArithmeticNs62.ConvexMeasureNs74.mvpoly_poly_iff_lem_6 hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := CoreArithmeticNs62.ConvexMeasureNs74.polynomial_rings_eq_lem_40 h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, CoreArithmeticNs62.ConvexMeasureNs74.ext (polynomial_rings_eq_lem_3870 G hρ f hQ) (by rw [hxw]; exact h)⟩

def sum_eq_lem_32 (hρ : Homogeneous2 ρ) (a : Fin ω.g) (D : Derivation k L L) : G.CoreArithmeticNs62 L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.value_2 a (P.artin_galois_eq_lem_7100 hρ) (P.contMatrixMatrixDef hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.polynomial_rings_prop_lem_968 hρ).2 (Q.polynomial_rings_prop_lem_968 hρ).2
      ((P - Q).polynomial_rings_prop_lem_968 hρ).2 (P.polynomial_rings_prop_lem_968 hρ).1 (Q.polynomial_rings_prop_lem_968 hρ).1
      ((P - Q).polynomial_rings_prop_lem_968 hρ).1 a D
theorem zmod_eq_lem_400 (a : Fin ω.g) (D : Derivation k L L) {P : G.CoreArithmeticNs62 L} {o x} (h : P.ConvexMeasureNs74 x) (ho : ω.IsAbelianHeightsEqZeroPred8 o x) :
    G.sum_eq_lem_32 hρ a D P = ω.value_2 a o x D :=
  polynomial_rings_eq_lem_2036 hρ (P.polynomial_rings_prop_lem_968 hρ).2 h (P.polynomial_rings_prop_lem_968 hρ).1 ho a D
theorem abelian_heights_eq_lem_336 (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.CoreArithmeticNs62 L) : G.sum_eq_lem_32 hρ a D' (G.map hρ f P) = f (G.sum_eq_lem_32 hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P
  have hfo : ω.IsAbelianHeightsEqZeroPred8 o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [artin_galois_eq_of_mvpoly_poly_lem_32, ho.2.2 i, map_zero]⟩
  rw [zmod_eq_lem_400 G hρ a D' (polynomial_rings_eq_lem_3870 G hρ f hx) hfo, zmod_eq_lem_400 G hρ a D hx ho]
  simp only [PolynomialRingsNs1216.value_2, h, artin_galois_eq_of_mvpoly_poly_lem_32, map_sum, map_mul]

theorem polynomial_rings_eq_of_inj_lem_20 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.CoreArithmeticNs62 K} {p q : G.CoreArithmeticNs62 L} (x y : Fin (r + 1) → A) (hP : P.ConvexMeasureNs74 fun l => i (x l))
    (hQ : Q.ConvexMeasureNs74 fun l => i (y l)) (hp : p.ConvexMeasureNs74 fun l => φ (x l)) (hq : q.ConvexMeasureNs74 fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).ConvexMeasureNs74 (fun l => i (z l)) ∧ (p - q).ConvexMeasureNs74 fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have coeff_ne_zero_of_val_lem : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1156]
      intro h0
      apply hjl
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1156, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l coeff_ne_zero_of_val_lem
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1156] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1156] at this
    exact this

private theorem mvpoly_poly_eq_lem_1168 {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := artin_galois_eq_of_mvpoly_poly_lem_32 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_eq_hyp_9734 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_eq_hyp_9734, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem polynomial_rings_prop_lem_1036 [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.CoreArithmeticNs62 K}
    {p : G.CoreArithmeticNs62 L} (h : P.Specialises E p) (c : G.CoreArithmeticNs62 E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).Specialises E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have h_le_hyp_15204 := polynomial_rings_eq_lem_3870 G hρ (IsScalarTower.toAlgHom k E K) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  have prop_fld_2202 := polynomial_rings_eq_lem_3870 G hρ (IsScalarTower.toAlgHom k E L) (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ p
  have hPb : P.1.rep b ≠ 0 :=
    CoreArithmeticNs62.Specialises.matrix_linear_ne_zero_lem_18 h (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) hpx (by rw [hxb]; exact one_ne_zero)
  have h_step_hyp_44974 : P.ConvexMeasureNs74 ((P.1.rep b)⁻¹ • P.1.rep) := CoreArithmeticNs62.ConvexMeasureNs74.smul (CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P) (inv_ne_zero hPb)
  have hS := (CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_44974 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, convexMeasureDef_642, hjl⟩ := G.complete L p _ _ _ hpx prop_fld_2202
  have coeff_ne_zero_of_val_lem : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j convexMeasureDef_642) ≠ 0 := by
    rw [← mvpoly_poly_eq_lem_1168]
    intro h0
    exact hjl (by rw [← mvpoly_poly_eq_lem_1168]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ h_step_hyp_44974 h_le_hyp_15204 j convexMeasureDef_642 coeff_ne_zero_of_val_lem
  have hpz := G.sound L p _ _ _ hpx prop_fld_2202 j convexMeasureDef_642 hjl
  intro q e hq h0
  have h_deriv_hyp_28 := (tensor_liouville_iff_of_mvpoly_poly_lem_6 hPz hq).1 h0
  refine (tensor_liouville_iff_of_mvpoly_poly_lem_6 hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [mvpoly_poly_eq_lem_1168] using h_deriv_hyp_28)
  rw [aeval_bind₁] at this
  simpa only [mvpoly_poly_eq_lem_1168] using this

end PolynomialRingsNs1508
end PolynomialRingsNs1216
end Corollaries.LogCotangent
