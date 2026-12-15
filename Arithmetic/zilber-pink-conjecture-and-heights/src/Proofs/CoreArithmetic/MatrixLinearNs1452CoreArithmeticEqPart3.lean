import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLe206
import Proofs.CoreArithmetic.MatrixLinearNs2MatrixEq2098
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l} {S : Set (Fin l → ℤ)} {g g' t u : CoreArithmeticNs1920 n R} {y h d : IsPolynomialRingsEqPred490 n R}

theorem core_arithmetic_eq_lem_24842 {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val polynomial_rings_eq_lem_4406).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans mvpoly_poly_eq_lem_1986)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem matrix_exists_lem_300 {K : Type} [Field K] {O : ValuationSubring K} (δ : CoreArithmeticNs654 H O) {g : CoreArithmeticNs1920 n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := MatrixLinearNs2.CoreArithmeticNs654.matrix_exists_lem_156 (O := O) δ (MatrixLinearNs2.core_arithmetic_eq_lem_14434 δ.submodule_eq_lem_354) hg
  obtain ⟨k, linear_recurrence_eq_lem_486, rfl⟩ := MatrixLinearNs2.matrix_exists_lem_8 (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, core_arithmetic_eq_lem_20322⟩ := (δ.map O.subtype).combinatorics_graph_eq_lem_2150 a
  obtain ⟨t', t1, -, t2⟩ := matrix_linear_exists_lem_478 b
  exact ⟨u', u1, t', t1, k, linear_recurrence_eq_lem_486, by rw [← mul_assoc, MatrixLinearNs2.matrix_linear_exists_lem_1462 t2 core_arithmetic_eq_lem_20322, one_mul]; rfl⟩
theorem core_arithmetic_mem_lem_1226 (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.coeff_iff_lem_50.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => matrix_linear_le_lem_2054 a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem core_arithmetic_nonempty_lem (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : CoreArithmeticNs1920 n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := core_arithmetic_mem_lem_1226 hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := core_arithmetic_nonempty_lem k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    MatrixLinearNs2.matrix_exists_lem_8 (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem tot_deg_exists_lem (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := core_arithmetic_eq_lem_24842 (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem matrix_exists_lem_2 {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (CoreArithmeticNs1920 n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (polynomial_rings_le_lem_1844 fun ν u _ _ => ?_) (core_arithmetic_le_lem_1444 fun i a b z _ => ⟨_, matrix_linear_le_lem_2054 a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ν (u := v) trivial trivial), by rw [convex_measure_eq_of_matrix_lem_154, ← core_arithmetic_eq_lem_22838 (H := H) ν]; exact congrArg _ (Units.ext (by simp [core_arithmetic_eq_lem_15176, h0])),
      by rw [convex_measure_eq_of_matrix_lem_154, convex_measure_eq_of_matrix_lem_154]; exact congrArg _ (Units.ext (by simp [core_arithmetic_eq_lem_15176, h1]))⟩
  · rw [matrix_eq_lem_446 _ t2, map_mul, h0, zero_mul, matrix_linear_ne_zero_lem_14]
  · rw [matrix_eq_lem_446 _ t2, matrix_eq_lem_446 _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem matrix_ne_zero_lem_2 (g : CoreArithmeticNs1920 n R) (y : IsPolynomialRingsEqPred490 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem inj_mem_lem (a : y ∈ submoduleDef_222 H R S) : φ ∘ y ∈ submoduleDef_222 H R' S := fun i b => by simp [a i b]
theorem matrix_mem_of_inj_lem_4 (i : Function.Injective φ) (a : φ ∘ y ∈ submoduleDef_222 H R' S) : y ∈ submoduleDef_222 H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem matrix_sum_eq_lem_132 (y : IsPolynomialRingsEqPred490 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem matrix_inj_mem_lem (a : g ∈ PolynomialRingsNs1658 H R S) : φ.mapMatrix g ∈ PolynomialRingsNs1658 H R' S := fun i j b => by simp [a i j b]
theorem core_arithmetic_mem_of_matrix_inj_lem (i : Function.Injective φ) (a : φ.mapMatrix g ∈ PolynomialRingsNs1658 H R' S) : g ∈ PolynomialRingsNs1658 H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def MatrixLinearNs2738 (k g : CoreArithmeticNs1920 n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 (l := l) 1)
theorem MatrixLinearNs2738.map (a : MatrixLinearNs2738 H t g) : MatrixLinearNs2738 H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact matrix_inj_mem_lem φ c⟩
theorem MatrixLinearNs2738.tensorLiouvilleDef_10 (i : Function.Injective φ) (e : t * u = 1) (a : MatrixLinearNs2738 H (φ.mapMatrix t) (φ.mapMatrix g)) : MatrixLinearNs2738 H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, core_arithmetic_mem_of_matrix_inj_lem φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem MatrixLinearNs2206.matrix_linear_eq_lem_5674 [IsLocalRing R] (γ : MatrixLinearNs2206 H R) (δ : CoreArithmeticNs654 H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ PolynomialRingsNs1658 H R (ArtinGaloisNs2926 (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.core_arithmetic_exists_lem_710 δ hg (matrix_eq_lem_2896 (γ.matrix_linear_exists_lem_162 hg).choose_spec.2.1 (Or.inr (matrix_linear_le_lem_1716 e).2))
  replace c := MatrixLinearNs2.core_arithmetic_mem_lem_658 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) c
  obtain ⟨v', v1, v2, -⟩ := γ.combinatorics_graph_eq_lem_2150 b
  obtain ⟨m', m1, log_sum_prod_exists_lem, -⟩ := matrix_linear_exists_lem_478 c
  have := matrix_abs_lt_lem_56 e (matrix_abs_lt_lem_56 (γ.matrix_linear_eq_zero_lem_226 v1) (matrix_linear_ne_zero_lem_396 (ArtinGaloisNs2926 (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, MatrixLinearNs2.matrix_linear_exists_lem_1462 log_sum_prod_exists_lem v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.matrix_eq_lem_6 a (by rwa [neg_neg]), one_mul]⟩
theorem ArtinGaloisNs636.core_arithmetic_exists_lem_344 (γ : ArtinGaloisNs636 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleDef_222 H R {0}) (hy : y - h ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ 0)) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ z ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ z ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, core_arithmetic_eq_lem_20322⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at core_arithmetic_eq_lem_20322
      have polynomial_rings_lt_lem_158 : w ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ 0) := fun a b => core_arithmetic_eq_lem_20322 a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ submoduleDef_222 H R (convex_measure_le_lem_54 Λ ρ k) := fun a b => mul_eq_zero_of_right _ (core_arithmetic_eq_lem_20322 a b)
      obtain ⟨t, t1, t2⟩ := γ.matrix_linear_exists_lem_532 e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, matrix_linear_mem_lem_1776 a b, polynomial_rings_lt_lem_158 a b],
        fun a b => by simp [mulVec_diagonal, matrix_linear_ne_zero_lem_38 a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (matrix_linear_exists_lem_472 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (matrix_linear_exists_lem_472 (add_mem (matrix_le_lem_144 t2 k.le_succ) (submodule_eq_zero_lem_20 e0)) (add_mem matrix_linear_mem_lem_1776 polynomial_rings_lt_lem_158) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ convex_measure_le_lem_54 Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), matrix_eq_lem_1910, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem ArtinGaloisNs636.core_arithmetic_exists_lem_1362 {k : Type} [Field k] (γ : ArtinGaloisNs636 H k) {t u : CoreArithmeticNs1920 n k} (ht : t ∈ T H ⊤) (hu : u ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) :
    ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_exists_lem_478 ht
  obtain ⟨z, -, rfl⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 t1
  let Λ' : ArtinGaloisFramesNs l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (MatrixLinearNs2.complex_analytic_eq_lem_4 z v)) fun a b => congrArg _ (MatrixLinearNs2.matrix_linear_eq_lem_9764 z a b)).ker
  have cm : ∀ e ∈ CoreArithmeticNs3786 H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : MatrixLinearNs2.artin_galois_eq_lem_1714 H z * e = e * MatrixLinearNs2.artin_galois_eq_lem_1714 H z := Matrix.ext fun p q => by
      rw [MatrixLinearNs2.artin_galois_eq_lem_1714, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), MatrixLinearNs2.matrix_linear_eq_lem_9764, show MatrixLinearNs2.complex_analytic_eq_lem_4 z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.matrix_linear_le_lem_1216 (matrix_linear_le_lem_2096 a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← matrix_linear_le_lem_2088, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : CoreArithmeticNs3786 H Λ' (⊤ : Subring k) ρ ≤ CoreArithmeticNs3786 H Λ ⊤ ρ := matrix_linear_ne_zero_lem_324 fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u₁ ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, ∃ u₀ ∈ CoreArithmeticNs3786 H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ PolynomialRingsNs1658 H k (convex_measure_le_lem_54 Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.matrix_linear_iff_lem_258.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, witt_subspace_eq_lem_336, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ CoreArithmeticNs3786 H Λ ⊤ ρ → y ∈ submoduleDef_222 H k (convex_measure_le_lem_54 Λ ρ j) → a - 1 - ad H.L k y ∈ PolynomialRingsNs1658 H k (convex_measure_le_lem_54 Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ PolynomialRingsNs1658 H k (convex_measure_le_lem_54 Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ PolynomialRingsNs1658 H k (convex_measure_le_lem_54 Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (matrix_le_lem_144 h3 j.le_succ) (submodule_eq_zero_lem_20 h2)
        exact ⟨by convert add_mem h3 (matrix_le_lem_144 (core_arithmetic_eq_lem_4456 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) h4 (γ.matrix_linear_iff_lem_258.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (matrix_le_lem_144 (core_arithmetic_eq_lem_4456 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) (γ.matrix_linear_iff_lem_258.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := γ.combinatorics_graph_eq_lem_2150 (le witt_subspace_eq_lem_336)
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_836 γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.matrix_linear_iff_lem_258.1 (mul_mem core_arithmetic_exists_lem_182 p1)).1) (by
        convert add_mem f (matrix_le_lem_144 (core_arithmetic_eq_lem_4456 (MatrixLinearNs2.core_arithmetic_iff_lem_22 Λ) (γ.matrix_linear_iff_lem_258.1 core_arithmetic_exists_lem_182).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, core_arithmetic_exists_lem_1208])
      replace core_arithmetic_le_lem_1694 : y ∈ submoduleDef_222 H k (convex_measure_le_lem_54 Λ ρ j) := fun _ => γ.coreArithmeticDef_100 core_arithmetic_le_lem_1694
      obtain ⟨y₀, a1, a2, a3⟩ := matrix_linear_exists_lem_592 (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.matrix_linear_exists_lem_532 (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ core_arithmetic_le_lem_1694 a fun s => b ⟨c, s.2⟩) (a1 a)
      have h_norm_le_hyp_56 : (fun a => ((MatrixLinearNs2.complex_analytic_eq_lem_4 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ submoduleDef_222 H k (convex_measure_le_lem_54 Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ core_arithmetic_le_lem_1694) core_arithmetic_le_lem_1694 a b)
      have h_norm_le_hyp_86 : MatrixLinearNs2.artin_galois_eq_lem_1714 H z *ᵥ (fun a => ((MatrixLinearNs2.complex_analytic_eq_lem_4 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((MatrixLinearNs2.complex_analytic_eq_lem_4 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ core_arithmetic_le_lem_1694) core_arithmetic_le_lem_1694 a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : MatrixLinearNs2.complex_analytic_eq_lem_4 z _ = 1)⟩))) _
      generalize (fun a => ((MatrixLinearNs2.complex_analytic_eq_lem_4 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at h_norm_le_hyp_56 h_norm_le_hyp_86
      obtain ⟨s, s1, s2⟩ := γ.matrix_linear_exists_lem_532 h_norm_le_hyp_56
      obtain ⟨s', witt_subspace_eq_lem_2272, -, witt_subspace_eq_lem_3180⟩ := γ.combinatorics_graph_eq_lem_2150 s1
      have abelianHeightsDef_260 := γ.norm_integral_eq_of_measurable_lem (Λ' := ⊥) (by simp) (matrix_linear_ne_zero_lem_222 t1) (matrix_linear_ne_zero_lem_222 ht) matrix_linear_le_lem_2088 s1
      have n1 := mul_mem (mul_mem abelianHeightsDef_260 p1) witt_subspace_eq_lem_2272
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem witt_subspace_eq_lem_336 r1, by
        simp only [mul_assoc, e, ← mul_assoc s', witt_subspace_eq_lem_3180, ← mul_assoc t (MatrixLinearNs2.artin_galois_eq_lem_1714 H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := MatrixLinearNs2.artin_galois_eq_lem_1714 H z * s * t) p1 (add_mem h_norm_le_hyp_56 (sub_mem (a3 _ core_arithmetic_le_lem_1694) core_arithmetic_le_lem_1694)) ?_).1 (L n1 h_norm_le_hyp_56 s2).2) (L (le witt_subspace_eq_lem_336) core_arithmetic_le_lem_1694 y2).2)
        (L (le witt_subspace_eq_lem_336) (a3 _ core_arithmetic_le_lem_1694) (mono_le_lem_8 r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', witt_subspace_eq_lem_3180, mul_one, ← mul_assoc q, matrix_linear_ne_zero_lem_334, one_mul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996]; abel
      rw [← h_norm_le_hyp_86, (MatrixLinearNs2.matrix_linear_ne_zero_lem_616 z).matrix_linear_eq_lem_11628 matrix_linear_le_lem_2088, ← matrix_linear_le_lem_2088, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact matrix_abs_lt_lem_56 (matrix_abs_lt_lem_56 (matrix_linear_ne_zero_lem_396 ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (matrix_linear_ne_zero_lem_396 ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem ArtinGaloisNs636.core_arithmetic_mem_lem_774 [Nontrivial R] (γ : ArtinGaloisNs636 H R) (h : g ∈ IsZmodLePred2 H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.suppSumDef hj e⟩⟩

end PureShimura.MatrixLinearNs1452
