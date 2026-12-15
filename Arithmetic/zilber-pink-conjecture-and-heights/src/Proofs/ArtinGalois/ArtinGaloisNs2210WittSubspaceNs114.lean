import Mathlib

set_option autoImplicit false
namespace PureShimuraBounds.K.ArtinGaloisNs2210
open Polynomial Module IntermediateField Finset

def WittSubspaceNs114 (k : IntermediateField ℚ ℂ) (h : ℝ) (c : ℂ) : Prop := c ∈ k ∧ IsIntegral ℤ c ∧ ∀ θ : ℂ ≃+* ℂ, ‖θ c‖ ≤ h
variable {k k' : IntermediateField ℚ ℂ} {h h' : ℝ} {a b : ℂ} {ι : Type}
namespace WittSubspaceNs114
theorem mono (x : WittSubspaceNs114 k h a) (l : k ≤ k') (l' : h ≤ h') : WittSubspaceNs114 k' h' a := ⟨l x.1, x.2.1, fun θ => (x.2.2 θ).trans l'⟩
theorem mul (x : WittSubspaceNs114 k h a) (y : WittSubspaceNs114 k h' b) : WittSubspaceNs114 k (h * h') (a * b) := ⟨mul_mem x.1 y.1, x.2.1.mul y.2.1, fun θ => by
  rw [map_mul, norm_mul]; exact mul_le_mul (x.2.2 θ) (y.2.2 θ) (norm_nonneg _) ((norm_nonneg _).trans (x.2.2 θ))⟩
theorem pow (x : WittSubspaceNs114 k h a) (n : ℕ) : WittSubspaceNs114 k (h ^ n) (a ^ n) := ⟨pow_mem x.1 n, x.2.1.pow n, fun θ => by
  rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (x.2.2 θ) n⟩
theorem sum_prod_mem_of_mvpoly_poly_lem (s : Finset ι) {f : ι → ℂ} {g : ι → ℝ} (x : ∀ i ∈ s, WittSubspaceNs114 k (g i) (f i)) : WittSubspaceNs114 k (∏ i ∈ s, g i) (∏ i ∈ s, f i) :=
  ⟨prod_mem fun i m => (x i m).1, .prod _ fun i m => (x i m).2.1, fun θ => by
    rw [map_prod, norm_prod]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i m => (x i m).2.2 θ⟩
theorem core_arithmetic_prop_lem_8 (s : Finset ι) {f : ι → ℂ} (x : ∀ i ∈ s, WittSubspaceNs114 k h (f i)) : WittSubspaceNs114 k (s.card * h) (∑ i ∈ s, f i) :=
  ⟨sum_mem fun i m => (x i m).1, .sum _ fun i m => (x i m).2.1, fun θ => by
    rw [map_sum, ← nsmul_eq_mul]; exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun i m => (x i m).2.2 θ)⟩
theorem mvpoly_poly_eq_lem_20 (l : 0 ≤ h) : WittSubspaceNs114 k h 0 := ⟨zero_mem _, isIntegral_zero, fun _ => by rwa [map_zero, norm_zero]⟩
end WittSubspaceNs114

theorem threeSiteGhzOrWittVar [Fintype ι] {R : ℕ} {P : MvPolynomial (ι ⊕ Unit) ℂ} (d : P.totalDegree ≤ R) {r s : ℂ} {v : ι → ℂ}
    (c : ∀ m, WittSubspaceNs114 k h (r * P.coeff m)) (hs : WittSubspaceNs114 k h' s) (core_arithmetic_eq_lem_15176 : ∀ i, WittSubspaceNs114 k h' (s * v i)) : ∃ p : ℂ[X], p.natDegree ≤ R ∧
      (∀ n, WittSubspaceNs114 k (P.support.card * (h * h' ^ R)) (p.coeff n)) ∧ ∀ t, p.eval t = r * s ^ R * MvPolynomial.eval (Sum.elim v fun _ => t) P := by
  have e : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ R := fun m w => by
    have := (MvPolynomial.le_totalDegree w).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a => m (.inr a)] at this
  refine ⟨∑ m ∈ P.support, monomial (m (.inr ())) (r * P.coeff m * (s ^ (R - ∑ i, m (.inl i)) * ∏ i, (s * v i) ^ m (.inl i))),
    natDegree_sum_le_of_forall_le _ _ fun m w => (natDegree_monomial_le _).trans (le_of_add_le_right (e m w)), fun n => ?_, fun t => ?_⟩
  · rw [finsetSum_coeff]
    refine .core_arithmetic_prop_lem_8 _ fun m w => ?_
    have := (c m).mul ((hs.pow (R - ∑ i, m (.inl i))).mul (.sum_prod_mem_of_mvpoly_poly_lem univ fun i _ => (core_arithmetic_eq_lem_15176 i).pow (m (.inl i))))
    rw [prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel (le_of_add_le_left (e m w))] at this
    rw [coeff_monomial]
    split_ifs
    exacts [this, .mvpoly_poly_eq_lem_20 ((norm_nonneg _).trans (this.2.2 (.refl ℂ)))]
  · rw [eval_finsetSum, MvPolynomial.eval_eq', mul_sum]
    refine sum_congr rfl fun m w => ?_
    conv_rhs => rw [← Nat.sub_add_cancel (le_of_add_le_left (e m w))]
    simp only [eval_monomial, Fintype.prod_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, Sum.elim_inl, Sum.elim_inr, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, pow_add]
    ring

theorem matrix_linear_exists_of_poly_lem {p : ℂ[X]} (p0 : p ≠ 0) (c : ∀ n, WittSubspaceNs114 k h (p.coeff n)) {z : ℂ} (e : p.eval z = 0) :
    (IsIntegral k z ∧ (minpoly k z).natDegree ≤ p.natDegree) ∧ ∀ k', k ≤ k' → z ∈ k' → WittSubspaceNs114 k' (2 * h) (p.leadingCoeff * z) := by
  refine ⟨?_, fun k' l m => ⟨mul_mem (l (c _).1) m, ?_, fun θ => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k ℂ) p).1 ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, (c n).1⟩, rfl⟩)
    rw [eval_map_algebraMap] at e
    have q0 : q ≠ 0 := fun w => p0 (by rw [w, Polynomial.map_zero])
    exact ⟨IsAlgebraic.isIntegral ⟨q, q0, e⟩, (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k z q0 e)).trans (natDegree_map _).ge⟩
  · obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap (integralClosure ℤ ℂ) ℂ) p).1
      ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, (c n).2.1⟩, rfl⟩)
    rw [eval_map_algebraMap] at e
    rw [leadingCoeff_map_of_injective Subtype.val_injective, ← Algebra.smul_def]
    exact isIntegral_trans _ (isIntegral_leadingCoeff_smul q z e)
  · have h0 := (norm_nonneg _).trans ((c 0).2.2 θ)
    lift h to NNReal using h0
    have q0 := Polynomial.map_ne_zero (f := θ.toRingHom) p0
    have := (IsRoot.norm_lt_cauchyBound q0 (IsRoot.map (f := θ.toRingHom) e)).le.trans (add_le_add_left (div_le_div_of_nonneg_right
      (Finset.sup_le fun n _ => show _ ≤ h by rw [coeff_map]; exact (c n).2.2 θ) zero_le) 1)
    have a0 := norm_pos_iff.2 (leadingCoeff_ne_zero.2 q0)
    rw [leadingCoeff_map] at this a0
    have : ‖θ z‖ ≤ h / ‖θ p.leadingCoeff‖ + 1 := this
    have a0 : 0 < ‖θ p.leadingCoeff‖ := a0
    rw [map_mul, norm_mul, two_mul]
    exact (mul_le_mul_of_nonneg_left this a0.le).trans (by
      rw [mul_add, mul_one, mul_div_cancel₀ _ a0.ne']; exact add_le_add_right ((c _).2.2 θ) _)

theorem finrank_card_le_of_nat_deg_lem_2 (R : ℕ) (s : Finset ℂ) (h : ∀ z ∈ s, IsIntegral k z ∧ (minpoly k z).natDegree ≤ R) :
    finrank k (adjoin k (s : Set ℂ)) ≤ R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert z s n ih =>
    have w := h z (mem_insert_self z s)
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem n, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank w.1).trans_le w.2) (ih fun x m => h x (mem_insert_of_mem m)))

theorem matrix_linear_le_lem_224 {F L : Type} (k : Type) [Field F] [Field k] [Field L] [Algebra F k] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
    (E : IntermediateField k L) [FiniteDimensional F k] [FiniteDimensional k E] :
    FiniteDimensional F (E.restrictScalars F) ∧ finrank F (E.restrictScalars F) = finrank F k * finrank k E :=
  have : IsScalarTower F k E := ⟨fun a b c => Subtype.ext (smul_assoc a b c.1)⟩
  have f : Module.Finite F E := .trans k E
  ⟨f, (finrank_mul_finrank F k E).symm⟩

theorem InjMvpolyPolyStruct [Fintype ι] [FiniteDimensional ℚ k] {R : ℕ} (ArtinGaloisNs1956 : 1 ≤ R) (n : Fintype.card ι ≤ R) (h1 : 1 ≤ h) (z : ι → ℂ)
    (H : ∀ j, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ R ∧ (∀ n, WittSubspaceNs114 k h (p.coeff n)) ∧ p.eval (z j) = 0) : ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * R ^ R ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i : Option ι, WittSubspaceNs114 k' ((2 * h) ^ R) (s * i.elim 1 z) := by
  classical
  choose p p0 d c e using H
  have w := fun j => matrix_linear_exists_of_poly_lem (p0 j) (c j) (e j)
  have i : ∀ x ∈ univ.image z, IsIntegral k x ∧ (minpoly k x).natDegree ≤ R := forall_mem_image.2 fun j _ => ⟨(w j).1.1, (w j).1.2.trans (d j)⟩
  have : FiniteDimensional k (adjoin k (univ.image z : Set ℂ)) := finiteDimensional_adjoin fun x m => (i x m).1
  have l : k ≤ (adjoin k (univ.image z : Set ℂ)).restrictScalars ℚ := fun x m => (adjoin k _).algebraMap_mem ⟨x, m⟩
  have g : ∀ f : ι → ℂ, (∀ j, WittSubspaceNs114 ((adjoin k (univ.image z : Set ℂ)).restrictScalars ℚ) (2 * h) (f j)) →
      WittSubspaceNs114 ((adjoin k (univ.image z : Set ℂ)).restrictScalars ℚ) ((2 * h) ^ R) (∏ j, f j) := fun f a =>
    (WittSubspaceNs114.sum_prod_mem_of_mvpoly_poly_lem univ fun j _ => a j).mono le_rfl (by rw [prod_const]; exact pow_le_pow_right₀ (by linarith) n)
  have a := fun j => (c j (p j).natDegree).mono l (show h ≤ 2 * h by linarith)
  refine ⟨_, l, (matrix_linear_le_lem_224 k _).1, (matrix_linear_le_lem_224 k _).2.trans_le
    (Nat.mul_le_mul_left _ ((finrank_card_le_of_nat_deg_lem_2 R _ i).trans (Nat.pow_le_pow_right ArtinGaloisNs1956 (card_image_le.trans n)))), ∏ j, (p j).leadingCoeff,
    prod_ne_zero_iff.2 fun j _ => leadingCoeff_ne_zero.2 (p0 j), ?_⟩
  rintro (_ | j)
  · exact (mul_one (∏ j, (p j).leadingCoeff)).symm ▸ g _ a
  · have := g (fun i => (p i).leadingCoeff * if i = j then z j else 1) fun i => by
      split_ifs with u
      · exact u ▸ (w i).2 _ l (subset_adjoin k _ (mem_image_of_mem z (mem_univ i)))
      · rw [mul_one]; exact a i
    rwa [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ j)] at this

theorem coreArithmeticDef_100 [Fintype ι] {R : ℕ} {P : MvPolynomial ι ℂ} (d : P.totalDegree ≤ R) : P.support.card ≤ (R + 1) ^ Fintype.card ι := by
  classical
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (R + 1)) (fun m : ι →₀ ℕ => ⇑m) (fun m w => mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
    mem_range_succ_iff.2 ((MvPolynomial.monomial_le_degreeOf i w).trans ((MvPolynomial.degreeOf_le_totalDegree P i).trans d))))
    DFunLike.coe_injective.injOn).trans_eq (by simp)

end PureShimuraBounds.K.ArtinGaloisNs2210
