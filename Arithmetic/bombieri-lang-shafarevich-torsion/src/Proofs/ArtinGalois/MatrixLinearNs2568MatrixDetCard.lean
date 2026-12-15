import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEq
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm.MatrixLinearNs2568
open Matrix Finset Equiv
variable {k K : Type} [Field k] [Field K] [Algebra k K] {p q : ℕ}

theorem matrix_det_card_eq_lem_4 (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) : (M * N).det = ∑ I : Fin p → Fin q, (M.submatrix id I).det * ∏ b, N (I b) b := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ, sum_mul, submatrix_apply, id, prod_mul_distrib, mul_assoc]
  rw [sum_comm]
theorem det_card_eq_of_matrix_sum_lem (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) :
    ∑ I : Fin p → Fin q, (M.submatrix id I).det * (N.submatrix I id).det = (Fintype.card (Perm (Fin p)) : K) * (M * N).det := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun I _ => by rw [det_apply' (N.submatrix I id), mul_sum], sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [matrix_det_card_eq_lem_4]
  refine Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl _)) _ _ fun I => ?_
  show _ = ((M.submatrix id I).submatrix id σ).det * ∏ b, N (I (σ b)) b
  rw [det_permute', mul_left_comm, mul_assoc]
  rfl
theorem val_iff_lem_8 (O : ValuationSubring K) (x : K) : x ∉ O ↔ x ≠ 0 ∧ O.valuation x⁻¹ < 1 := by
  rw [← O.valuation_le_one_iff, not_le, map_inv₀]
  constructor
  · exact fun h => ⟨fun z => by rw [z, map_zero] at h; exact not_lt_zero h, (inv_lt_one₀ (zero_lt_one.trans h)).2 h⟩
  · exact fun h => (inv_lt_one₀ (O.valuation.pos_iff.2 h.1)).1 h.2
theorem subsetEqualIndicator (O : ValuationSubring K) (x : K) : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · exact fun h => ⟨fun z => by rw [z, map_zero] at h; exact zero_ne_one h, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · exact fun h => le_antisymm ((O.valuation_le_one_iff x).2 h.2.1) (not_lt.1 fun l => (val_iff_lem_8 O x⁻¹).2 ⟨inv_ne_zero h.1, by rwa [inv_inv]⟩ h.2.2)
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 [CharZero k] (O : ValuationSubring K) (o : ∀ a : k, algebraMap k K a ∈ O) (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) (h : M * N = 1) (ρ : K)
    (l : ∀ I, O.valuation (M.submatrix id I).det ≤ O.valuation ρ) : ∃ I : Fin p → Fin q, (N.submatrix I id).det ≠ 0 ∧
      ∀ (m : ℕ) s, s * ρ ^ m ∈ O → s / (N.submatrix I id).det ^ m ∈ O := by
  obtain ⟨I, hI⟩ : ∃ I : Fin p → Fin q, ¬ O.valuation (ρ * (N.submatrix I id).det) < 1 := by
    by_contra! c
    have s := O.valuation.map_sum_lt (s := univ) (f := fun I : Fin p → Fin q => (M.submatrix id I).det * (N.submatrix I id).det) one_ne_zero fun I _ =>
      lt_of_le_of_lt (by rw [map_mul, map_mul]; exact mul_le_mul' (l I) le_rfl) (c I)
    rw [det_card_eq_of_matrix_sum_lem, h, det_one, mul_one, ← map_natCast (algebraMap k K)] at s
    refine s.ne ((subsetEqualIndicator O _).2 ⟨(map_ne_zero _).2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero), o _, ?_⟩)
    rw [← map_inv₀]
    exact o _
  have n : ρ * (N.submatrix I id).det ≠ 0 := fun z => hI (by rw [z, map_zero]; exact zero_lt_one)
  have i : (ρ * (N.submatrix I id).det)⁻¹ ∈ O := by_contra fun c => hI (by simpa only [inv_inv] using ((val_iff_lem_8 O _).1 c).2)
  refine ⟨I, right_ne_zero_of_mul n, fun m s hs => ?_⟩
  have := mul_mem hs (pow_mem i m)
  rwa [mul_assoc, ← mul_pow, mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul n), inv_pow, ← div_eq_mul_inv] at this
theorem matrix_linear_eq_of_mvpoly_poly_lem (τ : Fin p → K) (h : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i => (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = fun i => (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := ⟨_, rfl⟩
  have e : ∀ i, (u i : K) = τ i := fun i => by rw [hu]
  rw [← hu]
  have a : AlgebraicIndependent k u := AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range τ)).val (by rw [hu]; exact h)
  have l : IntermediateField.adjoin k (Set.range τ) ≤ (IntermediateField.adjoin k (Set.range u)).map (IntermediateField.adjoin k (Set.range τ)).val :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => ⟨u i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩, e i⟩)
  refine a.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => ?_⟩)
  obtain ⟨z, m, w⟩ := l x.2
  exact (Subtype.ext w : z = x) ▸ isAlgebraic_algebraMap (⟨z, m⟩ : IntermediateField.adjoin k (Set.range u))
theorem val_lt_lem_294 {ι : Type} (O : ValuationSubring K) (y : ι → K) (u : Fin p → K) (ξ : K) (h : (∀ i, y i ∈ O) → O.valuation ξ < 1 ∨ ∀ i, O.valuation (u i) = 1) :
    ∃ A B : Finset K, ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ B, O.valuation b < 1) ∧ ∀ O' : ValuationSubring K, (∀ a ∈ A, a ∈ O') → (∀ b ∈ B, O'.valuation b < 1) →
      (∀ i, y i ∈ O') → O'.valuation ξ < 1 ∨ ∀ i, O'.valuation (u i) = 1 := by
  classical
  by_cases c : ∀ i, y i ∈ O
  · rcases h c with h | h
    · exact ⟨∅, {ξ}, ⟨by simp, by simpa using h⟩, fun O' _ b _ => .inl (b ξ (mem_singleton_self ξ))⟩
    · refine ⟨univ.image u ∪ univ.image fun i => (u i)⁻¹, ∅, ⟨forall_mem_union.2 ⟨forall_mem_image.2 fun i _ => ((subsetEqualIndicator O _).1 (h i)).2.1,
        forall_mem_image.2 fun i _ => ((subsetEqualIndicator O _).1 (h i)).2.2⟩, by simp⟩, fun O' a _ _ => .inr fun i => (subsetEqualIndicator O' _).2 ⟨((subsetEqualIndicator O _).1 (h i)).1, ?_, ?_⟩⟩
      · exact a _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      · exact a _ (mem_union_right _ (mem_image_of_mem (fun i => (u i)⁻¹) (mem_univ i)))
  · obtain ⟨i, hi⟩ := not_forall.1 c
    obtain ⟨a, b⟩ := (val_iff_lem_8 O _).1 hi
    exact ⟨∅, {(y i)⁻¹}, ⟨by simp, fun _ m => mem_singleton.1 m ▸ b⟩, fun O' _ w m => ((val_iff_lem_8 O' _).2 ⟨a, w _ (mem_singleton_self _)⟩ (m i)).elim⟩
end SmoothHypersurfaces.EffectiveForm.MatrixLinearNs2568

namespace SmoothHypersurfaces.EffectiveForm
open Finset
theorem artin_galois_iff_lem_448 : IsCoreArithmeticEqPred1506 := by
  intro mvpoly_poly_le_of_submodule_lem cp ι K _ _ _ p m y τ f ind H
  classical
  obtain ⟨G, hG⟩ : ∃ G : (Fin p → K) × K × (Fin p → Derivation ℚ K K) → Prop, ∀ d, G d ↔ d.2.1 ≠ 0 ∧ matrix_linear_eq_lem_128 d.1 (fun a i => d.2.2 a (d.1 i)) ≠ 0 ∧
    (∀ a i, d.2.2 a (τ i) = if a = i then 1 else 0) ∧ ∀ i, d.1 i ∈ IntermediateField.adjoin ℚ (Set.range τ) := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring K → (Fin p → K) × K × (Fin p → Derivation ℚ K K) → Prop, ∀ O d, P O d ↔ d.2.1 ∈ O ∧
    (∀ i, f * mvpoly_poly_eq_lem τ i / (matrix_linear_eq_lem_128 d.1 (fun a i => d.2.2 a (d.1 i)) * d.2.1) ^ m ∈ O) ∧ ((∀ i, y i ∈ O) → O.valuation d.2.1 < 1 ∨ ∀ i, O.valuation (d.1 i) = 1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have loc : ∀ O : ValuationSubring K, Over ℚ O → ∃ d, G d ∧ P O d := fun O o => by
    obtain ⟨ρ, ⟨q, z, t, z0, e, l⟩, hρ⟩ := H O o
    obtain ⟨u, D, u1, d1, ideal_zmod_eventually_lem, mvpolyPolyDef_950⟩ := mvpoly_poly_le_of_submodule_lem ℚ K O _ p _ (univ.image z) o (MatrixLinearNs2568.matrix_linear_eq_of_mvpoly_poly_lem τ ind)
    replace d1 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := d1
    replace ideal_zmod_eventually_lem : matrix_linear_eq_lem_128 u (fun a i => D a (u i)) ≠ 0 := ideal_zmod_eventually_lem
    obtain ⟨I, n, hI⟩ := MatrixLinearNs2568.matrix_linear_mem_of_mvpoly_poly_lem_134 O o (Matrix.of t) (Matrix.of fun i b => D b (z i) / z i) (Matrix.ext fun a b => by
      rw [Matrix.one_apply, Matrix.mul_apply]
      exact ((e (D b) a).symm.trans (d1 b a)).trans (if_congr eq_comm rfl rfl)) ρ l
    rw [← Matrix.det_transpose] at n hI
    obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, ((Matrix.of fun i b => D b (z i) / z i).submatrix I id).transpose.det = J := ⟨_, rfl⟩
    obtain ⟨core_arithmetic_eq_lem_9840, prop_fld_68⟩ : O.valuation J ≤ O.valuation (matrix_linear_eq_lem_128 u fun a i => D a (u i)) ∧ ((∃ i, O.valuation (u i) ≠ 1) → (∀ i, O.valuation (z (I i)) = 1) →
        O.valuation J < O.valuation (matrix_linear_eq_lem_128 u fun a i => D a (u i))) := by
      rw [← matrix_eq_zero_lem_168]
      exact mvpolyPolyDef_950 (fun i => z (I i)) fun i => mem_image_of_mem _ (mem_univ _)
    rw [matrix_eq_zero_lem_168] at n hI
    have v0 := O.valuation.pos_iff.2 ideal_zmod_eventually_lem
    refine ⟨(u, J / matrix_linear_eq_lem_128 u (fun a i => D a (u i)), D), (hG _).2 ⟨div_ne_zero n ideal_zmod_eventually_lem, ideal_zmod_eventually_lem, d1, u1⟩, (hP _ _).2 ⟨(O.valuation_le_one_iff _).1 ?_, fun i => ?_, fun w => ?_⟩⟩
    · show O.valuation (J / matrix_linear_eq_lem_128 u fun a i => D a (u i)) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ v0).2 core_arithmetic_eq_lem_9840
    · show f * mvpoly_poly_eq_lem τ i / (matrix_linear_eq_lem_128 u (fun a i => D a (u i)) * (J / matrix_linear_eq_lem_128 u fun a i => D a (u i))) ^ m ∈ O
      rw [mul_div_cancel₀ _ ideal_zmod_eventually_lem]
      exact hI m _ (hρ i)
    · refine or_iff_not_imp_right.2 fun c => ?_
      show O.valuation (J / matrix_linear_eq_lem_128 u fun a i => D a (u i)) < 1
      rw [map_div₀]
      exact (div_lt_one₀ v0).2 (prop_fld_68 (not_forall.1 c) fun i => (z0 (I i)).2 w)
  have nb : ∀ O : ValuationSubring K, ∃ (A B : Finset K) (d : _), G d ∧ ((∀ a ∈ A, a ∈ O) ∧ ∀ b ∈ B, O.valuation b < 1) ∧
      ∀ O' : ValuationSubring K, (∀ a ∈ A, a ∈ O') → (∀ b ∈ B, O'.valuation b < 1) → Over ℚ O' → P O' d := fun O => by
    by_cases o : Over ℚ O
    · obtain ⟨d, g, h⟩ := loc O o
      obtain ⟨h1, h2, h3⟩ := (hP _ _).1 h
      obtain ⟨A, B, ⟨a, b⟩, c⟩ := MatrixLinearNs2568.val_lt_lem_294 O y d.1 d.2.1 h3
      refine ⟨insert d.2.1 (A ∪ univ.image fun i => f * mvpoly_poly_eq_lem τ i / (matrix_linear_eq_lem_128 d.1 (fun a i => d.2.2 a (d.1 i)) * d.2.1) ^ m), B, d, g,
        ⟨(forall_mem_insert _ _ _).2 ⟨h1, forall_mem_union.2 ⟨a, forall_mem_image.2 fun i _ => h2 i⟩⟩, b⟩, fun O' a' b' _ => ?_⟩
      obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (forall_mem_insert _ _ _).1 a'
      obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := forall_mem_union.1 linear_recurrence_eq_lem_500
      exact (hP _ _).2 ⟨linear_recurrence_eq_lem_486, fun i => forall_mem_image.1 linear_recurrence_eq_lem_320 (mem_univ i), c O' linear_recurrence_eq_lem_500 b'⟩
    · obtain ⟨d, g, -⟩ := loc ⊤ fun _ => ValuationSubring.mem_top _
      obtain ⟨a, ha⟩ := not_forall.1 o
      obtain ⟨a1, a2⟩ := (MatrixLinearNs2568.val_iff_lem_8 O _).1 ha
      exact ⟨∅, {(algebraMap ℚ K a)⁻¹}, d, g, ⟨fun _ h => absurd h (notMem_empty _), fun _ h => mem_singleton.1 h ▸ a2⟩,
        fun O' _ w o' => ((MatrixLinearNs2568.val_iff_lem_8 O' _).2 ⟨a1, w _ (mem_singleton_self _)⟩ (o' a)).elim⟩
  choose A B d g c1 c2 using nb
  obtain ⟨s, hs⟩ := cp K _ A B fun O => ⟨O, c1 O⟩
  refine ⟨s.card, fun j => (d (s.equivFin.symm j)).1, fun j => (d (s.equivFin.symm j)).2.1, fun j => (d (s.equivFin.symm j)).2.2, fun j => (hG _).1 (g _), fun O o => ?_⟩
  obtain ⟨i, m, a, b⟩ := hs O
  obtain ⟨j, hj⟩ := s.equivFin.symm.surjective ⟨i, m⟩
  obtain rfl : (s.equivFin.symm j).1 = i := congrArg Subtype.val hj
  exact ⟨j, (hP _ _).1 (c2 _ O a b o)⟩
end SmoothHypersurfaces.EffectiveForm
