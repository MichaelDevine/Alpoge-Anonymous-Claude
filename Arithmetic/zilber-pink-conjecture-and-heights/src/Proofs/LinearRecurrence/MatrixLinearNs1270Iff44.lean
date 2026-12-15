import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex PureShimura.BinaryPolynomial Polynomial

theorem val_iff_lem_44 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (h : a ≤ 1) (h' : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left' h).trans_lt h'
theorem prime_val_lt_lem_8 (z : ℂ) (h : IsAlgebraic ℚ z) : ∃ r : ℕ, 0 < r ∧ ∀ (q : ℕ) (O : ValuationSubring ℂ), q.Prime → ¬ q ∣ r →
    O.valuation (q : ℂ) < 1 → z ∈ O := by
  obtain ⟨n, n0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n0, fun q O p d v => ?_⟩
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := O))
  obtain ⟨a, b, c⟩ := (Nat.prime_iff_prime_int.1 p).irreducible.coprime_iff_not_dvd.2 (mt Int.natCast_dvd.1 d)
  refine (O.mem_or_inv_mem z).elim id fun m => by_contra fun k => ?_
  have z0 : z ≠ 0 := fun o => k (o ▸ O.zero_mem)
  have l : O.valuation z⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using z0), ← not_le, O.valuation_le_one_iff]; exact k
  have : (1 : ℂ) = a * q + b * w * z⁻¹ := by
    rw [show (w : ℂ) = n • z from e, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel_right₀ z0]; exact_mod_cast c.symm
  refine lt_irrefl (O.valuation 1) (lt_of_eq_of_lt (congrArg _ this) ?_)
  rw [map_one]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact val_iff_lem_44 ((O.valuation_le_one_iff _).2 (intCast_mem O a)) v
  · exact val_iff_lem_44 ((O.valuation_le_one_iff _).2 (mul_mem (intCast_mem O b) w.2)) l
theorem polynomial_rings_eq_zero_of_inj_lem_4 {p : ℚ[X]} (h : p ≠ 0) : ∃ r : ℕ, 0 < r ∧ ∀ a : ℂ, aeval a p = 0 → ArtinGaloisNs1938 r a := by
  classical
  choose! ρ abelianHeightsDef_526 r1 using prime_val_lt_lem_8
  let T := (p.aroots ℂ).toFinset
  have t : ∀ a, a ∈ T ↔ aeval a p = 0 := fun a => by simp [T, h]
  have al : ∀ a ∈ T, IsAlgebraic ℚ a := fun a m => ⟨p, h, (t a).1 m⟩
  refine ⟨∏ x ∈ T ×ˢ T, ρ x.2 * ρ (x.1 - x.2)⁻¹, Finset.prod_pos fun x m => ?_, fun a m q O σ polynomialRingsDef_1072 d v s => by_contra fun n => ?_⟩
  · rw [Finset.mem_product] at m
    exact mul_pos (abelianHeightsDef_526 _ (al _ m.2)) (abelianHeightsDef_526 _ ((al _ m.1).sub (al _ m.2)).inv)
  have m1 := (t a).2 m
  have log_sum_prod_exists_lem := (t (σ a)).2 ((aeval_algHom_apply σ.toRingHom.toRatAlgHom a p).trans (by rw [m, map_zero]))
  have k := Finset.dvd_prod_of_mem (fun x : ℂ × ℂ => ρ x.2 * ρ (x.1 - x.2)⁻¹) (Finset.mk_mem_product log_sum_prod_exists_lem m1)
  have := val_iff_lem_44 ((O.valuation_le_one_iff _).2 (r1 _ ((al _ log_sum_prod_exists_lem).sub (al _ m1)).inv q O polynomialRingsDef_1072
    (fun x => d ((x.mul_left _).trans k)) v)) (s a (r1 _ (al _ m1) q O polynomialRingsDef_1072 (fun x => d ((x.mul_right _).trans k)) v) (al _ m1))
  rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 n), map_one] at this
  exact lt_irrefl _ this
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cont_eq_of_mvpoly_poly_lem_28 {Z : Set (Matrix ι ι ℂ)} (c : ∀ A ∈ Z, ∀ B ∈ Z, A * B = B * A) {A : Matrix ι ι ℂ} (m : A ∈ Z) {a : ℂ}
    (h : a ∈ spectrum ℂ A) : ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v ∧ ∀ B ∈ Z, ∃ b : ℂ, B *ᵥ v = b • v := by
  have st : ∀ A ∈ Z, ∀ (a : ℂ), ∀ B ∈ Z, ∀ v ∈ Module.End.eigenspace A.toLin' a, B *ᵥ v ∈ Module.End.eigenspace A.toLin' a :=
    fun A m a B n v e => by
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at e ⊢
      rw [mulVec_mulVec, c A m B n, ← mulVec_mulVec, e, mulVec_smul]
  obtain ⟨W, ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩, complexAnalyticDef_66⟩ := exists_minimal_of_wellFoundedLT (fun W : Submodule ℂ (ι → ℂ) => W ≠ ⊥ ∧
    W ≤ Module.End.eigenspace A.toLin' a ∧ ∀ B ∈ Z, ∀ v ∈ W, B *ᵥ v ∈ W)
    ⟨_, Module.End.hasEigenvalue_iff_mem_spectrum.2 (by rwa [spectrum_toLin']), le_rfl, st A m a⟩
  obtain ⟨v, v1, v0⟩ := (Submodule.ne_bot_iff _).1 abelianHeightsDef_260
  refine ⟨v, v0, Module.End.mem_eigenspace_iff.1 (complexAnalyticDef_38 v1), fun B n => ?_⟩
  have := Submodule.nontrivial_iff_ne_bot.2 abelianHeightsDef_260
  obtain ⟨b, e⟩ := Module.End.exists_eigenvalue (B.toLin'.restrict (complexAnalyticDef_128 B n))
  obtain ⟨u, e⟩ := e.exists_hasEigenvector
  exact ⟨b, Module.End.mem_eigenspace_iff.1 (complexAnalyticDef_66 (y := W ⊓ Module.End.eigenspace B.toLin' b) ⟨(Submodule.ne_bot_iff _).2
    ⟨u, ⟨u.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val e.apply_eq_smul)⟩, fun o => e.2 (Subtype.ext o)⟩,
      inf_le_left.trans complexAnalyticDef_38, fun C k v x => ⟨complexAnalyticDef_128 C k v x.1, st B n b C k v x.2⟩⟩ inf_le_left v1).2⟩
theorem linear_recurrence_lt_of_submodule_matrix_lem (Z : Submodule ℚ (Matrix ι ι ℚ)) (c : ∀ A ∈ Z, ∀ B ∈ Z, A * B = B * A) :
    ∃ r : ℕ, 0 < r ∧ ∀ A ∈ Z, ∀ a ∈ spectrum ℂ (A.map (Rat.cast : ℚ → ℂ)), ArtinGaloisNs1938 r a := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian Z
  obtain ⟨r, abelianHeightsDef_526, r1⟩ := polynomial_rings_eq_zero_of_inj_lem_4 (p := ∏ B ∈ s, B.charpoly) (Finset.prod_ne_zero_iff.2 fun B _ => B.charpoly_monic.ne_zero)
  refine ⟨r, abelianHeightsDef_526, fun A m a h q O σ x y z w => ?_⟩
  let f : Matrix ι ι ℚ →ₐ[ℚ] Matrix ι ι ℂ := (Algebra.ofId ℚ ℂ).mapMatrix
  obtain ⟨v, v0, v1, v2⟩ := cont_eq_of_mvpoly_poly_lem_28 (Z := f '' (Submodule.span ℚ (s : Set (Matrix ι ι ℚ)) : Set _)) (A := f A) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, c A a B b, map_mul]) ⟨A, m, rfl⟩ h
  obtain ⟨b, e, k⟩ : ∃ b : ℂ, f A *ᵥ v = b • v ∧ σ b = b := by
    clear v1 h
    induction m using Submodule.span_induction with
    | mem B n =>
      refine (v2 _ ⟨B, Submodule.subset_span n, rfl⟩).imp fun b e => ⟨e, r1 b ?_ q O σ x y z w⟩
      rw [map_prod]
      refine Finset.prod_eq_zero n ?_
      rw [← eval_map_algebraMap, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff]
      exact ⟨v, v0, by rw [sub_mulVec, sub_eq_zero]; exact Eq.trans (by ext; simp [mulVec_diagonal]) e.symm⟩
    | zero => exact ⟨0, by simp, map_zero σ⟩
    | add _ _ _ _ a b =>
      obtain ⟨a, a1, a2⟩ := a
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b
      exact ⟨a + b, by rw [map_add, add_mulVec, a1, mvpoly_poly_eq_lem_1986, add_smul], by rw [map_add, a2, polynomial_rings_eq_lem_4406]⟩
    | smul t _ _ a =>
      obtain ⟨a, a1, a2⟩ := a
      exact ⟨t • a, by rw [map_smul, smul_mulVec, a1, smul_assoc], by rw [map_rat_smul, a2]⟩
  rwa [smul_left_injective ℂ v0 (v1.symm.trans e)]
theorem matrix_linear_eq_lem_3254 {D : PolynomialRingsNs280} {g : ℕ} (U : MatrixLinearNs1520 D.n) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] MatrixLinearNs2372.AbelianHeightsNs14 g ℚ) : ∃ r, IsMvpolyPolyPropPred34 U ρ r := by
  obtain ⟨r, a, b⟩ := linear_recurrence_lt_of_submodule_matrix_lem (Algebra.adjoin ℚ (ρ '' U) ⊓ Subalgebra.centralizer ℚ (ρ '' U)).toSubmodule fun A a B b =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute b.1 fun x m => (a.2 x m).symm
  exact ⟨r, a, fun A m c => b A ⟨m, by rintro _ ⟨x, h, rfl⟩; exact (c x h).symm⟩⟩

end PureShimura.MatrixLinearNs1270
