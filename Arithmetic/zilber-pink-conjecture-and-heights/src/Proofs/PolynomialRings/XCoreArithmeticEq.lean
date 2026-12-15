import Proofs.CoreArithmetic.XCoreArithmeticLt
import Proofs.PolynomialRings.PolynomialRingsNs1500PolynomialRings1732
import Proofs.PolynomialRings.PolynomialRingsNs1114PolynomialRingsMem
import Proofs.CoreArithmetic.CoreArithmeticNs388CoreArithmeticMem

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.X
open MatrixLinearNs2372 MvPolynomial PolynomialRingsNs1114
variable {g M : ℕ}

theorem core_arithmetic_eq_of_disjoint_lem_16 {ι : Type} {δ : ℕ} (Z : ι → Set (ArtinGaloisNs1088 g)) (h : ∀ i, IsMvpolyPolyAbsExistsPred30 Set.univ M δ (Z i)) (s : Finset ι) :
    IsMvpolyPolyAbsExistsPred30 Set.univ M (s.card * δ) (⋃ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by rintro _ rfl; exact ⟨⟨0, zero_le, isHomogeneous_one _ _⟩, fun _ => trivial⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨𝒢, a1, a2⟩ := ih
    obtain ⟨𝒢', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h a
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, a2, polynomial_rings_eq_lem_4406]
    refine ⟨{R | ∃ P ∈ 𝒢, ∃ Q ∈ 𝒢', R = P * Q}, ?_, Set.ext fun τ => ⟨?_, fun c => ?_⟩⟩
    · rintro _ ⟨P, hP, Q, hQ, rfl⟩
      obtain ⟨m, m1, log_sum_prod_exists_lem⟩ := (a1 P hP).1
      obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := (mvpoly_poly_eq_lem_1986 Q hQ).1
      exact ⟨⟨m + n, by rw [add_mul, one_mul]; exact add_le_add m1 n1, log_sum_prod_exists_lem.mul polynomial_rings_not_lem_24⟩, fun _ => trivial⟩
    · rintro (c | c) <;> refine ⟨c.1, ?_⟩ <;> rintro _ ⟨P, hP, Q, hQ, rfl⟩ <;> rw [map_mul]
      exacts [mul_eq_zero_of_right _ (c.2 Q hQ), mul_eq_zero_of_left (c.2 P hP) _]
    · refine or_iff_not_imp_left.2 fun d => ⟨c.1, fun P hP => by_contra fun e => d ⟨c.1, fun Q hQ => ?_⟩⟩
      exact (mul_eq_zero.1 ((map_mul _ P Q).symm.trans (c.2 _ ⟨P, hP, Q, hQ, rfl⟩))).resolve_left e

theorem polynomial_rings_prop_lem_162 (f : SchemesCurvesNs450) {𝒯} (hl : ConvexMeasureCellNs8 g M 𝒯) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 M γ.1 1 → γ ∈ Γ) {ω R : ℕ}
    (hR : ContainsSpecialLinear R) (hM : M ^ (2 * g) ≤ R) (hM' : M ≤ R) (hω : ω ≤ R) {W : Set (ArtinGaloisNs1088 g)} (hW : Subvariety (forms Γ) W)
    (hd : IsMvpolyPolyExistsPred94 Set.univ M (dim (forms Γ) W) ω W) : IsMvpolyPolyAbsExistsPred30 Set.univ M (absDef_436 12 R) W := by
  classical
  have hno := (f.val_fld_4112 _ _ _ _ _ (f.val_fld_3482 g M 𝒯 hl)).1
  obtain ⟨-, -, hidx, -, polynomial_rings_eq_lem_148, hinv, -, -⟩ := f.val_fld_3636 g M 𝒯 hl
  have ia : CoreArithmeticNs388.IsCoreArithmeticMemPred40 (fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) Γ (absDef_314 g) := fun τ hτ =>
    ⟨polynomial_rings_mem_lem_82 f.val_fld_4024 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 f.val_fld_4024 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 f.val_fld_4024 δ γ hτ⟩⟩
  have polynomial_rings_eq_lem_4466 : CoreArithmeticNs388.IsAbsExistsPred64 (fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) Γ (absDef_314 g) (F.polynomial_rings_iff_lem_218 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)) := fun W hW =>
    ⟨abs_exists_lem_272 f.val_fld_4024 hidx hinv Γ hW, fun γ _ => polynomial_rings_eq_lem_148 γ W hW⟩
  obtain ⟨Y, hY, rfl⟩ := CoreArithmeticNs388.core_arithmetic_exists_lem_490 (f.val_fld_5100 g M 𝒯 hl Γ hΓ) f.val_fld_2810 hno ia polynomial_rings_eq_lem_4466 hW
  have hs := CoreArithmeticNs388.core_arithmetic_subset_lem_24 hY.1
  have e : dim (forms Γ) _ = U.matrixLinearDef_510 M Y := CoreArithmeticNs388.core_arithmetic_eq_lem_4272 (f.val_fld_5100 g M 𝒯 hl Γ hΓ) f.val_fld_2810 hno ia polynomial_rings_eq_lem_4466 hY
  rw [e] at hd
  have c := U.PolynomialRingsNs1500.polynomial_rings_prop_lem_1732 f.val_fld_2068 f.val_fld_1576 f.val_fld_4112 f.val_fld_3482 hl hR hM hω hY fun c => by
    obtain ⟨n, P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hd c
    exact ⟨n, P, p1, p2, core_arithmetic_ne_zero_lem_70, fun τ h => matrix_linear_le_lem_512 τ (CoreArithmeticNs388.core_arithmetic_subset_lem_70 ia hs h)⟩
  have := Fintype.ofFinite (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M)
  have st : ∀ s ∈ artin_galois_exists_of_submodule_lem g M, ∀ τ ∈ Y, arithmeticAction s.1 τ ∈ Y := fun s h τ h' => (hinv Y hY.1).le ⟨s, h, τ, h', rfl⟩
  obtain ⟨𝒢, a1, a2⟩ := core_arithmetic_eq_of_disjoint_lem_16 (fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => arithmeticAction q.out.1 '' Y) (fun q => polynomial_rings_prop_lem_1632 f.val_fld_3636 f.val_fld_4024 hl _ c)
    (Finset.univ.filter fun q => ∃ γ ∈ Γ, q = γ)
  refine ⟨𝒢, fun P h => ?_, Eq.trans (Set.ext fun τ => ?_) a2⟩
  · obtain ⟨⟨n, a, b⟩, d⟩ := a1 P h
    refine ⟨⟨n, a.trans (Le.mul (j := 11) (Le.core_arithmetic_le_lem_78 ((Finset.card_le_univ _).trans
      (Nat.card_eq_fintype_card.symm.trans_le (sum_prop_of_witt_mvpoly_lem f.val_fld_3636 f.val_fld_4024 hl))) ?_) (fun _ => le_rfl) hR), b⟩, d⟩
    exact Le.pow (j := 9) (Le.mul (j := 8) (.coreArithmeticDef_56 hM) (Le.mul (j := 7) .abelian_heights_le_lem_14 (Le.pow (j := 5) (.coreArithmeticDef_56 hM') .abelian_heights_le_lem_14)))
      (.coreArithmeticDef_56 hM)
  · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨γ, h, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
      refine ⟨γ, ⟨γ, h, rfl⟩, _, st _ (inv_mem s.2) τ' h', ?_⟩
      rw [← polynomial_rings_eq_lem_878 f.val_fld_4024 _ _ (hs h'), k, mul_inv_cancel_right]
    · rintro ⟨_, ⟨γ, h, rfl⟩, τ', h', rfl⟩
      obtain ⟨s, k⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
      exact ⟨γ, h, _, st _ s.2 τ' h', by rw [k, polynomial_rings_eq_lem_878 f.val_fld_4024 _ _ (hs h')]⟩

theorem polynomial_rings_eq_lem_3840 (f : SchemesCurvesNs450) (hg : IsAbelianHeightsLtPred4) (h : PolynomialRingsNs966) : IsCoreArithmeticLtPred12 :=
  fun g M h0 h1 Γ hΓ V hV δ D K hK hc W hW =>
  polynomial_rings_prop_lem_162 f (hg g M h0 h1).polynomial_rings_prop_lem_952 hΓ (ω := towerBound g M δ 1 * D) (Nat.le_add_left _ _)
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) hW.1
    fun c => by
      obtain ⟨n, P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := (((h g M h0 h1 Γ hΓ V hV).2 δ D 1 K one_pos hK hc).2.2 W hW).1 c
      exact ⟨n, P, by rwa [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at p1, p2, ⟨core_arithmetic_ne_zero_lem_70.1, fun _ => trivial⟩, matrix_linear_le_lem_512⟩

end CoreArithmeticNs1418.X
