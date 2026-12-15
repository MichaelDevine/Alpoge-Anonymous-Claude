import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34

set_option autoImplicit false
namespace CoreArithmeticNs192.CoreArithmeticNs2082
open Matrix CoreArithmeticNs192.ConvexMeasureNs1588 Set
open MatrixLinearNs2372 hiding Closed2 Subvariety chains_2 dim defect Optimal IsAbsEqPred30 AtypFinite forms WittSubspaceNs904 IsForm ComplexAnalyticNs154
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → ArtinGaloisNs1088 g → ArtinGaloisNs1088 g} {j : G → ArtinGaloisNs1088 g → ℂ} {w : ℕ}

theorem val_eq_lem_8 (l1 : coefficientNorm) (d : SchemesCurvesNs262 𝔥 a j w) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : ConvexMeasureNs1540 𝔥 τ :=
  ⟨h.1, d.sp, h.2.elim fun Y u => (((l1 g).1 τ h.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩

theorem closed_iff_lem {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} :
    Closed2 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨T, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun τ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun u => c ⟨f, t hf, u, fun σ v => (e.subset v).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ u => u.1, Set.ext fun τ => ⟨fun u => ⟨h1 u, fun f v => v.2 τ u⟩,
    fun u => by_contra fun n => (h2 τ u.1 n).elim fun f v => v.2.1 (u.2 f ⟨v.1, v.2.2⟩)⟩⟩⟩

theorem core_arithmetic_eq_lem_12912 (d : SchemesCurvesNs262 𝔥 a j w) (δ γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : a (δ * γ) τ = a δ (a γ τ) :=
  (((d.mul τ h).2 γ).2 δ).1
theorem core_arithmetic_mem_lem_340 (d : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : a γ τ ∈ IsAbsExistsPred6 𝔥 := ((d.mul τ h).2 γ).1
theorem det_eq_lem_222 (d : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : a γ⁻¹ (a γ τ) = τ := by
  rw [← core_arithmetic_eq_lem_12912 d _ _ h, inv_mul_cancel, (d.mul τ h).1]
theorem core_arithmetic_iff_lem_708 (d : SchemesCurvesNs262 𝔥 a j w) (γ : G) {τ : ArtinGaloisNs1088 g} (h : τ ∈ IsAbsExistsPred6 𝔥) : a γ (a γ⁻¹ τ) = τ := by
  rw [← core_arithmetic_eq_lem_12912 d _ _ h, mul_inv_cancel, (d.mul τ h).1]
theorem matrix_le_lem_184 (d : SchemesCurvesNs262 𝔥 a j w) {Γ : Subgroup G} {W : Set (ArtinGaloisNs1088 g)} (h : W ⊆ IsAbsExistsPred6 𝔥) :
    IsAbsExistsPred10 a Γ W = W ↔ ∀ γ ∈ Γ, ∀ τ ∈ W, a γ τ ∈ W :=
  ⟨fun e γ u τ v => e.subset ⟨γ, u, τ, v, rfl⟩, fun e => Subset.antisymm (fun _ ⟨γ, u, τ, v, x⟩ => x ▸ e γ u τ v)
    fun τ v => ⟨1, Γ.one_mem, τ, v, (d.mul τ (h v)).1.symm⟩⟩

theorem mvpoly_poly_mem_lem_44 (l1 : coefficientNorm) (val_fld_5530 : ArtinGaloisNs2432) (linear_recurrence_eq_lem_320 : F.PolynomialRingsNs1298) : IsCoreArithmeticEqPred1182 := by
  intro separable_eq_lem_16 matrix_linear_le_of_mvpoly_poly_lem_2 matrix_linear_eq_lem_692 norm_integral_eq_of_measurable_lem g 𝔥 G _ a j w G₀ M 𝒯 st Γ hΓ W
  classical
  have d := st.matrix_linear_eq_lem_14106
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => ?_⟩ <;> obtain ⟨h1, h2⟩ := closed_iff_lem.1 h
  · refine ⟨closed_iff_lem.2 ⟨h1, fun τ hτ n => ?_⟩, (matrix_le_lem_184 d h1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := h2 τ hτ n
      obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := st.polynomial_rings_prop_lem_952
      obtain ⟨T, t1, t2⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hτ.1
      obtain ⟨e, b, e0, r⟩ := matrix_linear_le_of_mvpoly_poly_lem_2 g 𝔥 G a j w G₀ M 𝒯 st f ⟨k, f1.holo, fun γ u => f1.inv γ (hΓ u), f1.submodule_mem_lem_284⟩ T t1
      obtain ⟨norm_sum_eq_lem_28, e1, -⟩ := (val_fld_5530 g τ).2.1 𝔥 (val_eq_lem_8 l1 d hτ)
      have c := separable_eq_lem_16 g M 𝒯 st.polynomial_rings_prop_lem_952 𝔥 τ norm_sum_eq_lem_28 b _ (e1 ▸ r)
      rw [← e1] at c
      obtain ⟨f', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (closed_iff_lem.1 c).2 τ hτ fun u => mul_ne_zero t2 (pow_ne_zero e f2) u.2
      exact ⟨f', u1, core_arithmetic_eq_lem_20322, fun σ v => wittMvpolyPolyDef_84 σ ⟨h1 v, mul_eq_zero_of_right _ ((pow_eq_zero_iff e0.ne').2 (linear_recurrence_eq_lem_228 σ v))⟩⟩
    · obtain ⟨f, ⟨k, f1⟩, f2, linear_recurrence_eq_lem_228⟩ := h2 _ (core_arithmetic_mem_lem_340 d γ (h1 v)) n
      exact f2 ((f1.inv γ u τ (h1 v)).trans (mul_eq_zero_of_right _ (linear_recurrence_eq_lem_228 τ v)))
  refine closed_iff_lem.2 ⟨h1, fun τ hτ n => ?_⟩
  obtain ⟨Λ, artin_galois_mem_lem_526, -, hΛ⟩ := matrix_linear_eq_lem_692 g 𝔥 G a j w G₀ M 𝒯 st
  obtain ⟨s, hq⟩ : ∃ s : Finset Γ, ∀ γ : Γ, ∃ γ' ∈ s, (QuotientGroup.mk γ'.1⁻¹ : G ⧸ Λ) = QuotientGroup.mk γ.1⁻¹ :=
    ⟨(toFinite (univ : Set (G ⧸ Λ))).toFinset.image (Function.invFun fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)),
      fun γ => ⟨_, Finset.mem_image_of_mem _ ((Finite.mem_toFinset _).2 (mem_univ _)), Function.invFun_eq
        (f := fun γ : Γ => (QuotientGroup.mk γ.1⁻¹ : G ⧸ Λ)) ⟨γ, rfl⟩⟩⟩
  obtain ⟨h, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ((linear_recurrence_eq_lem_320 _ _ (IsAbsExistsPred6 𝔥) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)).1 W h).2.2 (s.image fun γ => a γ.1 τ) fun σ v => by
    obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 v
    exact ⟨core_arithmetic_mem_lem_340 d _ hτ, fun u => n (det_eq_lem_222 d γ.1 hτ ▸ (matrix_le_lem_184 d h1).1 hs _ (Γ.inv_mem γ.2) _ u)⟩
  obtain ⟨f, ⟨k, f1⟩, f2⟩ := hΛ h u1
  obtain ⟨f', v1, v2⟩ := (norm_integral_eq_of_measurable_lem g 𝔥 G a j w d Λ f ⟨k, f1⟩).2 artin_galois_mem_lem_526 Γ
  refine ⟨f', v1, fun z => ?_, fun σ v => (v2 σ (h1 v)).2 ⟨1, Γ.one_mem, by
    rw [(d.mul σ (h1 v)).1]; exact (f2 σ (h1 v)).2 (core_arithmetic_eq_lem_20322 σ v)⟩⟩
  obtain ⟨γ, x1, core_arithmetic_le_lem_5742⟩ := (v2 τ hτ).1 z
  obtain ⟨γ', core_arithmetic_le_lem_1694, y2⟩ := hq ⟨γ, x1⟩
  have := f1.inv _ (QuotientGroup.eq.1 y2) _ (core_arithmetic_mem_lem_340 d γ hτ)
  rw [core_arithmetic_le_lem_5742, mul_zero, ← core_arithmetic_eq_lem_12912 d _ _ hτ, inv_inv, inv_mul_cancel_right] at this
  exact wittMvpolyPolyDef_84 _ (Finset.mem_image_of_mem _ core_arithmetic_le_lem_1694) ((f2 _ (core_arithmetic_mem_lem_340 d _ hτ)).1 this)

end CoreArithmeticNs192.CoreArithmeticNs2082
