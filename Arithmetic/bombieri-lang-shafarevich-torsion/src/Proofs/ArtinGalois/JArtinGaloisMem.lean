import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticEq
import Proofs.SchemesCurves.TAbsIff32
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.MatrixLinear.JMatrixLinearNs2886

namespace CoreArithmeticNs3620.J

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AlgClosureLoc10}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem artin_galois_mem_lem_818 {j : V (Fin g) →+ A} {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M) →* Module.End ℤ A} (h : PolynomialRingsNs2238 Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset AlgebraicNumbers, ∀ σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : PolynomialRingsStruct384 (Fin g), n • a ∈ MatrixLinearNs2444 _ → φ σ (j (linear_recurrence_eq_of_computable_lem a)) = j (linear_recurrence_eq_of_computable_lem a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (abs_iff_lem_32.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := abs_iff_lem_32.1 (schemes_curves_iff_lem_218.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (linear_recurrence_eq_of_computable_lem a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem PolynomialRingsNs2238.artin_galois_eq_lem_88 [NumberField M] {j : V (Fin g) →+ A} {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M) →* Module.End ℤ A}
    (h : PolynomialRingsNs2238 Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : AlgClosureLoc10) (_ : NumberField M')
      (Φ : CoreArithmeticNs92 M' →* AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ MatrixLinearNs1644 e Ω c E θ ∧
      PolynomialRingsNs2010 E θ Φ ∧ ∀ (γ : CoreArithmeticNs92 M') (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : PolynomialRingsStruct384 (Fin g), φ σ (j (linear_recurrence_eq_of_computable_lem a)) = j (linear_recurrence_eq_of_computable_lem a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.schemes_curves_eq_lem_2
  have k₁ := h.ker.1
  let π : PolynomialRingsStruct384 (Fin g) →+ A := j.comp (IsSchemesCurvesIffPred24 g)
  have hπ : ∀ a, π a = j (linear_recurrence_eq_of_computable_lem a) := fun _ => rfl
  have h_step_hyp_5202 : ∀ a b : PolynomialRingsStruct384 (Fin g), (sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) : ℂ) = (IsMatrixSumEqPred2 a b : ℚ) := fun a b => by
    simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  have key : ∀ σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ MatrixLinearNs2444 _ → φ σ (π b) = π b) →
      ∃ (U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)) (d : ℂ), (∀ l ∈ MatrixLinearNs2444 _, U l ∈ MatrixLinearNs2444 _) ∧
        (∀ a, K • a ∈ MatrixLinearNs2444 _ → σ.1 (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) = d * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) ∧ ∀ a, n • a ∈ MatrixLinearNs2444 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) = d * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (U a)) ∧
            ∀ b, n • b ∈ MatrixLinearNs2444 _ → σ.1 (ex (IsMatrixSumEqPred2 a b)) = ex (IsMatrixSumEqPred2 (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, tensorLiouvilleDef_56⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := schemes_curves_mem_lem_298 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ MatrixLinearNs2444 _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (tensorLiouvilleDef_56 _ (schemes_curves_iff_lem_218.2 ha)).1]
    have up : ∀ {c : ℕ} {a : PolynomialRingsStruct384 (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ MatrixLinearNs2444 _ →
        (n * (2 * K ^ 2)) • a ∈ MatrixLinearNs2444 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (tensorLiouvilleDef_56 _ (schemes_curves_iff_lem_218.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(tensorLiouvilleDef_56 _ (schemes_curves_iff_lem_218.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        schemes_curves_eq_lem_2934 h.sg K0 (fun b hb => ?_) ha]
      refine schemes_curves_iff_lem_238.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_step_hyp_5202, ← h_step_hyp_5202, v₁, v₁]
      exact (tensorLiouvilleDef_56 _ (schemes_curves_iff_lem_218.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (schemes_curves_iff_lem_218.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
      obtain ⟨S, hS⟩ := artin_galois_mem_lem_818 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, core_arithmetic_le_lem_5742⟩ := abs_eq_lem_938.exists_mem_open (isOpen_ne_fun h.sg.artin_galois_prop_lem_1672.cont_eq_lem_16
    continuous_const) (Function.ne_iff.1 h.sg.complex_analytic_ne_zero_lem_26)
  obtain ⟨a₀, rfl⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 x1
  replace core_arithmetic_le_lem_5742 : CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a₀) ≠ 0 := core_arithmetic_le_lem_5742
  obtain ⟨n₀, n0, hn⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a₀
  choose θ hθ using fun a : PolynomialRingsStruct384 (Fin g) => polynomial_rings_mem_lem_322 e (x := CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) / CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a₀)) fun σ hσ => by
    obtain ⟨k, linear_recurrence_eq_lem_476, hk⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    let σ' : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero linear_recurrence_eq_lem_476 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have linear_recurrence_eq_lem_486 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have linear_recurrence_eq_lem_500 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 core_arithmetic_le_lem_5742 (by rw [linear_recurrence_eq_lem_500, c, zero_mul])
    rw [map_div₀, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => polynomial_rings_mem_lem_468 e (x := ex t)
    (let _ := e.toAlgebra; (PolynomialRingsNs1402.matrix_linear_eq_lem_9814 t).tower_top AlgebraicNumbers)
  obtain ⟨S, hS⟩ := artin_galois_mem_lem_818 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgebraicNumbers) : Set AlgebraicNumbers)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : AlgClosureLoc10) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset AlgebraicNumbers) : Set AlgebraicNumbers), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : CoreArithmeticNs92 M' => show ∃ σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_7044 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : CoreArithmeticNs92 M') (N : ℕ), N ≠ 0 → ∃ U, IsCoreArithmeticPropPred12 E θ γ.1 N U ∧
      ∀ a : PolynomialRingsStruct384 (Fin g), N • a ∈ MatrixLinearNs2444 _ → φ (s γ) (π a) = π (U a) := fun γ N MatrixLinearNs996 => by
    obtain ⟨U, d, u₁, tensorLiouvilleDef_56, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 MatrixLinearNs996
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 core_arithmetic_le_lem_5742 (by rw [tensorLiouvilleDef_56 a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, tensorLiouvilleDef_56 a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : CoreArithmeticNs92 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ MatrixLinearNs2444 _ → a' ∈ MatrixLinearNs2444 _) := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := lw γ N MatrixLinearNs996
    exact ⟨U a, core_arithmetic_eq_lem_20322 a hN, u1.1 a⟩
  let α : CoreArithmeticNs92 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_17690 (L := MatrixLinearNs2444 (Fin g)) π.rangeRestrict
    (fun a ha => schemes_curves_iff_lem_238.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : PolynomialRingsStruct384 (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, core_arithmetic_le_lem_5742, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ core_arithmetic_le_lem_5742]⟩, ⟨fun γ N MatrixLinearNs996 => (lw γ N MatrixLinearNs996).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N MatrixLinearNs996 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := artin_galois_mem_lem_818 h MatrixLinearNs996
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (IsConvexMeasureExistsPred82 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end CoreArithmeticNs3620.J
