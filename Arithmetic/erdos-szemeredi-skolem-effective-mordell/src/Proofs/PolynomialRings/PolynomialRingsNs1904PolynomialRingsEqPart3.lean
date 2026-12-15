module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_652 (P : PolynomialRingsNs1208 g M) (F : MvPolynomial P.WittSubspaceNs16 ℤ) :
    aeval P.wittSubspaceDef_824 (mvpolyPolyIdealDef_42 ℚ F) = aeval P.wittSubspaceDef_824 F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyIdealDef_42]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem mvpoly_poly_eq_lem_1622 {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem ideal_mem_of_mvpoly_poly_lem_38 (P : PolynomialRingsNs1208 g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ)
    (h_mem_hyp_2074 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.WittSubspaceNs16 ℚ} (hQ : aeval P.wittSubspaceDef_824 Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => mvpolyPolyIdealDef_42 ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := mvpoly_poly_eq_lem_1622 Q
  have hzI : z ∈ P.mvpolyPolyIdealDef_2 := by
    refine RingHom.mem_ker.mpr ?_
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_652, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := h_mem_hyp_2074 z hzI
  have hmem : mvpolyPolyIdealDef_42 ℚ (n • z) ∈ Ideal.span (Set.range fun j => mvpolyPolyIdealDef_42 ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (mvpolyPolyIdealDef_42 ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have zmodDef_48 : mvpolyPolyIdealDef_42 ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have coeff_ne_zero_of_val_lem : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * mvpolyPolyIdealDef_42 ℚ (n • z) := by
    rw [zmodDef_48, ← mul_assoc, ← C_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def mvpolyPolyIdealDef_46 (P : PolynomialRingsNs1208 g M) {m : ℕ} (f : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ)
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) : Ideal (MvPolynomial P.WittSubspaceNs16 ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)) fun j => mvpolyPolyIdealDef_42 ℚ (f j))

theorem polynomial_rings_iff_of_mvpoly_poly_lem_124 {P : PolynomialRingsNs1208 g M} {m : ℕ} (f : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hf : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2) (h_mem_hyp_2074 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (n₂ : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ) :
    IsWittSubspacePropPred28 P σ₀ n₂ ↔ IsCombinatoricsGraphEqPred32 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      (IsProdIffPred4 M σ₀).1 ≠ 0 ∧ sumDef_478 M n₂ ≠ 0 ∧
        ∀ x, mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n₂) * x ∈ mvpolyPolyIdealDef_46 P f σ₀ → x ∈ mvpolyPolyIdealDef_46 P f σ₀ := by
  have h_step_hyp_9060 : ∀ Q : MvPolynomial P.WittSubspaceNs16 ℚ, aeval P.wittSubspaceDef_824 Q ∈ P.ring := fun Q => by
    rw [PolynomialRingsNs1208.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.WittSubspaceNs16 ℚ →+* P.ring :=
    (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℚ →ₐ[ℚ] WittSubspaceStruct322 g).toRingHom.codRestrict P.ring h_step_hyp_9060 with h_step_hyp_45494
  have h_step_hyp_34334 : ∀ Q, (ψ Q : WittSubspaceStruct322 g) = aeval P.wittSubspaceDef_824 Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : WittSubspaceStruct322 g) ∈ (aeval P.wittSubspaceDef_824 : MvPolynomial P.WittSubspaceNs16 ℚ →ₐ[ℚ] WittSubspaceStruct322 g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀)) : WittSubspaceStruct322 g) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 := by
    rw [h_step_hyp_34334, polynomial_rings_eq_of_mvpoly_poly_lem_652, P.witt_subspace_prop_lem_438]
  have hc : (ψ (mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n₂)) : WittSubspaceStruct322 g) =
      algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) := by
    rw [h_step_hyp_34334, polynomial_rings_eq_of_mvpoly_poly_lem_652, P.witt_subspace_prop_lem_818]
  set t := mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_688 (η := P.η) σ₀) with h_step_hyp_45322
  set c := mvpolyPolyIdealDef_42 ℚ (mvpolyPolyDef_1282 (η := P.η) n₂) with h_step_hyp_53444
  set I := mvpolyPolyIdealDef_46 P f σ₀ with h_step_hyp_26416
  set J : Ideal P.ring := Ideal.span {ψ t} with h_log_height_sum_hyp_2
  have h_mem_hyp_1378 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => mvpolyPolyIdealDef_42 ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.WittSubspaceNs16 ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with h_step_hyp_21618
  have h_surj_hyp_72 : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [h_step_hyp_21618, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, h_log_height_sum_hyp_2, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.wittSubspaceDef_824 z * aeval P.wittSubspaceDef_824 t = aeval P.wittSubspaceDef_824 x := congrArg Subtype.val hy
      have det_exists_lem_30 : x - z * t ∈ Ideal.span (Set.range fun j => mvpolyPolyIdealDef_42 ℚ (f j)) := by
        refine ideal_mem_of_mvpoly_poly_lem_38 P f h_mem_hyp_2074 ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI det_exists_lem_30) (I.mul_mem_left z h_mem_hyp_1378)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (mvpolyPolyIdealDef_42 ℚ (f j)) = 0 :=
            Subtype.ext (by rw [h_step_hyp_34334, polynomial_rings_eq_of_mvpoly_poly_lem_652]; exact RingHom.mem_ker.mp (hf j))
          show ψ (mvpolyPolyIdealDef_42 ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have h_ideal_hyp_106 : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [h_ideal_hyp_106]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := h_surj_hyp_72 a
      obtain ⟨y, rfl⟩ := h_surj_hyp_72 b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have core_arithmetic_eq_lem_7230 : (∀ x₁ x₂ : P.ring,
      (x₁ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ₀).1 →
      (x₂ : WittSubspaceStruct322 g) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold IsWittSubspacePropPred28
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (core_arithmetic_eq_lem_7230.trans hreg))))

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
