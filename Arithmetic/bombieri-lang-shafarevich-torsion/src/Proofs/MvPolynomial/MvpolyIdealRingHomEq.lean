module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.MvPolynomial.MvpolyPolyRingHom8

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_sym_5394 (P : AuxNs3551 g M) (F : MvPolynomial P.AuxNs73 ℤ) :
    aeval P.auxDef_10981 (aux_sym_1546 ℚ F) = aeval P.auxDef_10981 F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [aux_sym_1546]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

private theorem mvpoly_lt_lem_7 {τ : Type*} (r : MvPolynomial τ ℚ) :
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

private theorem ideal_mem_of_mvpoly_aeval_lem_4 (P : AuxNs3551 g M) {m : ℕ}
    (f : Fin m → MvPolynomial P.AuxNs73 ℤ)
    (h_step_26873 : ∀ F ∈ P.aux_decl_323, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    {Q : MvPolynomial P.AuxNs73 ℚ} (hQ : aeval P.auxDef_10981 Q = 0) :
    Q ∈ Ideal.span (Set.range fun j => aux_sym_1546 ℚ (f j)) := by
  obtain ⟨N, hN, z, hz⟩ := mvpoly_lt_lem_7 Q
  have hzI : z ∈ P.aux_decl_323 := by
    refine RingHom.mem_ker.mpr ?_
    rw [← aux_sym_5394, hz, map_mul, hQ, mul_zero]
  obtain ⟨n, hn, hnz⟩ := h_step_26873 z hzI
  have hmem : aux_sym_1546 ℚ (n • z) ∈ Ideal.span (Set.range fun j => aux_sym_1546 ℚ (f j)) := by
    have h := Ideal.mem_map_of_mem (aux_sym_1546 ℚ) hnz
    rw [Ideal.map_span, ← Set.range_comp] at h
    exact h
  have aux_sym_1515 : aux_sym_1546 ℚ (n • z) = C ((n : ℚ) * N) * Q := by
    rw [nsmul_eq_mul, map_mul, map_natCast, hz]
    simp only [map_mul, map_natCast]
    ring
  have aux_sym_8036 : (n : ℚ) * N ≠ 0 := by positivity
  have hQ' : Q = C (((n : ℚ) * N)⁻¹) * aux_sym_1546 ℚ (n • z) := by
    rw [aux_sym_1515, ← mul_assoc, ← C_mul, inv_mul_cancel₀ aux_sym_8036, C_1, one_mul]
  rw [hQ']
  exact Ideal.mul_mem_left _ _ hmem
def mvpolyIdealDef_10 (P : AuxNs3551 g M) {m : ℕ} (f : Fin m → MvPolynomial P.AuxNs73 ℤ)
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) : Ideal (MvPolynomial P.AuxNs73 ℚ) :=
  Ideal.span (Set.range fun o : Option (Fin m) =>
    o.elim (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)) fun j => aux_sym_1546 ℚ (f j))

theorem iff_of_mvpoly_ideal_lem_10 {P : AuxNs3551 g M} {m : ℕ} (f : Fin m → MvPolynomial P.AuxNs73 ℤ)
    (hf : ∀ j, f j ∈ P.aux_decl_323) (h_step_26873 : ∀ F ∈ P.aux_decl_323, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : aux_sym_10374 g 2 → aux_sym_10374 g M) (n₂ : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    aux_decl_732 P σ₀ n₂ ↔ auxDef_13019 σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → auxDef_13019 σ) ∧
      (prodDef_72 M σ₀).1 ≠ 0 ∧ sumDef_171 M n₂ ≠ 0 ∧
        ∀ x, aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n₂) * x ∈ mvpolyIdealDef_10 P f σ₀ → x ∈ mvpolyIdealDef_10 P f σ₀ := by
  have h_step_7966 : ∀ Q : MvPolynomial P.AuxNs73 ℚ, aeval P.auxDef_10981 Q ∈ P.ring := fun Q => by
    rw [AuxNs3551.ring, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨Q, rfl⟩
  set ψ : MvPolynomial P.AuxNs73 ℚ →+* P.ring :=
    (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℚ →ₐ[ℚ] aux_sym_10545 g).toRingHom.codRestrict P.ring h_step_7966 with h_step_40154
  have h_step_30256 : ∀ Q, (ψ Q : aux_sym_10545 g) = aeval P.auxDef_10981 Q := fun Q => rfl
  have hψs : Function.Surjective ψ := by
    intro y
    have hy : (y : aux_sym_10545 g) ∈ (aeval P.auxDef_10981 : MvPolynomial P.AuxNs73 ℚ →ₐ[ℚ] aux_sym_10545 g).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact y.2
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨Q, Subtype.ext hQ⟩
  have ht : (ψ (aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀)) : aux_sym_10545 g) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 := by
    rw [h_step_30256, aux_sym_5394, P.alg_hom_aeval_lem_2]
  have hc : (ψ (aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n₂)) : aux_sym_10545 g) =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) := by
    rw [h_step_30256, aux_sym_5394, P.alg_hom_aeval_eq_lem_17]
  set t := aux_sym_1546 ℚ (mvpolyProdDef_11 (η := P.η) σ₀) with h_step_40009
  set c := aux_sym_1546 ℚ (mvpolySumDef_42 (η := P.η) n₂) with h_step_47321
  set I := mvpolyIdealDef_10 P f σ₀ with h_step_23368
  set J : Ideal P.ring := Ideal.span {ψ t} with h_step_5234
  have h_step_16759 : t ∈ I := Ideal.subset_span ⟨none, rfl⟩
  have hKI : Ideal.span (Set.range fun j => aux_sym_1546 ℚ (f j)) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨some j, rfl⟩)
  set π : MvPolynomial P.AuxNs73 ℚ →+* P.ring ⧸ J := (Ideal.Quotient.mk J).comp ψ with h_step_19126
  have h_step_52137 : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hψs
  have hπ : ∀ x, π x = 0 ↔ x ∈ I := by
    intro x
    rw [h_step_19126, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, h_step_5234, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := hψs y
      have h : aeval P.auxDef_10981 z * aeval P.auxDef_10981 t = aeval P.auxDef_10981 x := congrArg Subtype.val hy
      have aux_sym_5181 : x - z * t ∈ Ideal.span (Set.range fun j => aux_sym_1546 ℚ (f j)) := by
        refine ideal_mem_of_mvpoly_aeval_lem_4 P f h_step_26873 ?_
        rw [map_sub, map_mul, h, sub_self]
      have hsum := I.add_mem (hKI aux_sym_5181) (I.mul_mem_left z h_step_16759)
      rwa [sub_add_cancel] at hsum
    · intro hx
      have hle : I ≤ J.comap ψ := Ideal.span_le.mpr (by
        rintro _ ⟨o, rfl⟩
        cases o with
        | none => exact Ideal.subset_span (Set.mem_singleton _)
        | some j =>
          have h0 : ψ (aux_sym_1546 ℚ (f j)) = 0 :=
            Subtype.ext (by rw [h_step_30256, aux_sym_5394]; exact RingHom.mem_ker.mp (hf j))
          show ψ (aux_sym_1546 ℚ (f j)) ∈ J
          rw [h0]
          exact J.zero_mem)
      exact Ideal.mem_span_singleton'.mp (hle hx)
  have hreg : IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) ↔ ∀ x, c * x ∈ I → x ∈ I := by
    have h_step_38609 : Ideal.Quotient.mk J (ψ c) = π c := rfl
    rw [h_step_38609]
    constructor
    · intro h x hx
      rw [← hπ] at hx ⊢
      refine h (?_ : π c • π x = π c • 0)
      simp only [smul_eq_mul, mul_zero]
      rw [← map_mul, hx]
    · intro h
      refine fun a b hab => ?_
      obtain ⟨x, rfl⟩ := h_step_52137 a
      obtain ⟨y, rfl⟩ := h_step_52137 b
      simp only [smul_eq_mul] at hab
      rw [← map_mul, ← map_mul] at hab
      rw [← sub_eq_zero, ← map_sub, hπ]
      apply h
      rw [← hπ, mul_sub, map_sub, hab, sub_self]
  have aux_sym_3246 : (∀ x₁ x₂ : P.ring,
      (x₁ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (prodDef_72 M σ₀).1 →
      (x₂ : aux_sym_10545 g) = algebraMap (aux_sym_765 g) (aux_sym_10545 g) (sumDef_171 M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)) ↔
        IsSMulRegular (P.ring ⧸ J) (Ideal.Quotient.mk J (ψ c)) := by
    constructor
    · intro h
      exact h _ _ ht hc
    · intro h x₁ x₂ h₁ h₂
      obtain rfl : x₁ = ψ t := Subtype.ext (h₁.trans ht.symm)
      obtain rfl : x₂ = ψ c := Subtype.ext (h₂.trans hc.symm)
      exact h
  unfold aux_decl_732
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (aux_sym_3246.trans hreg))))

end aux_sym_5167.aux_sym_6953.AuxNs5683
