module

public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.NumberField.NumberFieldIdealComplexEq

@[expose] public section

namespace aux_sym_9833

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def aux_sym_9891 (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem ideal_ne_lem_4 {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (ideal_lem_12 K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h

theorem ideal_ne_of_complex_lem_2 {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ aux_sym_9891 K P.1 w := by
  refine (ideal_ne_lem_4 K hw).of_norm_bounded fun P ↦ ?_
  unfold aux_sym_9891
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (aux_lt_lem_892 K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev idealPrimeDef_2 : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

noncomputable def auxDef_8640 (x : idealPrimeDef_2 K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

noncomputable def idealDef_84 (p : Nat.Primes) :
    {x : idealPrimeDef_2 K // auxDef_8640 K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, aux_sym_5052 K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance h_step_39056 (p : Nat.Primes) :
    Finite {x : idealPrimeDef_2 K // auxDef_8640 K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simpa using h)
  exact Finite.of_equiv _ (idealDef_84 K p).symm

theorem ideal_complex_ne_lem_6 {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, aux_sym_9891 K P.1 w =
      ∑' p : Nat.Primes, (numberFieldIdealCardDef K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, aux_sym_9891 K P.1 w =
      ∑' x : idealPrimeDef_2 K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      aux_sym_9891 K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by simp [aux_sym_9891, x.2]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := fun hp ↦ h ⟨⟨P, hp⟩, rfl⟩
      simp [aux_sym_9891, hn]
  have hs : Summable fun x : idealPrimeDef_2 K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((ideal_ne_lem_4 K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (aux_lt_lem_892 K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (auxDef_8640 K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ (Summable.of_finite).hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hc : ∀ y : {x : idealPrimeDef_2 K // auxDef_8640 K x = p},
      (absNorm ((Equiv.sigmaFiberEquiv (auxDef_8640 K)) ⟨p, y⟩).1.1 : ℂ) ^ (-w) =
        (p : ℂ) ^ (-w) := fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3]
  refine (tsum_congr hc).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (idealDef_84 K p)]
  rfl

end aux_sym_9833
