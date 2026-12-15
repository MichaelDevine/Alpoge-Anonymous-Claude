module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open scoped NumberField BigOperators

namespace ArtinDedekindLSeries.ArtinGaloisCountNs

open AnalyticZeroFree AnalyticZeroFree.Field

section Count

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (P : ℕ) [hP : Fact P.Prime]

omit [IsGalois ℚ L] in
theorem card_zmod_eq_of_ideal_prime_lem (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have h_mem_hyp_1020 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have coeff_ne_zero_of_val_lem : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at h_mem_hyp_1020
    exact hP.out.ne_zero (by exact_mod_cast h_mem_hyp_1020)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance coeff_ne_zero_of_val_lem
  obtain ⟨ι₀, rfl⟩ := zmod_eq_of_ideal_lem_2 P 𝔓 (by exact_mod_cast h_mem_hyp_1020)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [abs_zmod_eq_lem_16, Nat.card_range_of_injective (inj_zmod_eq_lem_2 P ι₀),
    Nat.card_fin]

theorem ideal_card_zmod_mem_lem (CoreArithmeticInjNs2 : Ideal (𝓞 L) → Prop) :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // CoreArithmeticInjNs2 (RingHom.ker ι)} =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
  classical
  let e : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // CoreArithmeticInjNs2 (RingHom.ker ι)} ≃
      Σ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓},
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} :=
    { toFun := fun ι => ⟨⟨RingHom.ker ι.1, ⟨(ideal_prop_of_zmod_lem P ι.1).1.isPrime,
          (ideal_prop_of_zmod_lem P ι.1).2⟩, ι.2⟩, ι.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ι => rfl
      right_inv := fun x => by
        obtain ⟨⟨𝔓, h_step_hyp_63464, h_prod_le_hyp_18⟩, ⟨ι, hι⟩⟩ := x
        cases hι
        rfl }
  have : Finite ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓} :=
    Finite.of_injective (fun 𝔓 => (⟨𝔓.1, 𝔓.2.1⟩ : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)))
      (fun a b h => Subtype.ext
        (congrArg (fun x : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) => x.1) h))
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓} :=
    Fintype.ofFinite _
  have hfin : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓},
      Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} =
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    rw [card_zmod_eq_of_ideal_prime_lem L P 𝔓.1,
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(P : ℤ)}) 𝔓.1 Gal(L/ℚ)]
  have : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ CoreArithmeticInjNs2 𝔓},
      Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_zmod_eq_of_ideal_prime_lem L P 𝔓.1]
    exact (Ideal.inertiaDeg_pos 𝔓.1 ℤ).ne'
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun 𝔓 _ => hfin 𝔓), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {L P}

def IsDiscrZmodDiscrDvdPred (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : L ≃ₐ[ℚ] L :=
  (artin_galois_eq_of_galois_discr_lem P hd ι).exists.choose

theorem artin_galois_eq_of_discr_zmod_lem_2 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∀ x : 𝓞 L, ι (IsDiscrZmodDiscrDvdPred hd ι • x) = ι x ^ P :=
  (artin_galois_eq_of_galois_discr_lem P hd ι).exists.choose_spec

theorem artin_galois_eq_of_discr_zmod_lem (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) : σ = IsDiscrZmodDiscrDvdPred hd ι :=
  (artin_galois_eq_of_galois_discr_lem P hd ι).unique h (artin_galois_eq_of_discr_zmod_lem_2 hd ι)

theorem artin_galois_iff_of_discr_zmod_lem (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (c : L ≃ₐ[ℚ] L) : IsDiscrZmodDiscrDvdPred hd ι = c ↔ IsArithFrobAt ℤ c (RingHom.ker ι) := by
  constructor
  · rintro rfl
    exact (artin_galois_iff_of_zmod_lem P ι _).1 (artin_galois_eq_of_discr_zmod_lem_2 hd ι)
  · intro h
    exact (artin_galois_eq_of_discr_zmod_lem hd ι c ((artin_galois_iff_of_zmod_lem P ι c).2 h)).symm

theorem finrank_sum_eq_of_discr_lem (hd : ¬ (P : ℤ) ∣ NumberField.discr L) [Fintype (𝓞 L →+* AlgebraicClosure (ZMod P))]
    (F : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), F (IsDiscrZmodDiscrDvdPred hd ι) =
      (Module.finrank ℚ L : ℝ) * ∑ c, idealDiscrPrimeDef L c P * F c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (IsDiscrZmodDiscrDvdPred hd) (fun ι => F (IsDiscrZmodDiscrDvdPred hd ι)), Finset.mul_sum]
  have h_le_hyp_7034 : Module.finrank ℚ L =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← finrank_card_eq_of_discr_lem (L := L) P hd,
      ← Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : 𝓞 L →+* AlgebraicClosure (ZMod P) => True)
        (fun _ => trivial)), ideal_card_zmod_mem_lem L P (fun _ => True)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have core_arithmetic_exists_lem_828 : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ ι ∈ Finset.univ with IsDiscrZmodDiscrDvdPred hd ι = c, F (IsDiscrZmodDiscrDvdPred hd ι) =
      ((Finset.univ.filter fun ι => IsDiscrZmodDiscrDvdPred hd ι = c).card : ℝ) * F c := by
    rw [Finset.sum_congr rfl (fun ι hι => by rw [(Finset.mem_filter.1 hι).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun ι => IsDiscrZmodDiscrDvdPred hd ι = c).card =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c 𝔓} * (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← ideal_card_zmod_mem_lem L P (fun 𝔓 => IsArithFrobAt ℤ c 𝔓), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ι => artin_galois_iff_of_discr_zmod_lem hd ι c))
  rw [hcard, idealDiscrPrimeDef, ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.out, hd⟩)]
  have hg : (Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    apply core_arithmetic_exists_lem_828
    rw [h_le_hyp_7034, Nat.cast_mul, h0, zero_mul]
  rw [h_le_hyp_7034]
  push_cast
  field_simp

end Count

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def primeDef_152 (q : CoreArithmeticNs226 L) : L ≃ₐ[ℚ] L :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  IsDiscrZmodDiscrDvdPred q.2 q.1.ι

theorem artin_galois_eq_lem_3886 (q : CoreArithmeticNs226 L) (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, q.1.ι (σ • x) = q.1.ι x ^ (q.1.P : ℕ)) :
    σ = primeDef_152 q :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  artin_galois_eq_of_discr_zmod_lem q.2 q.1.ι σ h

end ArtinDedekindLSeries.ArtinGaloisCountNs
