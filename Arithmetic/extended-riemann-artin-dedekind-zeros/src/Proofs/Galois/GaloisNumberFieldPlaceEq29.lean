module

public import Proofs.Measure.MeasureGaloisNumberField61

@[expose] public section

noncomputable section

open scoped NumberField BigOperators

namespace aux_sym_10207.GaloisNumberFieldNs123

open aux_sym_9833 aux_sym_9833.Field

section Count

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (P : ℕ) [hP : Fact P.Prime]

omit [IsGalois ℚ L] in
theorem place_ring_hom_eq_of_ideal_lem_2 (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have h_step_12561 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have aux_sym_8036 : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at h_step_12561
    exact hP.out.ne_zero (by exact_mod_cast h_step_12561)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance aux_sym_8036
  obtain ⟨ι₀, rfl⟩ := ring_hom_zmod_eq_of_ideal_lem_2 P 𝔓 (by exact_mod_cast h_step_12561)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [place_ring_hom_eq_lem_8, Nat.card_range_of_injective (place_ring_hom_injective_lem P ι₀),
    Nat.card_fin]

theorem ideal_ring_hom_mem_lem_3 (aux_sym_7730 : Ideal (𝓞 L) → Prop) :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // aux_sym_7730 (RingHom.ker ι)} =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
  classical
  let e : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // aux_sym_7730 (RingHom.ker ι)} ≃
      Σ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓},
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} :=
    { toFun := fun ι => ⟨⟨RingHom.ker ι.1, ⟨(ideal_ring_hom_of_zmod_lem P ι.1).1.isPrime,
          (ideal_ring_hom_of_zmod_lem P ι.1).2⟩, ι.2⟩, ι.1, rfl⟩
      invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact x.1.2.2⟩
      left_inv := fun ι => rfl
      right_inv := fun x => by
        obtain ⟨⟨𝔓, h_step_56202, h_step_50477⟩, ⟨ι, hι⟩⟩ := x
        cases hι
        rfl }
  have : Finite ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := inferInstance
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓} :=
    Finite.of_injective (fun 𝔓 => (⟨𝔓.1, 𝔓.2.1⟩ : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)))
      (fun a b h => Subtype.ext
        (congrArg (fun x : (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) => x.1) h))
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓} :=
    Fintype.ofFinite _
  have hfin : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓},
      Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} =
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    rw [place_ring_hom_eq_of_ideal_lem_2 L P 𝔓.1,
      Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(P : ℤ)}) 𝔓.1 Gal(L/ℚ)]
  have : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ aux_sym_7730 𝔓},
      Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓.1} := by
    intro 𝔓
    have : 𝔓.1.IsPrime := 𝔓.2.1.1
    have : 𝔓.1.LiesOver (Ideal.span {(P : ℤ)}) := 𝔓.2.1.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [place_ring_hom_eq_of_ideal_lem_2 L P 𝔓.1]
    exact (Ideal.inertiaDeg_pos 𝔓.1 ℤ).ne'
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl (fun 𝔓 _ => hfin 𝔓), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

variable {L P}

def numberFieldRingHomAlgHomDef_23 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) : L ≃ₐ[ℚ] L :=
  (eq_of_galois_ring_hom_lem P hd ι).exists.choose

theorem eq_of_number_field_ring_hom_lem_11 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∀ x : 𝓞 L, ι (numberFieldRingHomAlgHomDef_23 hd ι • x) = ι x ^ P :=
  (eq_of_galois_ring_hom_lem P hd ι).exists.choose_spec

theorem eq_of_number_field_ring_hom_lem_7 (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) : σ = numberFieldRingHomAlgHomDef_23 hd ι :=
  (eq_of_galois_ring_hom_lem P hd ι).unique h (eq_of_number_field_ring_hom_lem_11 hd ι)

theorem ring_hom_iff_of_number_field_alg_hom_lem (hd : ¬ (P : ℤ) ∣ NumberField.discr L) (ι : 𝓞 L →+* AlgebraicClosure (ZMod P))
    (c : L ≃ₐ[ℚ] L) : numberFieldRingHomAlgHomDef_23 hd ι = c ↔ IsArithFrobAt ℤ c (RingHom.ker ι) := by
  constructor
  · rintro rfl
    exact (ring_hom_iff_of_zmod_lem P ι _).1 (eq_of_number_field_ring_hom_lem_11 hd ι)
  · intro h
    exact (eq_of_number_field_ring_hom_lem_7 hd ι c ((ring_hom_iff_of_zmod_lem P ι c).2 h)).symm

theorem finrank_ring_hom_of_number_field_lem (hd : ¬ (P : ℤ) ∣ NumberField.discr L) [Fintype (𝓞 L →+* AlgebraicClosure (ZMod P))]
    (F : (L ≃ₐ[ℚ] L) → ℝ) :
    ∑ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), F (numberFieldRingHomAlgHomDef_23 hd ι) =
      (Module.finrank ℚ L : ℝ) * ∑ c, idealAlgHomPrimeDef L c P * F c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (numberFieldRingHomAlgHomDef_23 hd) (fun ι => F (numberFieldRingHomAlgHomDef_23 hd ι)), Finset.mul_sum]
  have h_step_25190 : Module.finrank ℚ L =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} *
        (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← finrank_ring_hom_eq_lem_6 (L := L) P hd,
      ← Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : 𝓞 L →+* AlgebraicClosure (ZMod P) => True)
        (fun _ => trivial)), ideal_ring_hom_mem_lem_3 L P (fun _ => True)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have aux_sym_6653 : (Module.finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum : ∑ ι ∈ Finset.univ with numberFieldRingHomAlgHomDef_23 hd ι = c, F (numberFieldRingHomAlgHomDef_23 hd ι) =
      ((Finset.univ.filter fun ι => numberFieldRingHomAlgHomDef_23 hd ι = c).card : ℝ) * F c := by
    rw [Finset.sum_congr rfl (fun ι hι => by rw [(Finset.mem_filter.1 hι).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum]
  have hcard : (Finset.univ.filter fun ι => numberFieldRingHomAlgHomDef_23 hd ι = c).card =
      Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧
        IsArithFrobAt ℤ c 𝔓} * (Ideal.span {(P : ℤ)}).inertiaDegIn (𝓞 L) := by
    rw [← ideal_ring_hom_mem_lem_3 L P (fun 𝔓 => IsArithFrobAt ℤ c 𝔓), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun ι => ring_hom_iff_of_number_field_alg_hom_lem hd ι c))
  rw [hcard, idealAlgHomPrimeDef, ite_eq_left_of_eq_true _ _ (eq_true ⟨hP.out, hd⟩)]
  have hg : (Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓 ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} : ℝ) ≠ 0 := by
    intro h0
    apply aux_sym_6653
    rw [h_step_25190, Nat.cast_mul, h0, zero_mul]
  rw [h_step_25190]
  push_cast
  field_simp

end Count

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def algHomPrimeDef_6 (q : aux_sym_360 L) : L ≃ₐ[ℚ] L :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  numberFieldRingHomAlgHomDef_23 q.2 q.1.ι

theorem eq_of_alg_hom_lem_109 (q : aux_sym_360 L) (σ : L ≃ₐ[ℚ] L) (h : ∀ x : 𝓞 L, q.1.ι (σ • x) = q.1.ι x ^ (q.1.P : ℕ)) :
    σ = algHomPrimeDef_6 q :=
  haveI : Fact (q.1.P : ℕ).Prime := ⟨q.1.P.2⟩
  eq_of_number_field_ring_hom_lem_7 q.2 q.1.ι σ h

end aux_sym_10207.GaloisNumberFieldNs123
