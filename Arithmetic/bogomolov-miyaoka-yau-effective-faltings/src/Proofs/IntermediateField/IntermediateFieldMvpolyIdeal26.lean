import Proofs.MvPolynomial.MvpolySubmoduleIdealEqZero5
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq12
import Proofs.MvPolynomial.MvpolySubmoduleIdeal26

namespace AuxNs4536

namespace AuxNs3691

open MvPolynomial AuxNs3019.AuxNs3294 AuxNs5287

section AuxStruct121

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem of_mvpoly_lem_45 (hρ : AuxNs70 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : mvpolyAevalDef_109 ρ S y) {u : E} (hu : u ≠ 0) :
    mvpolyAevalDef_109 ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [aeval_eq_of_mvpoly_lem_114 hm, hy.2 p hp, mul_zero]

private def idealDef_17 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem iff_of_mvpoly_lem_5 {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ idealDef_17 ρ S E b ↔ ∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem aeval_eq_zero_of_mvpoly_lem_30 (hρ : AuxNs70 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_step_32101 : q ∈ idealDef_17 ρ S E b) {y : Fin (r + 1) → E} (hy : mvpolyAevalDef_109 ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := iff_of_mvpoly_lem_5.1 h_step_32101 _ (of_mvpoly_lem_45 hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [aeval_eq_of_mvpoly_lem_114 hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem of_mvpoly_lem_256 (hρ : AuxNs70 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : mvpolyAevalDef_12 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y ∧ y b = 1) : (idealDef_17 ρ S E b).IsPrime := by
  have h_step_42629 : ¬ ∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := iff_of_mvpoly_lem_5.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := mvpoly_aeval_eq_lem_117 a b a.totalDegree le_rfl
    obtain ⟨C, hC, h_step_10688⟩ := mvpoly_aeval_eq_lem_117 c b c.totalDegree le_rfl
    have hAC : A * C ∈ idealDef_17 ρ S E b := iff_of_mvpoly_lem_5.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, h_step_10688 E y hyb, ← map_mul]
      exact iff_of_mvpoly_lem_5.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => aeval_eq_zero_of_mvpoly_lem_30 hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left h_step_42629)).imp (fun h => ?_) (fun h => ?_)
    · exact iff_of_mvpoly_lem_5.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact iff_of_mvpoly_lem_5.2 fun y hy hyb => by rw [← h_step_10688 E y hyb]; exact h y hy

private theorem of_mvpoly_aeval_lem_29 (hρ : AuxNs70 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : mvpolyAevalDef_12 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (h_step_32101 : ¬ ∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → aeval y q = 0) :
    q ∉ idealDef_17 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => aeval_eq_zero_of_mvpoly_lem_30 hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact h_step_32101 h'

private theorem aeval_eq_zero_of_mvpoly_lem_3 [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (h_step_55536 : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ idealDef_17 ρ S E b) : aeval x a = 0 := by
  refine aeval_eq_zero_of_mvpoly_lem_39 (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact h_step_55536 i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine iff_of_mvpoly_lem_5.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem mvpoly_lt_of_ideal_lem {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (AuxNs2587.AuxNs82.eq_of_mvpoly_ideal_lem_10 h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem intermediate_field_eq_lem_7 {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem aux_le_lem_60 {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end AuxStruct121

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem intermediate_field_le_of_mvpoly_aeval_lem (hρ : AuxNs70 ρ) (hirr : mvpolyAevalDef_12 ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (h_step_6532 : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → y b = 1 → aeval y a = 0))
    (h_step_12266 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, AuxNs434 ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : AuxNs70 σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → mvpolyAevalDef_12 ρ S E →
      (∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ mvpolyAevalDef_12 ρ S' E ∧
        (∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S y → mvpolyAevalDef_109 ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S' y ∧ ¬ mvpolyAevalDef_109 ρ S y) ∧
        ∃ y : Fin (r + 1) → E, AuxNs434 ρ y ∧ ¬ mvpolyAevalDef_109 ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (h_step_55536 : ∀ i, aeval x (ρ i) = 0) (h_step_38859 : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set aux_sym_8053 : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have h_step_41045 : ∀ p ∈ aux_sym_8053, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have h_step_14024 : ∀ p ∈ aux_sym_8053, aeval x p = 0 := fun p hp => hp.2
  have h_step_17180 : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ aux_sym_8053 y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    aeval_eq_zero_of_mvpoly_lem_3 (E := E) (b := b) hxb h_step_55536 h_step_14024 (iff_of_mvpoly_lem_5.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ aux_sym_8053 y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := aeval_eq_zero_of_mvpoly_lem_3 (E := E) (ρ := ρ) (S := aux_sym_8053) (a := 1) hxb h_step_55536 h_step_14024
      (iff_of_mvpoly_lem_5.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have h_step_39055 : mvpolyAevalDef_12 ρ aux_sym_8053 E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := h_step_17180 _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', h_step_4573, h_step_26260, hsub, ⟨aux_sym_2778, hy1, h_step_50188⟩, ⟨y2, hy2, h_step_32435⟩⟩ :=
    hW aux_sym_8053 h_step_41045 h_step_39055 fun y hy i => hy.2 _ ⟨hσ i, h_step_38859 i⟩
  obtain ⟨aux_sym_3129, h_step_7886, h_step_54601⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ S' y ∧ y b = 1 := ⟨aux_sym_3129, hsub aux_sym_3129 h_step_7886, h_step_54601⟩
  have aux_sym_989 : ∃ y : Fin (r + 1) → E, mvpolyAevalDef_109 ρ ∅ y ∧ y b = 1 := ⟨aux_sym_3129, ⟨h_step_7886.1, by simp⟩, h_step_54601⟩
  have h_step_2869 : ∀ p ∈ S', aeval x p = 0 := fun p hp => h_step_17180 p fun y hy => (hsub y hy).2 p hp
  haveI := of_mvpoly_lem_256 hρ (S := ∅) (by simp) hirr aux_sym_989
  haveI := of_mvpoly_lem_256 hρ h_step_4573 h_step_26260 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have h_step_2963 : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : idealDef_17 ρ ∅ E b < idealDef_17 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => iff_of_mvpoly_lem_5.2 fun y hy hyb => iff_of_mvpoly_lem_5.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_step_32435 ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := h_step_4573 p hp
    refine of_mvpoly_aeval_lem_29 hρ (S := ∅) (by simp) hirr aux_sym_989 hm (fun aux_sym_6589 => hpy (aux_sym_6589 y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact iff_of_mvpoly_lem_5.2 fun y hy _ => hy.2 p hp
  have h1 : idealDef_17 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (h_step_2963 a).2 (aeval_eq_zero_of_mvpoly_lem_3 hxb h_step_55536 h_step_2869 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ aux_sym_8053, aeval aux_sym_2778 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_step_50188 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine of_mvpoly_aeval_lem_29 hρ h_step_4573 h_step_26260 hb' hm (fun aux_sym_6589 => hpy (aux_sym_6589 aux_sym_2778 hy1)) ?_
    rw [h, h_step_2963]
    exact hp.2
  have h_step_29888 : ξ b ≠ 0 := by
    intro h
    have := (h_step_12266 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) aux_sym_3129 h_step_7886.1
    simp [h_step_54601] at this
  have aux_sym_5181 : ∀ a, a ∈ idealDef_17 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [iff_of_mvpoly_lem_5, hξ b h_step_29888]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ idealDef_17 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (aux_sym_5181 a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, aux_sym_5181]
    exact hq
  rw [intermediate_field_eq_lem_7, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (aux_le_lem_60 (mvpoly_lt_of_ideal_lem h1)) le_rfl).trans
    ((aux_le_lem_60 (mvpoly_lt_of_ideal_lem h0)).trans hK)

end AuxNs3691

end AuxNs4536
