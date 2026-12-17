module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly84

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs2887
open MvPolynomial AuxNs3590
variable (S : AuxNs1802)

private theorem aeval_iff_of_mvpoly_lem_12 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.AuxStruct13 L}
    {x : Fin (S.r + 1) → L} (h : P.AuxNs346 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := AuxStruct13.AuxNs346.aux_lem_11091 h (AuxStruct13.aux_lem_21389 P)
  rw [hx, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aux_lem_9777 (A : Set (S.G.AuxStruct13 S.E)) (o : Fin (S.r + 1)) (ho : S.ω.Λ o = ∅)
    (P : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [P.IsPrime]
    (hA : vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.AuxNs346 x} ≤ P) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K) (_ : IsScalarTower S.k S.E K)
      (η : S.G.AuxStruct13 K), S.mvpolyAevalDef_87 A η ∧
      ∀ (p : S.G.AuxStruct13 S.E) (x : Fin (S.r + 1) → S.E), p.AuxNs346 x → x o = 1 →
        P ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.aux_sym_2671 η := by
  let B := MvPolynomial (Fin (S.r + 1)) S.E ⧸ P
  let ξ : Fin (S.r + 1) → FractionRing B := fun l => algebraMap B (FractionRing B) (Ideal.Quotient.mk P (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap B (FractionRing B) (Ideal.Quotient.mk P q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E B (FractionRing B)).comp (Ideal.Quotient.mkₐ S.E P) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ P := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective B (FractionRing B)), Ideal.Quotient.eq_zero_iff_mem]
  have h_step_17180 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      (∀ p ∈ A, ∀ x : Fin (S.r + 1) → S.E, p.AuxNs346 x → x o = 1 → aeval x q = 0) → aeval ξ q = 0 :=
    fun q hq => (hξ q).2 (hA fun x ⟨hxo, p, hp, hx⟩ => hq p hp x hx hxo)
  have h_step_52872 : ξ o = 1 := by
    have := h_step_17180 (X o - 1) fun p _ x _ hxo => by simp [hxo]
    simpa [sub_eq_zero] using this
  have h_step_51577 : ∀ i, aeval ξ (S.ρ i) = 0 := fun i => by
    rw [← aeval_map_algebraMap S.E]
    exact h_step_17180 _ fun p _ x hx _ => by rw [aeval_map_algebraMap]; exact hx.aeval_lem_2 S.homogeneous i
  obtain ⟨η, hη⟩ := AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_51577 ⟨o, ho, by rw [h_step_52872]; exact one_ne_zero⟩
  refine ⟨FractionRing B, inferInstance, inferInstance, inferInstance, inferInstance, η,
    fun q e hq hA' => ?_, fun p x hx hxo hP => ?_⟩
  · rw [aeval_iff_of_mvpoly_lem_12 S hη hq]
    exact h_step_17180 q fun p hp x hx _ => (aeval_iff_of_mvpoly_lem_12 S hx hq).1 (hA' p hp)
  · exact (AuxStruct13.mvpoly_aeval_iff_lem_9 hη hx h_step_52872 hxo).2 fun q hq => RingHom.mem_ker.1 (hP ((hξ q).1 hq))

theorem aux_lem_19667 (A : Set (S.G.AuxStruct13 S.E)) : ∃ (n : ℕ) (C : Fin n → Set (S.G.AuxStruct13 S.E)),
    (∀ p ∈ A, ∃ j, p ∈ C j) ∧ ∀ j, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.AuxStruct13 K), S.mvpolyAevalDef_87 A η ∧ C j = S.aux_sym_2671 η := by
  classical
  let I : Fin (S.r + 1) → Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := fun o =>
    vanishingIdeal S.E {x : Fin (S.r + 1) → S.E | x o = 1 ∧ ∃ p ∈ A, p.AuxNs346 x}
  let s : Set (Fin (S.r + 1) × Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :=
    {t | S.ω.Λ t.1 = ∅ ∧ t.2 ∈ (I t.1).minimalPrimes}
  have hs : s.Finite := by
    refine (Set.finite_iUnion fun o =>
      (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I o)).image (Prod.mk o)).subset ?_
    rintro ⟨o, P⟩ ⟨-, hP⟩
    exact Set.mem_iUnion.2 ⟨o, P, hP, rfl⟩
  have hgen : ∀ t : s, ∃ (K : Type) (_ : Field K) (_ : Algebra S.k K) (_ : Algebra S.E K)
      (_ : IsScalarTower S.k S.E K) (η : S.G.AuxStruct13 K), S.mvpolyAevalDef_87 A η ∧
      ∀ (p : S.G.AuxStruct13 S.E) (x : Fin (S.r + 1) → S.E), p.AuxNs346 x → x t.1.1 = 1 →
        t.1.2 ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) → p ∈ S.aux_sym_2671 η := fun t =>
    haveI := t.2.2.1.1
    aux_lem_9777 S A t.1.1 t.2.1 t.1.2 t.2.2.1.2
  choose K hK hk hE hT η aux_sym_446 hloc using hgen
  haveI := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n, fun j => S.aux_sym_2671 (η (e.symm j)), fun p hp => ?_,
    fun j => ⟨K (e.symm j), hK _, hk _, hE _, hT _, η (e.symm j), aux_sym_446 _, rfl⟩⟩
  obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := AuxStruct13.aux_exists_lem_557 S.homogeneous p
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E)).IsPrime := RingHom.ker_isPrime _
  have hle : I o ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) :=
    fun q hq => RingHom.mem_ker.2 (hq x ⟨hxo, p, hp, hx⟩)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨e ⟨(o, P), ho, hP⟩, ?_⟩
  show p ∈ S.aux_sym_2671 (η (e.symm (e ⟨(o, P), ho, hP⟩)))
  rw [Equiv.symm_apply_apply]
  exact hloc _ p x hx hxo hPx

end AuxNs3019.AuxNs3294.AuxNs2887
