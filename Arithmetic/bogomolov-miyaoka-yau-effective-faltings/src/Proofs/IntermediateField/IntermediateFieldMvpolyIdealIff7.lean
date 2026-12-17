module
public import Proofs.Galois.GaloisIntermediateFieldNumberField29
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly59

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs2642 Pointwise

namespace AuxNs1169
variable (S : AuxNs1802)

theorem aeval_iff_of_mvpoly_lem_12 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.AuxStruct13 L}
    {x : Fin (S.r + 1) → L} (h : P.AuxNs346 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.aux_sym_7477 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [AuxNs3590.AuxStruct13.aux_sym_7508] using this

theorem of_intermediate_field_mvpoly_lem_3 (h_step_46992 : auxDef_4733) (h_step_32556 : S.G.auxDef_120) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : AuxNs70 σ) {Γ Γ₀ : AddSubgroup (S.G.AuxStruct13 S.E)}
    (h_step_34017 : Γ₀.FG) (aux_sym_2075 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (h_step_17180 : ∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    AuxNs2080 Γ σ o I := by
  classical
  by_cases aux_sym_8036 : ∃ s₀, AuxNs445 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (aux_sym_8036 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := aux_sym_8036
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_step_17180 q h)
  have h_step_52872 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_step_51577 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.aeval_lem_2 S.homogeneous i
  have hIn : S.ω.auxDef_5983 o ξ := ⟨ho, h_step_52872, h_step_51577⟩
  obtain ⟨P₀, hP₀⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := S.ω) S.homogeneous h_step_51577 ⟨o, ho, by rw [h_step_52872]; exact one_ne_zero⟩
  have hspec : ∀ P, AuxNs445 Γ σ o I P → P ∈ S.aux_sym_2671 P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 (E := S.E) hP₀ h3 h_step_52872 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.AuxNs48 P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have aux_sym_446 : S.mvpolyAevalDef_87 {p ∈ S.aux_sym_2671 P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [aeval_iff_of_mvpoly_lem_12 S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, aux_sym_2075 P h1⟩
    rwa [aeval_iff_of_mvpoly_lem_12 S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have h_step_23741 := h_step_46992 S K P₀ h_step_32556 hgen Γ₀ h_step_34017 aux_sym_446
  have hstab : ∀ b ∈ S.aux_sym_9847 P₀, ∀ p ∈ S.aux_sym_2671 P₀, b + p ∈ S.aux_sym_2671 P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have h_step_44372 : AuxNs3590.AuxStruct13.aux_sym_7508 P₀ σ := (hP₀.aux_sym_7477 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.aux_sym_7477 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_step_55897 := hspec s₀ hs₀
  let H : AddSubgroup (S.G.AuxStruct13 S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.aux_sym_2671 P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_step_55897⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (h_step_23741 _ ha.2 _ h_step_55897) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (h_step_23741 _ h_step_55897 _ ha.2) _ h_step_55897
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_step_36715 : ∀ P : S.G.AuxStruct13 S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_step_36715] at h2
    have h2' : P₀.AuxNs3351 S.E P := h2
    refine ⟨by simpa [h_step_36715] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (h_step_44372 i)
  · show s₀ + (P - s₀) ∈ S.aux_sym_2671 P₀
    rw [h_step_36715]
    exact hspec P hP

theorem of_mvpoly_ideal_lem_26 (h_step_46992 : auxDef_4733) (h_step_32556 : S.G.auxDef_120) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : AuxNs70 σ) {Γ Γ₀ : AddSubgroup (S.G.AuxStruct13 S.E)}
    (h_step_34017 : Γ₀.FG) (aux_sym_2075 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (h_step_17180 : ∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    AuxNs2080 Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine of_intermediate_field_mvpoly_lem_3 S h_step_46992 h_step_32556 hσ h_step_34017 aux_sym_2075 ho h_step_17180 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin S.E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end AuxNs1169

theorem aux_lem_21097 : AuxNs1169 := by
  intro h_step_46992 k _ _ r ι ι' ρ hρ ω G hS h_step_8071 h_step_32556 E _ _ _ σ hσ Γ Γ₀ h_step_34017 aux_sym_2075
  classical
  let S : AuxNs1802 :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := h_step_8071, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → AuxNs2080 Γ σ o ⊥ := fun o ho =>
    of_mvpoly_lem_23 (fun I _ h_step_17180 => AuxNs1169.of_mvpoly_ideal_lem_26 S h_step_46992 h_step_32556 hσ h_step_34017 aux_sym_2075 ho I h_step_17180) ⊥
  let s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨h_step_16483, h_step_20619⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ (P : ω.AuxStruct13 E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨h_step_16483, h_step_20619, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end AuxNs3019.AuxNs3294
