module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs2642
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {G : ω.AuxNs4382} {E : Type} [Field E] [Algebra k E]

def AuxNs445 (Γ : AddSubgroup (G.AuxStruct13 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.AuxStruct13 E) : Prop :=
  P ∈ Γ ∧ P.aux_sym_7508 σ ∧ ∃ x, P.AuxNs346 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def AuxNs2080 (Γ : AddSubgroup (G.AuxStruct13 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.AuxStruct13 E × AddSubgroup (G.AuxStruct13 E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.aux_sym_7508 σ) ∧
    ∀ P, AuxNs445 Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.AuxStruct13 E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem of_mvpoly_ideal_lem_2 {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (aux_sym_5952 : AuxNs2080 Γ σ o J)
    (h : ∀ P, AuxNs445 Γ σ o I P → AuxNs445 Γ σ o J P) : AuxNs2080 Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := aux_sym_5952
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem of_mvpoly_ideal_lem_33 {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (aux_sym_5952 : AuxNs2080 Γ σ o J)
    (hJ' : AuxNs2080 Γ σ o J') (h : ∀ P, AuxNs445 Γ σ o I P → AuxNs445 Γ σ o J P ∨ AuxNs445 Γ σ o J' P) : AuxNs2080 Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := aux_sym_5952
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem aux_lem_20043 : AuxNs2080 Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem aux_iff_lem_1684 (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem of_mvpoly_lem_23 (aux_sym_5024 : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      AuxNs2080 Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : AuxNs2080 Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.aux_sym_7508 σ ∧ P.AuxNs346 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have aux_sym_5952 : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (aux_sym_5952 q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine of_mvpoly_ideal_lem_2 (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (aux_sym_5952 q).1 hq P x h1 h2 h3 h4 h5⟩
  have h_step_17180 : ∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (aux_sym_5952 q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact aux_lem_20043
  by_cases hprime : Ideal.IsPrime I
  · exact aux_sym_5024 I hprime h_step_17180
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine of_mvpoly_ideal_lem_33 (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (aux_iff_lem_1684 I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (aux_iff_lem_1684 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (aux_iff_lem_1684 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem of_intermediate_field_mvpoly_lem_3 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : intermediateFieldNumberFieldDerivationDef_6 p) (h_step_46992 : AuxNs6160) [NumberField k] (hρ : AuxNs70 ρ) (G : ω.AuxNs4382)
    (hS : ω.aux_decl_392) (h_step_8071 : ω.aux_sym_223) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : AuxNs70 σ) {Γ : AddSubgroup (G.AuxStruct13 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (h_step_17180 : ∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    AuxNs2080 Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases aux_sym_8036 : ∃ s₀, AuxNs445 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (aux_sym_8036 ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := aux_sym_8036
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_step_17180 q h)
  have h_step_52872 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_step_51577 : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.aeval_lem_2 hρ i
  have hIn : ω.auxDef_5983 o ξ := ⟨ho, h_step_52872, h_step_51577⟩
  have h_step_39047 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.AuxNs346 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have h_step_22709 : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (h_step_17180 q) h_step_22709
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, aux_sym_10106⟩ := h
    exact ⟨P, h1, x, h3, aux_sym_10106, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS h_step_8071 hp E K o ξ hIn hadj Γ hΓ h_step_39047
  obtain ⟨P₀, hP₀⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_51577 ⟨o, ho, by rw [h_step_52872]; exact one_ne_zero⟩
  have h_step_23741 := h_step_46992 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, AuxNs445 Γ σ o I P → AuxNs3590.AuxStruct13.AuxNs3351 E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 (E := E) hP₀ h3 h_step_52872 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have h_step_44372 : AuxNs3590.AuxStruct13.aux_sym_7508 P₀ σ := (hP₀.aux_sym_7477 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.aux_sym_7477 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_step_55897 := hspec s₀ hs₀
  let H : AddSubgroup (G.AuxStruct13 E) :=
    { carrier := {b | b ∈ Γ ∧ AuxNs3590.AuxStruct13.AuxNs3351 E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_step_55897⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := h_step_23741 _ _ _ ha.2 h_step_55897 hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := h_step_23741 _ _ _ h_step_55897 ha.2 h_step_55897
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_step_36715 : ∀ P : G.AuxStruct13 E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_step_36715] at h2
    refine ⟨by simpa [h_step_36715] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (h_step_44372 i)
  · show AuxNs3590.AuxStruct13.AuxNs3351 E P₀ (s₀ + (P - s₀))
    rw [h_step_36715]
    exact hspec P hP

theorem of_mvpoly_ideal_lem_26 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : intermediateFieldNumberFieldDerivationDef_6 p) (h_step_46992 : AuxNs6160) [NumberField k] (hρ : AuxNs70 ρ) (G : ω.AuxNs4382)
    (hS : ω.aux_decl_392) (h_step_8071 : ω.aux_sym_223) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : AuxNs70 σ) {Γ : AddSubgroup (G.AuxStruct13 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (h_step_17180 : ∀ q, (∀ P x, P ∈ Γ → P.aux_sym_7508 σ → P.AuxNs346 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    AuxNs2080 Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine of_intermediate_field_mvpoly_lem_3 hC h_step_46992 hρ G hS h_step_8071 hp hσ hΓ ho h_step_17180 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end AuxNs2642

theorem aux_lem_32379 : AuxNs2642 := by
  intro p hC h_step_46992 k _ _ r ι ι' ρ hρ ω G hS h_step_8071 hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → AuxNs2642.AuxNs2080 Γ σ o ⊥ := fun o ho =>
    AuxNs2642.of_mvpoly_lem_23 (fun I _ h_step_17180 => AuxNs2642.of_mvpoly_ideal_lem_26 hC h_step_46992 hρ G hS h_step_8071 hp hσ hΓ ho I h_step_17180) ⊥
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
