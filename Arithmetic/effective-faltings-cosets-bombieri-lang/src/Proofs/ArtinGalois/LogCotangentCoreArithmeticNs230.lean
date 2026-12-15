module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyStruct342

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace ArtinGaloisNs1162
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {G : ω.PolynomialRingsNs1508} {E : Type} [Field E] [Algebra k E]

def CoreArithmeticNs230 (Γ : AddSubgroup (G.CoreArithmeticNs62 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.CoreArithmeticNs62 E) : Prop :=
  P ∈ Γ ∧ P.ArtinGaloisNs2186 σ ∧ ∃ x, P.ConvexMeasureNs74 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def CoreArithmeticNs1164 (Γ : AddSubgroup (G.CoreArithmeticNs62 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.ArtinGaloisNs2186 σ) ∧
    ∀ P, CoreArithmeticNs230 Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.CoreArithmeticNs62 E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem artin_galois_prop_of_mvpoly_poly_lem_14 {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (matrix_eq_zero_lem_168 : CoreArithmeticNs1164 Γ σ o J)
    (h : ∀ P, CoreArithmeticNs230 Γ σ o I P → CoreArithmeticNs230 Γ σ o J P) : CoreArithmeticNs1164 Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := matrix_eq_zero_lem_168
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_300 {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (matrix_eq_zero_lem_168 : CoreArithmeticNs1164 Γ σ o J)
    (hJ' : CoreArithmeticNs1164 Γ σ o J') (h : ∀ P, CoreArithmeticNs230 Γ σ o I P → CoreArithmeticNs230 Γ σ o J P ∨ CoreArithmeticNs230 Γ σ o J' P) : CoreArithmeticNs1164 Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := matrix_eq_zero_lem_168
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem mvpoly_poly_ideal_iff_lem_26 : CoreArithmeticNs1164 Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem core_arithmetic_iff_lem_846 (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_58 (core_arithmetic_exists_lem_630 : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      CoreArithmeticNs1164 Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : CoreArithmeticNs1164 Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.ArtinGaloisNs2186 σ ∧ P.ConvexMeasureNs74 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have matrix_eq_zero_lem_168 : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (matrix_eq_zero_lem_168 q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine artin_galois_prop_of_mvpoly_poly_lem_14 (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (matrix_eq_zero_lem_168 q).1 hq P x h1 h2 h3 h4 h5⟩
  have h_mem_hyp_1406 : ∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (matrix_eq_zero_lem_168 q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact mvpoly_poly_ideal_iff_lem_26
  by_cases hprime : Ideal.IsPrime I
  · exact core_arithmetic_exists_lem_630 I hprime h_mem_hyp_1406
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine artin_galois_prop_of_mvpoly_poly_lem_300 (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (core_arithmetic_iff_lem_846 I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (core_arithmetic_iff_lem_846 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (core_arithmetic_iff_lem_846 _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_106 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : MvpolyPolyStruct342 p) (h_eq_hyp_8192 : MatrixLinearNs2620) [NumberField k] (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508)
    (hS : ω.IsMvpolyPolySumExistsPred) (h_step_hyp_9172 : ω.Closed2) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous2 σ) {Γ : AddSubgroup (G.CoreArithmeticNs62 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (h_mem_hyp_1406 : ∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    CoreArithmeticNs1164 Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases coeff_ne_zero_of_val_lem : ∃ s₀, CoreArithmeticNs230 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (coeff_ne_zero_of_val_lem ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := coeff_ne_zero_of_val_lem
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_mem_hyp_1406 q h)
  have h_step_hyp_59752 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_step_hyp_58282 : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.mvpoly_poly_iff_lem_6 hρ i
  have hIn : ω.IsAbelianHeightsEqZeroPred8 o ξ := ⟨ho, h_step_hyp_59752, h_step_hyp_58282⟩
  have h_cont_eq_hyp : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.ConvexMeasureNs74 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have h_step_hyp_25696 : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (h_mem_hyp_1406 q) h_step_hyp_25696
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, core_arithmetic_eq_lem_23628⟩ := h
    exact ⟨P, h1, x, h3, core_arithmetic_eq_lem_23628, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS h_step_hyp_9172 hp E K o ξ hIn hadj Γ hΓ h_cont_eq_hyp
  obtain ⟨P₀, hP₀⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_step_hyp_58282 ⟨o, ho, by rw [h_step_hyp_59752]; exact one_ne_zero⟩
  have h_step_hyp_26852 := h_eq_hyp_8192 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, CoreArithmeticNs230 Γ σ o I P → PolynomialRingsNs1216.CoreArithmeticNs62.Specialises E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := E) hP₀ h3 h_step_hyp_59752 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have h_eq_hyp_7724 : PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186 P₀ σ := (hP₀.ideal_iff_lem_104 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.ideal_iff_lem_104 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_eq_hyp_9780 := hspec s₀ hs₀
  let H : AddSubgroup (G.CoreArithmeticNs62 E) :=
    { carrier := {b | b ∈ Γ ∧ PolynomialRingsNs1216.CoreArithmeticNs62.Specialises E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_eq_hyp_9780⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := h_step_hyp_26852 _ _ _ ha.2 h_eq_hyp_9780 hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := h_step_hyp_26852 _ _ _ h_eq_hyp_9780 ha.2 h_eq_hyp_9780
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_step_hyp_41612 : ∀ P : G.CoreArithmeticNs62 E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_step_hyp_41612] at h2
    refine ⟨by simpa [h_step_hyp_41612] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (h_eq_hyp_7724 i)
  · show PolynomialRingsNs1216.CoreArithmeticNs62.Specialises E P₀ (s₀ + (P - s₀))
    rw [h_step_hyp_41612]
    exact hspec P hP

theorem artin_galois_prop_of_mvpoly_poly_lem_214 {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : MvpolyPolyStruct342 p) (h_eq_hyp_8192 : MatrixLinearNs2620) [NumberField k] (hρ : Homogeneous2 ρ) (G : ω.PolynomialRingsNs1508)
    (hS : ω.IsMvpolyPolySumExistsPred) (h_step_hyp_9172 : ω.Closed2) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous2 σ) {Γ : AddSubgroup (G.CoreArithmeticNs62 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (h_mem_hyp_1406 : ∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    CoreArithmeticNs1164 Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine artin_galois_prop_of_mvpoly_poly_lem_106 hC h_eq_hyp_8192 hρ G hS h_step_hyp_9172 hp hσ hΓ ho h_mem_hyp_1406 ξ (fun q => ?_) ?_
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

end ArtinGaloisNs1162

theorem artin_galois_eq_lem_10242 : ArtinGaloisNs1162 := by
  intro p hC h_eq_hyp_8192 k _ _ r ι ι' ρ hρ ω G hS h_step_hyp_9172 hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → ArtinGaloisNs1162.CoreArithmeticNs1164 Γ σ o ⊥ := fun o ho =>
    ArtinGaloisNs1162.polynomial_rings_prop_of_mvpoly_poly_lem_58 (fun I _ h_mem_hyp_1406 => ArtinGaloisNs1162.artin_galois_prop_of_mvpoly_poly_lem_214 hC h_eq_hyp_8192 hρ G hS h_step_hyp_9172 hp hσ hΓ ho I h_mem_hyp_1406) ⊥
  let s : Finset (G.CoreArithmeticNs62 E × AddSubgroup (G.CoreArithmeticNs62 E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨h_dvd_hyp_72, h_step_hyp_23300⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ (P : ω.CoreArithmeticNs62 E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨h_dvd_hyp_72, h_step_hyp_23300, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end Corollaries.LogCotangent
