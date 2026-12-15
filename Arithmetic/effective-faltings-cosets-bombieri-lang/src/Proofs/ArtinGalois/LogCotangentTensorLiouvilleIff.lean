module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.ArtinGalois.LogCotangentCoreArithmeticNs230

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial ArtinGaloisNs1162 Pointwise

namespace SchemesCurvesNs146
variable (S : MatrixLinearNs708)

theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.CoreArithmeticNs62 L}
    {x : Fin (S.r + 1) → L} (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := h.ideal_iff_lem_104 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩)
  simpa [PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186] using this

theorem artin_galois_prop_of_mvpoly_poly_lem_106 (h_eq_hyp_8192 : IsAbsExistsPred130) (h_exists_hyp_278 : S.G.IsSubmodulePrimeSubmoduleExistsPred) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous2 σ) {Γ Γ₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (h_step_hyp_38530 : Γ₀.FG) (log_height_le_lem_26 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)}
    (h_mem_hyp_1406 : ∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra S.E K] [Algebra S.k K] [IsScalarTower S.k S.E K] (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) :
    CoreArithmeticNs1164 Γ σ o I := by
  classical
  by_cases coeff_ne_zero_of_val_lem : ∃ s₀, CoreArithmeticNs230 Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (coeff_ne_zero_of_val_lem ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := coeff_ne_zero_of_val_lem
  have hmem : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (h_mem_hyp_1406 q h)
  have h_step_hyp_59752 : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have h_step_hyp_58282 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.mvpoly_poly_iff_lem_6 S.homogeneous i
  have hIn : S.ω.IsAbelianHeightsEqZeroPred8 o ξ := ⟨ho, h_step_hyp_59752, h_step_hyp_58282⟩
  obtain ⟨P₀, hP₀⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := S.ω) S.homogeneous h_step_hyp_58282 ⟨o, ho, by rw [h_step_hyp_59752]; exact one_ne_zero⟩
  have hspec : ∀ P, CoreArithmeticNs230 Γ σ o I P → P ∈ S.abelianHeightsDef_224 P₀ := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 (E := S.E) hP₀ h3 h_step_hyp_59752 h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hgen : S.CoreArithmeticNs18 P₀ := ⟨o, ξ, hIn, hP₀, hadj⟩
  have polynomial_rings_eq_lem_148 : S.IsMvpolyPolyEqZeroPred46 {p ∈ S.abelianHeightsDef_224 P₀ | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P₀ := by
    intro q e hq h
    rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 S hP₀ hq]
    refine hmem q fun P x h1 h2 h3 h4 h5 => ?_
    have hP := h P ⟨hspec P ⟨h1, h2, x, h3, h4, h5⟩, log_height_le_lem_26 P h1⟩
    rwa [tensor_liouville_iff_of_mvpoly_poly_lem_6 S h3 hq, MvPolynomial.aeval_def, Algebra.algebraMap_self] at hP
  have h_step_hyp_26852 := h_eq_hyp_8192 S K P₀ h_exists_hyp_278 hgen Γ₀ h_step_hyp_38530 polynomial_rings_eq_lem_148
  have hstab : ∀ b ∈ S.artinGaloisDef_1462 P₀, ∀ p ∈ S.abelianHeightsDef_224 P₀, b + p ∈ S.abelianHeightsDef_224 P₀ := by
    intro b hb p hp
    have h := Set.vadd_mem_vadd_set (a := b) hp
    rwa [AddAction.mem_stabilizer_iff.1 hb, vadd_eq_add] at h
  have h_eq_hyp_7724 : PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186 P₀ σ := (hP₀.ideal_iff_lem_104 hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.ideal_iff_lem_104 hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have h_eq_hyp_9780 := hspec s₀ hs₀
  let H : AddSubgroup (S.G.CoreArithmeticNs62 S.E) :=
    { carrier := {b | b ∈ Γ ∧ s₀ + b ∈ S.abelianHeightsDef_224 P₀}
      zero_mem' := ⟨Γ.zero_mem, by simpa using h_eq_hyp_9780⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hstab _ (h_step_hyp_26852 _ ha.2 _ h_eq_hyp_9780) _ hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hstab _ (h_step_hyp_26852 _ h_eq_hyp_9780 _ ha.2) _ h_eq_hyp_9780
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have h_step_hyp_41612 : ∀ P : S.G.CoreArithmeticNs62 S.E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [h_step_hyp_41612] at h2
    have h2' : P₀.Specialises S.E P := h2
    refine ⟨by simpa [h_step_hyp_41612] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2' (σ i) e he (h_eq_hyp_7724 i)
  · show s₀ + (P - s₀) ∈ S.abelianHeightsDef_224 P₀
    rw [h_step_hyp_41612]
    exact hspec P hP

theorem artin_galois_prop_of_mvpoly_poly_lem_214 (h_eq_hyp_8192 : IsAbsExistsPred130) (h_exists_hyp_278 : S.G.IsSubmodulePrimeSubmoduleExistsPred) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.E} (hσ : Homogeneous2 σ) {Γ Γ₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)}
    (h_step_hyp_38530 : Γ₀.FG) (log_height_le_lem_26 : ∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (h_mem_hyp_1406 : ∀ q, (∀ P x, P ∈ Γ → P.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    CoreArithmeticNs1164 Γ σ o I := by
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let ξ : Fin (S.r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A (FractionRing A)).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine artin_galois_prop_of_mvpoly_poly_lem_106 S h_eq_hyp_8192 h_exists_hyp_278 hσ h_step_hyp_38530 log_height_le_lem_26 ho h_mem_hyp_1406 ξ (fun q => ?_) ?_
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

end SchemesCurvesNs146

theorem schemes_curves_eq_lem_2594 : SchemesCurvesNs146 := by
  intro h_eq_hyp_8192 k _ _ r ι ι' ρ hρ ω G hS h_step_hyp_9172 h_exists_hyp_278 E _ _ _ σ hσ Γ Γ₀ h_step_hyp_38530 log_height_le_lem_26
  classical
  let S : MatrixLinearNs708 :=
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hS, closed := h_step_hyp_9172, E := E }
  have hcov : ∀ o, ω.Λ o = ∅ → CoreArithmeticNs1164 Γ σ o ⊥ := fun o ho =>
    polynomial_rings_prop_of_mvpoly_poly_lem_58 (fun I _ h_mem_hyp_1406 => SchemesCurvesNs146.artin_galois_prop_of_mvpoly_poly_lem_214 S h_eq_hyp_8192 h_exists_hyp_278 hσ h_step_hyp_38530 log_height_le_lem_26 ho I h_mem_hyp_1406) ⊥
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
