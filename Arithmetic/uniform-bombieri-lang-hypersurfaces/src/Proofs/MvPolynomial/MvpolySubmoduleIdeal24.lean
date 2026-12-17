import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.MvPolynomial.MvpolyIdealComplex2
import Proofs.MvPolynomial.MvpolyComplexEventually
import Proofs.MvPolynomial.MvpolyComplexDerivLe2
import Proofs.MvPolynomial.MvpolyEventuallyNhdsMem2

noncomputable section

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.Core

open AuxNs1688.MvpolyIdealNs12 AuxNs1688.MvpolyComplexNs2 AuxNs1688.MvpolyComplexNs10
  AuxNs1688.MvpolyEventuallyNs

private lemma mvpoly_aeval_of_complex_lem_5 {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ h_step_30717 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - h_step_30717) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (h_step_30717 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma aux_lem_6218 (hL : AuxNs263) (hT : AuxNs272) (hF : auxDef_9808) (hP : mvpolyComplexEvalDef_37) (hI : mvpolySubmoduleIdealDef)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) (hsep : U.AuxNs6579 c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.aux_sym_363 c x μ).Finite) : U.AuxNs1114 c x μ := by
  have hS := hL.aux_sym_8886 (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.aux_sym_8435 f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have h_step_6903 : U.AuxNs627 ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.aux_sym_11016 (n + 1) X U hU).2.2.2.2.2.2.1)
  have aux_sym_3024 : ∀ i, U.AuxNs3221 (g i) := fun i =>
    ((hL.fld_1041 (n + 1) X U hU).2 _ h_step_6903).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU aux_sym_3024 (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => complex_mem_lem_65 _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have h_step_19909 : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨aux_sym_9572, aux_sym_10464, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have h_step_19678 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => aux_sym_9572 (g i) (hg i).1.1
  have h_step_13020 : ∀ i, mvpolyComplexEvalDef_32 U x (l * μ) (g i) (G i) := hG
  have h_step_41712 : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (h_step_19678 (G i)).1
    (of_complex_lem_733 (fun z _ => sub_sub_cancel _ _) (of_complex_lem_320 (hg i).2 (of_complex_lem_765 hp h_step_19909 (hG i))))
  have h_step_26873 : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 h_step_41712)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with aux_sym_5952
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have h_step_19278 : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := mvpoly_aeval_of_complex_lem_5 u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, aux_sym_6589⟩ := mvpoly_ideal_mem_of_complex_lem_2 u' h_step_19278 (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => aux_sym_9572 (a i) (ha i)
    have hsum : mvpolyComplexEvalDef_32 U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      sum_mem_of_mvpoly_complex_lem_2 Finset.univ fun i _ => of_mvpoly_complex_lem_3 hp (hcont _ (hg i).1.1) (hA i) (h_step_13020 i)
    obtain ⟨P, h_step_45036⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (aux_sym_10464 P).1 (by
      refine of_complex_lem_733 (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, h_step_45036, map_sub, map_mul, hu', mvpoly_aeval_of_complex_lem_5]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [h_step_45036]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ aux_sym_6589)
  obtain ⟨ι, h_step_18950, h_step_41850⟩ := aux_lt_lem_546 n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J h_step_26873 hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have h_step_38824 : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.aux_decl_379 (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), mvpolyComplexEvalDef_32 U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, aux_lem_5801 ?_ (mvpoly_eval_mem_of_complex_lem_2 (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact of_mvpoly_complex_lem_3 hp (prod_of_complex_lem_9 (fun i => hcont _ (hg i).1.1) β)
          (of_mvpoly_complex_lem_56 (fun z hz => (Set.indicator_of_mem hz _).symm) (mvpoly_eval_of_complex_lem_16 s))
          (prod_of_mvpoly_complex_lem hp (fun i => hcont _ (hg i).1.1) h_step_13020 β)
    | zero => exact ⟨_, complex_mem_lem_65 _, aux_lem_11727⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, mem_of_complex_lem_42 hF₁ hF₂, of_mvpoly_complex_lem_36 hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, h_step_41530⟩ := h
      exact ⟨_, mem_of_complex_lem_58 a hF, of_mvpoly_complex_lem_51 a h_step_41530⟩
  choose F h_step_9688 h_step_33908 using fun j => h_step_38824 (q' j) (hq' j)
  refine ⟨F, h_step_9688, fun a ha => ?_⟩
  have h_step_33816 : mvpolyComplexEvalDef_32 U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    sum_mem_of_mvpoly_complex_lem_2 Finset.univ fun j _ => of_mvpoly_complex_lem_51 (a j) (h_step_33908 j)
  have h_step_17180 : U.AuxNs4283 (fun z => ∑ j, a j * F j z) x (l * μ) :=
    of_complex_lem_733 (fun z _ => by simp [Finset.sum_apply]) ha
  have h_step_9891 : ∑ j, a j • q' j ∈ J :=
    (aux_sym_10464 _).1 (of_complex_lem_733 (fun z _ => sub_sub_cancel _ _) (of_complex_lem_320 h_step_17180 h_step_33816))
  refine eq_zero_of_mvpoly_ideal_lem_12 ι h_step_18950 h_step_41850 a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem h_step_9891 (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem aux_lem_24041 : auxDef_11881 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have aux_sym_5952 := aux_lem_6218 hL hT hF hP hI U hU hsep hx hfin
  exact ⟨aux_sym_5952, aux_lem_24221 hL.aux_sym_8886 hU hx aux_sym_5952⟩

end aux_sym_5167.aux_sym_7962.Core
