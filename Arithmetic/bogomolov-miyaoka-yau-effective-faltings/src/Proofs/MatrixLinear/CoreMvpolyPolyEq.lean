import Proofs.PolynomialRings.MilnorWoodComp
import Proofs.PolynomialRings.PolynomialRingsNs1560MvpolyPolyIdeal
import Proofs.PolynomialRings.PolynomialRingsNs362MvpolyPolyMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs1092LogLe1576
import Proofs.PolynomialRings.PolynomialRingsNs92PolynomialRingsMem

noncomputable section

open Filter Topology

namespace Arithmetic2.MilnorWood.Core

open PolynomialRingsNs534.PolynomialRingsNs1560 PolynomialRingsNs534.PolynomialRingsNs362 PolynomialRingsNs534.PolynomialRingsNs1092
  PolynomialRingsNs534.PolynomialRingsNs92

private lemma mvpoly_poly_eq_lem_1730 {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ h_poly_hyp_58 : Fin m → ℂ) :
    MvPolynomial.eval (ξ - h_poly_hyp_58) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (h_poly_hyp_58 k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma matrix_linear_prop_lem_450 (hL : CoreArithmeticNs134) (hT : WittSubspaceNs48) (hF : IsNcardAbsExistsPred30) (hP : IsMvpolyPolyAbsExistsPred54) (hI : IsMvpolyPolyIdealExistsPred52)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : MatrixLinearNs626 X (n + 1)) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hsep : U.ArtinGaloisNs3030 c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.ArtinGaloisStruct12 c x μ).Finite) : U.ConvexMeasureNs280 c x μ := by
  have hS := hL.deriv_sum_eq_of_analytic_lem (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.ComplexAnalyticNs154 f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have h_eq_hyp_1204 : U.ConvexMeasureAlgebraNs ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU).2.2.2.2.2.2.1)
  have absDef_164 : ∀ i, U.MatrixLinearNs1264 (g i) := fun i =>
    ((hL.val_fld_2340 (n + 1) X U hU).2 _ h_eq_hyp_1204).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU absDef_164 (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => polynomial_rings_mem_lem_480 _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have h_step_hyp_22524 : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨val_fld_5822, val_fld_6406, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have h_eq_hyp_3472 := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => val_fld_5822 (g i) (hg i).1.1
  have h_step_hyp_14776 : ∀ i, IsMvpolyPolyMvpolyEqPred2 U x (l * μ) (g i) (G i) := hG
  have h_ideal_mem_hyp_52 : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (h_eq_hyp_3472 (G i)).1
    (polynomial_rings_prop_lem_1582 (fun z _ => sub_sub_cancel _ _) (polynomial_rings_eq_lem_2686 (hg i).2 (polynomial_rings_prop_of_cont_lem_8 hp h_step_hyp_22524 (hG i))))
  have h_mem_hyp_2074 : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 h_ideal_mem_hyp_52)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with matrix_eq_zero_lem_168
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_660 : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := mvpoly_poly_eq_lem_1730 u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_ideal_exists_lem_44 u' h_ne_zero_hyp_660 (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => val_fld_5822 (a i) (ha i)
    have hsum : IsMvpolyPolyMvpolyEqPred2 U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      sum_mem_of_mvpoly_poly_lem_68 Finset.univ fun i _ => polynomial_rings_eq_of_mvpoly_poly_lem_24 hp (hcont _ (hg i).1.1) (hA i) (h_step_hyp_14776 i)
    obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (val_fld_6406 P).1 (by
      refine polynomial_rings_prop_lem_1582 (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, h_step_hyp_50862, map_sub, map_mul, hu', mvpoly_poly_eq_lem_1730]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [h_step_hyp_50862]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ core_arithmetic_eq_lem_15176)
  obtain ⟨ι, h_inj_hyp_116, h_step_hyp_47340⟩ := inj_deg_lt_lem n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J h_mem_hyp_2074 hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have h_eq_hyp_6764 : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.core_arithmetic_eq_lem_244 (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), IsMvpolyPolyMvpolyEqPred2 U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, core_arithmetic_mem_lem_256 ?_ (mvpoly_poly_sum_mem_lem_2 (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact polynomial_rings_eq_of_mvpoly_poly_lem_24 hp (cont_prod_eq_lem (fun i => hcont _ (hg i).1.1) β)
          (polynomial_rings_prop_of_mvpoly_poly_lem_648 (fun z hz => (Set.indicator_of_mem hz _).symm) (mvpoly_poly_eq_lem_1572 s))
          (prod_eq_of_mvpoly_poly_lem_46 hp (fun i => hcont _ (hg i).1.1) h_step_hyp_14776 β)
    | zero => exact ⟨_, polynomial_rings_mem_lem_480 _, mvpoly_poly_eq_lem_938⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, polynomial_rings_mem_lem_136 hF₁ hF₂, polynomial_rings_eq_of_mvpoly_poly_lem_630 hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, h_mem_hyp_3206⟩ := h
      exact ⟨_, polynomial_rings_mem_lem_194 a hF, polynomial_rings_eq_of_mvpoly_poly_lem_748 a h_mem_hyp_3206⟩
  choose F h_step_hyp_11026 h_le_hyp_9538 using fun j => h_eq_hyp_6764 (q' j) (hq' j)
  refine ⟨F, h_step_hyp_11026, fun a ha => ?_⟩
  have h_sum_hyp_202 : IsMvpolyPolyMvpolyEqPred2 U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    sum_mem_of_mvpoly_poly_lem_68 Finset.univ fun j _ => polynomial_rings_eq_of_mvpoly_poly_lem_748 (a j) (h_le_hyp_9538 j)
  have h_mem_hyp_1406 : U.VanishesAt (fun z => ∑ j, a j * F j z) x (l * μ) :=
    polynomial_rings_prop_lem_1582 (fun z _ => by simp [Finset.sum_apply]) ha
  have h_sum_mem_hyp_24 : ∑ j, a j • q' j ∈ J :=
    (val_fld_6406 _).1 (polynomial_rings_prop_lem_1582 (fun z _ => sub_sub_cancel _ _) (polynomial_rings_eq_lem_2686 h_mem_hyp_1406 h_sum_hyp_202))
  refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_224 ι h_inj_hyp_116 h_step_hyp_47340 a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem h_sum_mem_hyp_24 (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem matrix_linear_eq_lem_10156 : IsPolynomialRingsEqPred1416 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have matrix_eq_zero_lem_168 := matrix_linear_prop_lem_450 hL hT hF hP hI U hU hsep hx hfin
  exact ⟨matrix_eq_zero_lem_168, polynomial_rings_prop_lem_1476 hL.deriv_sum_eq_of_analytic_lem hU hx matrix_eq_zero_lem_168⟩

end Arithmetic2.MilnorWood.Core
