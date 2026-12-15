module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory

private theorem convex_measure_eq_of_mvpoly_poly_lem_8 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem polynomial_rings_finite_of_mvpoly_poly_lem_6 {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : IsMvpolyPolyMvpolyExistsPred16 P coord) (s : Fin d → ℂ) :
    (mvpolyPolyDef_728 P coord s).Finite := by
  classical
  choose E h_le_hyp_2016 hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, mvpolyPolyMvpolyDef_266] at h0
  exact (Polynomial.mem_roots ((h_le_hyp_2016 i).map _).ne_zero).2 h0

private theorem sum_eq_lem_1964 {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have h_step_hyp_34084 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v core_arithmetic_eq_lem_15176
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 core_arithmetic_eq_lem_15176
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have core_arithmetic_eq_lem_7230 : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [h_step_hyp_34084 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_7230.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun coeff_ne_zero_of_val_lem => hb (x, y) ⟨hx, hy⟩ coeff_ne_zero_of_val_lem ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem polynomial_rings_prop_lem_1534 (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem polynomial_rings_exists_lem_604 : IsPolynomialRingsEqPred30 := by
  intro h_step_hyp_40656 hA hB hC hD hE hF hG ι _ P hP h p hp h_step_hyp_11700 E _ _ _ Φ V w₀ hV hw₀ hΦ hinj h_mvpoly_poly_hyp_144 h_step_hyp_5536
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [h_mvpoly_poly_hyp_144]; exact hcov
  have h_mem_hyp_10 : h ∉ P := fun hm => h_step_hyp_11700 ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, h_step_hyp_54960, h_step_hyp_1746⟩ := h_step_hyp_40656 ι P hP h h_mem_hyp_10
  have hrank := hC ι P h d h_step_hyp_54960 hP h_step_hyp_1746 E Φ V w₀ hV hw₀ hΦ hinj h_step_hyp_5536 hcov'
  have hdisc : aeval h_step_hyp_54960.coord h_step_hyp_54960.matrix_linear_eq_lem_10600 ∉ P := h_step_hyp_1746.2.2.2.1 _ h_step_hyp_1746.2.2.1
  have hg : h * aeval h_step_hyp_54960.coord h_step_hyp_54960.matrix_linear_eq_lem_10600 ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim h_mem_hyp_10 hdisc
  have := polynomial_rings_prop_lem_1534 ι d
  obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864, ha4⟩ := ((hD ι P h d h_step_hyp_54960 hP h_step_hyp_1746).and
    ((hE ι P h d h_step_hyp_54960 hP h_step_hyp_1746 _ p hg).and ((hF ι P h d h_step_hyp_54960 hP h_step_hyp_1746 p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj h_step_hyp_5536 hcov' hrank)))).exists
  rw [h_mvpoly_poly_hyp_144] at ha4
  have h_step_hyp_58940 : ∀ x ∈ mvpolyPolyDef_728 P (mvpolyPolyIdealDef_82 a) (fun j => eval p (mvpolyPolyIdealDef_82 a j)),
      IsMvpolyPolyPropPred56 P (mvpolyPolyIdealDef_82 a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, h_step_hyp_11700⟩
    · have hgx : eval x (h * aeval h_step_hyp_54960.coord h_step_hyp_54960.matrix_linear_eq_lem_10600) ≠ 0 := fun h0 => hxp (matrix_linear_eq_lem_2406 x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨polynomial_rings_eq_lem_5864 x hx hxp ?_, hx1⟩
      rwa [convex_measure_eq_of_mvpoly_poly_lem_8] at hx2
  obtain ⟨b, hb⟩ := sum_eq_lem_1964 (polynomial_rings_finite_of_mvpoly_poly_lem_6 polynomial_rings_lt_lem_106
    (fun j => eval p (mvpolyPolyIdealDef_82 a j)))
  obtain ⟨𝒢, -, -, h𝒢, h_step_hyp_13018⟩ := hA ι P hP h d (mvpolyPolyIdealDef_82 a) _ p polynomial_rings_lt_lem_106 hp
    (fun x hx => (h_step_hyp_58940 x hx).2) hb (hB ι P d (mvpolyPolyIdealDef_82 a) p polynomial_rings_lt_lem_106 hp fun x hx => (h_step_hyp_58940 x hx).1)
  exact ⟨d, 𝒢, h𝒢, h_step_hyp_13018⟩

end Arithmetic2.AbelianHeights
