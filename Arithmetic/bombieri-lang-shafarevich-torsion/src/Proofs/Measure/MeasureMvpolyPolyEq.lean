module
public import Proofs.Measure.MeasureMvpolyPoly7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory

private theorem aeval_eval_eq_of_mvpoly_lem_47 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem of_mvpoly_ideal_lem_48 {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : mvpolyPolyIdealDef_22 P coord) (s : Fin d → ℂ) :
    (mvpolyIdealComplexDef_35 P coord s).Finite := by
  classical
  choose E h_step_7437 hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, auxDef_8561] at h0
  exact (Polynomial.mem_roots ((h_step_7437 i).map _).ne_zero).2 h0

private theorem complex_eval_exists_lem {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have h_step_30039 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v aux_sym_6589
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 aux_sym_6589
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
  have aux_sym_3246 : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [h_step_30039 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := aux_sym_3246.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun aux_sym_8036 => hb (x, y) ⟨hx, hy⟩ aux_sym_8036 ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem measure_complex_lem_4 (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem aux_lem_24319 : auxDef_519 := by
  intro h_step_35923 hA hB hC hD hE hF hG ι _ P hP h p hp h_step_10293 E _ _ _ Φ V w₀ hV hw₀ hΦ hinj h_step_49419 h_step_4861
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [h_step_49419]; exact hcov
  have h_step_150 : h ∉ P := fun hm => h_step_10293 ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, h_step_48657, h_step_1512⟩ := h_step_35923 ι P hP h h_step_150
  have hrank := hC ι P h d h_step_48657 hP h_step_1512 E Φ V w₀ hV hw₀ hΦ hinj h_step_4861 hcov'
  have hdisc : aeval h_step_48657.coord h_step_48657.aux_sym_8326 ∉ P := h_step_1512.2.2.2.1 _ h_step_1512.2.2.1
  have hg : h * aeval h_step_48657.coord h_step_48657.aux_sym_8326 ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim h_step_150 hdisc
  have := measure_complex_lem_4 ι d
  obtain ⟨a, aux_sym_4153, aux_sym_2090, aux_sym_8664, ha4⟩ := ((hD ι P h d h_step_48657 hP h_step_1512).and
    ((hE ι P h d h_step_48657 hP h_step_1512 _ p hg).and ((hF ι P h d h_step_48657 hP h_step_1512 p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj h_step_4861 hcov' hrank)))).exists
  rw [h_step_49419] at ha4
  have h_step_52168 : ∀ x ∈ mvpolyIdealComplexDef_35 P (mvpolyComplexSumDef a) (fun j => eval p (mvpolyComplexSumDef a j)),
      mvpolyIdealComplexDef_14 P (mvpolyComplexSumDef a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, h_step_10293⟩
    · have hgx : eval x (h * aeval h_step_48657.coord h_step_48657.aux_sym_8326) ≠ 0 := fun h0 => hxp (aux_sym_2090 x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨aux_sym_8664 x hx hxp ?_, hx1⟩
      rwa [aeval_eval_eq_of_mvpoly_lem_47] at hx2
  obtain ⟨b, hb⟩ := complex_eval_exists_lem (of_mvpoly_ideal_lem_48 aux_sym_4153
    (fun j => eval p (mvpolyComplexSumDef a j)))
  obtain ⟨𝒢, -, -, h𝒢, h_step_11481⟩ := hA ι P hP h d (mvpolyComplexSumDef a) _ p aux_sym_4153 hp
    (fun x hx => (h_step_52168 x hx).2) hb (hB ι P d (mvpolyComplexSumDef a) p aux_sym_4153 hp fun x hx => (h_step_52168 x hx).1)
  exact ⟨d, 𝒢, h𝒢, h_step_11481⟩

end aux_sym_5167.aux_sym_6953
