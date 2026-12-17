module
public import Proofs.General.AuxLemmas213
import Proofs.Measure.MeasureIntermediateFieldMvpoly2
import Proofs.Measure.MeasureMvpolyRingHom3
import Proofs.Matrix.MatrixComplexContinuousLe2
import Proofs.Measure.MeasurableMeasureComplexEqZero

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter MeasureIntermediateFieldNs3

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}

private theorem aux_lem_27876 (hτ : AuxNs1421 τ) (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) :
    AuxNs1802 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (aux_lem_15788 g M τ hτ c).differentiableOn
  fld_2177 Q hQ :=
    aux_lem_11528 aux_lem_15788 aux_lem_19742 g M τ hτ L i Q hQ

private theorem complex_of_mvpoly_lem_4 (hτ : AuxNs1421 τ) (P : MvPolynomial (aux_sym_10374 g M) L) :
    AnalyticOnNhd ℂ (auxDef_7016 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : auxDef_7016 i τ (C a : MvPolynomial (aux_sym_10374 g M) L) = fun _ => i a :=
      funext fun z => mvpoly_eq_of_complex_lem_5 a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : auxDef_7016 i τ (p + q) = fun z => auxDef_7016 i τ p z + auxDef_7016 i τ q z :=
      funext fun z => eq_of_mvpoly_complex_lem_23 p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : auxDef_7016 i τ (p * X c) = fun z => auxDef_7016 i τ p z * aux_sym_3667 M τ z c := by
      funext z
      rw [eq_of_mvpoly_complex_lem_47]
      simp [auxDef_7016, mvpolyMatrixRingHomDef_3]
    rw [h]
    exact fun z hz => (hp z hz).mul (aux_lem_15788 g M τ hτ c z hz)

private theorem poly_eventually_eq_zero_of_aeval_lem {hM : 0 < M} (hS : AuxNs1802 i τ ρ)
    (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in measureComplexFilterDef g, Polynomial.eval (matrixRingHomComplexDef_15 i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have h_step_12338 : ∀ᶠ z in measureComplexFilterDef g, ∀ j ∈ Finset.range n,
      matrixRingHomComplexDef_15 i τ (p.coeff j • k ^ j) z = i (p.coeff j) * matrixRingHomComplexDef_15 i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [eventually_eq_lem_32 hS (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (p.coeff j)) (k ^ j),
      alg_hom_eventually_eq_lem_4 hS (p.coeff j), eventually_eq_lem_8 hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [h_step_12338, eventually_sum_eq_of_finset_lem_4 hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    alg_hom_eventually_eq_lem_4 hS (0 : L)] with z hz hsum aux_sym_6647
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, aux_sym_6647, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem aux_lem_19140 : auxDef_8399 := by
  intro g M hM hC τ hτ L _ _ i y hy h_step_45035 hζ F _ _ ρ hρ k hk
  have hS : AuxNs1802 i τ ρ := aux_lem_27876 hτ hρ
  have aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M from hρ]
    simp [mvpolyMatrixIdealDef_10, mvpolyMatrixIdealDef_7]
  refine hC τ hτ L i y hy hζ h_step_45035 F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    aux_sym_5181 k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, h_step_7964⟩ := aux_lem_5079 k
  have aux_sym_5102 := poly_eventually_eq_zero_of_aeval_lem hS k p hpk
  have aux_sym_2075 := eventually_ne_zero_of_mvpoly_lem hS hQ h_step_7964
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have h_step_21011 := complex_of_mvpoly_lem_4 (i := i) hτ P
  have h_step_1134 := complex_of_mvpoly_lem_4 (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, auxDef_7016 i τ P z = c * auxDef_7016 i τ Q z := by
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    have h_step_30039 : ∀ c ∈ S,
        volume {z | auxDef_7016 i τ P z - c * auxDef_7016 i τ Q z = 0} = 0 := fun c hc =>
      aux_lem_19742 g _ (fun z hz => (h_step_21011 z hz).sub (analyticAt_const.mul (h_step_1134 z hz)))
        (let ⟨z, hz⟩ := aux_sym_8036 c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | auxDef_7016 i τ P z - c * auxDef_7016 i τ Q z = 0}
    have aux_sym_3246 : ∀ᵐ z, z ∈ U := by
      filter_upwards [of_complex_eventually_lem_4 (aux_sym_5102.and aux_sym_2075)] with z hz
      obtain ⟨aux_sym_10234, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := matrixRingHomComplexDef_15 i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 aux_sym_10234)
      · change auxDef_7016 i τ P z - mvpolyMatrixRingHomDef_9 i τ ρ (k : F) z * auxDef_7016 i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 h_step_30039
    rw [ae_iff] at aux_sym_3246
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU aux_sym_3246)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [of_complex_eventually_lem_4 aux_sym_2075] with z hz
  obtain ⟨aux_sym_10234, hz2⟩ := hz
  change mvpolyMatrixRingHomDef_9 i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ aux_sym_10234]

end aux_sym_5167.aux_sym_6953
