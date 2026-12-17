module
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.NumberField.NumberFieldPolyMatrix35
public import Proofs.Galois.GaloisNumberFieldMatrixEq25
public import Proofs.Measure.MeasureIntegralGaloisEq9
public import Proofs.Measure.MeasureGaloisNumberFieldEq165
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Matrix.MatrixEnnrealEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

namespace AuxStruct6
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_eq_lem_13252 (p : aux_sym_360 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.ringHomDef_154 p.1.ι S :=
  h.aux_sym_5909 p S

theorem aux_eq_lem_3280 (p : aux_sym_360 L) (y : h.W.M.F) (a : ℝ) : (h.auxDef_6224 p y).step a = (h.res p).red (y.step a) := by
  simp only [AuxStruct6.auxDef_6224, aux_sym_5890.auxDef_6224, aux_sym_6440.aux_sym_824]

theorem le_of_ring_hom_lem_5 {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* aux_sym_7243 P)
    (A : J → h.W.M.Sub Unit) : h.ringHomDef_154 ι (aux_sym_10033.aux_sym_3244 A) ≤ aux_sym_10033.aux_sym_3244 fun j => h.ringHomDef_154 ι (A j) := by
  unfold aux_sym_10033.aux_sym_3244
  refine le_iInf fun j => (h.aux_le_lem_2902 ι (iInf_le _ j)).trans ?_
  have h4 := h.le_of_matrix_lem_54 ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem aux_eq_lem_5755 {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) {E₁ E₂ : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k}
    (h₁ : E.AuxNs3959 p E₁) (h₂ : E.AuxNs3959 p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', h_step_5115, ap', z', R', it'⟩
  obtain ⟨hg1, aux_sym_10234, hR1⟩ := h₁
  obtain ⟨hg2, hz2, h_step_2433⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (aux_sym_10234 v).trans (hz2 v).symm
  have aux_sym_7858 : R = R' := hR1.trans h_step_2433.symm
  subst e1 e2 aux_sym_7858
  rfl

theorem finset_sum_eq_lem_95 (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def finsetSumDef_103 {k : ℕ} {K : Type} [Field K] {M' : aux_sym_3844.{0} K} (E : h.AuxNs4061 k) (E' : aux_sym_10033.AuxStruct29 M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.aux_sym_5734), (aux_sym_3844.aux_sym_6360 (E'.aux_decl_973 e) - aux_sym_3844.aux_sym_6360 (E.aux_decl_973 e))

variable {k : ℕ} (E : h.AuxNs4061 k) (p : aux_sym_360 L) (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k)

theorem aux_le_lem_9334 (hE : E.AuxNs3959 p E') (e : ℕ) : (h.res p).red (E.aux_decl_973 e) ≤ E'.aux_decl_973 e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.aux_decl_973 e = (AuxNs6798.lam E.z E.R).aux_sym_254 ((matrixDef_292 E.aux_sym_9587 E.R e).map (algebraMap (𝓞 L) L)) :=
    eq_of_matrix_det_lem_82 (algebraMap (𝓞 L) L) E.toAuxStruct29 E.aux_sym_9587 E.cast E.one e
  have h2 : E'.aux_decl_973 e = (AuxNs6798.lam E'.z E'.R).aux_sym_254 ((matrixDef_292 E.aux_sym_9587 E'.R e).map p.1.ι) :=
    eq_of_matrix_det_lem_82 p.1.ι E' E.aux_sym_9587 hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.aux_eq_lem_13252]
  have h3 := h.le_of_matrix_lem_54 p.1.ι (matrixDef_292 E.aux_sym_9587 E.R e) (⊤ : h.W.M.Sub (Fin e)) (AuxNs6798.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (AuxStruct26.Sub.aux_lem_427 _ ?_))
  refine (h.le_of_ring_hom_lem_5 p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold AuxNs6798.lam
  congr 1
  funext i
  rw [← h.aux_eq_lem_13252, ← h.aux_eq_lem_3280, hz]

theorem aux_le_lem_7188 (hE : E.AuxNs3959 p E') : 0 ≤ h.finsetSumDef_103 E E' := by
  unfold finsetSumDef_103
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := aux_sym_3844.aux_le_lem_1915 (h.aux_le_lem_9334 E p E' hE e)
  rwa [(h.res p).aux_sym_9838] at h1

theorem aux_eq_lem_2045 (hE : E.AuxNs3959 p E') (q : L × L) (q' : aux_sym_7243 p.1.P × aux_sym_7243 p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    aux_sym_2804 ((E'.h (h.A.res p.1.P).mass).aux_sym_347 q') ^ 2 = aux_sym_2804 ((E.h h.W.mass).aux_sym_347 q) ^ 2 + 2 * h.finsetSumDef_103 E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h_step_10213 : E'.aux_sym_5734 = E.aux_sym_5734 := by unfold aux_sym_10033.AuxStruct29.aux_sym_5734; rw [hR]
  have s1 := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 E' hq'
  have s2 := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 E.toAuxStruct29 hq
  have hm : ∀ v, (E'.z v).aux_sym_181 = (E.z v).aux_sym_181 := fun v => by rw [hz v]; exact (h.aux_eq_lem_3563 p _).1
  have m1 : (h.A.res p.1.P).M.aux_sym_127 = 1 := (h.A.res p.1.P).mass
  have aux_sym_1112 : h.W.M.aux_sym_127 = 1 := h.W.mass
  simp only [hm, h_step_10213, m1] at s1
  rw [aux_sym_1112] at s2
  rw [finsetSumDef_103, finset_sum_eq_lem_95, Finset.sum_sub_distrib, s1, s2]
  simp only [aux_sym_10033.AuxStruct29.h]
  ring

theorem aux_exists_lem_201 : ∃ c : ℝ, ∀ aux_sym_9065 ≥ c, h.distLogFinsetDef aux_sym_9065 := by
  classical
  obtain ⟨c, hc⟩ := MeasureGaloisNs129.sum_le_lem_220 h
  refine ⟨max c 0, fun aux_sym_9065 aux_sym_10160 k E => ?_⟩
  let ex : aux_sym_360 L → ℝ := fun p =>
    if hx : ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E' then h.finsetSumDef_103 E hx.choose else 0
  have hex : ∀ p (E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k), E.AuxNs3959 p E' → ex p = h.finsetSumDef_103 E E' := by
    intro p E' hE
    have hx : ∃ E'' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.aux_eq_lem_5755 E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.aux_le_lem_7188 E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.logCardDef_9 p =
        ∑ p ∈ s.filter (fun p => ∃ E' : aux_sym_10033.AuxStruct29 (h.A.res p.1.P).M k, E.AuxNs3959 p E'), ex p * h.logCardDef_9 p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have aux_sym_5417 : 0 ≤ Real.log (2 * E.H * E.aux_sym_5734) := by
        rcases Nat.eq_zero_or_pos E.aux_sym_5734 with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.aux_sym_5734 := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ aux_sym_9065 := le_trans (le_max_left _ _) aux_sym_10160
      have key : c * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) ≤ aux_sym_9065 * (E.aux_sym_5734 : ℝ) ^ 2 * Real.log (2 * E.H * E.aux_sym_5734) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) aux_sym_5417
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.aux_eq_lem_2045 E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact MeasureIntegralNs32.dist_finset_le_lem_6 h E p E' hE q hq

end AuxStruct6

end aux_sym_9833.Field
