module

public import Proofs.Metric.RingHomZmodDist
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.MeasureMatrixNs51

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.aux_sym_5838.RingHomZmodNs

private theorem finset_eq_lem_16 {w : aux_sym_9833.AuxNs1686} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → AuxStruct302 w Γ)
    (X : aux_sym_1797 → Γ) : (aux_decl_1011 F).Y X = aux_sym_4518 Finset.univ fun i => (F i).Y X := by
  unfold aux_decl_1011 aux_sym_4518
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem mem_of_finset_lem_35 {X' : Type} [MetricSpace X'] [aux_sym_10020 X'] [AuxNs355 X'] {𝒦 : Set X'}
    (h : AuxNs938 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : aux_sym_4518 s u ∈ 𝒦 := by
  unfold aux_sym_4518
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem sum_eq_of_finset_lem_104 {X' : Type} [MetricSpace X'] [aux_sym_10020 X'] [AuxNs355 X'] {𝒦 : Set X'}
    (h : AuxNs938 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : aux_sym_6129 z (aux_sym_4518 s u) = ∑ i ∈ s, aux_sym_6129 z (u i) := by
  have e1 : aux_sym_4518 ({()} : Finset Unit) (fun _ => z) = z := by simp [aux_sym_4518]
  have := h.sum_eq_lem_423 (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem sqrt_card_le_of_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] (e : aux_sym_6449 Pl h_step_43816 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.aux_sym_4055 1 Q α)] (ha : e.AuxNs1035 1 Q) (hT : aux_sym_7357.auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.AuxNs3805 sc (e.aux_sym_4055 1 Q α) (st' α)) (h_step_42737 : ∀ π, w.AuxNs3805 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : aux_sym_1797 → Box (e.aux_sym_4055 1 Q)) (hX : AuxNs2909 X) :
    aux_sym_2804 ((aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y X) ≤
      Real.sqrt (∑ α, integralNnrealFinsetDef sc.n (st' α) (st' α)) + Fintype.card σ * aux_sym_7357.aux_decl_302 sc 1 := by
  classical
  have h_step_18364 := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  have h_step_40779 : ∀ π, AuxNs2909 fun o => zmodDef_76 e (Q := Q) 1 π (X o) :=
    fun π => aux_lem_24513 (aux_lem_18844 e ha π) X hX
  obtain ⟨U, aux_sym_6465⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toAuxStruct96.toAuxStruct302.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, h_step_30822⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302.Y (fun o => zmodDef_76 e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : h_step_43816 → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ h_step_43816 → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have h_step_1732 : ∀ α, (x α).aux_sym_181 = 0 ∧ aux_sym_34 (fun ω => X ω α) (x α) ∧
      aux_sym_2804 (x α) ^ 2 ≤ integralNnrealFinsetDef sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := h_step_18364.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, aux_sym_6465]
        refine ⟨(J' (e.up π)).toAuxStruct96.toAuxStruct302.mean _ hu, (J' (e.up π)).toAuxStruct96.toAuxStruct302.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).le_of_nnreal_lem_24 w hu)).2
      · have hu := h_step_40779 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, h_step_30822]
        refine ⟨(h_step_42737 π).toAuxStruct96.toAuxStruct302.mean _ hu, ?_, ?_⟩
        · refine aux_sym_34.mono ((h_step_42737 π).toAuxStruct96.toAuxStruct302.fix _ hu) ?_
          intro ω ω' h
          simp only [zmodDef_76, aux_sym_6449.auxDef_2378, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.aux_sym_4055 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((h_step_42737 π).le_of_nnreal_lem_24 w hu)).2
    · have hu := h_step_18364.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.mean _ hu,
        (J' (e (Sum.inr i))).toAuxStruct96.toAuxStruct302.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).le_of_nnreal_lem_24 w hu)).2
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 h_step_18364.2 (fun α => ⟨aux_lem_17726 (h_step_1732 α).1, (h_step_1732 α).2.1⟩)
  have aux_sym_1068 : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have h_step_14736 : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using aux_sym_1068 (Sum.inl (π, 0))
  have h_step_9496 : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using aux_sym_1068 (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using aux_sym_1068 (Sum.inr i)
  have hf : (aux_sym_7421 e ha (fun α => (J' α).toAuxStruct96.toAuxStruct302) (fun π => (h_step_42737 π).toAuxStruct96.toAuxStruct302)).Y X =
      aux_sym_4518 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ aux_sym_4518 Finset.univ I := by
    show (aux_decl_1011 _).Y X ⊞₂ (aux_decl_1011 _).Y X = _
    rw [finset_eq_lem_16, finset_eq_lem_16, aux_sym_6465, h_step_30822, hId]
    rfl
  have h_step_37967 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => h_step_11735.box _ (h_step_14736 π) _ (h_step_9496 π)
  have hfm : aux_sym_4518 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ aux_sym_4518 Finset.univ I ∈ 𝒦 :=
    h_step_11735.box _ (mem_of_finset_lem_35 h_step_11735 _ h_step_37967) _ (mem_of_finset_lem_35 h_step_11735 _ hIm)
  have hfx : aux_sym_4518 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ aux_sym_4518 Finset.univ I = aux_sym_4518 Finset.univ x := by
    have h1 := h_step_11735.eq_of_finset_sum_lem_3 (s := ({()} : Finset Unit))
      (u := fun _ => aux_sym_4518 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ aux_sym_4518 Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [aux_sym_4518] using h1
    intro z hz
    rw [Finset.sum_singleton, h_step_11735.add _ (mem_of_finset_lem_35 h_step_11735 _ h_step_37967) _ (mem_of_finset_lem_35 h_step_11735 _ hIm) z hz,
      sum_eq_of_finset_lem_104 h_step_11735 _ hz h_step_37967, sum_eq_of_finset_lem_104 h_step_11735 _ hz hIm,
      ← e.sum_comp (fun α => aux_sym_6129 z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => h_step_11735.add _ (h_step_14736 π) _ (h_step_9496 π) z hz
  have hreg := aux_sym_2044 h_step_18364.2 (x := x) (y := x) (fun α => ⟨(h_step_1732 α).1, (h_step_1732 α).2.1⟩)
    (fun α => ⟨(h_step_1732 α).1, (h_step_1732 α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, integralNnrealFinsetDef sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, h_step_14050⟩ := hT
  have h_step_40367 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
  have hsq : aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (h_step_1732 α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_41509 : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have h_step_7756 : aux_sym_7357.aux_decl_302 sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ aux_sym_7357.aux_decl_302 sc 1 ^ 2 := by
    rw [h_step_7756]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add aux_sym_4786, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right h_step_14050 aux_sym_4786.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add aux_sym_4786]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := Real.rpow_nonneg aux_sym_4786.le _
  have hsG := Real.sq_sqrt h_step_41509
  have h_step_34641 := Real.sqrt_nonneg G
  have h_step_34892 : aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2 ≤ (√G + c * aux_sym_7357.aux_decl_302 sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * aux_sym_7357.aux_decl_302 sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have aux_sym_10106 : c * aux_sym_7357.aux_decl_302 sc 1 ^ 2 ≤ c ^ 2 * aux_sym_7357.aux_decl_302 sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg h_step_34641 (mul_nonneg hc0 h_step_45179)]
  calc aux_sym_2804 (aux_sym_4518 Finset.univ x) = √(aux_sym_2804 (aux_sym_4518 Finset.univ x) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √((√G + c * aux_sym_7357.aux_decl_302 sc 1) ^ 2) := Real.sqrt_le_sqrt h_step_34892
    _ = √G + c * aux_sym_7357.aux_decl_302 sc 1 := Real.sqrt_sq (by positivity)

end aux_sym_10207.aux_sym_5838.MeasureMatrixNs51
