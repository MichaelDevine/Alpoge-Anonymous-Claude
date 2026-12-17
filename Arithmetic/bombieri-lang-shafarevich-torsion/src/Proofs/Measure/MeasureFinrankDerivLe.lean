import Mathlib
import Proofs.Measure.MeasureDerivFilterMem
import Proofs.Measure.MeasurableMeasureMatrixLe

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_step_15108 μ ι : Type} [Fintype κ] [Fintype h_step_15108] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : AuxStruct76 X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem aux_sym_7835 [DecidableEq h_step_15108] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (h_step_15108 ⊕ μ → ℝ)) {g : (μ → ℝ) → h_step_15108 → ℝ}
    (hg : Continuous g) (S : Finset h_step_15108) {b : ℕ → ℕ} (aux_sym_9404 : Monotone b) (hC : aux_sym_8530 C M ξ) (hb : aux_sym_8569 C b)
    (h : aux_sym_6093 C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → h_step_15108 → ℝ} (hH : ∀ i, aux_sym_7951 C M fun x => H x i)
    (s : h_step_15108 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ auxDef_4963 C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      measure_card_le_of_finrank_lem hC.smooth (of_finrank_lem_11 hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, aux_sym_1112⟩ := h.aux_sym_4494
  have cH := aux_lem_22232 hC.smooth (aux_lem_10107 hH)
  have c1 := aux_lem_12790 cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((h_step_15108 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := ((aux_lem_6537 X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => of_norm_lem_26 (deriv_lem_10 aux_lem_6537 hC (aux_lem_10107 hH) e)
      (of_norm_lem_11 (aux_sym_1112 e) (M.le_add_right M))).1 hd'.symm
  have aux_sym_1384 : (C.aux_decl_367 J).U = aux_sym_8954 C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := deriv_eq_lem ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [aux_sym_4350, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => bijective_of_finrank_lem hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := aux_lem_15282 hC aux_sym_7167
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.aux_sym_8427
  have h_step_43143 := aux_lem_13544 hN.smooth p1
  have hL := aux_sym_1384 ▸ aux_sym_4925 hd hC.smooth.1 c1
  have h_step_47210 : ∀ i, aux_sym_7951 (C.aux_decl_367 J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (aux_lem_4540 J (hH i)).mono le
  have cl := h.cd.mono (show (C.aux_decl_367 J).U ⊆ C.U from fun _ h => h.1)
  have aux_sym_3836 : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    auxDef_4963 ((C.aux_decl_367 J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, aux_sym_7014, aux_sym_619⟩ => ⟨v, Z, aux_sym_7014, fun x hx => ⟨⟨⟨(aux_sym_619 x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (aux_sym_619 x hx).1.1.2⟩, (aux_sym_619 x hx).1.2⟩, (aux_sym_619 x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, aux_sym_7014, aux_sym_619⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, aux_sym_7014, fun x hx => ⟨⟨⟨aux_sym_1384.ge (aux_sym_619 x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (aux_sym_619 x hx).1.2⟩,
      (aux_sym_619 x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have h_step_15509 : IsOpen (G k) := hB.inter ((of_finrank_lem_12 hd (h_step_43143.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage aux_sym_3836)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ auxDef_4963 (C.aux_decl_367 J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((h_step_15509.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((of_finrank_lem_12 hd hL.1 (aux_lem_12790 (aux_lem_22232 hN.smooth (aux_lem_10107 h_step_47210)) cl)).preimage
          ((aux_sym_3836.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using aux_sym_2801 hL h_step_43143 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => aux_sym_9404 (by omega)) hN (aux_lem_927 hC.smooth aux_sym_7167 hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (aux_lem_4540 J (aux_sym_1112 e φ)).mono le⟩, fun j => (aux_lem_4540 J (h.aux_sym_5331 j)).mono le,
        fun x hx => h.aux_sym_2926 x hx.1⟩ (h2.trans le) (hM.trans le) h_step_47210 (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (aux_sym_9404 ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end aux_sym_3620.aux_sym_10360
