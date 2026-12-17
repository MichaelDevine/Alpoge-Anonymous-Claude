module
public import Proofs.General.AuxModule49
import Proofs.Measure.MeasureIntegrableIntegral101

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs3247
namespace aux_sym_223
variable (T : aux_sym_223) {ι κ : Type} [Fintype ι] [Fintype κ]

def aux_sym_6907 (S : T.toAuxStruct26.Sub ι) (n : T.toAuxStruct26.Sub Unit) : ℝ :=
  limUnder atTop fun φ : ℝ => T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S

def aux_sym_388 (n : T.toAuxStruct26.Sub Unit) (φ : ℝ) : Prop := T.aux_sym_9569 φ T.o ≤ n ∧ n ≤ T.aux_sym_9569 (-φ) T.o

variable {T} {S S' : T.toAuxStruct26.Sub ι} {n n' : T.toAuxStruct26.Sub Unit}

theorem aux_mono_lem_102 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) :
    Monotone fun φ : ℝ => T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S := fun _ _ h =>
  aux_le_lem_8677 (inf_le_inf_left _ (aux_sym_9837 (neg_le_neg h) hS.1)) (aux_ne_lem_240 hS hn _)
    (aux_ne_lem_138 hS inf_le_right)

theorem tendsto_nhds_lem_52 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S) atTop (𝓝 (T.aux_sym_6907 S n)) := by
  have mono := aux_mono_lem_102 hS hn
  have h := tendsto_atTop_ciSup mono ⟨_, Set.forall_mem_range.2 fun φ =>
    (mono (le_max_left φ 0)).trans (aux_le_lem_982 hS hn (le_max_right φ 0))⟩
  rwa [aux_sym_6907, h.limUnder_eq]

private theorem tendsto_nhds_lem_278 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) :
    Tendsto (fun φ : ℝ => φ * T.aux_sym_332 S - (T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι)).toReal) atTop
      (𝓝 (T.aux_sym_6907 S n)) :=
  (tendsto_nhds_lem_52 hS hn).congr fun φ => aux_lem_4022 hS hn φ

theorem aux_mem_lem_1117 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    n.pow ι ⊔ T.aux_sym_9569 (-φ) S ∈ T.L ι ∧ T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S =
      T.toAuxStruct262.aux_sym_10069 (n.pow ι) - T.toAuxStruct262.aux_sym_10069 (n.pow ι ⊔ T.aux_sym_9569 (-φ) S) + φ * T.aux_sym_332 S := by
  have hN := aux_mem_lem_358 (ι := ι) hn
  have mem : n.pow ι ⊔ T.aux_sym_9569 (-φ) S ∈ T.L ι :=
    (aux_iff_lem_990 ((T.C ι).sup_mem (T.fld_1412 ι hN) (T.aux_sym_7336 _ S hS.1))).2
      (ne_top_of_le_ne_top (T.fin _ hN).2 (T.toAuxStruct318.aux_le_lem_9646 _ le_sup_left))
  have e := aux_eq_lem_10697 mem hN
  rw [aux_eq_lem_499 le_sup_left, T.toAuxStruct318.aux_eq_lem_3497] at e
  exact ⟨mem, by rw [aux_lem_4022 hS hn]; linarith⟩

theorem aux_eq_lem_8850 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : n ≤ T.aux_sym_9569 (-φ) T.o) :
    T.aux_sym_6907 S n = T.aux_sym_204 (n.pow ι ⊓ T.aux_sym_9569 (-φ) S) S :=
  tendsto_nhds_unique (tendsto_nhds_lem_52 hS hn) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop φ).mono fun _ hψ => (congrArg (T.aux_sym_204 · S) (aux_eq_lem_11924 hS h hψ)).symm))

theorem aux_le_lem_7345 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) {φ : ℝ} {X : T.toAuxStruct26.Sub ι}
    (h₁ : X ≤ n.pow ι) (h₂ : X ≤ T.aux_sym_9569 (-φ) S) (hX : T.rel S X ≠ ∞) : T.aux_sym_204 X S ≤ T.aux_sym_6907 S n :=
  (aux_le_lem_8677 (le_inf h₁ h₂) hX (aux_ne_lem_138 hS inf_le_right)).trans
    ((aux_mono_lem_102 hS hn).ge_of_tendsto (tendsto_nhds_lem_52 hS hn) φ)

theorem aux_eq_zero_lem_824 (hS : T.AuxNs94 S) : T.aux_sym_6907 S T.o = 0 := by
  rw [aux_eq_lem_8850 hS aux_mem_lem_1934 (φ := 0) (le_of_eq (by rw [neg_zero, aux_eq_lem_845 (T.fld_1412 _ aux_mem_lem_1934)])),
    neg_zero, aux_eq_lem_845 hS.1, inf_eq_right.2 hS.2.1, aux_eq_zero_lem_307]

theorem aux_eq_zero_lem_1671 (hn : n ∈ T.L Unit) : T.aux_sym_6907 (⊥ : T.toAuxStruct26.Sub ι) n = 0 :=
  tendsto_nhds_unique (tendsto_nhds_lem_52 aux_lem_25738.1 hn)
    (tendsto_const_nhds.congr fun φ => by rw [aux_eq_lem_13946, inf_bot_eq, aux_eq_zero_lem_307])

theorem card_eq_lem_13 (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 (T.o.pow ι) n = Fintype.card ι * T.toAuxStruct262.aux_sym_10069 n := by
  have hN := aux_mem_lem_358 (ι := ι) hn
  have hO := aux_lem_29874 (T := T) (ι := ι)
  have e : T.toAuxStruct262.aux_sym_10069 (n.pow ι) = Fintype.card ι * T.toAuxStruct262.aux_sym_10069 n := by
    simp only [AuxStruct262.aux_sym_10069, T.toAuxStruct318.card_eq_lem_202, aux_eq_lem_16223, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    ring
  have t := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ hN)
    (fun _ => zero_le) fun _ => le_self_add
  have t0 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t).const_sub
    (T.toAuxStruct262.aux_sym_10069 (n.pow ι))
  rw [ENNReal.toReal_zero, sub_zero, e] at t0
  refine tendsto_nhds_unique (tendsto_nhds_lem_52 hO.1 hn) (t0.congr fun φ => ?_)
  obtain ⟨mem, h⟩ := aux_mem_lem_1117 hO.1 hn φ
  have e2 := aux_eq_lem_10697 mem (aux_mem_lem_1060 (-φ) (T.aux_sym_2712 ι))
  rw [aux_eq_lem_499 le_sup_right, T.toAuxStruct318.aux_eq_lem_15046, card_eq_lem_172 _ (T.aux_sym_2712 ι), AuxStruct262.aux_eq_zero_lem_1065] at e2
  rw [h, hO.2, Function.comp_apply]
  linarith

theorem aux_eq_lem_15594 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (ϑ : ℝ) :
    T.aux_sym_6907 S (T.aux_sym_9569 (-ϑ) n) = T.aux_sym_6907 S n + ϑ * T.aux_sym_332 S := by
  refine tendsto_nhds_unique (tendsto_nhds_lem_278 hS (aux_mem_lem_1060 _ hn)) ((((tendsto_nhds_lem_278 hS hn).comp
    (tendsto_atTop_add_const_right _ (-ϑ) tendsto_id)).add_const (ϑ * T.aux_sym_332 S)).congr fun φ => ?_)
  rw [Function.comp_apply, id, ← aux_lem_31648 _ (T.fld_1412 _ hn), show -φ = -ϑ + -(φ + -ϑ) by ring,
    aux_lem_19528 _ _ hS.1, aux_eq_lem_9031 _ (T.aux_sym_7336 _ _ hS.1) (aux_lem_26 (T.fld_1412 _ hn))]
  ring

theorem aux_eq_lem_6471 {S' : T.toAuxStruct26.Sub κ} (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 (S.aux_sym_6126 S') n = T.aux_sym_6907 S n + T.aux_sym_6907 S' n :=
  tendsto_nhds_unique (tendsto_nhds_lem_278 (hS.aux_sym_6126 hS').1 hn)
    (((tendsto_nhds_lem_278 hS hn).add (tendsto_nhds_lem_278 hS' hn)).congr fun φ => by
      rw [(hS.aux_sym_6126 hS').2, aux_eq_lem_5407 _ hS.1 hS'.1, AuxStruct26.Sub.aux_eq_lem_568, T.toAuxStruct318.aux_eq_lem_368,
        ENNReal.toReal_add (aux_ne_lem_242 hS hn _) (aux_ne_lem_242 hS' hn _)]
      ring)

theorem card_le_lem_303 (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) (hn' : n' ∈ T.L Unit) :
    T.aux_sym_6907 S n - T.aux_sym_6907 S n' ≤ Fintype.card ι * (T.rel n n').toReal := by
  refine le_of_tendsto' ((tendsto_nhds_lem_278 hS hn).sub (tendsto_nhds_lem_278 hS hn')) fun φ => ?_
  have ha := aux_ne_lem_242 hS hn (-φ)
  have hb := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card ι))
    (AuxNs3247.aux_ne_lem_71 (T.fld_1412 _ hn) hn')
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩)
    (T.toAuxStruct318.card_eq_lem_202 ι n n' ▸ T.toAuxStruct318.aux_le_lem_7259 (T.aux_sym_9569 (-φ) S) (n.pow ι) (n'.pow ι))
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  linarith

theorem aux_le_lem_4877 (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.aux_sym_388 n φ) : |T.aux_sym_6907 S' n - T.aux_sym_6907 S n| ≤ φ * (T.aux_sym_332 S' - T.aux_sym_332 S) := by
  have hφ := aux_le_lem_5341 (hb.1.trans hb.2)
  have hr := aux_le_lem_3545 hS' h
  have ha := aux_ne_lem_242 hS hn (-φ)
  rw [aux_eq_lem_8850 hS hn hb.2, aux_eq_lem_8850 hS' hn hb.2, aux_lem_4022 hS hn, aux_lem_4022 hS' hn]
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ha⟩)
    (ennreal_le_lem_28 hS hS' h hφ hb.1)
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ha,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg two_pos.le hφ) (sub_nonneg.2 hr))] at up
  have lo := ENNReal.toReal_mono (aux_ne_lem_242 hS' hn _)
    (T.toAuxStruct318.aux_le_lem_5168 ((aux_sym_4375 (-φ) hS.1 hS'.1).2 h) (n.pow ι))
  rw [abs_le]
  constructor <;> linarith

theorem aux_le_lem_8383 {S'' : T.toAuxStruct26.Sub ι} (hS : T.AuxNs94 S) (hS' : T.AuxNs94 S') (hS'' : T.AuxNs94 S'')
    (h : S ⊔ S' ≤ S'') (hfin : T.rel S'' (S ⊔ S') ≠ ∞) (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 S n + T.aux_sym_6907 S' n - (T.rel S'' (S ⊔ S')).toReal ≤ T.aux_sym_6907 S'' n + T.aux_sym_6907 (S ⊓ S') n := by
  refine le_of_tendsto_of_tendsto (((tendsto_nhds_lem_278 hS hn).add (tendsto_nhds_lem_278 hS' hn)).sub_const _)
    ((tendsto_nhds_lem_278 hS'' hn).add (tendsto_nhds_lem_278 (hS.aux_decl_208 hS') hn))
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have sub := T.toAuxStruct318.aux_le_lem_420 (T.aux_sym_9569 (-φ) S) (T.aux_sym_9569 (-φ) S') (n.pow ι)
  rw [← aux_eq_lem_4766 _ hS.1 hS'.1, ← aux_eq_lem_5686 _ hS.1 hS'.1] at sub
  have aux_sym_9805 := T.toAuxStruct318.aux_le_lem_7259 (T.aux_sym_9569 (-φ) S'') (T.aux_sym_9569 (-φ) (S ⊔ S')) (n.pow ι)
  rw [aux_eq_lem_9031 _ hS''.1 ((T.C ι).sup_mem hS.1 hS'.1)] at aux_sym_9805
  have ha := aux_ne_lem_242 hS hn (-φ)
  have hb := aux_ne_lem_242 hS' hn (-φ)
  have key := calc T.rel (T.aux_sym_9569 (-φ) S'') (n.pow ι) + T.rel (T.aux_sym_9569 (-φ) (S ⊓ S')) (n.pow ι)
      _ ≤ T.rel S'' (S ⊔ S') + T.rel (T.aux_sym_9569 (-φ) (S ⊔ S')) (n.pow ι) +
          T.rel (T.aux_sym_9569 (-φ) (S ⊓ S')) (n.pow ι) :=
        add_le_add aux_sym_9805 le_rfl
      _ ≤ T.rel S'' (S ⊔ S') +
          (T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι) + T.rel (T.aux_sym_9569 (-φ) S') (n.pow ι)) := by
        rw [add_assoc]
        exact add_le_add le_rfl sub
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.add_ne_top.2 ⟨ha, hb⟩⟩) key
  rw [ENNReal.toReal_add hfin (ENNReal.add_ne_top.2 ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
    ENNReal.toReal_add (aux_ne_lem_242 hS'' hn _) (aux_ne_lem_242 (hS.aux_decl_208 hS') hn _)] at this
  beta_reduce
  nlinarith [aux_le_lem_8422 hS hS' hS'' h]

theorem le_of_matrix_lem_123 (t : Matrix κ ι ℤ) {S' : T.toAuxStruct26.Sub κ} (hS : T.AuxNs94 S)
    (hK : T.AuxNs94 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥))
    (hS' : T.AuxNs94 S') (h : S.map t ≤ S') (hfin : T.rel S' (S.map t) ≠ ∞) (hn : n ∈ T.L Unit) :
    T.aux_sym_6907 S n ≤ T.aux_sym_6907 (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥) n + T.aux_sym_6907 S' n + (T.rel S' (S.map t)).toReal := by
  refine le_of_tendsto_of_tendsto (tendsto_nhds_lem_278 hS hn)
    (((tendsto_nhds_lem_278 hK hn).add (tendsto_nhds_lem_278 hS' hn)).add_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have h_step_21748 := T.toAuxStruct318.le_of_matrix_lem_55 t (T.aux_sym_9569 (-φ) S) (AuxStruct26.Sub.le_of_matrix_lem_94 t n)
  rw [← aux_sym_10593 _ t hS.1, ← aux_eq_lem_13946 (-φ), ← eq_of_matrix_lem_327 _ t hS.1 (T.bot_mem' κ)] at h_step_21748
  have aux_sym_9805 := T.toAuxStruct318.aux_le_lem_7259 (T.aux_sym_9569 (-φ) S') (T.aux_sym_9569 (-φ) (S.map t)) (n.pow κ)
  rw [aux_eq_lem_9031 _ hS'.1 (T.matrix_fld_28 t S hS.1)] at aux_sym_9805
  have ha := aux_ne_lem_242 hS' hn (-φ)
  have hb := aux_ne_lem_242 hK hn (-φ)
  have key := calc T.rel (T.aux_sym_9569 (-φ) S') (n.pow κ) + T.rel (T.aux_sym_9569 (-φ) (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥)) (n.pow ι)
      _ ≤ T.rel S' (S.map t) + T.rel (T.aux_sym_9569 (-φ) (S.map t)) (n.pow κ) +
          T.rel (T.aux_sym_9569 (-φ) (S ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥)) (n.pow ι) := add_le_add aux_sym_9805 le_rfl
      _ ≤ T.rel S' (S.map t) + T.rel (T.aux_sym_9569 (-φ) S) (n.pow ι) := by
        rw [add_assoc]
        exact add_le_add le_rfl h_step_21748
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, aux_ne_lem_242 hS hn _⟩) key
  rw [ENNReal.toReal_add hfin (aux_ne_lem_242 hS hn _), ENNReal.toReal_add ha hb] at this
  beta_reduce
  nlinarith [le_of_matrix_lem_33 t hS hK hS' h]

theorem eq_of_matrix_lem_79 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (hS : T.AuxNs94 S) (hn : n ∈ T.L Unit) : T.aux_sym_6907 (S.map t) n = T.aux_sym_6907 S n := by
  unfold aux_sym_6907
  congr 1
  funext φ
  rw [aux_sym_10593 _ t hS.1, inf_comm, ← AuxStruct26.Sub.eq_of_matrix_lem_378, AuxStruct26.Sub.eq_of_matrix_lem_463 h, aux_sym_223.aux_sym_204,
    aux_sym_223.aux_sym_204, T.toAuxStruct318.of_matrix_lem_44 h, T.toAuxStruct318.of_matrix_lem_44 h, inf_comm (T.aux_sym_9569 (-φ) S)]

theorem aux_lem_30862 (x : T.toAuxStruct262.X) : ∃ tr : ℕ → T.toAuxStruct262.X,
    (∀ φ : ℕ, (tr φ).pt.1 = x.pt.1 ⊓ T.aux_sym_9569 (-(φ : ℝ)) T.o ⊔ T.aux_sym_9569 φ T.o) ∧ Tendsto tr atTop (𝓝 x) ∧
    Tendsto (fun φ => T.rel (tr φ).pt.1 x.pt.1 + T.rel x.pt.1 (tr φ).pt.1) atTop (𝓝 0) :=
  ⟨AuxNs3247.trunc x, AuxNs3247.aux_eq_lem_2157 x, AuxNs3247.tendsto_nhds_lem_198 x, AuxNs3247.tendsto_nhds_lem_229 x⟩

theorem aux_lem_593 (hn : n ∈ T.L Unit) {φ : ℝ} (hb : T.aux_sym_388 n φ) :
    ∃ x : T.toAuxStruct262.X, x.pt.1 = n :=
  ⟨AuxNs3247.aux_sym_296 hn hb.1 hb.2, rfl⟩

theorem dist_le_lem_31 (x x' : T.toAuxStruct262.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' :=
  AuxNs3247.dist_le_lem_31 x x'

theorem dist_le_lem_62 (x x' : T.toAuxStruct262.X) {φ : ℝ} (h : T.aux_sym_388 x.pt.1 φ)
    (h' : T.aux_sym_388 x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  AuxNs3247.dist_le_lem_383 x x' h.1 h.2 h'.1 h'.2

end aux_sym_223
end aux_sym_4249
