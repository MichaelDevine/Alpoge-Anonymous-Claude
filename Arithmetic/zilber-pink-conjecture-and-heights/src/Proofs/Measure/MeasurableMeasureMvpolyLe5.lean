module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty2
import Proofs.Submodule.SubmoduleLinearMapTendstoIff2
import Proofs.General.AuxLeLemmas180

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

private theorem aux_le_lem_1228 {L : Type*} [aux_sym_7861 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (aux_sym_5944 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have h_step_5869 : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := AuxStruct315.aux_sym_4634 (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [AuxStruct315.aux_sym_4634 (Y ⊔ V') T, aux_sym_7861.aux_sym_10201 ((Y ⊔ V') ⊓ T),
    AuxStruct315.aux_sym_5520 (inf_le_inf_left E aux_sym_5944),
    AuxStruct315.aux_sym_5520 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans h_step_5869) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    AuxStruct315.aux_sym_5520 (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section h_step_13309
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem poly_aeval_eq_of_coeff_lem {g : M.toAuxStruct26.subalgebraDef_25} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) :
    aux_sym_6360 (A.linearMapDef_4 (Polynomial.aeval g f) : M.Sub Unit) = aux_sym_6360 A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (aux_sym_3844.aux_le_lem_635 _ _)
    ((aux_le_lem_1915 ?_).trans (aux_sym_3844.aux_le_lem_635 (Polynomial.aeval g H) _))
  rw [← Sub.aux_eq_lem_2636]
  nth_rw 1 [← Sub.aux_eq_lem_13938 A, ← e]
  refine (Sub.aux_le_lem_6401 _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.aux_eq_lem_2636]
  exact ((Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le hA)).trans (Sub.aux_eq_lem_4588 _).le).trans bot_le
private theorem poly_aeval_le_lem_5 {g : M.toAuxStruct26.subalgebraDef_25} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.linearMapDef_4 (g ^ i) ≤ B) :
    A.linearMapDef_4 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_of_finset_lem_125 fun i _ => (Sub.aux_le_lem_2718 _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.aux_eq_lem_2636]
  exact (Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le hA)).trans ((Sub.aux_eq_lem_4588 _).trans_le bot_le)
end h_step_13309

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AuxNs2746
variable (S : AuxNs2746 dep)

private theorem aux_lt_lem_244 : (S.aux_sym_9563 : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.aux_sym_2120.le
private theorem aux_sym_3267 : 8 ≤ S.P.N := by
  have := S.aux_le_lem_3918
  rw [S.ok.aux_sym_4008] at this
  nlinarith [S.ok.aux_sym_4997, S.aux_sym_2120,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep))]
private theorem measurable_le_lem_10 (c : ℝ) :
    MeasurableSet (S.P.aux_sym_7723 ∩ {ω | ∀ β' : aux_sym_9450.aux_sym_384 dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurable_lem_13.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurable_lem_156) measurable_const
private theorem aux_le_lem_827 {ω : AuxNs34 (aux_sym_9450.aux_sym_384 dep)} (h : ω ∈ S.P.aux_sym_7723)
    (β : aux_sym_9450.aux_sym_384 dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold aux_sym_4028 at this
  exact ⟨(h.2 β).1, by unfold aux_sym_5591.y; linarith⟩
private theorem card_le_lem_423 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep))) := by
  have hN := S.aux_sym_3267
  have hn := S.aux_lt_lem_244
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.aux_sym_9563 - 2) _ S.P.s (S.measurable_le_lem_10 _) S.ok.fld_1114
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.aux_le_lem_827 hR β
    have hk : (1 : ℝ) ≤ aux_sym_10603 dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (aux_sym_10603 dep β * (ω β).1 + (ω β).2 : ℝ) / (aux_sym_10603 dep β + 1) +
        (S.P.A + S.P.Δ) / (aux_sym_10603 dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (aux_sym_10603 dep β + 1) := by
      unfold aux_sym_5591.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have h_step_33282 : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.aux_sym_10411 β]⟩
  have hf := (abs_le.1 (S.ok.measurable_fld_4 (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.auxDef_858 (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.aux_le_lem_827 h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.aux_le_lem_827 h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem aux_lem_2224 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (S.m.lift (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have hE := S.measurable_le_lem_10 (2 * S.aux_sym_9563 + 2)
  have hT : MeasurableSet {ω : AuxNs34 (aux_sym_9450.aux_sym_384 dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : aux_sym_9450.aux_sym_384 dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurable_lem_27 hG
  have hD := (S.P.measurable_lem_72 (B := aux_sym_9450.aux_sym_384 dep)).diff S.P.measurable_lem_13
  have h_step_45233 : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.aux_le_lem_9417 hE S.P.measurable_lem_72
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.AuxNs187 S.P ≤ S.X.M S.P :=
    S.X.C.aux_le_lem_9417 hD S.P.measurable_lem_72 Set.sdiff_subset.eventuallyLE
  rw [← S.m.fld_2696 (S.X.C.cell _), inf_eq_left.2 h_step_45233, ← S.m.fld_2696 (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.aux_sym_5371 _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le h_step_45233 hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((aux_le_lem_6733 _ _).trans (add_le_add le_rfl ((aux_le_lem_1228
    (S.X.C.of_measurable_lem_54 hV) (S.X.aux_sym_4770 β _ _ hG)
    (S.X.C.aux_le_lem_9417 hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.aux_le_lem_9417 hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun aux_sym_6589 => hg ⟨fun β' => aux_sym_6589 β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.measurable_fld_5 _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.card_le_lem_423 β)
      ((S.X.C.measurable_fld_7 _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.aux_le_lem_3918] : (0 : ℝ) < S.P.Δ) (Fintype.card (aux_sym_9450.aux_sym_384 dep)))).le]

private theorem aux_le_lem_5889 (β : aux_sym_9450.aux_sym_384 dep) (i : ℕ)
    {H H' : Set (aux_sym_9450.aux_sym_384 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.aux_sym_8177 d' β = S.aux_sym_8177 d β + i → (∀ β' ≠ β, S.aux_sym_8177 d' β' = S.aux_sym_8177 d β') → d' ∈ H') :
    (S.m.a.G.aux_sym_60 H).linearMapDef_4 (S.aux_sym_2733 β ^ i) ≤ S.m.a.G.aux_sym_60 H' := by
  have hm := S.mvpoly_lem_24 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [AuxNs2746.aux_sym_2733, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.aux_le_lem_7076
    (φ := fun d => d + S.p ^ S.aux_sym_4684 • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.aux_le_lem_365 ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177, aux_sym_10603, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177, Finsupp.single_apply, Ne.symm hb]
private theorem aux_le_lem_9616 : S.m.a.G.aux_sym_60 {d | ∀ β', S.aux_sym_8177 d β' ≤ 2 * S.aux_sym_9563} ≤
    S.m.lift (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2})) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans (S.m.mono (S.X.C.aux_le_lem_9417 ?_
    (S.measurable_le_lem_10 _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurable_lem_13.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurable_lem_156).sub_const _).abs) measurable_const
private theorem aux_le_lem_7607 (β : aux_sym_9450.aux_sym_384 dep) {J : S.m.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.aux_sym_4684 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.aux_sym_60 {d | S.aux_sym_8177 d β ≤ S.aux_sym_9563}).linearMapDef_4
      (aux_sym_2167 S.m.a.T (aux_sym_9450.wittDef_21 S.p (aux_sym_7328 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.aux_sym_9563)) := by
  have hc : aux_sym_4076 {β} = (Pi.single β 1 : aux_sym_9450.aux_sym_384 dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [aux_sym_4076, Pi.single_apply, h]
  rw [Sub.aux_eq_lem_2636, ← hc]
  refine (Sub.aux_le_lem_3456 _ (S.aux_le_lem_5694 aux_sym_5952 _)).trans (S.m.a.G.aux_le_lem_7720 fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177, aux_sym_10603, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.aux_sym_4684 + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem card_le_lem_4 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (Sub.linearMapComapDef_2 (S.aux_sym_2733 β ^ S.aux_sym_9563) ⊥ ⊓
      S.m.a.G.aux_sym_60 {d | S.aux_sym_8177 d β ≤ S.aux_sym_9563 ∧ ∀ β', S.aux_sym_8177 d β' ≤ 2 * S.aux_sym_9563}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  obtain ⟨J, aux_sym_5952, f, hf, e⟩ := S.h.lift.top β
  rw [← poly_aeval_eq_of_coeff_lem hf inf_le_left]
  refine le_trans (aux_le_lem_1915 (le_inf (poly_aeval_le_lem_5 f inf_le_left fun i hi =>
    ((Sub.aux_le_lem_3456 _ inf_le_right).trans (S.aux_le_lem_5889 β i
      (H' := {d | ∀ β', S.aux_sym_8177 d β' ≤ 2 * S.aux_sym_9563}) fun d hd d' e₁ e₂ β' => ?_)).trans S.aux_le_lem_9616)
    ?_)) (S.aux_lem_2224 β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.aux_sym_9563)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.aux_le_lem_3456 _ (inf_le_right.trans (S.m.a.G.aux_le_lem_365 fun d hd _ => hd.1))).trans
      (S.aux_le_lem_7607 β aux_sym_5952)
private theorem mvpoly_card_le_of_finset_lem_2 (T : Finset (aux_sym_9450.aux_sym_384 dep)) :
    aux_sym_6360 (Sub.linearMapComapDef_2 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.aux_sym_9563))) ⊥ ⊓
      S.m.a.G.aux_sym_60 {d | (∀ β ∈ T, S.aux_sym_8177 d β ≤ S.aux_sym_9563) ∧ ∀ β, S.aux_sym_8177 d β ≤ 2 * S.aux_sym_9563}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (aux_le_lem_1915 ((Sub.aux_eq_lem_13938 _).symm.trans_le ((Sub.aux_lem_23800 1).l_le inf_le_left))).trans
      aux_eq_zero_lem_1398.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, aux_eq_lem_3533 (S.aux_sym_2733 β ^ S.aux_sym_9563)]
    refine add_le_add (ih.trans' (aux_le_lem_1915 (le_inf ((Sub.aux_lem_23800 _).le_u ?_)
      ((Sub.aux_le_lem_3456 _ inf_le_right).trans
        (S.aux_le_lem_5889 β S.aux_sym_9563 fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.card_le_lem_4 β).trans' (aux_le_lem_1915 (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.aux_le_lem_365 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.aux_eq_lem_2636, AuxNs2746.aux_sym_2733, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.aux_sym_9563)) hβ]
      exact (Sub.aux_lem_23800 _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : aux_sym_6360 (S.aux_decl_255 ⊓ S.m.a.G.aux_sym_60 {d | ∀ β, S.aux_sym_8177 d β ≤ S.aux_sym_9563}) ≤
    5 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  refine le_trans ?_ ((S.mvpoly_card_le_of_finset_lem_2 Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact aux_le_lem_1915 (inf_le_inf_left _ (S.m.a.G.aux_le_lem_365 fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.aux_sym_9563 : (0 : ℝ) ≤ S.aux_sym_9563)]⟩))
end AuxNs2746

end aux_sym_4249.AuxNs4096.AuxNs5507
