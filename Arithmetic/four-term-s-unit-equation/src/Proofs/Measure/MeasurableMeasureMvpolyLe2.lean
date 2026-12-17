module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty
import Proofs.LinearMap.LinearMapTendstoEventuallyIff
import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

private theorem aux_le_lem_1228 {L : Type*} [aux_sym_7861 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (aux_sym_5944 : Z ≤ Y ⊔ V' ⊔ T) : val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' := sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := AuxStruct315.aux_sym_5520 (inf_le_inf_left E aux_sym_5944)
  have h₂ := AuxStruct315.aux_le_lem_2061 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := AuxStruct315.aux_sym_4634 (Y ⊔ V') T
  have h₄ := aux_sym_7861.aux_sym_10201 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    AuxStruct315.aux_sym_5520 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

section h_step_13309
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

private theorem poly_aeval_eq_of_coeff_lem {g : M.toAuxStruct26.subalgebraDef_25} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ} {A : M.Sub Unit}
    (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) : aux_sym_6360 (A.linearMapDef_4 (Polynomial.aeval g f) : M.Sub Unit) = aux_sym_6360 A := by
  have aux_sym_1175 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := aux_sym_1175.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.linearMapComapDef_2 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.aux_eq_lem_13938 _).ge.trans ?_)
    rw [← one]
    refine (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.aux_eq_lem_2636] <;>
      refine (Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le ?_)).trans (Sub.aux_eq_lem_4588 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [aux_eq_lem_3533 (Polynomial.aeval g f) A, bot, aux_eq_zero_lem_1398, add_zero]

private theorem poly_aeval_le_lem_5 {g : M.toAuxStruct26.subalgebraDef_25} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.linearMapComapDef_2 (g ^ n) ⊥) (h : ∀ i ≤ n, A.linearMapDef_4 (g ^ i) ≤ B) : A.linearMapDef_4 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sum_le_of_finset_lem_125 fun i _ => (Sub.aux_le_lem_2718 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.aux_eq_lem_2636]
    exact ((Sub.aux_le_lem_3456 _ ((Sub.aux_lem_23800 _).l_le hA)).trans (Sub.aux_eq_lem_4588 _).le).trans bot_le
end h_step_13309

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace AuxNs2746
variable (S : AuxNs2746 dep)

private theorem aux_lt_lem_244 : (S.aux_sym_9563 : ℝ) < S.P.N + 1 := Nat.ceil_lt_add_one S.aux_sym_2120.le

private theorem aux_sym_3267 : 8 ≤ S.P.N := by
  have h₁ := S.aux_le_lem_3918
  have h₂ := S.ok.aux_sym_4997
  have h₃ := S.ok.ε_pos
  have h₄ : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by positivity
  rw [S.ok.aux_sym_4008] at h₁
  nlinarith [S.aux_sym_2120]

private theorem measurable_le_lem_10 (c : ℝ) :
    MeasurableSet (S.P.aux_sym_7723 ∩ {ω | ∀ β' : aux_sym_9450.aux_sym_384 dep, S.P.y ω β' ≤ c}) := by
  have := S.P.measurable_lem_156 (B := aux_sym_9450.aux_sym_384 dep)
  refine S.P.measurable_lem_13.inter ?_
  measurability

private theorem aux_le_lem_827 {ω : AuxNs34 (aux_sym_9450.aux_sym_384 dep)} (h : ω ∈ S.P.aux_sym_7723) (β : aux_sym_9450.aux_sym_384 dep) :
    0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have h₁ := (h.1 β).2
  simp only [aux_sym_4028] at h₁
  exact ⟨(h.2 β).1, by simp only [aux_sym_5591.y]; linarith⟩

private theorem card_le_lem_222 : (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2}) ≤
    2 * (S.P.r * (3 * S.P.N) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have hN := S.aux_sym_3267
  have h_step_45970 := S.aux_lt_lem_244
  let G : Set (aux_sym_9450.aux_sym_384 dep → ℝ) := Set.Icc 0 fun _ => 3 * S.P.N
  have sub : S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2} ⊆ S.P.auxDef_858 G := fun ω h =>
    ⟨h.1.1, fun β => (S.aux_le_lem_827 h.1 β).1, fun β => by linarith [(S.aux_le_lem_827 h.1 β).2, h.2 β]⟩
  have aux_sym_10069 : volume.real G = (3 * S.P.N) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal fun _ => by simp only [Pi.zero_apply]; linarith]
    simp
  have flat := S.ok.measurable_fld_4 G measurableSet_Icc fun x hx β => ⟨hx.1 β, by linarith [hx.2 β]⟩
  rw [aux_sym_10069] at flat
  have pos : 0 ≤ S.P.r * (3 * S.P.N) ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by have := S.ok.r_pos; positivity
  have small : 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 := by nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos]
  refine (measureReal_mono sub).trans ?_
  nlinarith [(abs_le.1 flat).2, mul_le_mul_of_nonneg_right small pos]

private theorem card_le_lem_423 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep))) := by
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.aux_sym_9563 - 2) _ S.P.s (S.measurable_le_lem_10 _) S.ok.fld_1114
    fun ω h => ⟨?_, ?_⟩).trans ?_
  · have := h.2 β
    simp only [aux_sym_5591.y] at this
    linarith
  · obtain ⟨h₀, h₁⟩ := S.aux_le_lem_827 h.1 β
    have aux_sym_10411 := S.ok.aux_sym_10411 β
    simp only [aux_sym_5591.y] at h₁
    have hj : (0 : ℝ) < (aux_sym_10603 dep β : ℝ) + 1 := by positivity
    have key : (ω β).1 + (aux_sym_10603 dep β * (ω β).1 + (ω β).2) / (aux_sym_10603 dep β + 1) + (S.P.A + S.P.Δ) / (aux_sym_10603 dep β + 1) ≤
        2 * (S.P.A + S.P.Δ) := by
      rw [add_assoc, ← add_div, ← le_sub_iff_add_le', div_le_iff₀ hj]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (aux_sym_10603 dep β)) (h₀.trans h₁.le)]
    linarith [S.aux_lt_lem_244, S.aux_sym_2120]
  · rw [S.X.law]
    refine (mul_le_mul_of_nonneg_left S.card_le_lem_222 (Real.exp_pos _).le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left S.ok.small S.ok.r_pos.le]

theorem aux_lem_2224 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (S.m.lift (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  have meet := S.card_le_lem_423 β
  set E := S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2}) with hE
  set Y := S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563) with hY
  let T : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep)) := {ω | ∃ β, S.P.R ≤ (ω β).2}
  have hT : MeasurableSet T := by measurability
  have hV := S.P.measurable_lem_81 (B := aux_sym_9450.aux_sym_384 dep)
  have hK : S.X.AuxNs187 S.P ≤ S.X.C.cell S.P.auxDef_3263ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.measurable_fld_5 _ _ hV.compl hT]
    refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_72.diff S.P.measurable_lem_13) (hV.compl.union hT)
      (LE.le.eventuallySubset fun ω h => ?_)
    by_contra hω
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, T, Set.mem_ofPred_eq, not_exists, not_le] at hω
    exact h.2 ⟨hω.1, fun β' => ⟨(h.1 β').2, hω.2 β'⟩⟩
  have keep : Y = Y ⊓ S.X.C.cell S.P.auxDef_3263 ⊔ Y ⊓ S.X.C.cell S.P.auxDef_3263ᶜ :=
    S.X.aux_sym_4770 β _ {v | ∀ β', S.P.A ≤ v β' ∧ v β' < S.P.A + S.P.Δ} (by measurability)
  have aux_sym_7170 : aux_sym_6360 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.AuxNs187 S.P)) ≤ aux_sym_6360 (E ⊓ Y) + val (S.X.C.cell T) :=
    aux_le_lem_1228 (S.X.C.of_measurable_lem_54 hV) keep
      (S.X.C.aux_le_lem_9417 (S.measurable_le_lem_10 _) hV (LE.le.eventuallySubset fun ω h => h.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hK)
  rw [S.X.C.measurable_fld_7 T hT, S.X.law] at aux_sym_7170
  rw [← S.m.fld_2696 Y, ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.aux_sym_5371 _).trans ?_
  have pos : 0 ≤ S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := measureReal_nonneg.trans S.ok.tail
  linarith [aux_le_lem_1915 (inf_le_left : E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.AuxNs187 S.P) ⊓ S.X.M S.P ≤ _), S.ok.tail,
    aux_le_lem_9167 (E ⊓ (Y ⊓ S.X.M S.P ⊔ S.X.AuxNs187 S.P) ⊓ S.X.AuxNs187 S.P)]

private theorem mvpoly_eq_lem_157 (β : aux_sym_9450.aux_sym_384 dep) (i : ℕ) :
    S.aux_sym_2733 β ^ i = S.h.μ (MvPolynomial.X β ^ (S.p ^ β.1.2 * i)) := by
  rw [aux_sym_2733, ← pow_mul, map_pow]

private theorem aux_le_lem_5889 (β : aux_sym_9450.aux_sym_384 dep) (i : ℕ) {H H' : Set (aux_sym_9450.aux_sym_384 dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.aux_sym_8177 d' β = S.aux_sym_8177 d β + i → (∀ β' ≠ β, S.aux_sym_8177 d' β' = S.aux_sym_8177 d β') → d' ∈ H') :
    (S.m.a.G.aux_sym_60 H).linearMapDef_4 (S.aux_sym_2733 β ^ i) ≤ S.m.a.G.aux_sym_60 H' := by
  have mv := S.mvpoly_lem_24 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [← MvPolynomial.X_pow_eq_monomial, ← mvpoly_eq_lem_157] at mv
  refine (S.m.a.G.aux_le_lem_7076 (fun d => (?_ : _ = _ * S.m.a.G.π d).trans (congrArg (· * _) (mv d))) H).trans
    (S.m.a.G.aux_le_lem_365 ?_)
  · rw [mul_assoc, S.m.a.G.idem]
  · rintro _ ⟨d, hd, rfl⟩ -
    refine h d hd _ ?_ fun β' hβ => ?_
    · have hp : (S.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.hp.out.ne_zero
      simp only [AuxNs5507.aux_sym_8177, Pi.add_apply, Pi.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
      push_cast
      field_simp
      ring
    · simp [AuxNs5507.aux_sym_8177, Finsupp.single_eq_of_ne hβ]

private theorem aux_le_lem_9616 : S.m.a.G.aux_sym_60 {d | ∀ β', S.aux_sym_8177 d β' ≤ 2 * S.aux_sym_9563} ≤
    S.m.lift (S.X.C.cell (S.P.aux_sym_7723 ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.aux_sym_9563 + 2})) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans (S.m.mono (S.X.C.aux_le_lem_9417 ?_ (S.measurable_le_lem_10 _)
    (LE.le.eventuallySubset fun ω h => ⟨h.1, fun β' => ?_⟩)))
  · have := S.P.measurable_lem_156 (B := aux_sym_9450.aux_sym_384 dep)
    refine S.P.measurable_lem_13.inter ?_
    measurability
  · linarith [(abs_le.1 (h.2 β')).2, hd β']

private theorem aux_le_lem_7607 (β : aux_sym_9450.aux_sym_384 dep) {J : S.m.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.aux_sym_4684 + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.aux_sym_60 {d | S.aux_sym_8177 d β ≤ S.aux_sym_9563}).linearMapDef_4
      (aux_sym_2167 S.m.a.T (aux_sym_9450.wittDef_21 S.p (aux_sym_7328 S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.aux_sym_9563)) := by
  have aux_sym_3310 : aux_sym_4076 {β} = Pi.single β 1 := by
    funext β'
    simp [aux_sym_4076, Pi.single_apply]
  rw [Sub.aux_eq_lem_2636, ← aux_sym_3310]
  refine (Sub.aux_le_lem_3456 _ (S.aux_le_lem_5694 aux_sym_5952 _)).trans (S.m.a.G.aux_le_lem_7720 ?_)
  rintro _ ⟨d, hd, w, hw, rfl⟩
  refine S.m.move _ _ _ _ ?_
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  have hw' : (w β : ℝ) / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) ≤ 2 := (div_le_iff₀ hp).2 (by exact_mod_cast hw.1)
  have add : S.aux_sym_8177 (d + w) β = S.aux_sym_8177 d β + (w β : ℝ) / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) := by
    simp only [AuxNs5507.aux_sym_8177, Pi.add_apply, Nat.cast_add, add_div]
  rw [Finset.sum_singleton]
  linarith [show S.aux_sym_8177 d β ≤ S.aux_sym_9563 from hd]

theorem card_le_lem_4 (β : aux_sym_9450.aux_sym_384 dep) :
    aux_sym_6360 (Sub.linearMapComapDef_2 (S.aux_sym_2733 β ^ S.aux_sym_9563) ⊥ ⊓ S.m.a.G.aux_sym_60 {d | S.aux_sym_8177 d β ≤ S.aux_sym_9563 ∧ ∀ β', S.aux_sym_8177 d β' ≤ 2 * S.aux_sym_9563}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  obtain ⟨J, aux_sym_5952, f, hf, e⟩ := S.h.lift.top β
  replace e : _ = Polynomial.aeval (S.aux_sym_2733 β) f := e
  rw [← poly_aeval_eq_of_coeff_lem hf inf_le_left]
  refine (aux_le_lem_1915 (le_inf ?_ ?_)).trans (S.aux_lem_2224 β)
  · refine (poly_aeval_le_lem_5 f inf_le_left fun i hi => ?_).trans S.aux_le_lem_9616
    refine (Sub.aux_le_lem_3456 _ inf_le_right).trans (S.aux_le_lem_5889 β i fun d hd d' h₁ h₂ β' => ?_)
    rcases eq_or_ne β' β with rfl | hβ
    · linarith [hd.1, (Nat.cast_le (α := ℝ)).2 hi]
    · exact (h₂ β' hβ).trans_le (hd.2 β')
  · rw [← e]
    exact (Sub.aux_le_lem_3456 _ (inf_le_right.trans (S.m.a.G.aux_le_lem_365 fun d hd _ => hd.1))).trans (S.aux_le_lem_7607 β aux_sym_5952)

private theorem mvpoly_card_le_of_finset_lem_2 (T : Finset (aux_sym_9450.aux_sym_384 dep)) :
    aux_sym_6360 (Sub.linearMapComapDef_2 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.aux_sym_9563))) ⊥ ⊓
      S.m.a.G.aux_sym_60 {d | (∀ β ∈ T, S.aux_sym_8177 d β ≤ S.aux_sym_9563) ∧ ∀ β, S.aux_sym_8177 d β ≤ 2 * S.aux_sym_9563}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep))) := by
  induction T using Finset.induction_on with
  | empty =>
    have bot : Sub.linearMapComapDef_2 (1 : S.m.N.toAuxStruct26.subalgebraDef_25) (⊥ : S.m.N.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.aux_eq_lem_13938 _).ge.trans ((Sub.aux_lem_23800 _).l_u_le _))
    simp [bot, aux_eq_zero_lem_1398]
  | insert β T hβ ih =>
    rw [aux_eq_lem_3533 (S.aux_sym_2733 β ^ S.aux_sym_9563), Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul,
      Finset.prod_insert hβ, mul_comm (MvPolynomial.X β ^ _), map_mul, ← mvpoly_eq_lem_157]
    refine add_le_add ((aux_le_lem_1915 (le_inf ?_ ?_)).trans ih) ((aux_le_lem_1915 (le_inf inf_le_right ?_)).trans (S.card_le_lem_4 β))
    · refine (Sub.aux_lem_23800 _).le_u ?_
      rw [← Sub.aux_eq_lem_2636]
      exact (Sub.aux_lem_23800 _).l_le inf_le_left
    · refine (Sub.aux_le_lem_3456 _ inf_le_right).trans
        (S.aux_le_lem_5889 β _ fun d hd d' h₁ h₂ => ⟨fun β' h => ?_, fun β' => ?_⟩)
      · exact (h₂ β' (ne_of_mem_of_not_mem h hβ)).trans_le (hd.1 β' (Finset.mem_insert_of_mem h))
      · rcases eq_or_ne β' β with rfl | h
        · linarith [hd.1 β' (Finset.mem_insert_self _ _)]
        · exact (h₂ β' h).trans_le (hd.2 β')
    · exact inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.aux_le_lem_365 fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))

theorem kernel : aux_sym_6360 (S.aux_decl_255 ⊓ S.m.a.G.aux_sym_60 {d | ∀ β, S.aux_sym_8177 d β ≤ S.aux_sym_9563}) ≤
    5 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep)) := by
  refine le_trans (aux_le_lem_1915 (inf_le_inf_left _ (S.m.a.G.aux_le_lem_365 fun d hd _ => ?_)))
    ((S.mvpoly_card_le_of_finset_lem_2 Finset.univ).trans_eq ?_)
  · exact ⟨fun β _ => hd β, fun β => by linarith [hd β, Nat.cast_nonneg (α := ℝ) S.aux_sym_9563]⟩
  · rw [Finset.card_univ]
    ring
end AuxNs2746

end aux_sym_4249.AuxNs4096.AuxNs5507
