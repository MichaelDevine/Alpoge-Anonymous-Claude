import Proofs.MvPolynomial.MvpolyPolyIdealLe10
import Proofs.MvPolynomial.MvpolyPolyIdealIff3
import Proofs.MvPolynomial.MvpolyPolyRingHom88
import Proofs.MvPolynomial.MvpolyPolyMatrix82
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly154

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Z.MvpolyPolyNs57
open MvPolynomial aux_sym_6671.Z aux_sym_4729.AuxNs2420 aux_sym_9078.aux_sym_3096.aux_sym_787
open aux_sym_3620 (E aux_le_lem_6896 aux_eq_lem_9873)
open aux_sym_9078.aux_sym_3096 (aux_sym_4958 aux_sym_1037 aux_sym_918 aux_sym_3199 aux_sym_7320 Indep)
open aux_sym_9078.F (aux_sym_4014)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def aux_sym_2504 (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ aux_sym_10453 T c Y ∧ aux_sym_10453 T (c * a) Y
theorem aux_sym_53 (hY : aux_sym_3620.aux_sym_6058 Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, aux_sym_4958 (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (aux_sym_1037 T) a = 0) (n : q.map (aux_sym_1037 T) ≠ 0) : aux_sym_2504 T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : aux_sym_1037 T q.leadingCoeff = 0
  · have u : q.eraseLead.map (aux_sym_1037 T) = q.map (aux_sym_1037 T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [mvpoly_lem_195, h k]
  · exact ⟨_, l, (aeval_lem_75 hY (h _)).up 1, lead hY d h e⟩
theorem aux_sym_2504.mono {Y' : ℕ} (h : aux_sym_2504 T a Y) (l : Y ≤ Y') : aux_sym_2504 T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem aux_lem_19078 (hY : aux_sym_3620.aux_sym_6058 Y) (h : aux_sym_1701 Y a) : aux_sym_2504 T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (aux_sym_1037 T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine aux_sym_53 hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact aux_lem_6345 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem aux_decl_385 (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (aux_sym_1037 T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (AuxNs6209.opt _ _ Q).1]
  simp [aux_sym_1037]
theorem aux_decl_326 (aux_sym_838 : aux_sym_7320) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : aux_sym_4958 Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (aux_sym_1037 T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (aux_sym_1037 T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, aux_sym_4958 Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((aux_decl_385 z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((aux_decl_385 z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (aux_sym_1037 T) = ((optionEquivLeft ℤ σ Q).map (aux_sym_1037 T)).derivative := by
        rw [Polynomial.derivative_map, (AuxNs6209.opt (aux_sym_1037 T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((aux_sym_838 _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (aux_le_lem_8195 _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : aux_sym_3620.aux_sym_6058 Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, aux_sym_2504 T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, aux_sym_10453 T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f aux_sym_1305 f1 f2 using h
  have p (s : Finset τ) : aux_sym_10453 T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (aeval_lem_75 (T := f) hY (aux_sym_2248 (prod_mem_lem_28 s fun i _ => aux_sym_10128 i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).aux_sym_79 hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => aux_sym_1305 i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem aux_sym_196 (g : aux_sym_3620.aux_sym_6058 R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, aux_sym_2504 T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : aux_sym_4729.AuxNs30 R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : aux_sym_2504 T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.AuxNs4807.aux_decl_429 p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (aux_decl_150 g)
  obtain ⟨Δ, h_step_1397, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (aux_le_lem_6896 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (aux_lem_19078 g (p.2 m)).mono (aux_le_lem_6896 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (aux_sym_1037 fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [aux_sym_1037, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_53 (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (aux_le_lem_6896 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine aux_sym_2248 (sum_of_card_lem_2 (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (aux_decl_150 g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact aux_lem_8308 (aux_lem_8308 (aux_sym_10128 _) (aux_sym_2248 (aux_lem_19969 (aux_sym_10128 _) _) (by omega))) (aux_sym_2248 (prod_mem_lem_28 (Y := R) _ fun j _ =>
          aux_sym_2248 (aux_lem_19969 (aux_sym_10128 _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact mvpoly_lem_195) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ h_step_1397) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, aux_sym_3389, (aux_sym_8407.up 2).aux_sym_79 (g.E 4) (c'.trans (aux_le_lem_6896 3 _)) h, (aux_sym_6691.up 2).aux_sym_79 (g.E 4) (c'.trans (aux_le_lem_6896 3 _)) h⟩
theorem aux_lem_2735 (p1 : aux_sym_918) (p2 : aux_sym_3199) (g : aux_sym_3620.aux_sym_6058 R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : AuxNs4661 R w z) : aux_sym_2504 w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine aux_sym_53 (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (aux_le_lem_6896 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (aux_le_lem_6896 1 R) ?_) (by rw [← Polynomial.eval_map, aux_decl_385, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (aux_decl_150 g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← aux_decl_385, ← (AuxNs6209.opt (aux_sym_1037 w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem aux_lem_30535 (aux_sym_838 : aux_sym_7320) (g : aux_sym_3620.aux_sym_6058 Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : aux_sym_2504 w z Y) : AuxNs4661 (E 4 Y) w z := by
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := h
  obtain ⟨F, aux_sym_849, aux_sym_5369, aux_sym_4354⟩ := aux_sym_148 g {b} (by have := aux_sym_1136 g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : aux_sym_10453 w _ (E 3 Y) := (aux_sym_4354 b (Finset.mem_singleton_self b)).mul (g.E 2) (aux_sym_6691.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ aux_sym_3389] at e
  replace aux_sym_5369 : aux_sym_4958 F (E 3 Y) (2 ^ E 3 Y) := aux_sym_2248 aux_sym_5369 (aux_le_lem_6896 2 _)
  have g' := g.E 3
  change AuxNs4661 (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k aux_sym_5369 g' ⊢
  have aux_sym_1305 : aux_sym_1037 w F ≠ 0 := fun o => aux_sym_849 (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (aux_sym_1037 w) = (p.map (aux_sym_1037 w)).comp (Polynomial.C (aux_sym_1037 w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [aux_decl_385, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, aux_sym_1037, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := aux_decl_326 (T := w) (z := z) aux_sym_838 Z (Q := Q) (sum_of_card_lem_2 (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => aux_lem_8308 (aux_lem_27216 _ (k j))
    (aux_sym_2248 (aux_lem_19969 (aux_lem_8308 (aux_lem_27216 _ aux_sym_5369) (aux_sym_10128 _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ aux_sym_1305, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero aux_sym_1305)]; exact (m.map _).ne_zero)
    (by rw [← aux_decl_385, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (aux_decl_150 g') ((pow_add _ _ _).ge.trans (aux_le_lem_115 (aux_decl_150 g'))), h.2⟩
theorem aux_sym_9618 (p1 : aux_sym_918) (p2 : aux_sym_3199) (aux_sym_838 : aux_sym_7320) : auxDef_5044 fun η I R => ∀ z : ℂ, aux_sym_9152 ℂ R η z → AuxNs4661 (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (aux_lem_30535 aux_sym_838 (aux_sym_3620.aux_sym_6058.E g 5) h.1 (aux_sym_196 g (by simpa) (fun i : κ × Unit => aux_lem_2735 p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((aux_eq_lem_9873 4 5 R).trans_le (aux_sym_10896 9 R g (aux_decl_150 g)))
theorem aux_sym_7987 (p1 : aux_sym_918) (p2 : aux_sym_3199) (aux_sym_838 : aux_sym_7320) : complexDef_104 := fun s κ _ η I R g n h z r =>
  (aux_sym_9618 p1 p2 aux_sym_838 s κ η I R g n h z r).mono (aux_le_lem_6523 (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : aux_sym_4729.AuxNs30 R P) : ∃ P' : MvPolynomial ι aux_sym_4014, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap aux_sym_4014 ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem complex_lem_157 {α : Type} [AuxNs165 ℂ α] (g : aux_sym_6058 R) (n : aux_decl_368 ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : aux_sym_7951 ℂ (A k R) f) (h' : aux_sym_7951 ℂ (A k R) f') :
    (aux_sym_7951 ℂ (A (k + 1) R) fun a => f a + f' a) ∧ aux_sym_7951 ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.aux_le_lem_2368 k R
  rw [aux_eq_lem_3028]
  simpa using (K.P.aux_sym_5331 ℂ α α _ (aux_lem_12693 g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.aux_sym_105 (aux_lem_12693 g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem aux_sym_7902 (p1 : aux_sym_918) (p2 : aux_sym_3199) (aux_sym_838 : aux_sym_7320) (sp : auxDef_6252) : auxDef_7525 := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (mvpoly_aeval_iff_lem_12.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := aux_lem_12693 g l.le
  have n0 : aux_decl_368 ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : aux_decl_368 ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.aux_sym_5331 ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.aux_sym_105 g' (k := 1))
  have aux_sym_2616 (P) (p : aux_sym_4729.AuxNs30 R P) : aux_sym_7951 ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.aux_sym_5331 ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, of_mvpoly_lem_194 p l.le, fun _ => rfl⟩
  have aux_sym_9157 : aux_sym_7951 ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.aux_sym_2745 fun _ => K.P.aux_lem_32291 (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, aux_sym_10825, G2⟩ := (complex_lem_157 g' n1 3 (complex_lem_157 g' n1 2 (complex_lem_157 g' n1 1 (K.P.mono f2 (Z.aux_le_lem_2368 1 _)) (aux_sym_2616 P p)).2 (K.P.mono aux_sym_9157 (Z.aux_le_lem_2368 2 _))).1
    (K.P.mono (complex_lem_157 g' n1 1 (complex_lem_157 g' n1 0 aux_sym_9157 f2).2 (aux_sym_2616 Q q)).2 (aux_le_lem_6523 (by omega) _))).1 ()
  have aux_sym_8878 (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have aux_sym_10256 := Z.aux_le_lem_2368 5 R
  have h_step_23250 := l.trans_le (aux_le_lem_6523 (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (aux_lem_12693 g h_step_23250.le)
    (Fintype.card_option.trans_le (n.trans_lt h_step_23250)) ⟨h.1, Option.forall.2 ⟨aux_eq_lem_9196 3 5 R ▸ aux_sym_9618 p1 p2 aux_sym_838 s κ η I _ (aux_lem_12693 g aux_sym_10256) (n.trans aux_sym_10256)
      (h.mono aux_sym_10256) _ fun _ => ⟨G, aux_eq_lem_9196 4 1 R ▸ aux_sym_10825, (aux_sym_8878 _).trans (sub_eq_zero.2 i), 0, (aux_sym_8878 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono h_step_23250.le⟩⟩ κ some I rfl x hx (aux_eq_lem_3028 8 R ▸ ind)
  have := mvpoly_aeval_iff_lem_12.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end aux_sym_4729.Z.MvpolyPolyNs57
