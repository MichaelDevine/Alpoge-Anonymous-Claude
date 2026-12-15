import Proofs.ArtinGalois.ArtinGaloisNs1556ArtinGaloisNe

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs1556

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48
open scoped Classical

variable {Γ Γ' : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (ρ : Hom Γ' Γ) : EffectiveForm.ArtinGaloisStruct368 Γ' (ρ.sumDef_12 C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.core_arithmetic_prop_of_prime_lem_8, P.matrix_linear_nonempty_lem_12.pull ρ⟩

theorem artin_galois_eq_lem_6988 {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} (h : ArtinGaloisNs2378 n) (j : ∀ π, Fin (n π + 1)) : ArtinGaloisNs2378 fun π => (j π : ℕ) :=
  h.core_arithmetic_le_lem_78 fun π => Nat.le_of_lt_succ (j π).2

theorem card_eq_lem_142 {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} (h : ArtinGaloisNs2378 n) : FewOptimal fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem card_eq_lem_520 {P : Type} [PolynomialRingsNs10 P] {n : P → ℕ} (h : ArtinGaloisNs2378 n) :
    ArtinGaloisNs2378 fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : tensorLiouvilleDef_22)
include H

theorem convexMeasureDef_26 {n : Γ.P → ℕ} {a} (hC : ConvexMeasureNs1422 Γ C) (hn : ArtinGaloisNs2378 n)
    (ha : PolynomialRingsNs1110 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : PolynomialRingsNs30 Γ fun π x => ArtinGaloisNs80 (a π x) (C π x).z := by
  have abs_sum_le_of_matrix_det_lem := (card_eq_lem_142 hn).sum_prod_mem_of_mvpoly_poly_lem (card_eq_lem_142 hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC abs_sum_le_of_matrix_det_lem (ArtinGaloisNs2468.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine PolynomialRingsNs30.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.prop_fld_1356 abs_sum_le_of_matrix_det_lem fun Γ' ρ t => H.core_arithmetic_eq_lem_20320.ne (ha.core_arithmetic_exists_lem_24 ρ t) H.core_arithmetic_eq_lem_20320.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.core_arithmetic_prop_of_prime_lem_8
    exact H.fn.smul c (ha.core_arithmetic_exists_lem_24 ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (artin_galois_eq_lem_6988 hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (artin_galois_eq_lem_6988 hn' fun π => (t π).2)))

theorem artin_galois_mem_lem_848 (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) {a} (ha : PolynomialRingsNs1346 Γ a) : PolynomialRingsNs30 Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.prop_fld_1356 (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.core_arithmetic_eq_lem_20320.eq (P.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ i) (ha.pull ρ)

theorem artin_galois_eq_lem_34 (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) : PolynomialRingsNs30 Γ fun π x => MatrixLinearNs118 (X π x) (b π x) := by
  refine PolynomialRingsNs30.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : Place ℂ (C π x).K, (y.suppSumProdDef 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.suppSumProdDef (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.matrix_linear_ne_zero_lem_412 y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.prop_fld_812 (.sum_prod_mem_of_mvpoly_poly_lem (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.prop_fld_2034 P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.core_arithmetic_eq_lem_20320.eq (P.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ fun π => (t π).1) (P.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.core_arithmetic_eq_lem_11162 P'.cur P'.x hQ)) (artin_galois_mem_lem_848 H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem artin_galois_eq_lem_10452 {N : Γ.P → ℕ} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hN : ArtinGaloisNs2378 N) :
    PolynomialRingsNs30 Γ fun π x => IsArtinGaloisExistsPred486 (N π) (X π x) (b π x) := by
  unfold IsArtinGaloisExistsPred486
  refine H.defs.prop_fld_812 (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ i
  refine H.defs.or (H.defs.prop_fld_1444 (hN.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun Γ'' ρ' n hn => H.core_arithmetic_eq_lem_20320.eq (hb.pull ρ') (H.core_arithmetic_eq_lem_20320.nat hn))
    (H.pl.prop_fld_454 P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.core_arithmetic_eq_lem_11162 P''.cur P''.x hQ))
    (H.core_arithmetic_eq_lem_20320.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem artin_galois_eq_lem_4348 {L M : Γ.P → ℕ} {Q} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hL : ArtinGaloisNs2378 L) (hM : ArtinGaloisNs2378 M)
    (hQ : ArtinGaloisNs3060 Γ C (fun π => Fin (M π)) Q) : PolynomialRingsNs30 Γ fun π x => Set.range (Q π x) = measurableDef_6 (X π x) (b π x) (L π) := by
  refine PolynomialRingsNs30.congr (R := fun π x => ∀ y : Place ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.suppSumProdDef 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.prop_fld_2034 P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have core_arithmetic_eq_lem_15176 := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.core_arithmetic_prop_of_prime_lem_8
    refine H.defs.iff (H.defs.prop_fld_1356 (.fin (hM.comp ρ.core_arithmetic_prop_of_prime_lem_8)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (artin_galois_mem_lem_848 H P' core_arithmetic_eq_lem_15176))
        (H.defs.prop_fld_1356 (.sum_prod_mem_of_mvpoly_poly_lem (.fin P'.card) (.sum_prod_mem_of_mvpoly_poly_lem (.fin P'.card) (card_eq_lem_142 hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).core_arithmetic_exists_lem_24 ρ' j) (hy.pull ρ')
    · have h1 := P'.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ' fun π => (t π).1
      exact H.core_arithmetic_eq_lem_20320.eq (core_arithmetic_eq_lem_15176.pull ρ') (H.core_arithmetic_eq_lem_20320.add h1 (H.core_arithmetic_eq_lem_20320.mul (H.core_arithmetic_eq_lem_20320.nat (artin_galois_eq_lem_6988 (hL'.comp ρ'.core_arithmetic_prop_of_prime_lem_8)
        fun π => (t π).2.2)) (H.core_arithmetic_eq_lem_20320.sub (P'.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem coreArithmeticDef_826 {w L : Γ.P → ℕ} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hL : ArtinGaloisNs2378 L) :
    PolynomialRingsNs30 Γ fun π x => ConvexMeasureNs1206 (X π x) (s π) (w π) (L π) := by
  refine PolynomialRingsNs30.congr (R := fun π x => ∃ d ≤ L π, mvpolyPolyDef_1002 ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [combinatorics_graph_iff_lem_488, convex_measure_eq_lem_3452 H.mvpolyPolyDef_1002]
  exact H.defs.prop_fld_1444 hL fun Γ' ρ d hd => H.defs.and (H.pl.prop_fld_1176 (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem MatrixLinearStruct10 {w r : Γ.P → ℕ} {f} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hw : ArtinGaloisNs2378 w) (hr : ArtinGaloisNs2378 r)
    (hf : ArtinGaloisNs2468 Γ C (fun π => Fin (r π)) f) : PolynomialRingsNs30 Γ fun π x => LinearRecurrenceNs4 (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.forms P.cur P.x hw (.fin hr) hf)

theorem artin_galois_eq_lem_9486 (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) {c} (hc : PolynomialRingsNs1346 Γ c) {ψ : ∀ π x, Place ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) Q, ArtinGaloisNs1704 Γ' (ρ.sumDef_12 C) Q → PolynomialRingsNs1346 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    PolynomialRingsNs1346 Γ fun π x => artin_galois_lt_of_sum_lem (X π x) (c π x) (ψ π x) :=
  H.pl.artin_galois_lt_of_sum_lem P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (artin_galois_ne_lem_114 _ _)) h

theorem artin_galois_eq_lem_6744 (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) {l m n : Γ.P → ℕ} (hl : ArtinGaloisNs2378 l) (hm : ArtinGaloisNs2378 m) (hn : ArtinGaloisNs2378 n) {φ}
    (hφ : ArtinGaloisNs1644 Γ C φ) : PolynomialRingsNs1346 Γ fun π x => core_arithmetic_iff_lem_726 (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine artin_galois_eq_lem_9486 H P (H.core_arithmetic_eq_lem_20320.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.core_arithmetic_eq_lem_20320.mul (H.core_arithmetic_eq_lem_20320.mul (H.pl.val c hQ (hφ.pull ρ)) (H.core_arithmetic_eq_lem_20320.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.core_arithmetic_prop_of_prime_lem_8))) (H.core_arithmetic_eq_lem_20320.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.core_arithmetic_prop_of_prime_lem_8))

theorem artin_galois_eq_lem_5912 (core_arithmetic_eq_lem_15176 : Val.CoreArithmeticNs134) {u φ} (P : EffectiveForm.ArtinGaloisStruct368 Γ C X s b) (hu : PolynomialRingsNs1110 Γ (fun π => Fin (s π)) u)
    (hφ : ArtinGaloisNs1644 Γ C φ) (h : ∀ π x, MatrixLinearNs118 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    PolynomialRingsNs1346 Γ fun π x => mvpoly_poly_eq_lem_28 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.core_arithmetic_eq_lem_20320.graph fun Γ₁ ρ₁ a ha => PolynomialRingsNs30.congr ?_ fun π x => sum_eq_lem_2 core_arithmetic_eq_lem_15176 (h _ _).1 (h _ _).2 _ _
  refine H.defs.prop_fld_2224 fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have tensorLiouvilleDef_56 := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.prop_fld_2034 fun h_step_hyp_48056 h_log_eq_hyp_38 c hc => ?_) (H.core_arithmetic_eq_lem_20320.eq (ha.pull ρ₂)
    (H.core_arithmetic_eq_lem_20320.sum (card_eq_lem_520 P₂.card) fun h_step_hyp_48056 h_log_eq_hyp_38 i _ => H.core_arithmetic_eq_lem_20320.mul (tensorLiouvilleDef_56.core_arithmetic_exists_lem_24 h_log_eq_hyp_38 i) (hr.core_arithmetic_exists_lem_24 h_log_eq_hyp_38 i)))
  have P₃ := pull P₂ h_log_eq_hyp_38
  refine H.defs.imp (H.defs.not (artin_galois_mem_lem_848 H P₃ hc)) (H.core_arithmetic_eq_lem_20320.eq (artin_galois_eq_lem_9486 H P₃ hc fun h_step_hyp_15500 h_step_hyp_41540 Q hQ => ?_)
    (H.core_arithmetic_eq_lem_20320.sum (card_eq_lem_520 P₃.card) fun h_step_hyp_15500 h_step_hyp_41540 i _ => ?_))
  · exact H.pl.val (P₃.cur.pull h_step_hyp_41540) hQ ((φ₂.pull h_log_eq_hyp_38).pull h_step_hyp_41540)
  · exact H.core_arithmetic_eq_lem_20320.div ((hr.pull h_log_eq_hyp_38).core_arithmetic_exists_lem_24 h_step_hyp_41540 i) (H.core_arithmetic_eq_lem_20320.sub (hc.pull h_step_hyp_41540) (P₃.matrix_linear_nonempty_lem_12.core_arithmetic_exists_lem_24 h_step_hyp_41540 i))

theorem artin_galois_eq_of_mvpoly_poly_lem_104 {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : ArtinGaloisNs2378 s) (hr : ArtinGaloisNs2378 r) (hn : ArtinGaloisNs2378 n') (ha : ArtinGaloisNs2378 a)
    (hp : ∀ π j, linear_recurrence_exists_of_abs_lem (p π j) ≤ a π) (hb : PolynomialRingsNs1110 Γ (fun π => Fin (s π)) b)
    (hu : PolynomialRingsNs1110 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    PolynomialRingsNs30 Γ fun π x => IsMvpolyPolyLinIndepIffPred4 (p π) (b π x) (u π x) := by
  have d : PolynomialRingsNs1110 Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := PolynomialRingsNs1110.intro fun Γ' ρ j =>
    H.core_arithmetic_eq_lem_20320.aeval _ (((ha.add (ha.mul ha)).comp ρ.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => deriv_le_of_mvpoly_poly_lem_2 _ _ (hp _ _)) (hb.pull ρ)
  unfold IsMvpolyPolyLinIndepIffPred4
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.core_arithmetic_eq_lem_20320.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.core_arithmetic_eq_lem_20320.indep (.fin hn) (.fin hs) d) (H.defs.prop_fld_812 (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.core_arithmetic_eq_lem_20320.eq (H.core_arithmetic_eq_lem_20320.aeval _ ((ha.comp ρ₁.core_arithmetic_prop_of_prime_lem_8).core_arithmetic_le_lem_78 fun π => hp _ _) (hb.pull ρ₁)) H.core_arithmetic_eq_lem_20320.zero)
    (H.defs.prop_fld_812 (.fin (hr.comp ρ₁.core_arithmetic_prop_of_prime_lem_8)) fun Γ₂ ρ₂ l => ?_)
  refine H.core_arithmetic_eq_lem_20320.eq (H.core_arithmetic_eq_lem_20320.sum (card_eq_lem_520 ((hs.comp ρ₁.core_arithmetic_prop_of_prime_lem_8).comp ρ₂.core_arithmetic_prop_of_prime_lem_8)) fun h_step_hyp_48056 h_log_eq_hyp_38 i _ => ?_) H.core_arithmetic_eq_lem_20320.zero
  exact H.core_arithmetic_eq_lem_20320.mul (((hu.pull ρ₁).pull ρ₂).core_arithmetic_exists_lem_24 h_log_eq_hyp_38 fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).core_arithmetic_exists_lem_24 h_log_eq_hyp_38 fun π => (j _, i π))

end Arithmetic2.EffectiveForm.ArtinGaloisNs1556
