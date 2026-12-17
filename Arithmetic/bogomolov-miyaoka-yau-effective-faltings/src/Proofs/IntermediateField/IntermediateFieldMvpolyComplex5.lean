import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNe

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs3502

open Module AuxNs6291 IntermediateField AuxNs5946 AuxNs6225 AuxNs6225.AuxStruct29 AuxNs6225.AuxNs96
open scoped Classical

variable {Γ Γ' : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : aux_sym_7037.aux_decl_755 Γ C X s b) (ρ : Hom Γ' Γ) : aux_sym_7037.aux_decl_755 Γ' (ρ.aux_decl_235 C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.aux_sym_939, P.aux_sym_8060.pull ρ⟩

theorem aux_lem_22325 {P : Type} [AuxNs32 P] {n : P → ℕ} (h : AuxNs5212 n) (j : ∀ π, Fin (n π + 1)) : AuxNs5212 fun π => (j π : ℕ) :=
  h.aux_sym_224 fun π => Nat.le_of_lt_succ (j π).2

theorem aux_lem_7247 {P : Type} [AuxNs32 P] {n : P → ℕ} (h : AuxNs5212 n) : AuxNs1384 fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem finset_card_lem_9 {P : Type} [AuxNs32 P] {n : P → ℕ} (h : AuxNs5212 n) :
    AuxNs5212 fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : aux_decl_471)
include H

theorem aux_decl_200 {n : Γ.P → ℕ} {a} (hC : AuxNs4528 Γ C) (hn : AuxNs5212 n)
    (ha : AuxNs3301 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : AuxNs111 Γ fun π x => AuxNs400 (a π x) (C π x).z := by
  have aux_sym_3750 := (aux_lem_7247 hn).aux_decl_100 (aux_lem_7247 hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC aux_sym_3750 (AuxNs5427.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine AuxNs111.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.fld_1718 aux_sym_3750 fun Γ' ρ t => H.aux_sym_8752.ne (ha.aux_lem_373 ρ t) H.aux_sym_8752.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.aux_sym_939
    exact H.fn.smul c (ha.aux_lem_373 ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (aux_lem_22325 hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (aux_lem_22325 hn' fun π => (t π).2)))

theorem aux_mem_lem_1693 (P : aux_sym_7037.aux_decl_755 Γ C X s b) {a} (ha : AuxNs3931 Γ a) : AuxNs111 Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.fld_1718 (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.aux_sym_8752.eq (P.aux_sym_8060.aux_lem_373 ρ i) (ha.pull ρ)

theorem aux_decl_107 (P : aux_sym_7037.aux_decl_755 Γ C X s b) : AuxNs111 Γ fun π x => AuxNs364 (X π x) (b π x) := by
  refine AuxNs111.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : aux_sym_9762 ℂ (C π x).K, (y.aux_decl_218 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.aux_decl_218 (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.aux_sym_5212 y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.fld_1068 (.aux_decl_100 (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.fld_2540 P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.aux_sym_8752.eq (P.aux_sym_8060.aux_lem_373 ρ fun π => (t π).1) (P.aux_sym_8060.aux_lem_373 ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.aux_sym_4975 P'.cur P'.x hQ)) (aux_mem_lem_1693 H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem aux_lem_33042 {N : Γ.P → ℕ} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hN : AuxNs5212 N) :
    AuxNs111 Γ fun π x => auxDef_12222 (N π) (X π x) (b π x) := by
  unfold auxDef_12222
  refine H.defs.fld_1068 (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.aux_sym_8060.aux_lem_373 ρ i
  refine H.defs.or (H.defs.fld_1824 (hN.comp ρ.aux_sym_939) fun Γ'' ρ' n hn => H.aux_sym_8752.eq (hb.pull ρ') (H.aux_sym_8752.nat hn))
    (H.pl.fld_628 P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.aux_sym_4975 P''.cur P''.x hQ))
    (H.aux_sym_8752.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem aux_eq_lem_7015 {L M : Γ.P → ℕ} {Q} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hL : AuxNs5212 L) (hM : AuxNs5212 M)
    (hQ : AuxNs6653 Γ C (fun π => Fin (M π)) Q) : AuxNs111 Γ fun π x => Set.range (Q π x) = aux_sym_7090 (X π x) (b π x) (L π) := by
  refine AuxNs111.congr (R := fun π x => ∀ y : aux_sym_9762 ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.aux_decl_218 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.fld_2540 P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have aux_sym_6589 := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.aux_sym_939
    refine H.defs.iff (H.defs.fld_1718 (.fin (hM.comp ρ.aux_sym_939)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (aux_mem_lem_1693 H P' aux_sym_6589))
        (H.defs.fld_1718 (.aux_decl_100 (.fin P'.card) (.aux_decl_100 (.fin P'.card) (aux_lem_7247 hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).aux_lem_373 ρ' j) (hy.pull ρ')
    · have h1 := P'.aux_sym_8060.aux_lem_373 ρ' fun π => (t π).1
      exact H.aux_sym_8752.eq (aux_sym_6589.pull ρ') (H.aux_sym_8752.add h1 (H.aux_sym_8752.mul (H.aux_sym_8752.nat (aux_lem_22325 (hL'.comp ρ'.aux_sym_939)
        fun π => (t π).2.2)) (H.aux_sym_8752.sub (P'.aux_sym_8060.aux_lem_373 ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem aux_sym_3124 {w L : Γ.P → ℕ} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hL : AuxNs5212 L) :
    AuxNs111 Γ fun π x => AuxNs3805 (X π x) (s π) (w π) (L π) := by
  refine AuxNs111.congr (R := fun π x => ∃ d ≤ L π, aux_sym_7568 ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [aux_iff_lem_2007, aux_lem_15331 H.aux_sym_7568]
  exact H.defs.fld_1824 hL fun Γ' ρ d hd => H.defs.and (H.pl.complex_fld_7 (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem aux_decl_210 {w r : Γ.P → ℕ} {f} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hw : AuxNs5212 w) (hr : AuxNs5212 r)
    (hf : AuxNs5427 Γ C (fun π => Fin (r π)) f) : AuxNs111 Γ fun π x => AuxNs146 (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.aux_sym_4531 P.cur P.x hw (.fin hr) hf)

theorem of_complex_lem_860 (P : aux_sym_7037.aux_decl_755 Γ C X s b) {c} (hc : AuxNs3931 Γ c) {ψ : ∀ π x, aux_sym_9762 ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs3765 Γ' (ρ.aux_decl_235 C) Q → AuxNs3931 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    AuxNs3931 Γ fun π x => aux_sym_5526 (X π x) (c π x) (ψ π x) :=
  H.pl.aux_sym_5526 P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (aux_lem_24133 _ _)) h

theorem aux_lem_21573 (P : aux_sym_7037.aux_decl_755 Γ C X s b) {l m n : Γ.P → ℕ} (hl : AuxNs5212 l) (hm : AuxNs5212 m) (hn : AuxNs5212 n) {φ}
    (hφ : AuxNs3672 Γ C φ) : AuxNs3931 Γ fun π x => aux_sym_7527 (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine of_complex_lem_860 H P (H.aux_sym_8752.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.aux_sym_8752.mul (H.aux_sym_8752.mul (H.pl.val c hQ (hφ.pull ρ)) (H.aux_sym_8752.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.aux_sym_939))) (H.aux_sym_8752.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.aux_sym_939))

theorem aux_lem_18917 (aux_sym_6589 : Val.AuxNs263) {u φ} (P : aux_sym_7037.aux_decl_755 Γ C X s b) (hu : AuxNs3301 Γ (fun π => Fin (s π)) u)
    (hφ : AuxNs3672 Γ C φ) (h : ∀ π x, AuxNs364 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    AuxNs3931 Γ fun π x => aux_sym_352 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.aux_sym_8752.graph fun Γ₁ ρ₁ a ha => AuxNs111.congr ?_ fun π x => sum_iff_lem aux_sym_6589 (h _ _).1 (h _ _).2 _ _
  refine H.defs.complex_fld_20 fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have aux_sym_2424 := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.fld_2540 fun h_step_42516 h_step_45275 c hc => ?_) (H.aux_sym_8752.eq (ha.pull ρ₂)
    (H.aux_sym_8752.sum (finset_card_lem_9 P₂.card) fun h_step_42516 h_step_45275 i _ => H.aux_sym_8752.mul (aux_sym_2424.aux_lem_373 h_step_45275 i) (hr.aux_lem_373 h_step_45275 i)))
  have P₃ := pull P₂ h_step_45275
  refine H.defs.imp (H.defs.not (aux_mem_lem_1693 H P₃ hc)) (H.aux_sym_8752.eq (of_complex_lem_860 H P₃ hc fun h_step_13683 h_step_36655 Q hQ => ?_)
    (H.aux_sym_8752.sum (finset_card_lem_9 P₃.card) fun h_step_13683 h_step_36655 i _ => ?_))
  · exact H.pl.val (P₃.cur.pull h_step_36655) hQ ((φ₂.pull h_step_45275).pull h_step_36655)
  · exact H.aux_sym_8752.div ((hr.pull h_step_45275).aux_lem_373 h_step_36655 i) (H.aux_sym_8752.sub (hc.pull h_step_36655) (P₃.aux_sym_8060.aux_lem_373 h_step_36655 i))

theorem aux_sym_3390 {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : AuxNs5212 s) (hr : AuxNs5212 r) (hn : AuxNs5212 n') (ha : AuxNs5212 a)
    (hp : ∀ π j, aux_sym_5460 (p π j) ≤ a π) (hb : AuxNs3301 Γ (fun π => Fin (s π)) b)
    (hu : AuxNs3301 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    AuxNs111 Γ fun π x => mvpolyLinIndepAevalDef (p π) (b π x) (u π x) := by
  have d : AuxNs3301 Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := AuxNs3301.intro fun Γ' ρ j =>
    H.aux_sym_8752.aeval _ (((ha.add (ha.mul ha)).comp ρ.aux_sym_939).aux_sym_224 fun π => mvpoly_le_lem_268 _ _ (hp _ _)) (hb.pull ρ)
  unfold mvpolyLinIndepAevalDef
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.aux_sym_8752.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.aux_sym_8752.indep (.fin hn) (.fin hs) d) (H.defs.fld_1068 (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.aux_sym_8752.eq (H.aux_sym_8752.aeval _ ((ha.comp ρ₁.aux_sym_939).aux_sym_224 fun π => hp _ _) (hb.pull ρ₁)) H.aux_sym_8752.zero)
    (H.defs.fld_1068 (.fin (hr.comp ρ₁.aux_sym_939)) fun Γ₂ ρ₂ l => ?_)
  refine H.aux_sym_8752.eq (H.aux_sym_8752.sum (finset_card_lem_9 ((hs.comp ρ₁.aux_sym_939).comp ρ₂.aux_sym_939)) fun h_step_42516 h_step_45275 i _ => ?_) H.aux_sym_8752.zero
  exact H.aux_sym_8752.mul (((hu.pull ρ₁).pull ρ₂).aux_lem_373 h_step_45275 fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).aux_lem_373 h_step_45275 fun π => (j _, i π))

end aux_sym_5167.aux_sym_7037.AuxNs3502
