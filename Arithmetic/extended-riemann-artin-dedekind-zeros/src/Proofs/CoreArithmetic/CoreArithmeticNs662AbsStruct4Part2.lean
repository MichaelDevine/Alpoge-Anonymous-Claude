module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CatCoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42Part2

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev AbsStruct4 (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def absDef_532 : Option (κ × E) → CombinatoricsGraphStruct42 E
  | none => .inl true
  | some q => .inr q.2

def polynomialRingsDef_34 (R : AbsStruct4 κ E Ω) (i : κ) : CombinatoricsGraphStruct42 E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def IsArtinGaloisLtPred2 (r : ρ) (i : κ) : CombinatoricsGraphStruct42 E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def IsCoreArithmeticIffPred70 (R : AbsStruct4 κ E Ω) (S : Finset (CombinatoricsGraphStruct42 E)) (M : Type) : AbsStruct4 κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (absDef_532 q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem core_arithmetic_iff_lem_336 {R : AbsStruct4 κ E Ω} {S : Finset (CombinatoricsGraphStruct42 E)} {q} {a b : Ω × M} :
    IsCoreArithmeticIffPred70 R S M q a b ↔ R q a.1 b.1 ∧ (absDef_532 q ∈ S → a.2 = b.2) := Iff.rfl

theorem core_arithmetic_iff_lem_444 {R : AbsStruct4 κ E Ω} {S : Finset (CombinatoricsGraphStruct42 E)} (ho : .inl false ∈ S) (i : κ)
    (p : CombinatoricsGraphStruct42 E) (a b : Ω × M) :
    polynomialRingsDef_34 (IsCoreArithmeticIffPred70 R S M) i p a b ↔ polynomialRingsDef_34 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | e
  · change (⊥ : Setoid (Ω × M)) a b ↔ (⊥ : Setoid Ω) a.1 b.1 ∧ _
    simp only [Setoid.bot_def, ho, true_implies]
    exact Prod.ext_iff
  all_goals exact Iff.rfl

structure CoreArithmeticNs104 (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : CoreArithmeticNs1488 (CombinatoricsGraphStruct42 E)
  v : Matrix ρ κ ℤ
  P : CoreArithmeticCatNs (CombinatoricsGraphStruct42 E)
  mvpolyPolyMatrixDef_106 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace CoreArithmeticNs104
variable (C : CoreArithmeticNs104 ρ κ E)

def IsCardAbsSumLePred2 (R : AbsStruct4 κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → CombinatoricsGraphStruct42 E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (IsArtinGaloisLtPred2 r i p, {ω' | polynomialRingsDef_34 R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem core_arithmetic_iff_lem_358 (R : AbsStruct4 κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : CombinatoricsGraphStruct42 E) :
    C.IsCardAbsSumLePred2 R (.inl (r, i, ω)) p = C.IsCardAbsSumLePred2 R (.inl (r', i', ω')) p ↔
      IsArtinGaloisLtPred2 r i p = IsArtinGaloisLtPred2 r' i' p ∧ polynomialRingsDef_34 R i p ω ω' := by
  simp only [IsCardAbsSumLePred2, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun hi => ?_
  have hs : polynomialRingsDef_34 R i' p = polynomialRingsDef_34 R i p := by rcases p with (_ | _) | _ <;> simp_all [polynomialRingsDef_34, IsArtinGaloisLtPred2]
  rw [hs]
  set s := polynomialRingsDef_34 R i p
  refine ⟨fun h => ?_, fun h => Set.ext fun x => ⟨s.trans' (s.symm' h), s.trans' h⟩⟩
  have : ω' ∈ {x | s ω' x} := s.refl' ω'
  rwa [← h] at this

theorem inj_abs_eq_lem_6 (R : AbsStruct4 κ E Ω) : Function.Injective (C.IsCardAbsSumLePred2 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨hi : Sum.inl i = .inl i', h0 : (⊥ : Setoid Ω) ω ω'⟩ :=
      (C.core_arithmetic_iff_lem_358 R r r' i i' ω ω' _).1 (congrFun h (.inl false))
    obtain ⟨hr : Sum.inr r = .inr r', -⟩ :=
      (C.core_arithmetic_iff_lem_358 R r r' i i' ω ω' _).1 (congrFun h (.inl true))
    rw [Setoid.bot_def] at h0
    cases hi; cases hr; rw [h0]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · exact congrArg _ (C.P.inj (funext fun p => Sum.inr_injective (congrFun h p)))

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def core_arithmetic_eq_lem_23790 (R : AbsStruct4 κ E Ω) : CoreArithmeticCatNs (CombinatoricsGraphStruct42 E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.IsCardAbsSumLePred2 R
  inj := C.inj_abs_eq_lem_6 R

def wt (R : AbsStruct4 κ E Ω) (β : κ → ℝ) : (C.core_arithmetic_eq_lem_23790 R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.mvpolyPolyMatrixDef_106

def coreArithmeticDef_44 (R : AbsStruct4 κ E Ω) (β : κ → ℝ) : ℝ := (C.core_arithmetic_eq_lem_23790 R).val C.φ (.inl false) (C.wt R β)

theorem abs_exists_lem_436 [Nonempty Ω] (R : AbsStruct4 κ E Ω) : ∃ u, (C.core_arithmetic_eq_lem_23790 R).c u ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  simp only [core_arithmetic_eq_lem_23790]
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  exacts [⟨.inl (r, i, ω), Int.cast_ne_zero.2 h⟩, ⟨.inr u, h⟩]

theorem core_arithmetic_le_lem_5950 [Nonempty Ω] (R : AbsStruct4 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, β i ≤ β' i + c) :
    C.coreArithmeticDef_44 R β ≤ C.coreArithmeticDef_44 R β' + c := by
  refine CoreArithmeticCatNs.core_arithmetic_le_lem_1898 _ _ (C.abs_exists_lem_436 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  exacts [h i, le_add_of_nonneg_right hc]

theorem core_arithmetic_le_of_inj_lem_4 [Nonempty Ω'] {R' : AbsStruct4 κ E Ω'} {R : AbsStruct4 κ E Ω} (e : Ω' → Ω)
    (he : Function.Injective e) (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) :
    C.coreArithmeticDef_44 R' β ≤ C.coreArithmeticDef_44 R β := by
  have hs : ∀ i p a b, polynomialRingsDef_34 R i p (e a) (e b) → polynomialRingsDef_34 R' i p a b := by
    rintro i ((_ | _) | _) a b hab
    · change (⊥ : Setoid Ω) (e a) (e b) at hab
      change (⊥ : Setoid Ω') a b
      rw [Setoid.bot_def] at hab ⊢
      exact he hab
    all_goals exact h _ _ _ hab
  refine CoreArithmeticCatNs.val_le_lem_2 (N := C.core_arithmetic_eq_lem_23790 R) (N' := C.core_arithmetic_eq_lem_23790 R') _ _
    (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id) (by rintro (_ | _) <;> rfl) ?_ ?_ (C.abs_exists_lem_436 R')
    (by rintro (_ | _) <;> exact le_rfl)
  · rintro (⟨r, i, a⟩ | u) (⟨r', i', b⟩ | u') v core_arithmetic_eq_lem_15176
    · exact (C.core_arithmetic_iff_lem_358 R' r r' i i' a b v).2
        (((C.core_arithmetic_iff_lem_358 R r r' i i' (e a) (e b) v).1 core_arithmetic_eq_lem_15176).imp_right (hs _ _ _ _))
    all_goals simp_all [core_arithmetic_eq_lem_23790, IsCardAbsSumLePred2]
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', a⟩ | u', hu⟩ := hu (.inl false)
      · obtain ⟨-, rfl⟩ := (C.core_arithmetic_iff_lem_358 R r' r i' i (e a) ω _).1 hu
        exact ⟨.inl (r, i, a), rfl⟩
      · cases hu
    · exact ⟨.inr u, rfl⟩

theorem core_arithmetic_eq_lem_19246 [Nonempty Ω'] {R' : AbsStruct4 κ E Ω'} {R : AbsStruct4 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.coreArithmeticDef_44 R' β = C.coreArithmeticDef_44 R β := by
  have : Nonempty Ω := .map e ‹_›
  refine le_antisymm (C.core_arithmetic_le_of_inj_lem_4 e e.injective (fun q a b => (h q a b).1) β)
    (C.core_arithmetic_le_of_inj_lem_4 e.symm e.symm.injective (fun q a b hab => ?_) β)
  simpa using (h q _ _).2 hab

theorem log_card_eq_lem_32 [Nonempty Ω] [Fintype M] [Nonempty M] (R : AbsStruct4 κ E Ω) {S : Finset (CombinatoricsGraphStruct42 E)}
    (ho : .inl false ∈ S) (β : κ → ℝ) :
    C.coreArithmeticDef_44 (IsCoreArithmeticIffPred70 R S M) β = C.coreArithmeticDef_44 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 : C.coreArithmeticDef_44 (IsCoreArithmeticIffPred70 R S M) β =
      ((C.core_arithmetic_eq_lem_23790 R).cat Sum.isLeft ho m₀).val C.φ _ fun a => C.wt R β a.1 :=
    CoreArithmeticCatNs.matrix_linear_eq_lem_226 _ _ (Sum.elim (fun x => ⟨(.inl (x.1, x.2.1, x.2.2.1), x.2.2.2), .inl rfl⟩)
      fun u => ⟨(.inr u, m₀), .inr rfl⟩) ?hs (by rintro (_ | _) <;> rfl) ?hl (C.abs_exists_lem_436 _)
      (by rintro (_ | _) <;> rfl)
  have h2 := CoreArithmeticCatNs.log_card_eq_lem_16 (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
    (C.abs_exists_lem_436 R) (C.wt R β)
  rw [h1, h2]
  unfold coreArithmeticDef_44
  refine le_antisymm ?_ ?_ <;>
    refine (CoreArithmeticCatNs.core_arithmetic_le_lem_1898 (c := 0) _ _ (C.abs_exists_lem_436 R) ?_).trans (add_zero _).le <;>
    rintro (_ | _) <;> simp [core_arithmetic_eq_lem_23790, wt, IsCardAbsSumLePred2, IsArtinGaloisLtPred2]
  case hs =>
    rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, hm⟩
    · exact ⟨.inl (r, i, ω, m), rfl⟩
    · obtain rfl : m = m₀ := hm.resolve_left (by simp [core_arithmetic_eq_lem_23790, IsCardAbsSumLePred2])
      exact ⟨.inr u, rfl⟩
  case hl =>
    rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') v
    · simp only [CoreArithmeticCatNs.cat, core_arithmetic_eq_lem_23790, Sum.elim_inl, Prod.mk.injEq]
      rw [core_arithmetic_iff_lem_358, core_arithmetic_iff_lem_358, core_arithmetic_iff_lem_444 ho]
      by_cases core_arithmetic_eq_lem_15176 : v ∈ S <;> simp [core_arithmetic_eq_lem_15176, and_assoc]
    all_goals simp [CoreArithmeticCatNs.cat, core_arithmetic_eq_lem_23790, IsCardAbsSumLePred2]

theorem log_sum_eq_lem_22 [Nonempty Ω] (R : AbsStruct4 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (CombinatoricsGraphStruct42 E)) (ho : ∀ k, .inl false ∈ S k)
    {R' : AbsStruct4 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, absDef_532 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.coreArithmeticDef_44 R' β = C.coreArithmeticDef_44 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω with
  | zero =>
    rw [C.core_arithmetic_eq_lem_19246 (R := R) (Equiv.prodUnique Ω _) fun p a b => by simp [h]]
    simp
  | succ q ih =>
    have : ∀ k, Nonempty (Fin (n k)) := fun k => ⟨⟨0, hn k⟩⟩
    let e := (Equiv.prodAssoc Ω (Fin (n 0)) (∀ k : Fin q, Fin (n k.succ))).trans
      ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.core_arithmetic_eq_lem_19246 e (R := R') (R' := fun p => (R' p).comap e) (fun _ _ _ => Iff.rfl),
      ih (IsCoreArithmeticIffPred70 R (S 0) _) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        ?_,
      log_card_eq_lem_32 _ _ (ho 0)]
    · congr 1
      funext i
      rw [Fin.sum_univ_succ, Fintype.card_fin]
      ring
    · rintro p ⟨⟨ω, m⟩, f⟩ ⟨⟨ω', m'⟩, f'⟩
      simp [e, h, Setoid.comap_rel, core_arithmetic_iff_lem_336, Fin.forall_fin_succ, and_assoc]

end CoreArithmeticNs104
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
