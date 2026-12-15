module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CatCoreArithmeticLe
public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42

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

theorem core_arithmetic_iff_lem_444 {R : AbsStruct4 κ E Ω} {S : Finset (CombinatoricsGraphStruct42 E)} (ho : .inl false ∈ S) (i : κ) (p : CombinatoricsGraphStruct42 E)
    (a b : Ω × M) : polynomialRingsDef_34 (IsCoreArithmeticIffPred70 R S M) i p a b ↔ polynomialRingsDef_34 R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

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
  have h_mem_hyp_1784 (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [IsCardAbsSumLePred2, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : polynomialRingsDef_34 R i' p = polynomialRingsDef_34 R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, h_mem_hyp_1784]

theorem inj_abs_eq_lem_6 (R : AbsStruct4 κ E Ω) : Function.Injective (C.IsCardAbsSumLePred2 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.core_arithmetic_iff_lem_358 R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.core_arithmetic_iff_lem_358 R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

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
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem core_arithmetic_le_lem_5950 [Nonempty Ω] (R : AbsStruct4 κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.coreArithmeticDef_44 R β ≤ C.coreArithmeticDef_44 R β' + c := by
  refine CoreArithmeticCatNs.core_arithmetic_le_lem_1898 _ _ (C.abs_exists_lem_436 R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem core_arithmetic_le_of_inj_lem_4 [Nonempty Ω'] {R' : AbsStruct4 κ E Ω'} {R : AbsStruct4 κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.coreArithmeticDef_44 R' β ≤ C.coreArithmeticDef_44 R β := by
  refine CoreArithmeticCatNs.val_le_lem_2 (N := C.core_arithmetic_eq_lem_23790 R) (N' := C.core_arithmetic_eq_lem_23790 R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.abs_exists_lem_436 R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.core_arithmetic_iff_lem_358 R ..).1 hp
      refine (C.core_arithmetic_iff_lem_358 R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.core_arithmetic_iff_lem_358 R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem core_arithmetic_eq_lem_19246 [Nonempty Ω'] {R' : AbsStruct4 κ E Ω'} {R : AbsStruct4 κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.coreArithmeticDef_44 R' β = C.coreArithmeticDef_44 R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.core_arithmetic_le_of_inj_lem_4 e e.injective (fun q a b => (h q a b).1) β)
    (C.core_arithmetic_le_of_inj_lem_4 e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem log_card_eq_lem_32 [Nonempty Ω] [Fintype M] [Nonempty M] (R : AbsStruct4 κ E Ω) {S : Finset (CombinatoricsGraphStruct42 E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.coreArithmeticDef_44 (IsCoreArithmeticIffPred70 R S M) β = C.coreArithmeticDef_44 R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := CoreArithmeticCatNs.log_card_eq_lem_16 (N := C.core_arithmetic_eq_lem_23790 R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.abs_exists_lem_436 R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine CoreArithmeticCatNs.matrix_linear_eq_lem_226 (N := (C.core_arithmetic_eq_lem_23790 R).cat Sum.isLeft ho m₀) (N' := C.core_arithmetic_eq_lem_23790 (IsCoreArithmeticIffPred70 R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.abs_exists_lem_436 _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.core_arithmetic_iff_lem_358 R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.core_arithmetic_iff_lem_358 (IsCoreArithmeticIffPred70 R S M) ..).symm))
        rw [core_arithmetic_iff_lem_444 ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [CoreArithmeticCatNs.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (CoreArithmeticCatNs.core_arithmetic_le_lem_1898 _ _ (C.abs_exists_lem_436 R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [core_arithmetic_eq_lem_23790, wt, IsCardAbsSumLePred2, IsArtinGaloisLtPred2]

theorem log_sum_eq_lem_22 [Nonempty Ω] (R : AbsStruct4 κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (CombinatoricsGraphStruct42 E)) (ho : ∀ k, .inl false ∈ S k) {R' : AbsStruct4 κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, absDef_532 p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.coreArithmeticDef_44 R' β = C.coreArithmeticDef_44 R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.core_arithmetic_eq_lem_19246 (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.core_arithmetic_eq_lem_19246 (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (IsCoreArithmeticIffPred70 R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, core_arithmetic_iff_lem_336, Fin.forall_fin_succ, and_assoc]),
      C.log_card_eq_lem_32 R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end CoreArithmeticNs104
end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs662
