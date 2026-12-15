module

public import Proofs.CombinatoricsGraph.HeightTransferConvexMeasureNs1100

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.HeightTransfer
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J]

structure CombinatoricsGraphNs194 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  convexMeasureDef_462 : ∀ b : J → Fin 3 → ℕ, (∀ y, MatrixLinearNs1560 (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma combinatorics_graph_eq_lem_3694 (π : Equiv.Perm J) : Nonempty (CombinatoricsGraphNs194 π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := combinatorics_graph_eq_lem_26 π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace CombinatoricsGraphNs194
variable {π : Equiv.Perm J} (C : CombinatoricsGraphNs194 π) {k : ℕ}

def convexMeasureDef_652 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := normDef_18 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma combinatorics_graph_iff_lem_428 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma combinatorics_graph_iff_lem_166 {s y} (h : C.convexMeasureDef_652 s y) : C.σ s y ≠ y :=
  fun e => by simp [convexMeasureDef_652, e] at h
lemma combinatorics_graph_iff_lem_338 {s y} (h : C.σ s y ≠ y) : C.convexMeasureDef_652 s (C.σ s y) ↔ ¬ C.convexMeasureDef_652 s y := by
  have := (C.combinatorics_graph_iff_lem_428 s y).not.1 h
  simp only [convexMeasureDef_652, C.inv]; omega
lemma combinatorics_graph_ne_lem_54 (s y) : (propIndicator (C.convexMeasureDef_652 s y) + propIndicator (C.convexMeasureDef_652 s (C.σ s y)) : F) = propIndicator (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, core_arithmetic_eq_zero_lem_742 fun r => C.combinatorics_graph_iff_lem_166 r h]
  · rw [core_arithmetic_eq_zero_lem_194 (p := C.σ s y ≠ y) h, core_arithmetic_eq_lem_7614 (C.combinatorics_graph_iff_lem_338 h)]
    by_cases r : C.convexMeasureDef_652 s y <;> simp [r]
lemma combinatorics_graph_le_lem_302 (hk : card J ≤ 2 ^ k) (y b i) : coreArithmeticDef_106 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [coreArithmeticDef_106, CombinatoricsGraphNs194.u]; exact abs_le_lem_134 ((C.lt _ _).trans_le hk)
lemma combinatorics_graph_eq_lem_4164 (hk : card J ≤ 2 ^ k) (e s y b) :
    IsCoreArithmeticLtPred24 e (C.u k y) (some (s, b)) = propIndicator (C.convexMeasureDef_652 s (cond b y (C.σ s y))) := by
  cases b <;> simp [IsCoreArithmeticLtPred24, C.combinatorics_graph_le_lem_302 hk, convexMeasureDef_652, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma combinatorics_graph_iff_lem_334 (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    normDef_18 k (C.a y i) = normDef_18 k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← abs_le_lem_134 ((C.lt y i).trans_le hk), e, abs_le_lem_134 ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma tensor_liouville_lt_lem_10 (s y) : coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s y)) =
    Function.extend e₁ (fun q => normDef_18 k (C.a (cond q.1 (if C.convexMeasureDef_652 s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.convexMeasureDef_652 s y <;>
    simp only [coreArithmeticDef_2874, r, core_arithmetic_eq_zero_lem_910, core_arithmetic_iff_lem_920, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [CombinatoricsGraphNs194.u, C.pos]
lemma combinatorics_graph_iff_lem_226 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s y)) = coreArithmeticDef_2874 e₁ (C.u k z) s (propIndicator (C.convexMeasureDef_652 s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.combinatorics_graph_iff_lem_428 s y).not.1 n
  have := C.combinatorics_graph_iff_lem_338 n
  rw [C.tensor_liouville_lt_lem_10 e₁, C.tensor_liouville_lt_lem_10 e₁]
  refine (funext_iff.trans (cont_le_lem_6 e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.combinatorics_graph_iff_lem_334 hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.convexMeasureDef_652 s y <;> by_cases r2 : C.convexMeasureDef_652 s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end CombinatoricsGraphNs194

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure WittSubspaceNs1054 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma WittSubspaceNs1054.arithmeticAction {c : J → Option (Bool × Fin τ) → F} (h : WittSubspaceNs1054 c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def core_arithmetic_le_lem_12 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × ConvexMeasureNs1100 R w → F) (p : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ
    w) : F :=
  artinGaloisDef_450 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (IsCoreArithmeticLtPred24 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma combinatorics_graph_eq_lem_1044 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    ConvexMeasureNs1100 R w → F}
    (h1 : ∀ j, MatrixLinearNs1560 (Fintype.equivFin J j) (coreArithmeticDef_106 (u j) true) (coreArithmeticDef_106 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : CoreArithmeticInjNs2 (core_arithmetic_le_lem_12 e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [supp_sum_mem_lem] at h3; replace h3 := PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_388 h3
  have abs_exists_lem_148 : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((cont_le_lem_6 e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [core_arithmetic_le_lem_12, artinGaloisDef_450] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.convexMeasureDef_462 fun z => coreArithmeticDef_106 (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show coreArithmeticDef_106 (u (π y)) true = coreArithmeticDef_106 (u y) false from
      funext fun i => congrArg matrixDef_726 (funext fun j => abs_exists_lem_148 y (i, j))] at this
  have hl : ∀ z b i, coreArithmeticDef_106 (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [coreArithmeticDef_106, abs_exists_lem_148, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (core_arithmetic_eq_lem_9354 (hl z b i)) j

lemma combinatorics_graph_eq_lem_2226 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) :
    IsCombinatoricsGraphExistsPred22 (fun p : J × Bool => c p.1 none = 1) (fun p => propIndicator p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (propIndicator (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.arithmeticAction _).1 (by rwa [hi])
  refine (combinatorics_graph_iff_lem_410 (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [CombinatoricsGraphNs194.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.arithmeticAction y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.arithmeticAction y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma combinatorics_graph_iff_lem_250 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (polynomial_rings_eq_lem_1228 : J → V) :
    IsCombinatoricsGraphExistsPred22 (fun y => propIndicator (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => propIndicator (C.convexMeasureDef_652
            s y))
      (fun y => Sum.elim (fun i => (propIndicator (some (s, o) = i) : F)) (coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s
          y)))) polynomial_rings_eq_lem_1228 ↔
    ∀ y, propIndicator (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → polynomial_rings_eq_lem_1228 y = polynomial_rings_eq_lem_1228 (C.σ s y) := by
  have n : ∀ y, propIndicator (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => PlacedTensorLiouville.PlaquetteModels.prod_eq_lem_388 (left_ne_zero_of_mul_eq_one a)
  refine combinatorics_graph_iff_lem_410 (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show propIndicator (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.convexMeasureDef_652 s y <;> simp [r, C.combinatorics_graph_iff_lem_338 (n y a)]
  · rw [← C.combinatorics_graph_iff_lem_226 e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma combinatorics_graph_eq_lem_1276 (hk : card J ≤ 2 ^ k) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    CoreArithmeticInjNs2 (core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m) = propIndicator (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (propIndicator (some (s, o) = i) : F)) (coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [core_arithmetic_le_lem_12, artinGaloisDef_450, C.combinatorics_graph_eq_lem_4164 hk]
  have polynomialRingsDef_692 : ∀ y s o, core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      propIndicator (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [core_arithmetic_le_lem_12, artinGaloisDef_450, C.combinatorics_graph_eq_lem_4164 hk, C.combinatorics_graph_ne_lem_54]
  have sr : ∀ y s o, core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      propIndicator (C.convexMeasureDef_652 s y) := by
    intro y s o; simp [core_arithmetic_le_lem_12, artinGaloisDef_450, C.combinatorics_graph_eq_lem_4164 hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × PolynomialRingsNs1906 R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [supp_sum_mem_lem]; refine core_arithmetic_eq_lem_7614 ((combinatorics_graph_iff_of_inj_lem E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, core_arithmetic_le_lem_12, artinGaloisDef_450] at this ⊢
    first | exact (PlacedTensorLiouville.PlaquetteModels.core_arithmetic_iff_lem_890.1 this.symm).symm | exact (PlacedTensorLiouville.PlaquetteModels.core_arithmetic_iff_lem_890.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, polynomialRingsDef_692, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (cont_le_lem_6 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((combinatorics_graph_iff_lem_250 e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, polynomialRingsDef_692, sr, st] at H1
      exact congrFun ((combinatorics_graph_iff_lem_250 e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact combinatorics_graph_eq_lem_2226 e₂ h C
    simp only [Function.comp_def, E, polynomialRingsDef_692, sr, st]
    refine (combinatorics_graph_iff_lem_250 e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma combinatorics_graph_ne_lem_12 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y s o) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      propIndicator (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [core_arithmetic_le_lem_12, artinGaloisDef_450, C.combinatorics_graph_eq_lem_4164 hk, C.combinatorics_graph_ne_lem_54]
lemma combinatorics_graph_eq_lem_2638 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y s o) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = propIndicator (C.convexMeasureDef_652 s y) := by
  simp [core_arithmetic_le_lem_12, artinGaloisDef_450, C.combinatorics_graph_eq_lem_4164 hk]
lemma combinatorics_graph_eq_lem_5906 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y b) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
