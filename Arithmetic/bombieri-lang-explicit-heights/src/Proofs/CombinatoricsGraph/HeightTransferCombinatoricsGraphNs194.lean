module

public import Proofs.CoreArithmetic.HeightTransferConvexMeasureNs1100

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
  obtain ⟨a, σ, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := combinatorics_graph_eq_lem_26 π (Fintype.equivFin J ·) (fun _ _ h => Equiv.injective _ (Fin.ext h))
    fun _ => Fin.is_lt _
  exact ⟨a, σ, a1, a2, a3, fun s y => (polynomial_rings_le_lem_1128 s y).1, fun s y => (polynomial_rings_le_lem_1128 s y).2.1, fun s y => (polynomial_rings_le_lem_1128 s y).2.2.1,
    fun s y => (polynomial_rings_le_lem_1128 s y).2.2.2, polynomial_rings_le_lem_1056⟩

namespace CombinatoricsGraphNs194
variable {π : Equiv.Perm J} (C : CombinatoricsGraphNs194 π) {k : ℕ}

def convexMeasureDef_652 (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := normDef_18 k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma combinatorics_graph_iff_lem_428 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 := ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma combinatorics_graph_iff_lem_166 {s y} (h : C.convexMeasureDef_652 s y) : C.σ s y ≠ y := fun e => by simp [convexMeasureDef_652, e] at h
lemma combinatorics_graph_iff_lem_338 {s y} (h : C.σ s y ≠ y) : C.convexMeasureDef_652 s (C.σ s y) ↔ ¬ C.convexMeasureDef_652 s y := by
  simp only [convexMeasureDef_652, C.inv, Ne, C.combinatorics_graph_iff_lem_428] at h ⊢; omega
lemma combinatorics_graph_ne_lem_54 (s y) : (propIndicator (C.convexMeasureDef_652 s y) + propIndicator (C.convexMeasureDef_652 s (C.σ s y)) : F) = propIndicator (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · have : ¬ C.convexMeasureDef_652 s y := fun t => C.combinatorics_graph_iff_lem_166 t h
    simp [h, this]
  · by_cases t : C.convexMeasureDef_652 s y <;> simp [C.combinatorics_graph_iff_lem_338 h, h, t]
lemma combinatorics_graph_le_lem_302 (hk : card J ≤ 2 ^ k) (y b i) : coreArithmeticDef_106 (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  abs_le_lem_134 ((C.lt (cond b (π⁻¹ y) y) i).trans_le hk)
lemma combinatorics_graph_eq_lem_4164 (hk : card J ≤ 2 ^ k) (e s y b) :
    IsCoreArithmeticLtPred24 e (C.u k y) (some (s, b)) = propIndicator (C.convexMeasureDef_652 s (cond b y (C.σ s y))) := by
  cases b <;> simp [IsCoreArithmeticLtPred24, C.combinatorics_graph_le_lem_302 hk, convexMeasureDef_652, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
lemma combinatorics_graph_iff_lem_226 (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s y)) = coreArithmeticDef_2874 e₁ (C.u k z) s (propIndicator (C.convexMeasureDef_652 s z)) ↔ z = y ∨ z = C.σ s y := by
  have v : ∀ i j i' j', (∀ t, normDef_18 k (C.a i j) t = normDef_18 k (C.a i' j') t) ↔ C.a i j = C.a i' j' := fun i j i' j' => by
    rw [← funext_iff, ← inj_eq_lem_192.eq_iff, abs_le_lem_134 ((C.lt ..).trans_le hk), abs_le_lem_134 ((C.lt ..).trans_le hk)]
  have := C.inv s y; have := C.inv s z; have := C.lead s y; have := C.lead s z; have := C.pos s y
  have := C.pos s z; have := C.combinatorics_graph_iff_lem_428 s y
  have := C.inj y z; have := C.inj y (C.σ s z); have := C.inj (C.σ s y) z; have := C.inj (C.σ s y) (C.σ s z)
  by_cases a : C.convexMeasureDef_652 s y <;> by_cases b : C.convexMeasureDef_652 s z <;>
    simp only [funext_iff, coreArithmeticDef_2874, core_arithmetic_iff_lem_890, a, b, ite_true, ite_false, cont_le_lem_6, Prod.forall, Bool.forall_bool,
      Bool.cond_true, Bool.cond_false, u, v] <;> unfold convexMeasureDef_652 at a b <;> grind

end CombinatoricsGraphNs194

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure WittSubspaceNs1054 (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔ z = π y)

lemma WittSubspaceNs1054.arithmeticAction {c : J → Option (Bool × Fin τ) → F} (h : WittSubspaceNs1054 c π) (y) : c (π y) none = 1 ↔ c y none = 1 :=
  not_iff_not.1 ⟨fun t => by rwa [π.injective (h.idle _ t)] at t, fun t => by rwa [h.idle y t]⟩

def core_arithmetic_le_lem_12 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × ConvexMeasureNs1100 R w → F) (p : (J × PolynomialRingsNs1906 R) × coreArithmeticDef_2398 R τ w) : F :=
  artinGaloisDef_450 e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (IsCoreArithmeticLtPred24 (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma combinatorics_graph_eq_lem_1044 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool × ConvexMeasureNs1100 R w → F}
    (h1 : ∀ j, MatrixLinearNs1560 (Fintype.equivFin J j) (coreArithmeticDef_106 (u j) true) (coreArithmeticDef_106 (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : CoreArithmeticInjNs2 (core_arithmetic_le_lem_12 e₁ e₂ e₃ c u m) ≠ 0) :
    u = C.u k := by
  rw [supp_sum_mem_lem] at h3
  have link : ∀ z p, u (π z) (true, p) = u z (false, p) := fun z p => by
    by_cases t : c z none = 1
    · obtain ⟨⟨j, s⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := prod_eq_lem_388 h3 (z, .inl false) t
      rw [funext_iff] at polynomial_rings_eq_lem_4406 polynomial_rings_exists_lem_690
      rcases s with (_ | _) | s
      · exact absurd rfl polynomial_rings_eq_lem_3516
      · rw [← (h.tag z j t mvpoly_poly_eq_lem_1986).1 fun i => polynomial_rings_eq_lem_4406 (.inr i)]
        exact ((cont_le_lem_6 e₂ (fun p => u z (false, p)) fun p => u j (true, p)).1 polynomial_rings_exists_lem_690 p).symm
      · simpa [core_arithmetic_le_lem_12, artinGaloisDef_450] using polynomial_rings_eq_lem_4406 (.inl none)
    · rw [h.idle z t]; exact h2 z t p
  have := congrFun₂ ((C.convexMeasureDef_462 fun z => coreArithmeticDef_106 (u z) false).1 fun z => by
    convert h1 (π z) using 1; ext; simp only [coreArithmeticDef_106, link])
  ext z ⟨_ | _, i, j⟩
  · exact congrFun (core_arithmetic_eq_lem_9354 (this z i)) j
  · exact (by simpa using link (π⁻¹ z) (i, j) : u z _ = _).trans (congrFun (core_arithmetic_eq_lem_9354 (this _ i)) j)

lemma combinatorics_graph_eq_lem_2226 (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) :
    IsCombinatoricsGraphExistsPred22 (fun p : J × Bool => c p.1 none = 1) (fun p => propIndicator p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (propIndicator (none = i) : F)) fun i => c p.1 (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  refine (combinatorics_graph_iff_lem_410 (fun p => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 (by rintro ⟨y, _ | _⟩ - <;> simp [CombinatoricsGraphNs194.u])
  rintro ⟨y, b⟩ t
  have t' := (h.arithmeticAction (π⁻¹ y)).1 (by simpa using t)
  refine ⟨by cases b; exacts [(h.arithmeticAction y).2 t, t'], by cases b <;> simp, fun ⟨z, b'⟩ t₁ => ?_⟩
  have := h.tag y z t t₁; have := h.tag z y t₁ t; have := h.tag y _ t ((h.arithmeticAction y).2 t)
  have := h.tag z _ t₁ ((h.arithmeticAction y).2 t); have := h.tag _ y t' t; have := h.tag _ z t' t₁
  have := π.injective.eq_iff (a := y) (b := z)
  have : π (π⁻¹ y) = y := by simp
  have : π⁻¹ (π z) = z := by simp
  simp only [Sum.elim_eq_iff, true_and, ← funext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;> grind

lemma combinatorics_graph_iff_lem_250 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (s : Bool) (o : Option R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type} (polynomial_rings_eq_lem_1228 : J → V) :
    IsCombinatoricsGraphExistsPred22 (fun y => propIndicator (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => propIndicator (C.convexMeasureDef_652 s y))
      (fun y => Sum.elim (fun i => (propIndicator (some (s, o) = i) : F)) (coreArithmeticDef_2874 e₁ (C.u k y) s (propIndicator (C.convexMeasureDef_652 s y)))) polynomial_rings_eq_lem_1228 ↔
    ∀ y, propIndicator (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → polynomial_rings_eq_lem_1228 y = polynomial_rings_eq_lem_1228 (C.σ s y) := by
  refine combinatorics_graph_iff_lem_410 (C.σ s) fun y n => ?_
  have n' : C.σ s y ≠ y := prod_eq_lem_388 (left_ne_zero_of_mul_eq_one n)
  refine ⟨?_, ?_, fun z _ => Sum.elim_eq_iff.trans ((and_iff_right rfl).trans (C.combinatorics_graph_iff_lem_226 e₁ hk z n'))⟩
  · rw [C.inv, ne_comm]; cases o; exacts [n, (congrArg _ (t y _ n' rfl)).symm.trans n]
  · by_cases a : C.convexMeasureDef_652 s y <;> simp [C.combinatorics_graph_iff_lem_338 n', a]

lemma combinatorics_graph_eq_lem_1276 (hk : card J ≤ 2 ^ k) (h : WittSubspaceNs1054 c π) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    CoreArithmeticInjNs2 (core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m) = propIndicator (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  rw [supp_sum_mem_lem]
  refine core_arithmetic_eq_lem_7614 ?_
  rw [combinatorics_graph_iff_of_inj_lem (I := fun κ : Option (Bool × Option R) => κ.rec (J × Bool) fun _ => J)
    (fun κ => κ.rec (Prod.map id .inl) fun p y => (y, .inr p))
    (by rintro (_ | _); exacts [Function.injective_id.prodMap Sum.inl_injective, fun _ _ h => congrArg Prod.fst h])
    (by rintro ⟨y, b | p⟩ -; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    (fun κ i κ' i' h => by
      have := congrFun h (.inl κ)
      cases κ <;> cases κ' <;> exact (core_arithmetic_iff_lem_890.1 (this.symm.trans (core_arithmetic_iff_lem_890.2 rfl))).symm), Option.forall]
  refine (and_iff_right (combinatorics_graph_eq_lem_2226 e₂ h C)).trans ?_
  simp only [Function.comp_def, core_arithmetic_le_lem_12, artinGaloisDef_450, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    C.combinatorics_graph_eq_lem_4164 hk, C.combinatorics_graph_ne_lem_54, Prod.forall]
  refine forall_congr' fun s => ⟨fun H y => ?_, fun H o =>
    (combinatorics_graph_iff_lem_250 e₁ hk C m s o (fun y j _ _ => H y _) _).2 fun y _ => by simp only [H y]⟩
  have mask := fun y (n : C.σ s y ≠ y) => (cont_le_lem_6 e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1
    (congrFun ((combinatorics_graph_iff_lem_250 e₁ hk C m s none (by simp) _).1 (H none) y (by simp [n])))
  by_cases n : C.σ s y = y
  · simp [n]
  rintro (j | ⟨j, i⟩)
  · exact mask y n j
  by_cases t : m y (s, .inl j) = 1
  · exact congrFun ((combinatorics_graph_iff_lem_250 e₁ hk C m s j (fun y j' n e => mask y n j') _).1 (H j) y (by simp [n, t])) i
  · exact (sp _ _ _ _ t).trans (sp _ _ _ _ (mask y n j ▸ t)).symm

lemma combinatorics_graph_ne_lem_12 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y s o) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      propIndicator (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp only [core_arithmetic_le_lem_12, artinGaloisDef_450, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.combinatorics_graph_eq_lem_4164 hk, C.combinatorics_graph_ne_lem_54]
lemma combinatorics_graph_eq_lem_2638 (hk : card J ≤ 2 ^ k) (C : CombinatoricsGraphNs194 π) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y s o) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = propIndicator (C.convexMeasureDef_652 s y) := by
  simp only [core_arithmetic_le_lem_12, artinGaloisDef_450, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, C.combinatorics_graph_eq_lem_4164 hk]
lemma combinatorics_graph_eq_lem_5906 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × ConvexMeasureNs1100 R w → F) (y b) :
    core_arithmetic_le_lem_12 e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end PlacedTensorLiouville.PlaquetteModels.HeightTransfer
