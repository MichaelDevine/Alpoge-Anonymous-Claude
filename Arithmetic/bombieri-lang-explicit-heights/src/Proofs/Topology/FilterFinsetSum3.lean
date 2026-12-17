module

public import Proofs.Topology.FilterExpLog6
public import Proofs.Finset.FinsetSumProd3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def aux_sym_229 (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, aux_sym_10363 X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem aux_eq_lem_3366 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : aux_sym_229 a b (.inl v) = a v := rfl
@[simp] theorem aux_eq_lem_7849 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : aux_sym_229 a b (.inr v) = b v := rfl

def auxDef_6712 (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, aux_sym_10363 X X' p where
  toFun a := aux_sym_229 a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_eq_lem_844 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, aux_sym_10363 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (aux_sym_229 a b) := by
  rw [← (auxDef_6712 X X').sum_comp, Fintype.sum_prod_type]; rfl

def aux_decl_828 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, aux_sym_10363 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def auxDef_9584 (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V' X') : AuxStruct302 B (Z × Z') (W × W') (V ⊕ V') (aux_sym_10363 X X') :=
  fun z w => aux_decl_828 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem aux_iff_lem_484 {T : AuxStruct302 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem aux_ne_zero_lem_78 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : aux_decl_828 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨aux_sym_229 a b, mul_ne_zero ha hb⟩

theorem aux_ne_zero_lem_534 {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : auxDef_9584 S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := aux_iff_lem_484.1 hS
  obtain ⟨z', w', b, hb⟩ := aux_iff_lem_484.1 hT
  exact aux_iff_lem_484.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), aux_sym_229 a b, mul_ne_zero ha hb⟩

theorem aux_iff_lem_1009 {T : (∀ v, X v) → ℚ} : AuxStruct302.auxDef_12120 B T ≠ 0 ↔ T ≠ 0 := by
  rw [aux_iff_lem_484, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem aux_eq_zero_lem_967 : AuxStruct302.auxDef_12120 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def sumProdDef_11 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) :
    AuxStruct302 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem aux_lem_18911 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) :
    (sumProdDef_11 f κ c T).AuxNs57 T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem aux_iff_lem_844 {S : AuxStruct302 B Z'' W' V X} {T : AuxStruct302 B Z W V X} : S.AuxNs57 T ↔ ∃ f κ c, S = sumProdDef_11 f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ aux_lem_18911 f κ c T⟩

omit [Fintype Z''] in
theorem aux_eq_lem_11261 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f' κ' c' (sumProdDef_11 f κ c T) = sumProdDef_11 (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext h_step_48239 w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [sumProdDef_11, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem prod_lem_23 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) (z w x) :
    sumProdDef_11 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [sumProdDef_11, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem aux_eq_lem_8256 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c (S + T) = sumProdDef_11 f κ c S + sumProdDef_11 f κ c T := by
  funext z w x
  simp only [sumProdDef_11, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem aux_eq_zero_lem_1833 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    sumProdDef_11 f κ c (0 : AuxStruct302 B Z W V X) = 0 := by
  funext z w x; simp [sumProdDef_11]

theorem aux_eq_lem_11944 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c T = AuxStruct302.auxDef_12120 B (T.aux_decl_17 (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [sumProdDef_11, AuxStruct302.auxDef_12120, AuxStruct302.aux_decl_17]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def aux_decl_667 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : AuxStruct302 B Z W V X) : AuxStruct302 B Z W V'' X'' := fun z w => aux_decl_539 K (T z w)

omit [Fintype Z''] in
theorem aux_eq_lem_1894 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c (aux_decl_667 K T) = aux_decl_667 K (sumProdDef_11 f κ c T) := by
  funext z w x
  simp only [sumProdDef_11, aux_decl_667, aux_decl_539, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def aux_sym_7606 (S : AuxStruct302 B Z'' W' V'' X'') (y' : V'' → P) (T : AuxStruct302 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = aux_decl_667 K (sumProdDef_11 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_zero_lem_1288 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : aux_decl_667 K (0 : AuxStruct302 B Z W V X) = 0 :=
  funext fun _ => funext fun _ => aux_eq_zero_lem_1984 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_lem_10819 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : AuxStruct302 B Z W V X) :
    aux_decl_667 K (S + T) = aux_decl_667 K S + aux_decl_667 K T :=
  funext fun _ => funext fun _ => aux_eq_lem_5916 K _ _

omit [Fintype Z''] in
theorem aux_eq_lem_1372 {U : AuxStruct302 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : AuxStruct302 B Z W V X) : auxDef_9584 U (sumProdDef_11 f κ c T) = sumProdDef_11 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (auxDef_9584 U T) := by
  classical
  funext z w x
  simp only [auxDef_9584, aux_decl_828, sumProdDef_11, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem aux_eq_lem_13306 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    aux_decl_828 U (aux_decl_539 K T) = aux_decl_539 (fun (a : ∀ p, aux_sym_10363 X' X'' p) (b : ∀ p, aux_sym_10363 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (aux_decl_828 U T) := by
  funext a
  simp only [aux_decl_828, aux_decl_539, sum_eq_lem_844, aux_eq_lem_3366, aux_eq_lem_7849, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace aux_sym_7606
variable {S : AuxStruct302 B Z'' W'' V'' X''} {T : AuxStruct302 B Z W V X} {U : AuxStruct302 B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem aux_sym_256 : aux_sym_7606 (0 : AuxStruct302 B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem aux_sym_356 (h : aux_sym_7606 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, aux_eq_zero_lem_1833, aux_eq_zero_lem_1288])

theorem trans (h : aux_sym_7606 S y'' T y) (h' : aux_sym_7606 T y U y') : aux_sym_7606 S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.aux_sym_356 h0
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [aux_eq_lem_1894, aux_eq_lem_11261]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => sum_eq_lem_168 ..⟩

theorem of_prod_lem_4 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      aux_decl_539 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : aux_sym_7606 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, aux_decl_667, aux_decl_539, prod_lem_23, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem aux_sym_724 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : AuxNs1591 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : aux_sym_7606 S y'' T y := by
  classical
  refine of_prod_lem_4 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, aux_decl_539]

theorem aux_lem_10534 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : aux_sym_7606 (aux_decl_667 K T) y'' T y :=
  of_prod_lem_4 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [aux_decl_667]

theorem aux_lem_29641 {S : AuxStruct302 B Z'' W'' V X} (h : S.AuxNs57 T) : aux_sym_7606 S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := aux_iff_lem_844.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [aux_decl_667, aux_decl_539]

theorem aux_lem_24561 {Y : V → Type} {S : AuxStruct302 B Z W V Y} (h : S.AuxNs451 T) : aux_sym_7606 S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = aux_decl_667 (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ aux_lem_10534 (Loc.aux_sym_3100 y L)

theorem aux_lem_17553 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : aux_sym_4249.AuxNs451 S T) :
    aux_sym_7606 (AuxStruct302.auxDef_12120 B S) y (AuxStruct302.auxDef_12120 B T) y :=
  let ⟨L, h⟩ := h; aux_lem_24561 ⟨L, fun _ _ => h⟩

theorem aux_decl_17 (u : B → Z → W) (θ : B → Z → ℚ) : aux_sym_7606 (AuxStruct302.auxDef_12120 B (T.aux_decl_17 u θ)) y T y :=
  aux_lem_29641 (aux_iff_lem_844.2 ⟨_, _, _, (aux_eq_lem_11944 (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem aux_eq_lem_9589 {T' : AuxStruct302 B Z W V X} (h : aux_sym_7606 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ aux_sym_7606 R y'' T y ∧ aux_sym_7606 R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, aux_sym_256, aux_sym_256⟩
  · exact ⟨_, _, by rw [aux_eq_lem_8256, aux_eq_lem_10819], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_lem_226 {ι : Type} (s : Finset ι) {T : ι → AuxStruct302 B Z W V X} (h : aux_sym_7606 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → AuxStruct302 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, aux_sym_7606 (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => aux_sym_256⟩
  refine ⟨fun i => aux_decl_667 K (sumProdDef_11 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_zero_lem_1833, aux_eq_zero_lem_1288]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, aux_eq_lem_8256, aux_eq_lem_10819, ih]

theorem aux_lem_12725 (h : aux_sym_7606 S y'' T y) : aux_sym_7606 (auxDef_9584 U S) (Sum.elim y' y'') (auxDef_9584 U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [auxDef_9584, aux_decl_828])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), AuxNs1591 (Sum.elim y' w) y'
      fun (a : ∀ p, aux_sym_10363 X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), AuxNs1591 (Sum.elim y' w) w
      fun (a : ∀ p, aux_sym_10363 X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).aux_lem_10650 (l y) (l y'')).mul
    (hK.aux_lem_10650 (r y) (r y'')), Eq.trans ?_ (congrArg _ (aux_eq_lem_1372 f κ c T))⟩
  funext z w
  exact aux_eq_lem_13306 ..

theorem aux_lem_32413 : aux_sym_7606 (auxDef_9584 T U) (Sum.elim y y') (auxDef_9584 U T) (Sum.elim y' y) :=
  aux_sym_724 (.prodComm ..) Prod.swap (g := fun a => aux_sym_229 (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem aux_lem_5790 [Fintype W'] (h : aux_sym_7606 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : aux_sym_7606 (auxDef_9584 S U) (Sum.elim y'' y') (auxDef_9584 T U) (Sum.elim y y') :=
  aux_lem_32413.trans (h.aux_lem_12725.trans aux_lem_32413)

end aux_sym_7606

end aux_sym_4249.AuxNs65.AuxNs6390
