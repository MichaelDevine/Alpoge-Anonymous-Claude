module

public import Proofs.Topology.FilterExpLog6
public import Proofs.Finset.FinsetSumProd12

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

theorem sum_eq_lem_844 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, aux_sym_10363 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (aux_sym_229 a b) := by
  rw [← (auxDef_6712 X X').sum_comp, Fintype.sum_prod_type]; rfl

def aux_decl_828 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, aux_sym_10363 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def auxDef_9584 (S : AuxStruct302 B Z W V X) (T : AuxStruct302 B Z' W' V' X') : AuxStruct302 B (Z × Z') (W × W') (V ⊕ V')
    (aux_sym_10363 X X') :=
  fun z w => aux_decl_828 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem aux_iff_lem_484 {T : AuxStruct302 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem aux_ne_zero_lem_78 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    aux_decl_828 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨aux_sym_229 a b, mul_ne_zero ha hb⟩

theorem aux_ne_zero_lem_534 {S : AuxStruct302 B Z W V X} {T : AuxStruct302 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    auxDef_9584 S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := aux_iff_lem_484.1 hS
  obtain ⟨z', w', x', h'⟩ := aux_iff_lem_484.1 hT
  exact aux_iff_lem_484.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), aux_sym_229 x x', mul_ne_zero h h'⟩

theorem aux_iff_lem_1009 {T : (∀ v, X v) → ℚ} : AuxStruct302.auxDef_12120 B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem aux_eq_zero_lem_967 : AuxStruct302.auxDef_12120 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def sumProdDef_11 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) :
    AuxStruct302 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem aux_lem_18911 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : AuxStruct302 B Z W V X) :
    (sumProdDef_11 f κ c T).AuxNs57 T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem aux_iff_lem_844 {S : AuxStruct302 B Z'' W' V X} {T : AuxStruct302 B Z W V X} : S.AuxNs57 T ↔ ∃ f κ c, S =
    sumProdDef_11 f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact aux_lem_18911 f κ c T

omit [Fintype Z''] in
theorem aux_eq_lem_11261 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f' κ' c' (sumProdDef_11 f κ c T) = sumProdDef_11 (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext h_step_48239 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [sumProdDef_11, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem prod_lem_23 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : AuxStruct302 B Z W V X) (z w x) :
    sumProdDef_11 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [sumProdDef_11]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem aux_eq_lem_8256 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c (S + T) = sumProdDef_11 f κ c S + sumProdDef_11 f κ c T := by
  funext z' w' x
  simp only [sumProdDef_11, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem aux_eq_zero_lem_1833 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    sumProdDef_11 f κ c (0 : AuxStruct302 B Z W V X) = 0 := by
  funext z w x
  simp [sumProdDef_11]

theorem aux_eq_lem_11944 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c T = AuxStruct302.auxDef_12120 B (T.aux_decl_17 (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [sumProdDef_11, AuxStruct302.auxDef_12120, AuxStruct302.aux_decl_17]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def aux_decl_667 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : AuxStruct302 B Z W V X) : AuxStruct302 B Z W V'' X'' := fun z w =>
    aux_decl_539 K (T z w)

omit [Fintype Z''] in
theorem aux_eq_lem_1894 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : AuxStruct302 B Z W V X) :
    sumProdDef_11 f κ c (aux_decl_667 K T) = aux_decl_667 K (sumProdDef_11 f κ c T) := by
  funext z' w' a
  simp only [sumProdDef_11, aux_decl_667, aux_decl_539, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def aux_sym_7606 (S : AuxStruct302 B Z'' W' V'' X'') (y' : V'' → P) (T : AuxStruct302 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = aux_decl_667 K (sumProdDef_11 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_zero_lem_1288 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : aux_decl_667 K (0 : AuxStruct302 B Z W V X) = 0 := by
  funext z w
  exact aux_eq_zero_lem_1984 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem aux_eq_lem_10819 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : AuxStruct302 B Z W V X) :
    aux_decl_667 K (S + T) = aux_decl_667 K S + aux_decl_667 K T := by
  funext z w
  exact aux_eq_lem_5916 K _ _

omit [Fintype Z''] in
theorem aux_eq_lem_1372 {U : AuxStruct302 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : AuxStruct302 B Z W V X) : auxDef_9584 U (sumProdDef_11 f κ c T) = sumProdDef_11 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (auxDef_9584 U T) := by
  funext aux_sym_5578 ww x
  simp only [auxDef_9584, aux_decl_828, sumProdDef_11, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (aux_sym_5578 b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem aux_eq_lem_13306 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    aux_decl_828 U (aux_decl_539 K T) = aux_decl_539 (fun (a : ∀ p, aux_sym_10363 X' X'' p) (b : ∀ p, aux_sym_10363 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (aux_decl_828 U T) := by
  funext a
  simp only [aux_decl_828, aux_decl_539, mul_sum]
  rw [sum_eq_lem_844, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [aux_eq_lem_3366, aux_eq_lem_7849, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace aux_sym_7606
variable {S : AuxStruct302 B Z'' W'' V'' X''} {T : AuxStruct302 B Z W V X} {U : AuxStruct302 B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem aux_sym_256 : aux_sym_7606 (0 : AuxStruct302 B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem aux_sym_356 (h : aux_sym_7606 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [aux_eq_zero_lem_1833, aux_eq_zero_lem_1288])]

theorem trans (h : aux_sym_7606 S y'' T y) (h' : aux_sym_7606 T y U y') : aux_sym_7606 S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact aux_sym_256
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [aux_eq_zero_lem_1833, aux_eq_zero_lem_1288])
  obtain ⟨-, -, x₀, -⟩ := aux_iff_lem_484.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [aux_eq_lem_1894, aux_eq_lem_11261]; exact funext₂ fun z w => sum_eq_lem_168 K K' _⟩

theorem of_prod_lem_4 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      aux_decl_539 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : aux_sym_7606 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, aux_decl_667, aux_decl_539, prod_lem_23, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem aux_sym_724 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : AuxNs1591 y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : aux_sym_7606 S y'' T y := by
  exact of_prod_lem_4 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, aux_decl_539]

theorem aux_lem_10534 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : aux_sym_7606 (aux_decl_667 K T) y'' T y :=
    by
  exact of_prod_lem_4 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [aux_decl_667]

theorem aux_lem_29641 {S : AuxStruct302 B Z'' W'' V X} (h : S.AuxNs57 T) : aux_sym_7606 S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := aux_iff_lem_844.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [aux_decl_667, aux_decl_539]

theorem aux_lem_24561 {Y : V → Type} {S : AuxStruct302 B Z W V Y} (h : S.AuxNs451 T) : aux_sym_7606 S y T y := by
  obtain ⟨L, hL⟩ := h
  exact of_prod_lem_4 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.aux_sym_3100 y L)
    fun z w x => by simp [hL, aux_decl_539, aux_sym_4249.aux_decl_727]

theorem aux_lem_17553 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : aux_sym_4249.AuxNs451 S T) :
    aux_sym_7606 (AuxStruct302.auxDef_12120 B S) y (AuxStruct302.auxDef_12120 B T) y := by
  exact aux_lem_24561 (h.imp fun A hA _ _ => hA)

theorem aux_decl_17 (u : B → Z → W) (θ : B → Z → ℚ) : aux_sym_7606 (AuxStruct302.auxDef_12120 B (T.aux_decl_17 u θ)) y T y := by
  have := aux_lem_29641 (y := y) (aux_lem_18911 (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [aux_eq_lem_11944] at this

theorem aux_eq_lem_9589 {T' : AuxStruct302 B Z W V X} (h : aux_sym_7606 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ aux_sym_7606 R y'' T y ∧ aux_sym_7606 R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, aux_sym_256, aux_sym_256⟩
  exact ⟨_, _, by rw [aux_eq_lem_8256, aux_eq_lem_10819], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_lem_226 {ι : Type} (s : Finset ι) {T : ι → AuxStruct302 B Z W V X}
    (h : aux_sym_7606 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → AuxStruct302 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, aux_sym_7606 (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => aux_sym_256⟩
  refine ⟨fun i => aux_decl_667 K (sumProdDef_11 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, aux_eq_zero_lem_1833, aux_eq_zero_lem_1288]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, aux_eq_lem_8256, aux_eq_lem_10819, ih]

theorem aux_lem_12725 (h : aux_sym_7606 S y'' T y) : aux_sym_7606 (auxDef_9584 U S) (Sum.elim y' y'') (auxDef_9584 U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [auxDef_9584, aux_decl_828])
  rw [show auxDef_9584 U (aux_decl_667 K (sumProdDef_11 f κ c T)) = aux_decl_667 _ (auxDef_9584 U (sumProdDef_11 f κ c T)) from
    funext₂ fun z w => aux_eq_lem_13306 _ K _, aux_eq_lem_1372]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).aux_lem_10650
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.aux_lem_10650 (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem aux_lem_32413 : aux_sym_7606 (auxDef_9584 T U) (Sum.elim y y') (auxDef_9584 U T) (Sum.elim y' y) := by
  exact aux_sym_724 (Equiv.prodComm _ _) Prod.swap
    (g := fun x => aux_sym_229 (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem aux_lem_5790 [Fintype W'] (h : aux_sym_7606 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : aux_sym_7606 (auxDef_9584 S U) (Sum.elim y'' y') (auxDef_9584 T U) (Sum.elim y y') := by
  exact aux_sym_7606.trans aux_lem_32413 (aux_sym_7606.trans (aux_lem_12725 h) aux_lem_32413)

end aux_sym_7606

end aux_sym_4249.AuxNs65.AuxNs6390
