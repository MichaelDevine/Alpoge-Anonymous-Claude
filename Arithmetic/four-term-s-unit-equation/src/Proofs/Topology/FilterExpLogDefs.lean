module

public import Proofs.Topology.TendstoNhdsFilterLe13
public import Foundations.ConeMultiplicativeWitnessVariant2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390

structure AuxNs12 (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [zmodDef_169 : Fintype Z]
  [h_step_39159 : Fintype W]
  [fld_298 : Fintype V]
  [fld_386 : DecidableEq V]
  [h_step_24426 : ∀ v, Fintype (X v)]
  T : AuxStruct302 B Z W V X
  y : V → P

attribute [instance] AuxNs12.zmodDef_169 AuxNs12.h_step_39159 AuxNs12.fld_298 AuxNs12.fld_386 AuxNs12.h_step_24426

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem aux_eq_lem_7951 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : AuxStruct302 B Z' W' V' X')
    (S T : AuxStruct302 B Z W V X) : auxDef_9584 U (S + T) = auxDef_9584 U S + auxDef_9584 U T := by
  funext z w x; simp only [auxDef_9584, aux_decl_828, Pi.add_apply, mul_add]

theorem aux_lem_31173 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : aux_sym_7606 (aux_sym_5205 B c) y (aux_sym_5205 B c') y :=
  aux_sym_7606.of_prod_lem_4 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (AuxNs3781.aux_decl_367 (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [aux_sym_5205, AuxStruct302.auxDef_12120, aux_decl_539, h]

namespace AuxNs12

instance : Mul (AuxNs12 P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, aux_sym_10363 S.X T.X, auxDef_9584 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (AuxNs12 P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, aux_sym_5205 B 1, Empty.elim⟩⟩

abbrev aux_sym_152 (S : AuxNs12 P B) (T : AuxStruct302 B S.Z S.W S.V S.X) : AuxNs12 P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : AuxNs12 P B) : Prop := aux_sym_7606 S.T S.y T.T T.y

def size (S : AuxNs12 P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : AuxNs12 P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := aux_sym_7606.trans h h'
theorem Le.aux_lem_454 (h : S.Le T) (U : AuxNs12 P B) : (U * S).Le (U * T) := aux_sym_7606.aux_lem_12725 h
theorem aux_lem_4876 (S T : AuxNs12 P B) : (S * T).Le (T * S) := aux_sym_7606.aux_lem_32413
theorem Le.aux_lem_129 (h : S.Le T) (U : AuxNs12 P B) : (S * U).Le (T * U) := aux_sym_7606.aux_lem_5790 h

theorem aux_lem_7331 (S T U : AuxNs12 P B) : (S * T * U).Le (S * (T * U)) :=
  aux_sym_7606.aux_sym_724 (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => aux_sym_229 (fun v => a (.inl (.inl v))) (aux_sym_229 (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem aux_lem_21252 (S T U : AuxNs12 P B) : (S * (T * U)).Le (S * T * U) :=
  (aux_lem_4876 ..).trans <| ((aux_lem_4876 T U).aux_lem_129 S).trans <| (aux_lem_7331 U T S).trans <|
    (aux_lem_4876 ..).trans ((aux_lem_4876 T S).aux_lem_129 U)

theorem aux_lem_11669 (S T U : AuxNs12 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (aux_lem_21252 ..).trans (((aux_lem_4876 S T).aux_lem_129 U).trans (aux_lem_7331 ..))

theorem aux_lem_12949 (S : AuxNs12 P B) : (S * 1).Le S :=
  aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem aux_lem_13672 (S : AuxNs12 P B) : S.Le (S * 1) :=
  aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => aux_sym_229 a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem aux_lem_18351 (S : AuxNs12 P B) : (1 * S).Le S := (aux_lem_4876 ..).trans (aux_lem_12949 S)
theorem aux_lem_11023 (S : AuxNs12 P B) : S.Le (1 * S) := (aux_lem_13672 S).trans (aux_lem_4876 ..)

theorem aux_lem_27075 [Nonempty P] (S : AuxNs12 P B) (i c) : (S.aux_sym_152 (aux_sym_201 i c)).Le 1 :=
  (aux_lem_17520 i c S.y Empty.elim).trans (aux_lem_31173 c one_ne_zero _)

theorem aux_sym_95 [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := aux_iff_lem_484.1 h
  (aux_lem_31173 1 h _).trans (aux_lem_19014 S.T S.y Empty.elim z w x)

end AuxNs12

structure AuxNs407 (f : AuxNs12 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : AuxNs12 P B) (T T' : AuxStruct302 B S.Z S.W S.V S.X), f (S.aux_sym_152 (T + T')) ≤ f (S.aux_sym_152 T) + f (S.aux_sym_152 T')

theorem AuxNs407.congr {f : AuxNs12 P B → ℝ} (h : AuxNs407 f) {S T : AuxNs12 P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem AuxNs407.aux_le_lem_131 [Nonempty P] {f : AuxNs12 P B → ℝ} (h : AuxNs407 f) (S : AuxNs12 P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.aux_sym_152 (∑ i ∈ t, aux_sym_201 i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.aux_sym_152 0) 1 aux_sym_7606.aux_sym_256
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.aux_lem_27075 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← sum_eq_lem_445] at this

theorem aux_lem_27741 [Nonempty P] : aux_sym_6343.Cone (fun S : AuxNs12 P B => (S.size + 1 : ℝ)) {f | AuxNs407 f} where
  closed := by
    have : {f : AuxNs12 P B → ℝ | AuxNs407 f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : AuxNs12.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : AuxNs12 P B, ⋂ T, ⋂ T', {f | f (S.aux_sym_152 (T + T')) ≤ f (S.aux_sym_152 T) + f (S.aux_sym_152 T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.aux_lem_454 U), fun S T T' => by
    have := hf.3 (U * S) (auxDef_9584 U.T T) (auxDef_9584 U.T T')
    rwa [← aux_eq_lem_7951] at this⟩
  comm f hf S T U := AuxNs407.congr hf (AuxNs12.aux_lem_11669 ..) (AuxNs12.aux_lem_11669 ..)
  one f hf S := AuxNs407.congr hf S.aux_lem_12949 S.aux_lem_13672
  aux_sym_2926 f hf U := ⟨hf.1 U, AuxNs407.aux_le_lem_131 hf U⟩

theorem log_ne_zero_lem [Nonempty P] {G : ℝ} (hG : 0 < G) {g : AuxNs12 P B → ℝ} (h : AuxNs407 g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : AuxNs5882 P B G, ∀ S : AuxNs12 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : AuxNs12 P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (AuxNs12.aux_sym_95 hS))
  have aux_sym_4418 : ∀ S T : AuxNs12 P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (aux_sym_7606.aux_sym_356 H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => aux_sym_4418 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (aux_sym_7606.aux_lem_24561 H) hS,
    fun y H hS => aux_sym_4418 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (aux_sym_7606.aux_lem_29641 H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (aux_ne_zero_lem_132 hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (aux_lem_7034 S T y) (aux_lem_23280 S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (aux_sym_4418 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (aux_lem_1874 f T y) ((aux_lem_1794 f T y).aux_sym_356 hT))
      (aux_sym_4418 ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (aux_lem_1794 f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : AuxNs12.Le ⟨_, _, _, _, AuxStruct302.auxDef_12120 B T, y⟩ 1 :=
      aux_sym_7606.of_prod_lem_4 (T := aux_sym_5205 B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (AuxNs3781.aux_decl_367 (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [aux_sym_5205, AuxStruct302.auxDef_12120, aux_decl_539]
    rw [h.congr this (AuxNs12.aux_sym_95 hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : AuxStruct302 B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end aux_sym_4249.AuxNs65.AuxNs6390
