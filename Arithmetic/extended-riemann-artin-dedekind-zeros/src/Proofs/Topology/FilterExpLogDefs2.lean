module

public import Proofs.Topology.TendstoNhdsFilterNeZero
public import Foundations.ConeMultiplicativeWitness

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

theorem aux_lem_31173 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    aux_sym_7606 (aux_sym_5205 B c) y (aux_sym_5205 B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine aux_sym_7606.of_prod_lem_4 (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (AuxNs3781.aux_decl_367 (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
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
    (g := fun a => aux_sym_229 (fun v => a (.inl (.inl v)))
      (aux_sym_229 (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem aux_lem_21252 (S T U : AuxNs12 P B) : (S * (T * U)).Le (S * T * U) :=
  (aux_lem_4876 S _).trans <| (aux_lem_7331 T U S).trans <| (aux_lem_4876 T _).trans <|
    (aux_lem_7331 U S T).trans (aux_lem_4876 U _)

theorem aux_lem_11669 (S T U : AuxNs12 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (aux_lem_21252 S T U).trans <| ((aux_lem_4876 S T).aux_lem_129 U).trans (aux_lem_7331 T S U)

theorem aux_lem_12949 (S : AuxNs12 P B) : (S * 1).Le S :=
  aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem aux_lem_13672 (S : AuxNs12 P B) : S.Le (S * 1) :=
  aux_sym_7606.aux_sym_724 (Equiv.prodPUnit _).symm (·, ()) (g := fun a => aux_sym_229 a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem aux_lem_18351 (S : AuxNs12 P B) : (1 * S).Le S := (aux_lem_4876 1 S).trans (aux_lem_12949 S)
theorem aux_lem_11023 (S : AuxNs12 P B) : S.Le (1 * S) := (aux_lem_13672 S).trans (aux_lem_4876 S 1)

theorem aux_lem_27075 [Nonempty P] (S : AuxNs12 P B) (i c) : (S.aux_sym_152 (aux_sym_201 i c)).Le 1 :=
  (aux_lem_17520 i c S.y Empty.elim).trans (aux_lem_31173 c one_ne_zero _)

theorem aux_sym_95 [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 h
  exact (aux_lem_31173 1 hx _).trans (aux_lem_19014 _ _ _ z w x)

end AuxNs12

structure AuxNs407 (f : AuxNs12 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : AuxNs12 P B) (T T' : AuxStruct302 B S.Z S.W S.V S.X),
    f (S.aux_sym_152 (T + T')) ≤ f (S.aux_sym_152 T) + f (S.aux_sym_152 T')

theorem AuxNs407.congr {f : AuxNs12 P B → ℝ} (h : AuxNs407 f) {S T : AuxNs12 P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem AuxNs407.aux_le_lem_131 [Nonempty P] {f : AuxNs12 P B → ℝ} (h : AuxNs407 f) (S : AuxNs12 P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.aux_sym_152 (∑ i ∈ s, aux_sym_201 i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.aux_sym_152 0) 1 aux_sym_7606.aux_sym_256
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (aux_sym_201 a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, aux_sym_201 i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (AuxNs12.aux_lem_27075 S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← sum_eq_lem_445 S.T, card_univ] at this
  exact this

theorem aux_lem_27741 [Nonempty P] :
    aux_sym_6343.Cone (fun S : AuxNs12 P B => (S.size + 1 : ℝ)) {f | AuxNs407 f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : AuxNs407 g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : AuxNs407 g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : AuxNs407 g) => hg.add S T T') hf⟩
  add f (hf : AuxNs407 f) g (hg : AuxNs407 g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : AuxNs407 f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : AuxNs407 f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.aux_lem_454 S),
    fun U T T' => by
      have e : auxDef_9584 S.T (T + T') = auxDef_9584 S.T T + auxDef_9584 S.T T' := by
        funext z w x; simp only [auxDef_9584, aux_decl_828, Pi.add_apply, mul_add]
      have := hf.add (S * U) (auxDef_9584 S.T T) (auxDef_9584 S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : AuxNs407 f) S T U := hf.congr (AuxNs12.aux_lem_11669 S T U) (AuxNs12.aux_lem_11669 T S U)
  one f (hf : AuxNs407 f) S := hf.congr (AuxNs12.aux_lem_12949 S) (AuxNs12.aux_lem_13672 S)
  aux_sym_2926 f (hf : AuxNs407 f) U := ⟨hf.nonneg U, hf.aux_le_lem_131 U⟩

theorem log_ne_zero_lem [Nonempty P] {G : ℝ} (hG : 0 < G) {g : AuxNs12 P B → ℝ} (h : AuxNs407 g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : AuxNs5882 P B G, ∀ S : AuxNs12 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have aux_sym_8555 : ∀ S : AuxNs12 P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (AuxNs12.aux_sym_95 hS)
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : AuxNs12 P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : AuxNs12 P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (aux_sym_6589 S).trans (if_neg hS)
  have aux_sym_4418 : ∀ S T : AuxNs12 P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (aux_sym_7606.aux_sym_356 hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (aux_sym_8555 S hS)) (h.mono _ _ hST)) hG.le
  have aux_sym_4032 : ∀ S T : AuxNs12 P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (aux_sym_4418 S T h2 (aux_sym_7606.aux_sym_356 h3 hT)) (aux_sym_4418 T S h3 hT)
  have aux_sym_10539 : ∀ S U R : AuxNs12 P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (aux_sym_7606.aux_sym_356 h3 (aux_ne_zero_lem_534 hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (aux_sym_8555 S hS)).ne' (zero_lt_one.trans_le (aux_sym_8555 U hU)).ne',
      mul_add]
  have ex : ∀ S : AuxNs12 P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (aux_sym_8555 S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (aux_sym_6589 _).trans (if_pos rfl)
            res := fun _ hST hS => aux_sym_4418 _ _ (aux_sym_7606.aux_lem_24561 hST) hS
            step := fun _ hST hS => aux_sym_4418 _ _ (aux_sym_7606.aux_lem_29641 hST) hS
            mul := fun y hS hT => aux_sym_10539 _ _ _ (aux_lem_7034 _ _ y) (aux_lem_23280 _ _ y) hS hT
            push := fun f T y hT => by apply aux_sym_4032; exacts [aux_lem_1874 f T y, aux_lem_1794 f T y, hT]
            aux_sym_10984 := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : AuxStruct302.auxDef_12120 B T = 0
    · exact (aux_sym_6589 _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, AuxStruct302.auxDef_12120 B T, y⟩ 1 (aux_sym_7606.of_prod_lem_4 (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (AuxNs3781.aux_decl_367 (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (aux_sym_8555 _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end aux_sym_4249.AuxNs65.AuxNs6390
