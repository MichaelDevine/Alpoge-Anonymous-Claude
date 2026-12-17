module

public import Proofs.Finset.FinsetCardSum33

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G aux_sym_9652 AuxStruct196 L Y X : Type} [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def AuxNs6664 (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (aux_decl_62 fl v p.1, p.2)) : ℤ)

lemma of_card_lem_83 {Λ : Type} {M : ℕ} {aux_sym_4725 : DecidableEq H} {aux_sym_5959 : Fintype (H × G)}
    {aux_sym_6145 : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @sumProdDef_5 H (H × G) _ aux_sym_4725 aux_sym_5959 aux_sym_6145 (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (aux_sym_10963 : (L → F) → Λ) : AuxNs6664 Y fl (fun y v => aux_sym_10963 fun l => y (v, l)) t := by
  obtain ⟨A, h1, h2⟩ := h
  let aux_sym_7699 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v x w => A v (aux_sym_10963 x) fun p => aux_sym_7699 fun k => w ((decide (p.1 ≠ v), p.2), k), fun y => ?_⟩
  rw [h2]
  refine (sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => aux_sym_7699)) (by simp) fun u _ => ?_).symm
  refine prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ ?_)
  rintro ⟨a, i⟩ ⟨b, hb⟩
  refine congrArg aux_sym_7699 (funext fun k => congrArg u (Prod.ext (Prod.ext ?_ rfl) rfl))
  by_cases ha : a = v
  · simp [aux_decl_62, ha]
  · cases b
    · exact absurd hb ha
    · have : fl i a = v := hb
      subst this
      simp [aux_decl_62, ha]

lemma aux_eq_lem_12215 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : aux_sym_7418) * mono j (1, a) := by
  rcases s with _ | _ | _ <;> simp [mono]
lemma aux_lem_19466 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : aux_sym_7418) := by
  rw [aux_eq_lem_12215]; simp [mono, ← AddMonoidAlgebra.one_def]
def aux_sym_6061 (p : Prop) : SignType := if p then 1 else 0
lemma aux_eq_lem_10274 (j : ℕ) (p : Prop) : mono j (aux_sym_6061 p, 0) = aux_sym_294 p := by
  by_cases h : p <;> simp [aux_lem_19466, aux_sym_6061, h]
lemma aux_lem_19814 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]
  split_ifs
  exacts [hg _, he _]

variable (B : aux_sym_788 X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : AuxStruct50 J z ↪ (AuxStruct196 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def aux_decl_472 (u : (aux_sym_6424 ⊕ AuxStruct196) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (aux_decl_160 nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (aux_sym_6061 (I (toX fun p => u (.inr p))), 0) fun d => B.aux_sym_102 lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def auxDef_10791 (v : H) (u : (aux_sym_6424 ⊕ AuxStruct196) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (aux_decl_160 nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (aux_sym_6061 (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma aux_le_lem_7456 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(aux_decl_472 lo hi B I toX nm u).2| ≤ D := by
  rw [aux_decl_472]
  split_ifs
  · refine aux_lem_19814 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2
      fin_cases c <;> simp [aux_sym_788.aux_sym_102, abs_le] <;> omega
  · simp
lemma aux_le_lem_480 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(auxDef_10791 B nm v₀ A v u).2| ≤ D := by
  refine aux_lem_19814 (fun p : SignType × ℤ => |p.2| ≤ D) ?_ (by simp) _
  rintro (j | o)
  · simp only [Sum.elim_inl]
    split_ifs <;> simp [h]
  · simp

def auxDef_10705 (j : ℕ) : AuxNs6024 H G AuxStruct196 L Y where
  aux_sym_9411 u := mono j (aux_decl_472 lo hi B I toX nm u)
  aux_sym_10369 v u := mono j (auxDef_10791 B nm v₀ A v u)
  good c y h := by simp [aux_decl_472, h, aux_lem_19466]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (aux_decl_62 fl v p.1, p.2)) : ℤ))

include hA in
lemma sum_eq_lem_803 (j : ℕ) (st : AuxStruct50 J z) (y : H × L → F) :
    ∑ u, (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_7739 fl (aux_decl_160 nm st) y u = B.term lo hi j I (toX y) st := by
  simp only [AuxNs6024.aux_sym_7739, auxDef_10705, aux_decl_472, auxDef_10791, Sum.elim_inl, Sum.elim_inr, (aux_lem_11228 nm).extend_apply, aux_iff_lem_743, ← mul_sum]
  rcases st with a | o
  · have : ¬ aux_sym_140 (J := J) (z := z) (.inl a) (.inr true) := fun h => h a rfl
    simp only [this, ite_false, aux_lem_19466, Sum.elim_inl, aux_sym_788.term, hA]
    push_cast
    rw [SignType.coe_one, one_mul, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_congr rfl fun v _ => aux_eq_lem_12215 _ _ _, prod_mul_distrib,
      prod_eq_single (f := fun v => mono j (1, _)) v₀ (fun v _ aux_sym_6589 => by simp [aux_sym_6589, aux_lem_19466]) (by simp)]
    simp
  · have : aux_sym_140 (J := J) (z := z) (.inr o) (.inr true) := nofun
    simp only [this, ite_true, Sum.elim_inr, aux_eq_lem_10274, prod_eq_lem_128]
    have key : ∀ u : (H × G) × Y → F, (∀ v (p : (Bool × G) × Y), u (aux_decl_62 fl v p.1, p.2) = 0) ↔ u = 0 := fun u =>
      ⟨fun h => funext fun q => h q.1.1 ((false, q.1.2), q.2), fun h _ _ => by simp [h]⟩
    simp only [key]
    rw [sum_eq_lem_771 (p := True) (by simp) (by simp), aux_eq_lem_14101, mul_one]
    rcases o with _ | d
    exacts [aux_eq_lem_10274 _ _, rfl]

lemma sum_eq_zero_lem_45 (j : ℕ) {c : aux_sym_6424 ⊕ AuxStruct196 → F} (hc : ¬ ∃ st, aux_decl_160 nm st = c) (y : H × L → F) :
    ∑ u, (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_7739 fl c y u = 0 := by
  refine sum_eq_zero fun u _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v₀) ?_)
  simp only [auxDef_10705, auxDef_10791, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc]
  simp [mono]

include hA in
lemma aux_eq_lem_16390 (j : ℕ) (s : optionDef_97) (x : aux_sym_9652 → H × L → F) :
    (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_10171 fl κ s x = B.aux_sym_133 lo hi j κ I (fun b => toX (x b)) s := by
  rw [AuxNs6024.aux_sym_10171, sum_prod_lem_3 nm s (fun b c => ∑ u, (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_7739 fl c (x b) u)
    fun b c hc => sum_eq_zero_lem_45 lo hi B I toX nm v₀ A fl j hc _]
  simp only [sum_eq_lem_803 lo hi B I toX nm v₀ A fl hA, aux_sym_788.aux_sym_133]

end
end aux_sym_4249.AuxNs385.AuxNs821
