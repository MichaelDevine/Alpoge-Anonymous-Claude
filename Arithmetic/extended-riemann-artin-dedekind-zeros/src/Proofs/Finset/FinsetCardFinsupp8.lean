module
public import Proofs.Finset.FinsetCardSum76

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
  obtain rfl : aux_sym_5959 = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have aux_sym_7699 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (aux_sym_10963 l) fun p => aux_sym_7699 fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => aux_sym_7699)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show aux_sym_7699 _ = aux_sym_7699 _
  congr 2; funext q
  by_cases ha : a = v
  · simp [aux_decl_62, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [aux_decl_62, ha]

lemma aux_eq_lem_12215 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : aux_sym_7418) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma aux_lem_19466 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : aux_sym_7418) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def aux_sym_6061 (p : Prop) : SignType := if p then 1 else 0
lemma aux_eq_lem_10274 (j : ℕ) (p : Prop) : mono j (aux_sym_6061 p, 0) = aux_sym_294 p := by
  rw [aux_lem_19466, aux_sym_6061, aux_sym_294]; split_ifs <;> simp
lemma aux_lem_19814 {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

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
  unfold aux_decl_472; split_ifs
  · refine aux_lem_19814 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [aux_sym_788.aux_sym_102] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma aux_le_lem_480 {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(auxDef_10791 B nm v₀ A v u).2| ≤ D := by
  refine aux_lem_19814 (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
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
  have hinj := aux_lem_11228 nm
  rcases st with i | o
  · have hf : ¬ aux_decl_160 nm (.inl i) fail = 1 := by rw [aux_iff_lem_743]; simp [aux_sym_140]
    simp only [AuxNs6024.aux_sym_7739, auxDef_10705, aux_decl_472, auxDef_10791, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [aux_lem_19466]
    simp_rw [aux_eq_lem_12215 _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ aux_sym_6589 => by simp [aux_sym_6589, aux_lem_19466]) (by simp)]
    simp [aux_sym_788.term, ← Finset.sum_mul, hA]
  · have hf : aux_decl_160 nm (.inr o) fail = 1 := by rw [aux_iff_lem_743]; simp [aux_sym_140]
    simp only [AuxNs6024.aux_sym_7739, auxDef_10705, aux_decl_472, auxDef_10791, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, aux_eq_lem_10274]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (aux_sym_294 (∀ p : (Bool × G) × Y, u (aux_decl_62 fl v p.1, p.2) = 0) : aux_sym_7418) = 1 := by
      simp_rw [prod_eq_lem_128]
      rw [sum_eq_lem_771 (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, aux_eq_lem_14101]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact aux_eq_lem_10274 _ _
    · rfl

lemma sum_eq_zero_lem_45 (j : ℕ) {c : aux_sym_6424 ⊕ AuxStruct196 → F} (hc : ¬ ∃ st, aux_decl_160 nm st = c) (y : H × L → F) :
    ∑ u, (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_7739 fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [AuxNs6024.aux_sym_7739, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [auxDef_10705, auxDef_10791, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, aux_lem_19466]; simp

include hA in
lemma aux_eq_lem_16390 (j : ℕ) (s : optionDef_97) (x : aux_sym_9652 → H × L → F) :
    (auxDef_10705 lo hi B I toX nm v₀ A j).aux_sym_10171 fl κ s x = B.aux_sym_133 lo hi j κ I (fun b => toX (x b)) s := by
  rw [AuxNs6024.aux_sym_10171, sum_prod_lem_3 nm s _ fun b c hc => sum_eq_zero_lem_45 (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => sum_eq_lem_803 (hA := hA) ..)

end
end aux_sym_4249.AuxNs385.AuxNs821
