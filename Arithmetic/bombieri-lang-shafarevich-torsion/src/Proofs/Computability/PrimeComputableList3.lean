import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.NumberField.NumberFieldMatrixLinearMapMem
import Proofs.Computability.RingHomPrimeComputableEq

namespace aux_sym_3053.U

open AuxNs1944
open AuxNs2092.aux_sym_10572 (aux_sym_6649 aux_sym_4646 computableOptionDef computable_eq_lem_8 iff_of_prime_lem_16 aux_lem_11897)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable aux_sym_4014] (e : AuxNs2209)

abbrev aux_sym_6966 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], aux_sym_6649 l → Prop

abbrev aux_sym_4970 (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], aux_sym_6649 l → PadicAlgCl l

def aux_sym_7622 (P : aux_sym_6966 A) : Prop :=
  ∃ Q : primeDef_38 A, AuxNs344 Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (aux_sym_4646 (e l) V)

def aux_sym_2464 (F : aux_sym_4970 A) : Prop :=
  ∃ G : AuxStruct18 (A × ℕ), AuxNs2075 G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (aux_sym_4646 (e l) V)

variable {e} {P Q : aux_sym_6966 A} {F G : aux_sym_4970 A}
namespace aux_sym_2464

theorem aux_sym_353 (s : ℕ) {i : A → ℕ} (hi : Computable i) : aux_sym_2464 e fun a _ _ V => V s (i a) :=
  ⟨_, AuxNs2075.aux_sym_353 (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [aux_sym_4646]⟩

theorem const {c : A → aux_sym_4014} (hc : Computable c) : aux_sym_2464 e fun a l _ _ => e l (c a) :=
  ⟨_, AuxNs2075.aux_sym_353 (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [aux_sym_4646, computable_eq_lem_8]⟩

theorem aux_sym_256 : aux_sym_2464 e fun (_ : A) _ _ _ => 0 := ⟨_, AuxNs2075.aux_sym_256, fun _ _ _ _ _ => rfl⟩

theorem mul (h : aux_sym_2464 e F) (h' : aux_sym_2464 e G) : aux_sym_2464 e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem sum_of_computable_list_lem {F : aux_sym_4970 (A × B)} (h : aux_sym_2464 e F) {L : A → List B}
    (hL : Computable L) : aux_sym_2464 e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, AuxNs2075.sum_of_computable_list_lem (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem aux_sym_381 {F : aux_sym_4970 (A × B)} (h : aux_sym_2464 e F) {L : A → List B}
    (hL : Computable L) : aux_sym_2464 e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, AuxNs2075.aux_sym_381 (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : aux_sym_2464 e F) (h' : aux_sym_2464 e G) : aux_sym_7622 e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end aux_sym_2464

namespace aux_sym_7622

theorem aux_lem_20008 (h : aux_sym_7622 e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : aux_sym_7622 e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : aux_sym_7622 e P) {g : B → A} (hg : Computable g) : aux_sym_7622 e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem aux_decl_246 (h : aux_sym_7622 e P) : aux_sym_7622 e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.aux_decl_246, fun a l _ V => by simp only [h]⟩

theorem aux_decl_400 (h : aux_sym_7622 e P) (h' : aux_sym_7622 e Q) : aux_sym_7622 e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.aux_decl_400 hg, fun a l _ V => by simp only [h, h']⟩

theorem aux_lem_508 (h : aux_sym_7622 e P) (h' : aux_sym_7622 e Q) : aux_sym_7622 e fun a l _ V => P a l V → Q a l V :=
  (h.aux_decl_400 h'.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : aux_sym_7622 e fun a _ _ _ => q a :=
  ⟨_, AuxNs344.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem mem_of_computable_list_lem_5 {R : A → aux_sym_6966 B} {L : A → List B} (hL : Computable L)
    (h : aux_sym_7622 e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    aux_sym_7622 e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.mem_of_computable_list_lem_5 hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem mem_of_computable_list_lem_2 {R : A → aux_sym_6966 B} {L : A → List B} (hL : Computable L)
    (h : aux_sym_7622 e fun (x : A × B) l _ V => R x.1 x.2 l V) : aux_sym_7622 e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (mem_of_computable_list_lem_5 (R := fun a b l _ V => ¬ R a b l V) hL h.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by simp

theorem lt_of_computable_lem_3 {R : A → aux_sym_6966 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : aux_sym_7622 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : aux_sym_7622 e fun a l _ V => ∀ b < n a, R a b l V :=
  (mem_of_computable_list_lem_5 (aux_sym_7783.aux_lem_230 hn) h).aux_lem_20008 fun _ _ _ _ => by simp

theorem lt_of_computable_lem_6 {R : A → aux_sym_6966 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : aux_sym_7622 e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : aux_sym_7622 e fun a l _ V => ∃ b < n a, R a b l V :=
  (mem_of_computable_list_lem_2 (aux_sym_7783.aux_lem_230 hn) h).aux_lem_20008 fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → aux_sym_6649 l → Prop}
    (h : aux_sym_7622 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    aux_sym_7622 e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : AuxNs344 fun a p _ v => (φ a).aux_sym_305 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).aux_sym_293 + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (aux_sym_7783.add (aux_sym_7783.aux_decl_289 (hφ.comp Computable.fst))
      (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (aux_lem_11897 h1 hr).list_eq_of_computable_lem_2 (aux_sym_7783.aux_decl_289 hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).aux_sym_293 + 1 →
      (∀ i ≤ (φ a).aux_sym_293, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).aux_sym_305 l fun i => aux_sym_387 wl (aux_sym_4646 (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (iff_of_prime_lem_16 _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, aux_eq_lem_5425 h2, aux_sym_4646, h5]
      rfl
    · rw [if_pos (by rfl), eq_of_list_lem_100 _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [aux_sym_4646, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), aux_eq_lem_5425 h2]
      simp [aux_sym_4646, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).aux_sym_293 + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → aux_sym_6649 l → Prop}
    (h : aux_sym_7622 e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    aux_sym_7622 e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ => by simp

theorem aux_sym_7016 (he : AuxNs856 e) (h : aux_sym_7622 e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : AuxNs344 fun a p _ v => (φ a).aux_sym_305 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (aux_sym_7783.aux_lem_18339 (h1.prime_list_exists_lem he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).aux_sym_293 + 1)).map fun i => if i.unpair.1 = 0 then computableOptionDef aux_sym_4014 i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (aux_sym_7783.map (aux_sym_7783.aux_lem_230 (aux_sym_7783.aux_decl_289 (hφ.comp Computable.fst)))
      (aux_sym_7783.aux_lem_591 (aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (iff_of_prime_lem_16 _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, aux_sym_4646]
  rcases i.unpair.1 with _ | s <;> simp

end aux_sym_7622

end aux_sym_3053.U
