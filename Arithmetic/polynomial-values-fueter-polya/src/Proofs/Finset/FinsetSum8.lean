module

public import Proofs.Finset.ExpFinsetSumEq

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_340
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def AuxNs4866 (e : aux_sym_340 A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, aux_sym_4076 (x = n ω p) * c ω p

theorem AuxNs4866.self (e : aux_sym_340 A) : e.AuxNs4866 (fun _ y => y) e.T := fun ω x => (sum_eq_lem_849 x (e.T ω)).symm

def aux_decl_351 (e : aux_sym_340 A) (f : aux_sym_340 B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem aux_eq_lem_2158 (e : aux_sym_340 A) (f : aux_sym_340 B) (x y) : (e.mul f).aux_decl_350 (aux_decl_351 e f x y) = e.aux_decl_350 x + f.aux_decl_350 y := aux_eq_lem_16271 ..

theorem AuxNs4866.mul {e : aux_sym_340 A} {f : aux_sym_340 B} {n c n' c'} (h : e.AuxNs4866 (P := P) n c) (h' : f.AuxNs4866 (P := P') n' c') :
    (e.mul f).AuxNs4866 (P := fun ω => P ω.1 × P' ω.2) (fun ω p => aux_decl_351 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (aux_eq_lem_3210 _ _).symm.trans (congrArg aux_sym_4076 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem AuxNs4866.aux_sym_7739 [Fintype ι] {a : ι → aux_sym_340 A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).AuxNs4866 (P := P i) (n i) (c i)) :
    (aux_sym_7739 a).AuxNs4866 (P := fun ω => P ω.1 ω.2) (fun ω p => aux_sym_240 a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [sum_eq_lem_139, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (aux_sym_4076 (x = aux_sym_240 a ω.1 _)), sum_eq_lem_27]

theorem AuxNs4866.aux_decl_367 {e e' : aux_sym_340 A} {m n c} (h : e.AuxNs4866 (P := P) m c) (h' : e'.AuxNs4866 n c)
    (aux_sym_6395 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.aux_decl_350 (m ω p) ≤ e'.aux_decl_350 (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (aux_sym_6395 l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.aux_lem_191 n c h' (aux_mem_lem_2255 e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (aux_iff_lem_373.1 hx)
    exact hw ω p

end aux_sym_4249.AuxNs65.aux_sym_340
