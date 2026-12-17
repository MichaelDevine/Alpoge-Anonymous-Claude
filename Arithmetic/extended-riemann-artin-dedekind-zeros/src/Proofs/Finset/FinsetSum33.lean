module

public import Proofs.Finset.FinsetSumEq22

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.aux_sym_340
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def AuxNs4866 (e : aux_sym_340 A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, aux_sym_4076 (x = n ω p) * c ω p

theorem AuxNs4866.self (e : aux_sym_340 A) : e.AuxNs4866 (fun _ y => y) e.T :=
  fun ω x => (sum_eq_lem_849 x (e.T ω)).symm

def aux_decl_351 (e : aux_sym_340 A) (f : aux_sym_340 B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem aux_eq_lem_2158 (e : aux_sym_340 A) (f : aux_sym_340 B) (x y) :
    (e.mul f).aux_decl_350 (aux_decl_351 e f x y) = e.aux_decl_350 x + f.aux_decl_350 y :=
  aux_eq_lem_16271 e f _

theorem AuxNs4866.mul {e : aux_sym_340 A} {f : aux_sym_340 B} {n c n' c'} (h : e.AuxNs4866 (P := P) n c)
    (h' : f.AuxNs4866 (P := P') n' c') :
    (e.mul f).AuxNs4866 (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => aux_decl_351 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← aux_eq_lem_3210]
  exact congrArg (· * _) (congrArg aux_sym_4076 (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem AuxNs4866.aux_sym_7739 [Fintype ι] {a : ι → aux_sym_340 A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).AuxNs4866 (P := P i) (n i) (c i)) :
    (aux_sym_7739 a).AuxNs4866 (P := fun ω => P ω.1 ω.2) (fun ω p => aux_sym_240 a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (sum_eq_lem_139 a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_eq_lem_27 _ _)

theorem AuxNs4866.aux_decl_367 {e e' : aux_sym_340 A} {m n c} (h : e.AuxNs4866 (P := P) m c) (h' : e'.AuxNs4866 n c)
    (aux_sym_6395 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.aux_decl_350 (m ω p) ≤ e'.aux_decl_350 (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (aux_sym_6395 l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, AuxNs3781 e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.aux_lem_191 n c h' (aux_mem_lem_2255 e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (aux_iff_lem_373.1 hK) ▸ hw ω p

end aux_sym_4249.AuxNs65.aux_sym_340
