module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart5

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)]
  [∀ ω, Fintype (P' ω)]

def CoreArithmeticNs2844 (e : TensorLiouvilleTellNs A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω p) * c ω p

theorem CoreArithmeticNs2844.self (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs2844 (fun _ y => y) e.T :=
  fun ω x => (sum_eq_lem_2386 x (e.T ω)).symm

def core_arithmetic_eq_lem_224 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l :=
  Sum.rec x y

theorem core_arithmetic_eq_lem_3156 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x y) :
    (e.mul f).witt_subspace_eq_lem_40 (core_arithmetic_eq_lem_224 e f x y) = e.witt_subspace_eq_lem_40 x + f.witt_subspace_eq_lem_40 y :=
  core_arithmetic_eq_lem_25208 e f _

theorem CoreArithmeticNs2844.mul {e : TensorLiouvilleTellNs A} {f : TensorLiouvilleTellNs B} {n c n' c'} (h : e.CoreArithmeticNs2844 (P := P) n c)
    (h' : f.CoreArithmeticNs2844 (P := P') n' c') :
    (e.mul f).CoreArithmeticNs2844 (P := fun ω => P ω.1 × P' ω.2)
      (fun ω p => core_arithmetic_eq_lem_224 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h ω.1 _) (h' ω.2 _)).trans ?_
  beta_reduce
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_mul_mul_comm, ← prod_lt_lem_8]
  exact congrArg (· * _) (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun H => funext (Sum.rec (congrFun H.1)
    (congrFun H.2)), fun H => H ▸ ⟨rfl, rfl⟩⟩))

theorem CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 [Fintype ι] {a : ι → TensorLiouvilleTellNs A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).CoreArithmeticNs2844 (P := P i) (n i) (c i)) :
    (core_arithmetic_eq_lem_17920 a).CoreArithmeticNs2844 (P := fun ω => P ω.1 ω.2) (fun ω p => IsCoreArithmeticEqPred10 a ω.1 (n ω.1 ω.2 p))
      fun ω => c ω.1 ω.2 := fun ω z =>
  (sum_eq_lem_436 a ω z).trans <| by
    simp_rw [h ω.1 ω.2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ =>
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _).trans (sum_eq_lem_94 _ _)

theorem CoreArithmeticNs2844.core_arithmetic_eq_lem_236 {e e' : TensorLiouvilleTellNs A} {m n c} (h : e.CoreArithmeticNs2844 (P := P) m c) (h' : e'.CoreArithmeticNs2844 n c)
    (diff_det_eq_of_matrix_lem_6 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') →
      m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.witt_subspace_eq_lem_40 (m ω p) ≤ e'.witt_subspace_eq_lem_40 (n ω p)) : e.Loc e' := by
  let R l (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have key : ∀ x ω p, (∀ l, R l x (n ω p)) ↔ x = m ω p := fun x ω p =>
    ⟨fun H => funext fun l => let ⟨ω', p', hn, hx⟩ := H l; hx.trans (diff_det_eq_of_matrix_lem_6 l ω p ω' p' hn).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  have hR : ∀ l, CoreArithmeticClosureNs2 e.d e'.d (e.d l) (R l) := fun l _ _ _ _ hx hx' => by
    simp +contextual only [R, hx l rfl, hx']
  exact Loc.polynomial_rings_prop_of_matrix_lem n c h' (core_arithmetic_mem_lem_1082 e.d R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [h ω x, key])
    fun ω x p _ hK => (key x ω p).1 (core_arithmetic_iff_lem_216.1 hK) ▸ hw ω p

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
