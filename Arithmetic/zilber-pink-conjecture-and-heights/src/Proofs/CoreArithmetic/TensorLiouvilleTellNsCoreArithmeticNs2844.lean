module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart5

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def CoreArithmeticNs2844 (e : TensorLiouvilleTellNs A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n ω p) * c ω p

theorem CoreArithmeticNs2844.self (e : TensorLiouvilleTellNs A) : e.CoreArithmeticNs2844 (fun _ y => y) e.T := fun ω x => (sum_eq_lem_2386 x (e.T ω)).symm

def core_arithmetic_eq_lem_224 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem core_arithmetic_eq_lem_3156 (e : TensorLiouvilleTellNs A) (f : TensorLiouvilleTellNs B) (x y) : (e.mul f).witt_subspace_eq_lem_40 (core_arithmetic_eq_lem_224 e f x y) = e.witt_subspace_eq_lem_40 x + f.witt_subspace_eq_lem_40 y := core_arithmetic_eq_lem_25208 ..

theorem CoreArithmeticNs2844.mul {e : TensorLiouvilleTellNs A} {f : TensorLiouvilleTellNs B} {n c n' c'} (h : e.CoreArithmeticNs2844 (P := P) n c) (h' : f.CoreArithmeticNs2844 (P := P') n' c') :
    (e.mul f).CoreArithmeticNs2844 (P := fun ω => P ω.1 × P' ω.2) (fun ω p => core_arithmetic_eq_lem_224 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (prod_lt_lem_8 _ _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem CoreArithmeticNs2844.core_arithmetic_eq_lem_17920 [Fintype ι] {a : ι → TensorLiouvilleTellNs A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).CoreArithmeticNs2844 (P := P i) (n i) (c i)) :
    (core_arithmetic_eq_lem_17920 a).CoreArithmeticNs2844 (P := fun ω => P ω.1 ω.2) (fun ω p => IsCoreArithmeticEqPred10 a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [sum_eq_lem_436, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = IsCoreArithmeticEqPred10 a ω.1 _)), sum_eq_lem_94]

theorem CoreArithmeticNs2844.core_arithmetic_eq_lem_236 {e e' : TensorLiouvilleTellNs A} {m n c} (h : e.CoreArithmeticNs2844 (P := P) m c) (h' : e'.CoreArithmeticNs2844 n c)
    (diff_det_eq_of_matrix_lem_6 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.witt_subspace_eq_lem_40 (m ω p) ≤ e'.witt_subspace_eq_lem_40 (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (diff_det_eq_of_matrix_lem_6 l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.polynomial_rings_prop_of_matrix_lem n c h' (core_arithmetic_mem_lem_1082 e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (core_arithmetic_iff_lem_216.1 hx)
    exact hw ω p

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleTellNs
