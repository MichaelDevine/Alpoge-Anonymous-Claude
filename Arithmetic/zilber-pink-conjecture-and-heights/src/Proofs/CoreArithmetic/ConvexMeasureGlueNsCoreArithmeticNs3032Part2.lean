module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTellTensorLiouville14Part2
import Proofs.TensorLiouville.TensorLiouvilleNs164TensorLiouville8Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
variable {A B : Type}

structure CoreArithmeticNs3032 (e : TensorLiouvilleTellNs A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace CoreArithmeticNs3032
variable {e e' : TensorLiouvilleTellNs A} {f : TensorLiouvilleTellNs B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem prod_eq_of_matrix_sum_lem (h : CoreArithmeticNs3032 e φ) : TensorLiouvilleNs164.CoreArithmeticNs3032 e φ := ⟨h.one, h.zero, h.wt⟩

theorem core_arithmetic_exists_lem_304 (h : CoreArithmeticNs3032 e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem IsAbsExistsPred156 (h : CoreArithmeticNs3032 e φ) (h' : CoreArithmeticNs3032 e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.polynomial_rings_lt_lem_158 ≤ e'.polynomial_rings_lt_lem_158)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.TensorLiouvilleNs146 e' :=
  TensorLiouvilleNs164.core_arithmetic_prop_lem_2426 h.prod_eq_of_matrix_sum_lem h'.prod_eq_of_matrix_sum_lem hd hφ hw

theorem tensorLiouvilleDef_10 (h : CoreArithmeticNs3032 e φ) (g : B → A) : CoreArithmeticNs3032 (e.tensorLiouvilleDef_10 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : CoreArithmeticNs3032 e φ) (h' : CoreArithmeticNs3032 f ψ) :
    CoreArithmeticNs3032 (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.prod_eq_of_matrix_sum_lem.mul h'.prod_eq_of_matrix_sum_lem
  ⟨H.one, H.zero, H.wt⟩

theorem tensorLiouvilleDef_14 [Fintype A] (h : CoreArithmeticNs3032 e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (convexMeasureDef_462 : ∀ p, A → M p) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs3032 (e.tensorLiouvilleDef_14 M convexMeasureDef_462 q) fun ω => Sum.rec (φ ω) fun p => convexMeasureDef_462 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = convexMeasureDef_462 p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end CoreArithmeticNs3032

theorem tensor_liouville_eq_lem_450 (I : Finset matrixDef_658) (j : ℕ) (x : ConvexMeasureNs406 matrixDef_658) (E : Finset ℝ) :
    CoreArithmeticNs3032 (tensorLiouvilleDef_180 I j x E) fun ω => Option.rec ω fun e => ω.convexMeasureDef_462 (x e) :=
  let H := TensorLiouvilleNs164.tensor_liouville_eq_lem_450 I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem core_arithmetic_eq_lem_7634 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    CoreArithmeticNs3032 (IsTensorLiouvillePropPred10 n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def CombinatoricsGraphNs772 [Fintype A] (e e' : TensorLiouvilleTellNs A) : Prop := e.TensorLiouvilleTellNs2 e' ∧ e'.TensorLiouvilleTellNs2 e

theorem CombinatoricsGraphNs772.up [Fintype A] {e e' : TensorLiouvilleTellNs A} (h : CombinatoricsGraphNs772 e e') (c : ℝ) :
    CombinatoricsGraphNs772 (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem CombinatoricsGraphNs772.mul [Fintype A] [Fintype B] {e e' : TensorLiouvilleTellNs A} {f f' : TensorLiouvilleTellNs B} (h : CombinatoricsGraphNs772 e e')
    (h' : CombinatoricsGraphNs772 f f') : CombinatoricsGraphNs772 (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem core_arithmetic_eq_of_matrix_lem_498 [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → TensorLiouvilleTellNs A} {a a' : ι → TensorLiouvilleTellNs A} (hb : ∀ k, CombinatoricsGraphNs772 (b k) (b' k))
    (ha : ∀ i, CombinatoricsGraphNs772 (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s b a m).ex F G = (poly_exists_lem_16 s b' a' m).ex F G :=
  le_antisymm (tensor_liouville_le_of_matrix_lem_2 F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (tensor_liouville_le_of_matrix_lem_2 F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureGlueNs
