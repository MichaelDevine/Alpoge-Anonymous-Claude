module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleLe

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692

variable {P : Type} [Fintype P]

def CoreArithmeticNs36 (a : CoreArithmeticNs3752) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n p) * c p

theorem CoreArithmeticNs36.IsAbsExistsPred156 {a b : CoreArithmeticNs3752} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ}
    (ha : CoreArithmeticNs36 a n c) (hb : CoreArithmeticNs36 b n' c)
    (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.witt_subspace_eq_lem_40 (n p) ≤ b.witt_subspace_eq_lem_40 (n' p)) : a.TensorLiouvilleNs146 b := by
  unfold CoreArithmeticNs36 at ha hb
  let R : a.V → (∀ v, a.X v) → (∀ v, b.X v) → Prop := fun v x x' =>
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have key : ∀ x p, (∀ v, R v x (n' p)) ↔ x = n p := fun x p =>
    ⟨fun hx => funext fun v => by
      obtain ⟨q, hq, hq'⟩ := hx v
      exact hq.trans (h v q p fun v' hv' => (hq' v' hv').symm),
     fun hx v => ⟨p, by rw [hx], fun _ _ => rfl⟩⟩
  refine Relation.ReflTransGen.single (CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8
    (core_arithmetic_mem_lem_1082 a.y R (fun v x₁ x₂ x₁' x₂' hx hx' => propext (exists_congr fun p =>
      and_congr (by rw [hx v rfl]) (forall₂_congr fun v' hv' => by rw [hx' v' hv'])))
      (P := fun x x' => ∀ v, R v x x') fun _ _ => Iff.rfl) (fun x => ?_) fun x x' hT hK => ?_)
  · simp_rw [ha x, hb, mul_sum, mul_left_comm (polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ v, R v x _))]
    rw [sum_comm]
    simp_rw [sum_eq_lem_94, key]
  · rw [hb] at hT
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
    obtain rfl : x' = n' p := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hp)
    obtain rfl := (key x p).1 (core_arithmetic_iff_lem_216.1 hK)
    exact hw p

theorem CoreArithmeticNs36.IsTensorLiouvillePropPred4 {a : CoreArithmeticNs3752} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : CoreArithmeticNs36 a n c) {M Q : Type}
    [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs36 (a.IsTensorLiouvillePropPred4 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := by
  intro z
  dsimp only [CoreArithmeticNs3752.IsTensorLiouvillePropPred4]
  rw [core_arithmetic_lt_lem_154]
  refine (congrArg (polynomial_rings_prop_of_mvpoly_poly_lem_412 _ * ·) (ha _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← prod_lt_lem_8]
  exact congrArg (fun S => polynomial_rings_prop_of_mvpoly_poly_lem_412 S * c p) (propext ⟨fun ⟨hq, hz⟩ => funext fun t =>
    t.rec (congrFun hz) fun k => (hq k).trans (congrArg r (congrFun hz v₀)),
    by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩)

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem core_arithmetic_eq_lem_868 {a : ι → TensorLiouvilleTellNs A} {ψ : ∀ i, A → ∀ l, (a i).X l}
    (h : ∀ i ω x, (a i).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = ψ i ω)) (α : ι × A) (z) :
    (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).T α z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 a α.1 (ψ α.1 α.2)) := by
  simp only [TensorLiouvilleTellNs.sum_eq_lem_436, h, mul_comm (polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = _)), sum_eq_lem_94]

theorem core_arithmetic_eq_of_matrix_lem_620 (s : ℝ) {b : κ → TensorLiouvilleTellNs A} {a : ι → TensorLiouvilleTellNs A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    CoreArithmeticNs36 (poly_exists_lem_16 s b a m)
      (fun p : κ × ι × A =>
        Sum.rec (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 b p.1 (φ p.1 p.2.2)) (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := by
  classical
  intro x
  have hx : ∀ (E : ∀ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).X l) (F : ∀ l, (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).X l),
      polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = Sum.rec E F) = polynomial_rings_prop_of_mvpoly_poly_lem_412 ((fun l => x (Sum.inl l)) = E) *
        polynomial_rings_prop_of_mvpoly_poly_lem_412 ((fun l => x (Sum.inr l)) = F) := fun E F => by
    rw [← prod_lt_lem_8]
    exact congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨by rintro rfl; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => funext fun t => t.rec (congrFun h1) (congrFun h2)⟩)
  simp_rw [hx]
  simp only [poly_exists_lem_16, CoreArithmeticNs3752.up, core_arithmetic_eq_of_matrix_zmod_lem, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (congrArg₂ (fun u v => m k i * u * v) (core_arithmetic_eq_lem_868 hb (k, ω) fun l => x (Sum.inl l))
      (core_arithmetic_eq_lem_868 ha (i, ω) fun l => x (Sum.inr l))).trans (by ring)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692
