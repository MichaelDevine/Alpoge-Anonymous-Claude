module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiSumEq1286

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692

variable {P : Type} [Fintype P]

def CoreArithmeticNs36 (a : CoreArithmeticNs3752) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = n p) * c p

theorem CoreArithmeticNs36.IsAbsExistsPred156 {a b : CoreArithmeticNs3752} {n : P → ∀ v, a.X v} {n' : P → ∀ v, b.X v} {c : P → ℚ} (ha : CoreArithmeticNs36 a n c)
    (hb : CoreArithmeticNs36 b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.witt_subspace_eq_lem_40 (n p) ≤ b.witt_subspace_eq_lem_40 (n' p)) : a.TensorLiouvilleNs146 b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (CoreArithmeticNs3752.core_arithmetic_prop_of_sum_lem_8 (core_arithmetic_mem_lem_1082 a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).IsAbsExistsPred156
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (polynomial_rings_prop_of_mvpoly_poly_lem_412 (∀ v, R v x _)), sum_eq_lem_94, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := core_arithmetic_iff_lem_216.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (core_arithmetic_iff_lem_216.1 hK)
    exact hw p

theorem CoreArithmeticNs36.IsTensorLiouvillePropPred4 {a : CoreArithmeticNs3752} {n : P → ∀ v, a.X v} {c : P → ℚ} (ha : CoreArithmeticNs36 a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlaneR2) :
    CoreArithmeticNs36 (a.IsTensorLiouvillePropPred4 v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (core_arithmetic_lt_lem_154 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((prod_lt_lem_8 _ _).symm.trans (congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem core_arithmetic_eq_lem_868 {a : ι → TensorLiouvilleTellNs A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h : ∀ i ω x, (a i).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = ψ i ω))
    (α : ι × A) (z) : (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).T α z = polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 a α.1 (ψ α.1 α.2)) := by
  simp only [TensorLiouvilleTellNs.sum_eq_lem_436, h, mul_comm (polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = _)), sum_eq_lem_94]

theorem core_arithmetic_eq_of_matrix_lem_620 (s : ℝ) {b : κ → TensorLiouvilleTellNs A} {a : ι → TensorLiouvilleTellNs A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = polynomial_rings_prop_of_mvpoly_poly_lem_412 (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    CoreArithmeticNs36 (poly_exists_lem_16 s b a m)
      (fun p : κ × ι × A => Sum.rec (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 b p.1 (φ p.1 p.2.2)) (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : polynomial_rings_prop_of_mvpoly_poly_lem_412 (z = Sum.rec (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 b k (φ k ω)) (TensorLiouvilleTellNs.IsCoreArithmeticEqPred10 a i (ψ i ω))) =
      (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 b).T (k, ω) (fun l => z (.inl l)) * (TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920 a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((prod_lt_lem_8 _ _).trans (congrArg₂ (· * ·) (core_arithmetic_eq_lem_868 hb _ _) (core_arithmetic_eq_lem_868 ha _ _)).symm)
    refine congrArg polynomial_rings_prop_of_mvpoly_poly_lem_412 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [poly_exists_lem_16, CoreArithmeticNs3752.up, core_arithmetic_eq_of_matrix_zmod_lem, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs692
