import Proofs.Measure.MeasureIntegralMvpoly13

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6783

variable {Y : Type} {n : ℕ}

private def aux_sym_8086 (M : Subalgebra ℂ (Y → ℂ)) : Subalgebra ℂ (Y → ℂ) where
  carrier := {u | ∃ g ∈ M, (∀ y, g y ≠ 0) ∧ g * u ∈ M}
  mul_mem' := by
    rintro u v ⟨g, hg, hg₀, hu⟩ ⟨k, hk, hk₀, aux_sym_6589⟩
    refine ⟨g * k, mul_mem hg hk, fun y => mul_ne_zero (hg₀ y) (hk₀ y), ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hu aux_sym_6589
  add_mem' := by
    rintro u v ⟨g, hg, hg₀, hu⟩ ⟨k, hk, hk₀, aux_sym_6589⟩
    refine ⟨g * k, mul_mem hg hk, fun y => mul_ne_zero (hg₀ y) (hk₀ y), ?_⟩
    rw [show g * k * (u + v) = k * (g * u) + g * (k * v) by ring]
    exact add_mem (mul_mem hk hu) (mul_mem hg aux_sym_6589)
  algebraMap_mem' c := ⟨1, one_mem _, fun _ => one_ne_zero, mul_mem (one_mem _) (M.algebraMap_mem c)⟩

private theorem le_of_subalgebra_complex_lem (M : Subalgebra ℂ (Y → ℂ)) : M ≤ aux_sym_8086 M :=
  fun _ hu => ⟨1, one_mem _, fun _ => one_ne_zero, mul_mem (one_mem _) hu⟩

private theorem of_subalgebra_complex_lem_5 {M : Subalgebra ℂ (Y → ℂ)}
    (hdom : ∀ f ∈ M, ∀ g ∈ M, f * g = 0 → f = 0 ∨ g = 0) : NoZeroDivisors (aux_sym_8086 M) := by
  constructor
  rintro ⟨u, g, hg, hg₀, hu⟩ ⟨v, k, hk, hk₀, aux_sym_6589⟩ h
  have huv : u * v = 0 := congrArg Subtype.val h
  refine (hdom _ hu _ aux_sym_6589 (by rw [mul_mul_mul_comm, huv, mul_zero])).imp (fun e => ?_) fun e => ?_
  · exact Subtype.ext (funext fun y => (mul_eq_zero.1 (congrFun e y)).resolve_left (hg₀ y))
  · exact Subtype.ext (funext fun y => (mul_eq_zero.1 (congrFun e y)).resolve_left (hk₀ y))

private theorem complex_of_mvpoly_poly_lem_5 {R : Subalgebra ℂ (Y → ℂ)} (τ : Fin n → R) (u : R)
    {P : Polynomial (MvPolynomial (Fin n) ℂ)} (h₀ : ∀ y, P.eval₂ (MvPolynomial.eval fun i => (τ i).1 y) (u.1 y) = 0)
    (h₁ : ∃ y s, P.eval₂ (MvPolynomial.eval fun i => (τ i).1 y) s ≠ 0) :
    IsAlgebraic (Algebra.adjoin ℂ (range τ)) u := by
  let φ : MvPolynomial (Fin n) ℂ →+* Algebra.adjoin ℂ (range τ) :=
    (MvPolynomial.aeval fun i => (⟨τ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (range τ))).toRingHom
  let ev (y : Y) : R →+* ℂ := (Pi.evalRingHom _ y).comp R.val.toRingHom
  have key (y : Y) : (ev y).comp ((algebraMap _ R).comp φ) = MvPolynomial.eval fun i => (τ i).1 y := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_ <;> simp [ev, φ]
  refine ⟨P.map φ, fun e => ?_, Subtype.ext (funext fun y => ?_)⟩
  · obtain ⟨y, s, hs⟩ := h₁
    apply hs
    rw [← key y, ← RingHom.comp_assoc, ← Polynomial.eval₂_map, e, Polynomial.eval₂_zero]
  · change ev y (Polynomial.aeval u (P.map φ)) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, key y]
    exact h₀ y

theorem aux_lem_4896 (M : Subalgebra ℂ (Y → ℂ))
    (hdom : ∀ f ∈ M, ∀ g ∈ M, f * g = 0 → f = 0 ∨ g = 0) (t : Y → Fin n → ℂ) (ht : ∀ i, (fun y => t y i) ∈ M)
    (halg : ∀ f ∈ M, ∃ P : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ y, P.eval₂ (MvPolynomial.eval (t y)) (f y) = 0) ∧ ∃ y s, P.eval₂ (MvPolynomial.eval (t y)) s ≠ 0)
    {f : Fin (n + 1) → Y → ℂ} (hf : ∀ i, f i ∈ M) {h : Y → ℂ} (hh : h ∈ M) (aux_sym_8036 : ∀ y, h y ≠ 0) :
    ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q ≠ 0 ∧ ∀ y, MvPolynomial.eval (fun i => f i y / h y) Q = 0 := by
  have := of_subalgebra_complex_lem_5 hdom
  obtain ⟨-, -, y₀, -⟩ := halg 0 (zero_mem _)
  let τ : Fin n → aux_sym_8086 M := fun i => ⟨fun y => t y i, le_of_subalgebra_complex_lem M (ht i)⟩
  have alg (g) (hg : g ∈ M) : IsAlgebraic (Algebra.adjoin ℂ (range τ)) (⟨g, le_of_subalgebra_complex_lem M hg⟩ : aux_sym_8086 M) :=
    let ⟨_, h₀, h₁⟩ := halg g hg
    complex_of_mvpoly_poly_lem_5 τ _ h₀ h₁
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (range τ)) (aux_sym_8086 M) := by
    constructor
    rintro ⟨u, g, hg, hg₀, hu⟩
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun e => hg₀ y₀ (congrFun (congrArg Subtype.val e) y₀))
      (alg g hg) (alg _ hu)
  let u : Fin (n + 1) → aux_sym_8086 M := fun i => ⟨fun y => f i y / h y, h, hh, aux_sym_8036, by
    convert hf i using 1
    exact funext fun y => mul_div_cancel₀ _ (aux_sym_8036 y)⟩
  have h_step_32633 : ¬ AlgebraicIndependent ℂ u := fun hu => by
    have := hu.cardinalMk_le_trdeg.trans
      ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (range τ)).trans Cardinal.mk_range_le)
    rw [Cardinal.mk_fin, Cardinal.mk_fin, Nat.cast_le] at this
    omega
  rw [algebraicIndependent_iff] at h_step_32633
  push Not at h_step_32633
  obtain ⟨Q, hQ, h_step_38679⟩ := h_step_32633
  refine ⟨Q, h_step_38679, fun y => ?_⟩
  have := congrArg ((Pi.evalAlgHom ℂ (fun _ : Y => ℂ) y).comp (aux_sym_8086 M).val) hQ
  rwa [MvPolynomial.comp_aeval_apply, map_zero, MvPolynomial.aeval_eq_eval] at this

end AuxNs6783

end aux_sym_5167.aux_sym_7962.AuxNs362
