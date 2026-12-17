import Proofs.Measure.MeasureMvpolyComplexLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {n : ℕ}

def aux_sym_38 (a : AuxStruct22 (n + 1)) (z : AuxStruct22 n) : AuxStruct22 (n + 1) := Fin.cons (a 0 + ∑ i : Fin n, a i.succ * z i) z

theorem aux_eq_lem_10414 (a : AuxStruct22 (n + 1)) (z : AuxStruct22 n) : Fin.tail (aux_sym_38 a z) = z := by
  simp [aux_sym_38]

theorem complex_deriv_lem_17 (a : AuxStruct22 (n + 1)) : Differentiable ℂ (aux_sym_38 a) := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [aux_sym_38, Fin.cons_zero]; fun_prop
  · simp only [aux_sym_38, Fin.cons_succ]; fun_prop

theorem complex_deriv_lem_71 (z : AuxStruct22 n) : Differentiable ℂ fun a : AuxStruct22 (n + 1) => aux_sym_38 a z := by
  refine differentiable_pi.2 (Fin.cases ?_ fun i => ?_)
  · simp only [aux_sym_38, Fin.cons_zero]; fun_prop
  · simp only [aux_sym_38, Fin.cons_succ]; fun_prop

theorem aux_eq_lem_10412 (ξ : AuxStruct22 (n + 1)) : aux_sym_38 (Pi.single 0 (ξ 0)) (Fin.tail ξ) = ξ := by
  simp [aux_sym_38]

theorem sum_of_complex_lem_17 (a : AuxStruct22 (n + 1)) (u v : AuxStruct22 n) (s : ℂ) : aux_sym_38 a (u + s • v) =
    aux_sym_38 a u + s • (Fin.cons (∑ i : Fin n, a i.succ * v i) v : AuxStruct22 (n + 1)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [aux_sym_38, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_assoc, mul_left_comm]
  · simp [aux_sym_38]

theorem aux_le_lem_6625 (a : AuxStruct22 (n + 1)) (z : AuxStruct22 n) : aux_sym_1914 z ≤ aux_sym_1914 (aux_sym_38 a z) := by
  simp [aux_sym_38, aux_sym_1914, Fin.sum_univ_succ]

theorem aux_le_lem_9245 (a : AuxStruct22 (n + 1)) : ∃ K ≥ (1 : ℝ), ∀ z, 1 + aux_sym_1914 (aux_sym_38 a z) ≤ K * (1 + aux_sym_1914 z) := by
  refine ⟨1 + aux_sym_1914 a, by linarith [aux_sym_6697 a], fun z => ?_⟩
  have h1 : ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ≤
      ∑ j : Fin (n + 1), ‖a j‖ * (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j := by
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    simpa using (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le (a (Fin.succ i)) (z i))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a j‖)
    (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ)
  have h3 : ∑ j, (Fin.cons 1 fun i => ‖z i‖ : Fin (n + 1) → ℝ) j ^ 2 = 1 + aux_sym_1914 z := by
    simp [aux_sym_1914, Fin.sum_univ_succ]
  have h4 : aux_sym_1914 (aux_sym_38 a z) = ‖a 0 + ∑ i : Fin n, a i.succ * z i‖ ^ 2 + aux_sym_1914 z := by
    simp [aux_sym_38, aux_sym_1914, Fin.sum_univ_succ]
  have h5 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [h3] at h5
  rw [h4]
  change _ ≤ aux_sym_1914 a * _ at h5
  linarith

variable {X : Type} (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1))

theorem eval_eq_lem_47 (z : AuxStruct22 n) : MvPolynomial.eval z (U.slice a).Δ = MvPolynomial.eval (aux_sym_38 a z) U.Δ := by
  have : ∀ j, MvPolynomial.eval z ((Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n,
      MvPolynomial.C (a i.succ) * MvPolynomial.X i) MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) j) =
      aux_sym_38 a z j := Fin.cases (by simp [aux_sym_38]) (by simp [aux_sym_38])
  change MvPolynomial.eval z (MvPolynomial.aeval _ U.Δ) = _
  induction U.Δ using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, this]

theorem aux_iff_lem_1057 (x : X) : x ∈ (U.slice a).Ω ↔ x ∈ U.Ω ∧ aux_sym_38 a ((U.slice a).p x) = U.p x := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => (congrFun h 0).symm⟩
  have : aux_sym_38 a ((U.slice a).p x) = Fin.cons (U.p x 0) (Fin.tail (U.p x)) := by
    rw [h]; rfl
  rw [this, Fin.cons_self_tail]

theorem aux_eq_lem_2096 (z : AuxStruct22 n) : (U.slice a).aux_sym_124 z = U.aux_sym_124 (aux_sym_38 a z) := by
  ext x
  simp only [aux_sym_2191.aux_sym_124, mem_inter_iff, aux_iff_lem_1057, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, h'⟩, rfl⟩
    exact ⟨h, h'.symm⟩
  · rintro ⟨h, h'⟩
    have : (U.slice a).p x = z := by
      change Fin.tail (U.p x) = z
      rw [h', aux_eq_lem_10414]
    exact ⟨⟨h, by rw [this, h']⟩, this⟩

theorem aux_lem_14977 [TopologicalSpace X] {O : Set (AuxStruct22 (n + 1))} {σ : AuxStruct22 (n + 1) → X} (h : U.auxDef_2664 O σ) :
    (U.slice a).auxDef_2664 (aux_sym_38 a ⁻¹' O) (σ ∘ aux_sym_38 a) := by
  have hc := (complex_deriv_lem_17 a).continuous
  refine ⟨h.1.preimage hc, h.2.1.comp hc.continuousOn fun _ hz => hz, fun z hz => ?_⟩
  have : σ (aux_sym_38 a z) ∈ (U.slice a).aux_sym_124 z := by
    rw [aux_eq_lem_2096]
    exact h.2.2 _ hz
  exact this

end aux_sym_5167.aux_sym_7962.AuxNs362
