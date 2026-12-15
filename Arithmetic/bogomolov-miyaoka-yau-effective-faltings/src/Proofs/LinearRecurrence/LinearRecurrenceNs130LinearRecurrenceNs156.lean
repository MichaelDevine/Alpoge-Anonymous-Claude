import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {g k d : ℕ}

def LinearRecurrenceNs156 (C : CoreArithmeticNs2430 ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : Plane k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → MatrixLinearNs1476 φ f u

theorem convex_measure_eq_lem_4136 {R : Type} [CommRing R] (C : CoreArithmeticNs2430 R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem discr_separable_abs_iff_lem (b : Fin d → ℂ) : (coeff_le_lem_2 b).Separable ↔ (coeff_le_lem_2 b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : coeff_le_lem_2 b = C 1 := by simp [coeff_le_lem_2]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := deg_nat_deg_eq_lem_16 b
    have hpos : 0 < (coeff_le_lem_2 b).degree := natDegree_pos_iff_degree_pos.1 (by rw [coeff_nat_deg_lt_lem]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem LinearRecurrenceNs64.log_sum_ne_zero_lem (cl : LinearRecurrenceNs64) {R : Type} [CommRing R] {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ CoreArithmeticEchelonNs2 k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem LinearRecurrenceNs78.convex_measure_exists_lem_58 (pf : LinearRecurrenceNs78) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → CoreArithmeticNs2430 ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).CoreArithmeticModelNs ∧ (C p).card_le_of_prime_lem_16 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → Plane k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (coeff_le_lem_2 (u p).2).discr) ∈ S ∧ ∀ p ∈ O, LinearRecurrenceNs156 (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : LinearRecurrenceNs156 (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem LinearRecurrenceNs156.convex_measure_mem_lem_14 (cl : LinearRecurrenceNs64) (pf : LinearRecurrenceNs78) {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : Plane k d}
    (hu : LinearRecurrenceNs156 C a a' u) (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs156 C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.log_sum_ne_zero_lem hC hg a
  obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.card_le_of_prime_lem_16 (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (core_arithmetic_eq_lem_15176 φ f hφ hf)]

def IsMvpolyPolyLePred32 (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem LinearRecurrenceNs156.linear_recurrence_eq_lem (cl : LinearRecurrenceNs64) (pf : LinearRecurrenceNs78) {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : Plane k d}
    (hu : LinearRecurrenceNs156 C a a' u) (core_arithmetic_eq_lem_15176 : LinearRecurrenceNs156 C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem hC (hg.trans k.le_succ) a'
  have h : LinearRecurrenceNs156 C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := core_arithmetic_eq_lem_15176 φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.convex_measure_mem_lem_14 cl pf hC hk hg hd core_arithmetic_eq_lem_15176)).2

theorem mvpoly_poly_separable_iff_lem (cl : LinearRecurrenceNs64) (pf : LinearRecurrenceNs78) {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : Plane k d), LinearRecurrenceNs156 C a a' u → ((coeff_le_lem_2 u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (IsMvpolyPolyLePred32 k).range := fun c =>
    (IsMvpolyPolyLePred32 k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (IsMvpolyPolyLePred32 k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.convex_measure_exists_lem_58 (O := univ) ⟨0, trivial⟩ (IsMvpolyPolyLePred32 k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.card_le_of_prime_lem_16)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (coeff_le_lem_2 (w a).2).discr := congrFun hQ a
  rw [hu.linear_recurrence_eq_lem cl pf hC hk hg hd (hw a trivial), discr_separable_abs_iff_lem, ← h, MvPolynomial.aeval_eq_eval]

theorem LinearRecurrenceNs156.linear_recurrence_iff_lem (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (nm : IsSeparableNcardIffPred) {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : Plane k d} (hu : LinearRecurrenceNs156 C a a' u) :
    u.PolynomialRingsNs74 ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.log_sum_ne_zero_lem hC hg a
  obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (convexMeasureDef_662.1 g C hC) hk (hu φ f hφ hf)).1

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
