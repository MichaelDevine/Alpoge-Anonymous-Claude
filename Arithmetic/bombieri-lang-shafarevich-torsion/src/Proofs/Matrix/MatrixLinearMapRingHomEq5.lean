import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixLinearMap2
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix MvpolyMatrixNs4
set_option linter.unusedSectionVars false
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ → k} {θ : aux_sym_9092 n → k}
  {L : AddSubgroup (aux_sym_9092 n)} {R : Finset (aux_sym_9092 n)}

theorem aux_eq_lem_5700 (h : AuxNs5024 r E θ) : E 0 = 1 := by simpa [h.add, h.one] using (h.add 1 0).symm

theorem aux_eq_lem_5372 (h : AuxNs5024 r E θ) (m : ℕ) (t : ℚ) : E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using aux_eq_lem_5700 h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem aux_eq_lem_14985 (h : AuxNs5024 r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := aux_eq_lem_5372 h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← aux_eq_lem_5700 h]
    congr 1
    push_cast
    ring

theorem of_ring_hom_lem_226 (h : AuxNs5024 r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    AuxNs5024 r (fun t => g (E t)) fun a => g (θ a) :=
  AuxNs5024.aux_lem_51 (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem aux_eq_lem_2777 (m : ℕ) (x : aux_sym_9092 n) : (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem aux_eq_lem_9315 {m : ℕ} (hm : m ≠ 0) (a : aux_sym_9092 n) : ∃ b, a = m • b := ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem eq_of_linear_map_lem_24 (h : AuxNs5024 r E θ) {U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n} {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ AuxStruct291 n → U a - a ∈ AuxStruct291 n) {a : aux_sym_9092 n} (ha : m • a ∈ AuxStruct291 n) :
    ∃ y ∈ AuxStruct291 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + aux_sym_4960 a y) = 1 := by
  obtain ⟨b, rfl⟩ := aux_eq_lem_9315 (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := AuxNs4764.aux_eq_lem_15078 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← aux_eq_lem_14985 h (2 * m ^ 2 * t + s), aux_eq_lem_2777, e2]
  congr 1
  simp only [aux_eq_lem_9959, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem norm_eq_of_prime_lem_11 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) : ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l => h (AuxNs5077.norm_iff_lem_26.1 l))

end aux_sym_9917
