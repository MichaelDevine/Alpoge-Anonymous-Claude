import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.Polynomial.PolyMatrixNeZero
import Proofs.Matrix.MatrixRingHomSubringEq

set_option linter.unusedSectionVars false
open Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917 AuxNs1944 aux_sym_1701.MvpolyMatrixNs4 Polynomial
noncomputable section
namespace aux_sym_4240.K.aux_sym_11009

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem norm_eq_lem_109 [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : aux_sym_9092 n → k} (h : aux_sym_4644 E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, aux_sym_2073 a → ∃ b, 2 • b ∈ AuxStruct291 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : aux_sym_6119 n 4, θ (a + aux_sym_9366 b) ≠ 0) (a : aux_sym_9092 n) : ∃ b : aux_sym_6119 n 4, ‖θ (a + aux_sym_9366 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : aux_sym_6119 n 4 => ‖θ (A + aux_sym_9366 i)‖
  have aux_sym_4537 (A β) (m : 4 • β ∈ AuxStruct291 n) : ‖θ (A + β)‖ ≤ ‖θ (A + aux_sym_9366 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := aux_eq_lem_2046 E m
    simpa [T, u] using (congrArg norm (e θ h.aux_sym_2332 A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : aux_sym_6119 n 4 => aux_mem_lem_1292 four_ne_zero i
  have up {A A'} (l : A - A' ∈ AuxStruct291 n) : ‖θ (A + aux_sym_9366 (ν A))‖ ≤ ‖θ (A' + aux_sym_9366 (ν A'))‖ := by
    convert aux_sym_4537 A' (A - A' + aux_sym_9366 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := aux_ne_zero_lem_1159 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : aux_sym_6119 n N => ‖θ (aux_sym_9366 c + aux_sym_9366 (ν (aux_sym_9366 c)))‖
  have lo (A) (o : N • A ∈ AuxStruct291 n) : ‖θ (aux_sym_9366 c + aux_sym_9366 (ν (aux_sym_9366 c)))‖ ≤ ‖θ (A + aux_sym_9366 (ν A))‖ :=
    (MvpolyMatrixNs52.aux_mem_lem_2344 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • aux_sym_9366 c) (smul_comm N 2 (aux_sym_9366 c) ▸ nsmul_mem (aux_mem_lem_1292 z c) 2)
  generalize aux_sym_9366 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-aux_sym_9366 (ν (2 • B))) (aux_sym_2073.aux_sym_191 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize aux_sym_9366 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ AuxStruct291 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.aux_sym_9317 ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + aux_sym_9366 (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + aux_sym_9366 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := aux_mem_lem_2524 (aux_mem_lem_1292 two_ne_zero b)
      have x₃ := aux_mem_lem_2524 x₁
      have aux_sym_6568 (γ) (o : 4 • γ ∈ AuxStruct291 n) : ‖θ (-(B + γ) + aux_sym_9366 b)‖ ≤ ‖θ (B + aux_sym_9366 (ν B))‖ := by
        rw [← h.aux_sym_2332.even, show -(-(B + γ) + aux_sym_9366 b) = B + (γ - aux_sym_9366 b) by abel]
        exact aux_sym_4537 _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := aux_sym_4537 B (β - δ - x + aux_sym_9366 b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := aux_sym_6568 (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := aux_sym_6568 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem aux_lem_10829 [Field k] {E : ℚ → k} {θ : aux_sym_9092 n → k} (h : aux_sym_4644 E θ) (t : (2 : k) ≠ 0) (s : aux_sym_5458 θ)
    (ne : ∀ a, ∃ b : aux_sym_6119 n 4, θ (a + aux_sym_9366 b) ≠ 0) : AuxNs2836 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (aux_sym_9366 i) ⟨2, aux_mem_lem_1292 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := sum_ne_zero_lem_7 h t ![-a + aux_sym_9366 i, -a + aux_sym_9366 i, aux_sym_9366 i + x, -(aux_sym_9366 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.aux_sym_2332.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end aux_sym_4240.K.aux_sym_11009

end
