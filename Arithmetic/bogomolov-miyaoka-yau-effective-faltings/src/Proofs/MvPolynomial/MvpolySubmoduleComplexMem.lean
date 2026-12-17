import Proofs.IntermediateField.IntermediateFieldFinrankLinIndepEq

noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs4505
open AuxNs6291 AuxNs4238 AuxNs916
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem aeval_lem_42 (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (aux_sym_5331 D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold aux_sym_5331
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem aux_lem_27874 (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (h_step_4402 : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (aux_sym_6589 : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (aux_sym_5331 D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [aeval_lem_42]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, aux_sym_6589]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact h_step_4402 p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [AuxNs699 ℂ K] (L : AuxNs2638)
include L

theorem mvpoly_complex_le_lem_18 (hP : auxDef_4562) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, aux_sym_7568 ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : aux_sym_7568 ℂ (MvPolynomial.aeval z (aux_sym_5331 D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨aux_sym_5432, h_step_31328, h_step_37964, h0⟩ := (hPl.le (z 0) (aux_sym_7568 ℂ (z 0))).mp le_rfl
  obtain ⟨aux_sym_10280, h_step_4854, h_step_29419, h1⟩ := (hPl.le (z 1) (aux_sym_7568 ℂ (z 1))).mp le_rfl
  let E : AuxNs84 ℂ K := (D : ℤ) • aux_sym_5432 + (D : ℤ) • aux_sym_10280
  have h_step_11403 : ∀ P, E P = (D : ℤ) * aux_sym_5432 P + (D : ℤ) * aux_sym_10280 P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ aux_sym_5432 P := by simpa using Finsupp.le_def.mp h_step_31328 P
    have a1 : 0 ≤ aux_sym_10280 P := by simpa using Finsupp.le_def.mp h_step_4854 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [h_step_11403]; positivity
  · rw [aux_eq_lem_14604]
    have aux_sym_3389 : aux_sym_5432.aux_sym_377 ≤ n := by have := hz 0; omega
    have aux_sym_8407 : aux_sym_10280.aux_sym_377 ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [aeval_lem_42]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, aux_sym_3668⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 aux_sym_3668
    rw [L.aux_sym_3971 ℂ K]; intro P
    have aux_sym_6713 := aux_lem_27939 L ((L.aux_sym_3971 ℂ K aux_sym_5432 _).mp h0 P) m.1
    have g1 := aux_lem_27939 L ((L.aux_sym_3971 ℂ K aux_sym_10280 _).mp h1 P) m.2
    apply aux_lem_27824 L (aux_sym_1014 L aux_sym_6713 g1)
    have a0 : 0 ≤ aux_sym_5432 P := by simpa using Finsupp.le_def.mp h_step_31328 P
    have a1 : 0 ≤ aux_sym_10280 P := by simpa using Finsupp.le_def.mp h_step_4854 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [h_step_11403]; nlinarith

end aux_sym_5167.aux_sym_7037.AuxNs4505
