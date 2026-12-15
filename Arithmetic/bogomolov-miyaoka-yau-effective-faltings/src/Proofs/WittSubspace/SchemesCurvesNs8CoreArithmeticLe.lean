import Proofs.MatrixLinear.SchemesCurvesNs8MatrixLinearNs2546
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

open NumberField Module Arithmetic2.V.EffectiveForm

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem core_arithmetic_le_lem_1612 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (primeSum S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (primeSum S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (sums.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem witt_subspace_prop_lem_276 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (h : MarkedHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : MarkedHeightAt g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (core_arithmetic_le_lem_1612 sums F S _ hε hB)⟩

theorem witt_subspace_prop_lem_78 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (h : DivisorHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : DivisorHeightAt g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (core_arithmetic_le_lem_1612 sums F S _ hε hB)⟩

theorem witt_subspace_prop_lem_888 (sums : MatrixLinearNs110.FinPlaceInjStruct4) (core_arithmetic_eq_lem_21702 : ArtinGaloisNs2940) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → MarkedHeightAt g n s (1 / (s + 1)) (G s)) : PairHeightWith G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨witt_subspace_prop_lem_276 sums (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_262 1 s) (hG.core_arithmetic_le_lem_62 (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.log_le_lem_14 (hG.abelian_heights_le_lem_2 b) (hG.log_le_lem_14 b b)) (by norm_num)
  refine witt_subspace_prop_lem_78 sums (core_arithmetic_eq_lem_21702 g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (witt_subspace_prop_lem_276 sums (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem witt_subspace_lt_lem_190 (sums : MatrixLinearNs110.FinPlaceInjStruct4) {G : ℕ → ℕ} (h : PairHeightWith G) : IsWittSubspaceExistsPred318 ∧ IsWittSubspaceExistsPred134 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, witt_subspace_prop_lem_276 sums (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, witt_subspace_prop_lem_78 sums (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8
