import Proofs.Matrix.MatrixTraceFinrank4
import Proofs.IntermediateField.IntermediateFieldMatrixTrace
import Proofs.Matrix.MatrixComplexFinsetEq6
import Proofs.Matrix.MatrixTraceSubmoduleEq10
import Proofs.Polynomial.PolyMatrixSubmoduleEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem matrix_trace_le_of_card_lem {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ aux_sym_3620.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), aux_sym_7418 c Q χ → 0 < ν → (matrixDef_73 A)ᵀ * Q = ε • (Q * matrixDef_73 A) →
    ε * (matrixDef_73 A * matrixDef_73 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, aux_sym_8407, H⟩ := aux_lem_13601 κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := aux_lem_13454 κ c hc R₀ hR hκ hcR
  refine ⟨C, aux_sym_8407, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem aux_lem_20393 (aux_sym_7098 : aux_sym_9301) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ aux_sym_3620.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), aux_sym_7418 c Q χ → aux_sym_7418 c Q' χ' → 0 < ν → Q * matrixDef_73 B' = (Q' * matrixDef_73 B)ᵀ →
    2 * (matrixDef_73 B' * matrixDef_73 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, aux_sym_8407, H⟩ := matrix_trace_le_of_card_lem (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, aux_sym_8407, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : matrixDef_73 (fromBlocks 0 B' B 0) = fromBlocks 0 (matrixDef_73 B') (matrixDef_73 B) 0 := by
    simp [matrixDef_73, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((aux_sym_7098 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (matrixDef_73 B), two_mul] using h2

end

theorem aux_le_lem_792 (aux_sym_7098 : aux_sym_9301) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ aux_sym_3620.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : aux_sym_3628 g,
    AuxNs143 c τ → ∃ χ, aux_sym_7418 c' (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ)⁻¹) χ := by
  obtain ⟨a, aux_sym_8407, ha, H⟩ := aux_lem_20946 g c hc R₀ hR hκ hcR
  obtain ⟨b, aux_sym_6691, hb, H'⟩ := aux_lem_13454 (aux_sym_6975 g) a ha _ (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_1244 hR hκ)) aux_sym_8407
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  have := lt_min ha hb
  exact ⟨_, aux_sym_3620.aux_decl_526 (k := 3) hR (by have := aux_sym_3620.aux_le_lem_6840 (aux_sym_3620.aux_le_lem_10282 (k := 3) aux_sym_8407) (aux_sym_3620.aux_le_lem_10282 aux_sym_6691); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    pow_pos this 2, fun τ h => ⟨_, ((aux_sym_7098 _ _ _ _ _ this ((aux_sym_7098 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((aux_sym_7098 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem aux_lem_9266 (h1 : AuxNs382) (h2 : AuxNs459) (h5 : aux_sym_3740) (aux_sym_7098 : aux_sym_9301) : auxDef_11384 := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', aux_sym_8407, hc', w⟩ := aux_le_lem_792 (g := g) aux_sym_7098 hc hR hκ hcR
  obtain ⟨C, aux_sym_6691, H⟩ := aux_lem_20393 (κ := aux_sym_6975 g × aux_sym_6975 g) aux_sym_7098 hc' (hR.E 4) (aux_sym_3620.up (aux_sym_3620.card_le_lem_36 hR hκ)) aux_sym_8407
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_6691
  refine ⟨C * (2 * (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1)), aux_sym_3620.aux_le_lem_9081 (k := 11) hR (aux_sym_3620.aux_le_lem_10282 aux_sym_6691) (by positivity) (by have := aux_sym_3620.up (k := 11) (aux_sym_3620.aux_sym_3651 hR hκ); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear aux_sym_8407 aux_sym_6691 hcR hκ hR
  obtain ⟨χ, aux_sym_3055⟩ := w τ r
  obtain ⟨χ', aux_sym_2416⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ : (∀ Y, aux_sym_387 (matrixDef_73 v) Y ∈ aux_sym_4713 𝔷) ∧ (∀ Y ∈ aux_sym_4713 𝔷, aux_sym_387 (matrixDef_73 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (aux_sym_387 (matrixDef_73 v) Y * Z).trace = (Y * aux_sym_387 (matrixDef_73 v) Z).trace) ∧ _ := q D v p
  have aux_sym_1531 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have aux_sym_6806 : ∀ P Q : AuxNs196 g ℤ, matrixDef_73 (P ⊗ₖ Qᵀ) = matrixDef_73 P ⊗ₖ (matrixDef_73 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have aux_sym_7635 := aux_eq_lem_446 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (aux_sym_6975 g × aux_sym_6975 g) + 1) * D ^ 2) aux_sym_3055 aux_sym_2416 (by positivity) (eq_of_trace_lem fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← aux_eq_lem_10370 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), aux_lem_29827, aux_eq_lem_597, transpose_transpose, ← mul_assoc C] at this
  · simp only [aux_eq_lem_13430, aux_sym_6806, aux_lem_29827, aux_eq_lem_597, transpose_transpose]
    rw [aux_decl_76 h1 r.1 (aux_lem_26271 hz.2.1 (aux_sym_1323 _)), aux_decl_76 h1 r'.1 (aux_lem_25237 γ (aux_lem_26271 hz.2.1 (aux_sym_1323 _))), aux_eq_lem_16387 h2 γ hw.1]
    have k : ∀ W ∈ aux_sym_4713 𝔷, (aux_sym_822 τ' - aux_sym_822 τ) * W = W * (aux_sym_822 τ' - aux_sym_822 τ) := fun W hW => aux_lem_21089 (fun B hB =>
      (aux_lem_21089 (fun A hA => by rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, hc A hA B hB]) hw.2).symm) hW
    have aux_sym_5336 : ∀ W ∈ aux_sym_4713 𝔷, aux_sym_822 τ' * W * aux_sym_822 τ' = aux_sym_822 τ * W * aux_sym_822 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - aux_sym_822 τ' * k W hW +
        k W hW * aux_sym_822 τ' - k _ (aux_mem_lem_1057 hz hW)
    have aux_sym_5555 : ∀ Y Z, D * (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Y * aux_sym_822 τ * Z).trace =
        (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Y * (aux_sym_822 τ * aux_sym_387 (matrixDef_73 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← aux_sym_4257, aux_sym_1492 _ (q0 _ (aux_sym_1323 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ aux_sym_1531.ne' ?_
    rw [aux_sym_5555, trace_mul_comm, ← aux_sym_5555, ← aux_sym_5336 _ (aux_sym_1323 Y), ← mul_assoc _ _ (matrixDef_73 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * matrixDef_73 γ⁻¹.1 * matrixDef_73 γ.1 = x from fun x => by
      rw [mul_assoc, aux_sym_7635, mul_one]]
  · have e : matrixDef_73 v * matrixDef_73 v = (D : ℝ) • matrixDef_73 v := Matrix.ext fun p q => by
      rw [← aux_eq_lem_10370 (matrixDef_73 v * matrixDef_73 v), aux_lem_29827, aux_sym_1492 _ (aux_sym_1323 _), Matrix.smul_apply, aux_eq_lem_10370, Matrix.smul_apply]
    have := aux_decl_110 (P := (D : ℝ)⁻¹ • matrixDef_73 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ aux_sym_1531.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ aux_sym_1531] at this
    rw [aux_eq_lem_13430, aux_eq_lem_13430, aux_sym_6806, aux_sym_6806, mul_assoc (matrixDef_73 v), ← mul_assoc _ _ (matrixDef_73 v), ← mul_kronecker_mul,
      ← transpose_mul, aux_sym_7635, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this aux_sym_1531.le]

theorem aux_le_lem_2318 (h1 : AuxNs382) (h3 : aux_sym_6390) (h4 : aux_sym_1764) (d1 : auxDef_7556) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_4651 : auxDef_6398) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ aux_sym_3620.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → AuxNs143 c τ → aux_sym_5787 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), aux_sym_5787 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, aux_sym_2941 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ aux_sym_4713 𝔷) ∧ AuxNs313 (aux_sym_212 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, h_step_39726, H⟩ := aux_sym_4651 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_step_6302, Z⟩ := aux_sym_619 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, aux_sym_7098, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, aux_sym_3620.aux_sym_302 (k := 13) hR (by have := aux_sym_3620.up (k := 13) h_step_6302; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear h_step_39726 h_step_6302 hcR hκ hR
  obtain ⟨𝔷, aux_sym_7014, aux_sym_2634⟩ := aux_sym_7098 (aux_sym_212 𝔫)
  have n' : aux_sym_5787 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (aux_eq_lem_7561 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (aux_lem_33201 hA.1), (aux_sym_2634 _).2 fun B hB => by
      have k := (aux_sym_2634 _).1 (aux_lem_33201 hA.2)
      linear_combination (norm := noncomm_ring) aux_sym_822 τ * k B hB - k B hB * aux_sym_822 τ -
        aux_lem_21089 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, aux_sym_8407, aux_sym_6691⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * aux_sym_345 _ + aux_sym_345 _ * A = 0
      rw [← zero_sub, aux_eq_lem_11200, aux_sym_9508, show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, aux_sym_2941]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (aux_sym_7014 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have aux_sym_9368 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((aux_sym_7014 B).1 hB.2 A hA).symm, fun Y aux_sym_2778 y2 => (aux_eq_lem_7561 h4 _ _).ge
    ⟨(s2 Y).2 aux_sym_2778, (aux_sym_2634 Y).2 y2⟩, aux_sym_8407, aux_sym_6691.trans (up aux_sym_9368 (by positivity) (up aux_sym_9368 (by positivity)
      (up aux_sym_9368 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem aux_lem_7534 (h1 : AuxNs382) (h2 : AuxNs459) (h3 : aux_sym_6390) (h4 : aux_sym_1764) (h5 : aux_sym_3740) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004)
    (aux_sym_2767 : aux_sym_3620.auxDef_8300) (d1 : auxDef_7556) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_4651 : auxDef_6398) (ta : auxDef_11384) (tb : auxDef_8974) : traceFinsetCardDef :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, h_step_31829, Ha⟩ := aux_le_lem_2318 (g := g) h1 h3 h4 d1 aux_sym_619 aux_sym_4651 hc hR hκ hcR
  obtain ⟨C1, h_step_39726, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨aux_sym_2246, h_step_6302, H2⟩ : ∃ C : ℝ, C ≤ aux_sym_3620.E 12 R₀ ∧ aux_sym_3620.AuxNs3778 g c C := ⟨_, le_rfl, aux_sym_2767 g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', h_step_31205, hc', w⟩ := aux_lem_20946 g c hc R₀ hR hκ hcR
  obtain ⟨aux_sym_6164, h_step_55954, aux_sym_5587⟩ := aux_lem_13601 (aux_sym_6975 g) c' hc' _ (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_1244 hR hκ)) h_step_31205
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_55954
  obtain ⟨k, h_step_25527, hk⟩ : ∃ k : ℕ, k ≤ aux_sym_3620.E 12 R₀ ∧ max (max C1 aux_sym_2246) (max aux_sym_6164 1) < 2 ^ k := ⟨_, le_rfl,
    aux_sym_3620.aux_lt_lem_881 (max_le (max_le h_step_39726 h_step_6302) (max_le (aux_sym_3620.aux_le_lem_10282 h_step_55954) (inv_one.symm.trans_le (hR.E 12).aux_le_lem_125)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((aux_sym_6975 g × aux_sym_6975 g) × aux_sym_6975 g × aux_sym_6975 g ⊕ (aux_sym_6975 g × aux_sym_6975 g) × aux_sym_6975 g × aux_sym_6975 g ⊕ aux_sym_6975 g × aux_sym_6975 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, aux_sym_3620.aux_sym_302 (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := aux_sym_3620.up (k := 14) h_step_25527; have := aux_sym_3620.aux_sym_8093 14 hκ; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), fun τ X Y r => ?_⟩
  clear h_step_31829 h_step_39726 h_step_6302 h_step_31205 h_step_55954 h_step_25527 hcR hκ hR
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : aux_sym_3628 g) =>
    ∃ 𝔩, aux_sym_5787 𝔩 p ∧ AuxNs244 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      AuxNs2409 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • aux_sym_822 p - aux_sym_387 (matrixDef_73 (of fun i j => d (some (.inl (i, j))))) (aux_sym_822 τ) ∈ aux_sym_4713 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ ⟨h_step_24355, aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_4065⟩
    obtain rfl := le_antisymm (aux_le_lem_3912 h3 h5 p1 aux_sym_1323 p2 aux_sym_1492) (aux_le_lem_3912 h3 h5 aux_sym_1323 p1 aux_sym_1492 p2)
    refine tb g 𝔩 _ q p aux_sym_1323 ⟨p1.1, ((aux_sym_4713 𝔩).smul_mem_iff aux_sym_2364).1 ?_⟩ aux_sym_4257 aux_sym_838
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_7726 aux_sym_4065)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have aux_sym_2679 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3415 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, aux_sym_7014, aux_sym_2634, aux_sym_6603, h_step_14060, h_step_36088⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, aux_sym_2167⟩ := ((h5 g 𝔷 τ aux_sym_7014).2.2.2.1 D).1 h_step_14060
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, aux_sym_4629⟩ := a1 𝔫
  obtain ⟨-, a3, aux_sym_6438⟩ := a2 _ _ aux_sym_4629
  have n' := (aux_sym_6438 τ' hw.1).1 ((h_step_256 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', aux_sym_8407, aux_sym_6691⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := aux_lem_10769 h2 aux_sym_4629 hw.1 p
  refine aux_sym_7370 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, aux_sym_6691⟩, p', by simpa using h_step_14060.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_step_36088.trans (pow_le_pow_right₀ x1 a.le_succ)
    have aux_sym_7858 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans aux_sym_7858)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 aux_sym_7014 aux_sym_2634 hw r' aux_sym_2167 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← aux_eq_lem_597, ← aux_lem_29827, aux_eq_lem_10370] at this
    · exact fin (aux_sym_8407 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ aux_sym_2679 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := aux_lem_26271 n'.2.1 (aux_lem_33201 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [aux_eq_lem_6066] at s s'
      have e : (matrixDef_73 (γ.1 * t * γ⁻¹.1))ᵀ * aux_sym_9137 (aux_sym_47 γ.1 τ') =
          -(aux_sym_9137 (aux_sym_47 γ.1 τ') * matrixDef_73 (γ.1 * t * γ⁻¹.1)) := by
        rw [aux_sym_9137]
        linear_combination (norm := noncomm_ring) -(s * aux_sym_822 (aux_sym_47 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (aux_sym_5587 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans aux_sym_7858))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (aux_sym_9137 _), nonsing_inv_mul_cancel_left _ _ u,
          ← aux_eq_lem_13430, trace_neg, ← aux_eq_lem_6066, trace_eq_lem_32, trace_eq_lem_29, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, aux_lem_84, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, aux_lem_84, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (aux_sym_9137 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - aux_sym_387 (matrixDef_73 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [aux_eq_lem_13430, aux_lem_29827, show matrixDef_73 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixDef_73 γ.1)
      (matrixDef_73 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, aux_eq_lem_597, transpose_transpose,
      aux_eq_lem_16387 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine aux_mem_lem_2099 aux_sym_4629 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (aux_sym_90 h1 h5 h_step_42554 h aux_sym_7014 aux_sym_2634 aux_sym_6603 aux_sym_2167)

theorem aux_le_lem_2478 (h4 : aux_sym_1764) (h_step_256 : aux_sym_10759) (h_step_11541 : AuxNs5361) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_4651 : auxDef_6398) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ aux_sym_3620.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, AuxNs143 c τ₁ → aux_sym_5787 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
      AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, h_step_39726, H⟩ := aux_sym_4651 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_step_6302, Z⟩ := aux_sym_619 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, aux_sym_3620.aux_sym_302 (k := 13) hR (by have := aux_sym_3620.up (k := 13) h_step_6302; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear h_step_39726 h_step_6302 hcR hκ hR
  have n1 := ((h_step_256 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : aux_sym_7570 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [aux_sym_2941, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ sub_mem
      (aux_sym_7129 (h_step_24355 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((aux_eq_lem_7561 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (aux_sym_7129 (h_step_24355 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have aux_sym_2679 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3759 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have aux_sym_9368 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have aux_sym_6377 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have aux_sym_1403 : ∀ {U : Set (AuxNs196 g ℚ)} {y : ℝ} {e a a' : ℕ}, aux_sym_2859.aux_sym_270 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → aux_sym_2859.aux_sym_270 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => aux_sym_1403 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) aux_sym_2679
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := aux_sym_1403 ((H 𝔨 τ₁ ((h_step_11541 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') aux_sym_3759
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have aux_sym_7098 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (aux_sym_6377 _)
    (up aux_sym_9368 (aux_sym_6377 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have aux_sym_9858 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert aux_sym_7098 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (aux_sym_6377 _) (up aux_sym_9368 (aux_sym_6377 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := (H 𝔥 τ ((h_step_11541 g τ).2.1 𝔥 ad).1).2 _ (aux_sym_6377 _)
    ((Z _ (aux_sym_6377 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) aux_sym_9858).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, aux_sym_8407⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ add_mem
      (aux_sym_7129 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ aux_sym_6691.trans (up aux_sym_9368 (aux_sym_6377 _) le_rfl κ)

theorem aux_le_lem_9366 (h2 : AuxNs459) (h4 : aux_sym_1764) (h_step_256 : aux_sym_10759) (h_step_11541 : AuxNs5361) (h12 : aux_sym_11004) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_10718 : aux_sym_2249)
    (aux_sym_4651 : auxDef_6398) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ))
    {R₀ : ℕ} (hR : aux_sym_3620.aux_sym_6058 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ aux_sym_3620.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, aux_sym_5787 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
      AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := aux_le_lem_2478 (g := g) h4 h_step_256 h_step_11541 aux_sym_619 aux_sym_4651 hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, aux_sym_4629⟩ := a1 𝔫
  obtain ⟨-, a3, aux_sym_6438⟩ := a2 _ _ aux_sym_4629
  obtain ⟨aux_sym_6135, -, -, aux_sym_1912, -⟩ := aux_sym_6438 τ n.1
  have u : IsUnit (aux_sym_345 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := H 𝔩 _ _ X N₁ r (aux_sym_6135 n) (fun A hA => by
    have e : aux_sym_345 γ.1 * ((aux_sym_345 γ.1)⁻¹ * (A * aux_sym_345 γ.1)) * (aux_sym_345 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((aux_sym_4629 _).2 (e.symm ▸ hA)))) (aux_sym_1912.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((aux_sym_10718 g γ τ₁).1 N₁ x)
  have := (aux_sym_10718 g γ⁻¹ _).1 N aux_sym_8407
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← aux_sym_2869, aux_lem_84, aux_eq_lem_9282,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, aux_sym_6691⟩

theorem aux_lem_17941 (h4 : aux_sym_1764) (h_step_11541 : AuxNs5361) (d1 : auxDef_7556) (aux_sym_619 : aux_sym_2859.matrixSubmoduleCardDef_5) (aux_sym_4651 : auxDef_6398) (aux_sym_421 : AuxNs6370) : auxDef_1263 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, h_step_39726, H⟩ := aux_sym_4651 g c hc R₀ hR hκ hcR
  obtain ⟨b, h_step_6302, Z⟩ := aux_sym_619 (aux_sym_6975 g) _ (hR.E 1) (aux_sym_3620.aux_sym_1244 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, aux_sym_7098, aux_sym_9858⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, aux_sym_3620.aux_sym_302 (k := 13) hR (by have := aux_sym_3620.up (k := 13) h_step_6302; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373),
    fun 𝔩 τ N X r h d hX aux_sym_10448 => ?_⟩
  clear h_step_39726 h_step_6302 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := aux_sym_7098 (aux_sym_212 (aux_decl_364 τ))
  obtain ⟨𝔷, aux_sym_7014, -⟩ := aux_sym_7098 (aux_sym_212 𝔢)
  obtain ⟨m1, -⟩ := aux_sym_9858 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ aux_sym_822 τ * toR A = toR A * aux_sym_822 τ := fun A => (e1 A).trans
    ⟨fun h => (aux_lem_21089 (fun B hB => by rw [← aux_eq_lem_4133, h B hB, aux_eq_lem_4133]) m1.2.2).symm,
      fun h B hB => (aux_eq_lem_2443 h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (aux_sym_7014 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : aux_sym_7570 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), aux_sym_7129 (h_step_24355 := 𝔥) (fun A hA => by
      obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_421 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 aux_sym_8407)
      exact Submodule.mem_sup.2 ⟨B, aux_sym_8407, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 aux_sym_6691, (aux_sym_7014 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have aux_sym_2679 := N.cast_nonneg.trans hX
  have aux_sym_9368 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have aux_sym_6377 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have aux_sym_1403 : ∀ {U : Set (AuxNs196 g ℚ)} {y : ℝ} {a a' : ℕ}, aux_sym_2859.aux_sym_270 U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → aux_sym_2859.aux_sym_270 U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace aux_sym_10448 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔢) X := by
    convert aux_sym_10448 using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -aux_sym_822 τ * toR A = toR A * -aux_sym_822 τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔷) ((X + 2) ^ b) := by
    convert ((Z X aux_sym_2679).2.2 𝔢.toSubmodule ⊥ aux_sym_10448 fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (aux_sym_7014 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : aux_sym_2859.aux_sym_270 (aux_sym_212 𝔰) ((X + 2) ^ b) := by
    convert (Z X aux_sym_2679).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * aux_sym_345 _ + aux_sym_345 _ * A = 0
    rw [← zero_sub, aux_eq_lem_11200, aux_sym_9508, show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, aux_sym_2941]
  have aux_sym_9222 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (aux_sym_1403 (a := 1) aux_sym_10448 aux_sym_2679 (by linarith)
    (Nat.le_add_left 1 b)) (aux_sym_1403 t1 (aux_sym_6377 _) le_rfl b.le_succ)).2.1 (by positivity) (up aux_sym_9368 (aux_sym_6377 _) le_rfl b)
    (Nat.le_add_right _ b)
  have aux_sym_8421 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (aux_sym_1403 t2 (aux_sym_6377 _) le_rfl
    (Nat.le_add_left b _)) aux_sym_9222).2.1 (by positivity) (up aux_sym_9368 (aux_sym_6377 _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', aux_sym_8407, aux_sym_6691⟩ := (H 𝔥 τ ((h_step_11541 g τ).2.1 𝔥 ad).1).2 _ (aux_sym_6377 _) ((Z _ (aux_sym_6377 _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (aux_sym_1403 ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) aux_sym_8421).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, aux_sym_8407⟩, aux_sym_6691.trans (up aux_sym_9368 (aux_sym_6377 _) le_rfl κ)⟩

theorem aux_lem_29138 (h2 : AuxNs459) (d1 : auxDef_7556) (f1 : aux_sym_2859.aux_sym_5369) : finrankFinsetCardDef_2 := fun g M c 𝒯 b hM R₀ hR h_step_39726 h_step_6302 => by
  classical
  have aux_sym_6446 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (aux_sym_6119 g M → aux_sym_6119 g M)) ×ˢ
    Fintype.piFinset fun _ : aux_sym_6119 g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have h_step_31205 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, h_step_31205.trans (aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, aux_sym_6438⟩ := f1 k (aux_sym_6119 g M × aux_sym_6119 g M) (fun p => aux_sym_177 M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * aux_sym_9136 M w.2 (w.1.1 p.2) / (w.1.2 p.1 * aux_sym_9136 M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_step_15108, v⟩ := m.val
      obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := aux_sym_619 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff aux_sym_6446.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 aux_sym_9368 using fun c : aux_sym_6119 g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (aux_sym_9136 M τ c) = κ / s * (ξ c / ζ (f c) * aux_sym_9136 M (aux_sym_47 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using aux_sym_7014 (f c)
        rw [aux_sym_9368] at this
        rw [s2, show σ (aux_sym_9136 M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), aux_sym_47 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset aux_sym_6446 _).2 (by rw [div_pow, x1, aux_sym_7014, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [aux_sym_177, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_step_15108 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => aux_sym_6438 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end aux_sym_9078.aux_sym_7320.T
