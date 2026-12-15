import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.PolynomialRingsNs224Gen
import Proofs.ArtinGalois.WProd68
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs238.W
open MvPolynomial IntermediateField Set Module UniformPoints2.W
open UniformBounds (ArtinGaloisNs636 CombinatoricsGraphNs470 ht val_le_lem_114 artin_galois_le_lem_3564 val_exists_lem_122 artin_galois_le_lem_100)
open ArtinGaloisNs3042 (Over)
open Fintype (card)
open scoped Classical
theorem core_arithmetic_le_lem_6802 {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 7 100 s (a s) := AbelianHeightsNs314.mono (ha s)
  have n1 : AbelianHeightsNs314 7 102 s (s + 2 + a s) := .add (.computable_eq_lem_30 .coreArithmeticDef_56) mvpoly_poly_eq_lem_1986.mono
  have c1 : AbelianHeightsNs314 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.computable_eq_lem_30 mvpoly_poly_eq_lem_1986.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : AbelianHeightsNs314 7 105 s (s * c₁ + s) := .add (.mul .coreArithmeticDef_56 c1) .coreArithmeticDef_56
  have r1 : AbelianHeightsNs314 7 205 s (R (s * c₁ + s)) := AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (hR _) s1)
  have s2 : AbelianHeightsNs314 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : AbelianHeightsNs314 7 306 s (W s₂) := AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (hW _) s2)
  have witt_subspace_eq_lem_2272 : AbelianHeightsNs314 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .coreArithmeticDef_56 (.mul c1.mono (.computable_eq_lem_30 w))) .coreArithmeticDef_56
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at witt_subspace_eq_lem_2272 ⊢
  have matrix_linear_le_lem_238 : AbelianHeightsNs314 7 410 s (R s₃) := AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (hR _) witt_subspace_eq_lem_2272)
  have witt_subspace_eq_lem_3180 : AbelianHeightsNs314 7 413 s (W s₂ + s₃ + R s₃ + 1) := .computable_eq_lem_30 (.add (.add w.mono witt_subspace_eq_lem_2272.mono) matrix_linear_le_lem_238.mono)
  exact AbelianHeightsNs314.mono (AbelianHeightsNs314.matrix_linear_exists_lem_20 (hB _) witt_subspace_eq_lem_3180)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem polynomial_rings_exists_lem_180 {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : IsFinrankNeZeroPred10 D s l z u) (d : AbelianHeightsNs490 k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', IsFinrankNeZeroPred10 D s' (l * c) x u' := by
  obtain ⟨convexMeasureDef_642, u0, det_eq_lem_344, v⟩ := h
  obtain ⟨φ, schemesCurvesDef_408, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos convexMeasureDef_642 c0, mul_ne_zero schemesCurvesDef_408 (pow_ne_zero _ u0), PolynomialRingsNs224.tac_step_4 det_eq_lem_344 φ c fun O o => ?_, fun j ideal_zmod_eventually_lem => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (val_le_lem_114 z O) c), mul_comm, le_mul_inv_iff₀ (val_le_lem_114 x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 ideal_zmod_eventually_lem)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem artin_galois_eq_lem_276 {n s : ℕ} {z : Fin (n + 1) → K} (deriv_norm_integral_le_lem : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (CoreArithmeticNs2170 : aeval z P = 0) : UniformPoints2.W.CombinatoricsGraphNs884 k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, schemesCurvesDef_408, h⟩ := hyp tb.1 t P0 Ps CoreArithmeticNs2170
  refine ⟨deriv_norm_integral_le_lem, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, schemesCurvesDef_408, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => PolynomialRingsNs224.val_le_of_mvpoly_poly_lem o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := val_exists_lem_122 ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem matrix_linear_eq_zero_lem_982 (core_arithmetic_eq_lem_24382 : IsProdLePred8) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, AbelianHeightsNs490 k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ AbelianHeightsNs490 k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((core_arithmetic_eq_lem_24382 k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), AbelianHeightsNs490 k z (B + 1) ![a] := fun a m =>
    ((core_arithmetic_eq_lem_24382 k K _ _ z ![a] 1 (B + 1)).2.1 ((core_arithmetic_eq_lem_24382 k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((core_arithmetic_eq_lem_24382 k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((core_arithmetic_eq_lem_24382 k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((core_arithmetic_eq_lem_24382 k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem artin_galois_eq_lem_5272 (core_arithmetic_eq_lem_24382 : UniformPoints2.W.IsProdLePred8) (core_arithmetic_eq_lem_4136 : UniformPoints2.W.IsPolynomialRingsEqPred160) (core_arithmetic_eq_lem_9630 : UniformPoints2.W.IsPolynomialRingsLePred66) (core_arithmetic_eq_lem_9850 : UniformPoints2.W.IsPolynomialRingsExistsPred40) (core : UniformPoints2.W.IsPolynomialRingsLePred174) : UniformPoints2.W.IsPolynomialRingsEqPred48 := by
  obtain ⟨a, poly_prop_of_coeff_lem_4, ha⟩ := core_arithmetic_eq_lem_4136
  obtain ⟨R, h_le_hyp_9428, hR⟩ := core_arithmetic_eq_lem_9630
  obtain ⟨W, combinatoricsGraphDef_180, hW⟩ := core_arithmetic_eq_lem_9850
  obtain ⟨B, core_arithmetic_le_lem_3520, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n deriv_norm_integral_le_lem z D l u n0 polynomial_rings_iff_lem_218 top ⟨P, P0, Ps, CoreArithmeticNs2170⟩ v matrixDef_726
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, fin⟩ := core_arithmetic_le_lem_6802 poly_prop_of_coeff_lem_4 h_le_hyp_9428 combinatoricsGraphDef_180 core_arithmetic_le_lem_3520 s
  obtain ⟨Ξ, h_card_eq_hyp_56, h_step_hyp_33154, IsNormLePred22⟩ := ha s n ℂ K _ _ _ (artin_galois_eq_lem_276 deriv_norm_integral_le_lem polynomial_rings_iff_lem_218.tb top P0 Ps CoreArithmeticNs2170)
  obtain ⟨ι, _, ξ, h_step_hyp_19102, matrix_linear_le_lem_2040, h_step_hyp_5324, h_step_hyp_9936, d1⟩ := matrix_linear_eq_zero_lem_982 core_arithmetic_eq_lem_24382 z Ξ h_step_hyp_33154
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le deriv_norm_integral_le_lem
  replace d1 : AbelianHeightsNs490 ℂ z c₁ ξ := ((core_arithmetic_eq_lem_24382 ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have submoduleDef_184 : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := polynomial_rings_exists_lem_180 v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, ArtinGaloisNs1350, x, h_step_hyp_55304, d2, tm⟩ := hW s₂ ℂ K polynomial_rings_iff_lem_218.fg _ _ D polynomial_rings_iff_lem_218 ι ξ (submoduleDef_184 h_step_hyp_5324) (by omega) matrix_linear_le_lem_2040
    (PolynomialRingsNs224.rel (hR s₁ ℂ K polynomial_rings_iff_lem_218.fg _ _ D polynomial_rings_iff_lem_218 ι ξ (submoduleDef_184 h_step_hyp_5324) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := IsNormLePred22 O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans h_step_hyp_9936, q, r⟩
  have d3 : AbelianHeightsNs490 ℂ z (c₁ * (W s₂ + 1)) x := ((core_arithmetic_eq_lem_24382 ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((core_arithmetic_eq_lem_24382 ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have matrix_linear_eq_lem_12938 : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 matrix_linear_eq_lem_12938 matrix_linear_eq_lem_662
  obtain ⟨u₃, v₃⟩ := polynomial_rings_exists_lem_180 v d3 matrix_linear_eq_lem_12938 (Nat.le.intro matrix_linear_eq_lem_662)
  obtain ⟨u₄, h_eq_hyp_874⟩ := polynomial_rings_exists_lem_180 (s' := s₄) v d3 matrix_linear_eq_lem_12938 (by omega)
  refine (Nat.le_mul_of_pos_right l matrix_linear_eq_lem_12938).trans (le_trans (hB s₄ ℂ K polynomial_rings_iff_lem_218.fg _ _ D polynomial_rings_iff_lem_218 inferInstance prodDef_68 ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (h_step_hyp_55304 matrix_linear_le_lem_2040) (submoduleDef_184 (h_step_hyp_5324.trans h_step_hyp_55304)) tm
    (PolynomialRingsNs224.rel (hR s₃ ℂ K polynomial_rings_iff_lem_218.fg _ _ D polynomial_rings_iff_lem_218 _ x (submoduleDef_184 (h_step_hyp_5324.trans h_step_hyp_55304)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) h_eq_hyp_874 fun m m0 => ?_) fin)
  obtain ⟨g, matrixLinearDef_936, hg⟩ := matrixDef_726 trivial m m0
  exact ⟨g, matrixLinearDef_936, fun O o => (hg O o).mono ((pow_le_pow_left' (artin_galois_le_lem_3564 (h_step_hyp_5324.trans h_step_hyp_55304)) _).trans (pow_le_pow_right' (artin_galois_le_lem_100 x O) (by omega)))⟩
end UniformPoints2.ArtinGaloisNs238.W
