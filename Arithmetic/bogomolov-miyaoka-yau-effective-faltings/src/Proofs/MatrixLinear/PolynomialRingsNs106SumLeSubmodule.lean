import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

namespace MatrixLinearNs824
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem sum_le_of_submodule_lem_8 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {g : Fin r → V} (hg : MatrixLinearNs1310 b ν g)
    {v : V} (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span k (Set.range g)) (h1 : ν v ≤ 1) :
    ∃ a : Fin r → k, (∀ i, b (a i) ≤ 1) ∧ v = ∑ i, a i • g i := by
  obtain ⟨a, rfl⟩ := MatrixLinearNs1310.submodule_mem_lem_4 (e := g) v core_arithmetic_eq_lem_15176
  exact ⟨a, fun i => (sum_le_lem_1456 hg a i).trans h1, rfl⟩

theorem submodule_le_lem_206 {r : ℕ} {f : Fin r → V} {c : Fin r → k} (hc : ∀ i, c i ≠ 0) :
    Submodule.span k (Set.range f) ≤ Submodule.span k (Set.range fun i => c i • f i) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  have : f i = (c i)⁻¹ • (c i • f i) := by rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem weighted_homog_supp_coeff_ne_zero_lem {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {f : Fin r → V} {c : Fin r → k}
    (h : MatrixLinearNs1310 b ν fun i => c i • f i) (i : Fin r) : c i ≠ 0 := by
  intro h0
  have h1 := sum_le_lem_1328 h i
  simp only [h0, zero_smul] at h1
  rw [matrix_linear_eq_zero_lem_134 h] at h1
  exact zero_ne_one h1

theorem sum_le_of_submodule_lem_12 {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {W : Submodule k V}
    {W' : Submodule k V'} {r r' : ℕ} {g : Fin r → V} {g' : Fin r' → V'} (hg : MatrixLinearNs1310 b ν g) (hg' : MatrixLinearNs1310 b ν' g')
    (hW : W ≤ Submodule.span k (Set.range g)) (hW' : W' ≤ Submodule.span k (Set.range g'))
    {s : V ⊗[k] V'} (hs : s ∈ sums k (core_arithmetic_mem_lem_4 ν W) (core_arithmetic_mem_lem_4 ν' W')) :
    ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧ s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l') := by
  refine matrix_linear_prop_lem_1414 (p := fun s => ∃ β : Fin r → Fin r' → k, (∀ l l', b (β l l') ≤ 1) ∧
    s = ∑ l, ∑ l', β l l' • (g l ⊗ₜ[k] g' l')) ?_ ?_ ?_ ?_ hs
  · intro u hu q hq
    obtain ⟨a, ha, rfl⟩ := sum_le_of_submodule_lem_8 hg (hW hu.1) hu.2
    obtain ⟨a', ha', rfl⟩ := sum_le_of_submodule_lem_8 hg' (hW' hq.1) hq.2
    refine ⟨fun l l' => a l * a' l', fun l l' => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha l) (ha' l')
    · rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
  · exact ⟨0, fun _ _ => by simp, by simp⟩
  · rintro s t ⟨β, hβ, rfl⟩ ⟨β', hβ', rfl⟩
    refine ⟨β + β', fun l l' => (Valuation.map_add b _ _).trans (max_le (hβ l l') (hβ' l l')), ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro s ⟨β, hβ, rfl⟩
    refine ⟨-β, fun l l' => by simpa using hβ l l', ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

end MatrixLinearNs824

theorem matrix_linear_eq_lem_1528 : IsMatrixLinearEqPred288 := by
  intro hA k V V' _ _ _ _ _ b ν μ ν' μ' W W' hν hμ hν' hμ' hle hle' s hs hs0
  obtain ⟨r, f, c, mvpoly_poly_submodule_exists_lem_6, hfμ, hgν, -⟩ := (hA.norm k V V' b).common μ ν W hμ hν
  obtain ⟨r', f', c', h_step_hyp_37802, h_step_hyp_3518, h_step_hyp_59104, -⟩ := (hA.norm k V' V b).common μ' ν' W' hμ' hν'
  have hc := MatrixLinearNs824.weighted_homog_supp_coeff_ne_zero_lem hgν
  have hc' := MatrixLinearNs824.weighted_homog_supp_coeff_ne_zero_lem h_step_hyp_59104
  have h_mem_hyp_3396 : ∀ l, f l ∈ W := fun l => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨l, rfl⟩
  have h_mem_hyp_4054 : ∀ l, f' l ∈ W' := fun l => h_step_hyp_37802 ▸ Submodule.subset_span ⟨l, rfl⟩
  have hcb : ∀ l, b (c l) ≤ 1 := fun l => by
    calc b (c l) = μ (c l • f l) := (matrix_linear_eq_lem_1930 hfμ _ _).symm
      _ ≤ ν (c l • f l) := hle _ (W.smul_mem _ (h_mem_hyp_3396 l))
      _ = 1 := sum_le_lem_1328 hgν l
  have h_le_hyp_12374 : ∀ l, b (c' l) ≤ 1 := fun l => by
    calc b (c' l) = μ' (c' l • f' l) := (matrix_linear_eq_lem_1930 h_step_hyp_3518 _ _).symm
      _ ≤ ν' (c' l • f' l) := hle' _ (W'.smul_mem _ (h_mem_hyp_4054 l))
      _ = 1 := sum_le_lem_1328 h_step_hyp_59104 l
  have hW : W ≤ Submodule.span k (Set.range fun i => c i • f i) := by
    rw [← mvpoly_poly_submodule_exists_lem_6]; exact MatrixLinearNs824.submodule_le_lem_206 hc
  have hW' : W' ≤ Submodule.span k (Set.range fun i => c' i • f' i) := by
    rw [← h_step_hyp_37802]; exact MatrixLinearNs824.submodule_le_lem_206 hc'
  obtain ⟨β, hβ, h_supp_hyp_2⟩ := MatrixLinearNs824.sum_le_of_submodule_lem_12 hgν h_step_hyp_59104 hW hW' hs
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → Fin r' → k, ∀ l l', δ l l' = β l l' * (c l * c' l') := ⟨_, fun _ _ => rfl⟩
  have hsδ : s = ∑ l, ∑ l', δ l l' • (f l ⊗ₜ[k] f' l') := by
    rw [h_supp_hyp_2]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    simp only [hδ, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    congr 1
    ring
  have coeff_ne_zero_of_val_lem : ∃ l l', δ l l' ≠ 0 := by
    by_contra h
    push Not at h
    apply hs0
    rw [hsδ]
    simp [h]
  obtain ⟨l1, h_eq_hyp_8362, val_fld_1682⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p : Fin r × Fin r' => b (δ p.1 p.2))
    ⟨(l1, h_eq_hyp_8362), Finset.mem_univ _⟩
  have hc0 : δ p0.1 p0.2 ≠ 0 := by
    intro h0
    have := hp0 (l1, h_eq_hyp_8362) (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact val_fld_1682 ((Valuation.zero_iff b).1 (le_antisymm this zero_le))
  have h_le_hyp_350 : b (δ p0.1 p0.2) ≠ 0 := (Valuation.ne_zero_iff b).2 hc0
  have hνf : ∀ l, ν (f l) = b (c l)⁻¹ := fun l => by
    have := matrix_linear_eq_lem_1930 hgν (c l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc l), one_smul] at this
    exact this
  have h_step_hyp_41706 : ∀ l, ν' (f' l) = b (c' l)⁻¹ := fun l => by
    have := matrix_linear_eq_lem_1930 h_step_hyp_59104 (c' l)⁻¹ l
    simp only [smul_smul, inv_mul_cancel₀ (hc' l), one_smul] at this
    exact this
  refine ⟨r, r', f, f', fun l l' => δ l l' / δ p0.1 p0.2, δ p0.1 p0.2, h_mem_hyp_3396, h_mem_hyp_4054, hfμ, h_step_hyp_3518, hc0, ?_, ?_,
    ⟨p0.1, p0.2, ?_⟩, ?_⟩
  · rw [hsδ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← TensorProduct.smul_tmul', smul_smul]
    congr 1
    field_simp
  · intro l l'
    dsimp only
    rw [map_div₀]
    exact div_le_one_of_le₀ (hp0 (l, l') (Finset.mem_univ _)) zero_le
  · dsimp only
    rw [div_self hc0, map_one]
  · intro l l' h1
    dsimp only at h1
    rw [map_div₀, div_eq_one_iff_eq h_le_hyp_350] at h1
    have hbl : b (c l) ≠ 0 := (Valuation.ne_zero_iff b).2 (hc l)
    have h_step_hyp_25040 : b (c' l') ≠ 0 := (Valuation.ne_zero_iff b).2 (hc' l')
    constructor
    · rw [← h1, hνf, hδ, map_mul, map_mul, map_inv₀, mul_comm (b (c l)), ← mul_assoc, mul_inv_cancel_right₀ hbl]
      exact mul_le_one' (hβ l l') (h_le_hyp_12374 l')
    · rw [← h1, h_step_hyp_41706, hδ, map_mul, map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel_right₀ h_step_hyp_25040]
      exact mul_le_one' (hβ l l') (hcb l)

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
