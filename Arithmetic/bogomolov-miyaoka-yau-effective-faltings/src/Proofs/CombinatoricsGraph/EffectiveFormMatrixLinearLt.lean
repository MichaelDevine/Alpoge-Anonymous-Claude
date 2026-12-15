import Proofs.CoreArithmetic.CombinatoricsGraphNs382ArtinGaloisEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open Parshin Parshin.Data2 CoreArithmeticNs2284
open Parshin.LinearRecurrenceNs8 (detProdDef coreArithmeticDef_98 val_lt_lem_294)

namespace CombinatoricsGraphNs382

section

variable {g J : ℕ} (κ : WittSubspaceNs18 g J)

theorem matrix_linear_lt_lem_4 (j : ℕ) : 0 < κ.m j := by
  unfold WittSubspaceNs18.m
  split_ifs <;> omega

theorem combinatorics_graph_le_lem_680 (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold WittSubspaceNs18.m
  split_ifs with h
  · exact (κ.2.1 ⟨j, h⟩).2
  · omega

theorem combinatorics_graph_le_lem_1400 : 0 ≤ κ.α ∧ κ.α ≤ 1 := by
  refine ⟨by unfold WittSubspaceNs18.α; positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast Nat.lt_succ_iff.1 κ.2.2.2

theorem abs_le_lem_1502 : ((J + 1 : ℕ) : ℝ) * κ.α = (((κ.2.2 : ℕ) : ℤ) : ℝ) := by
  unfold WittSubspaceNs18.α
  push_cast
  field_simp

theorem core_arithmetic_le_lem_4808 : |3 * κ.z| ≤ ((3 * dim g 2 : ℕ) : ℝ) := by
  obtain ⟨h0, h1⟩ := combinatorics_graph_le_lem_1400 κ
  have h2 : 0 ≤ ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) := by positivity
  have h3 : ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) ≤ (dim g 2 : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => div_le_one_of_le₀ ?_ (by positivity)).trans ?_
    · exact_mod_cast matrix_linear_lt_lem_4 κ i
    · rw [Finset.card_range, nsmul_one]
      exact_mod_cast Nat.lt_succ_iff.1 κ.1.2
  have h4 : κ.α ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [Nat.cast_mul 3, WittSubspaceNs18.z, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h2 h4).trans h3) (by positivity)

theorem sum_mem_lem_1554 : ∃ a : ℤ, (((J + 1) ^ 2 * (J + 1).factorial : ℕ) : ℝ) * (3 * κ.z) = a := by
  choose c hc using fun i => Nat.dvd_factorial (matrix_linear_lt_lem_4 κ i) (combinatorics_graph_le_lem_680 κ i)
  refine ⟨3 * (κ.2.2 : ℕ) ^ 2 * ∑ i ∈ Finset.range κ.ν, c i, ?_⟩
  have h : ((J + 1).factorial : ℝ) * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ) = ∑ i ∈ Finset.range κ.ν, (c i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (κ.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (matrix_linear_lt_lem_4 κ i).ne'
    rw [hc i]
    push_cast
    field_simp
  have h' := abs_le_lem_1502 κ
  push_cast at h' ⊢
  rw [← h, ← h', WittSubspaceNs18.z]
  ring

end

variable {P : Type} [PolynomialRingsNs10 P] {V : P → Type} (al : ArtinGaloisStruct668) (mvpolyPolyDef_182 : ArtinGaloisStruct62) (tr : LogStruct36) (mm : MatrixStruct60) (matrix_linear_mem_lem_2754 : ArtinGaloisStruct188)
  {S : P → WittSubspaceNs8}

include al mm matrix_linear_mem_lem_2754 in
theorem combinatorics_graph_eq_of_matrix_lem_18 {r s M w : P → ℕ} (hr : ArtinGaloisNs2378 r) (hs : ArtinGaloisNs2378 s) (hM : ArtinGaloisNs2378 M) (hw : ArtinGaloisNs2378 w)
    (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) :
    (CombinatoricsGraphNs4 V fun π τ => detProdDef τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π))) ∧
      CombinatoricsGraphNs4 V fun π τ => coreArithmeticDef_98 τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) :=
  (mm P V _ r (fun π τ => (A π).map τ.φ) (fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π)) hr
    (FewOptimal.fin hM) (fun _ _ ρ _ j => al.atom fun π => A (ρ π) (j π).1 (j π).2) fun _ _ ρ hρ j =>
      matrix_linear_mem_lem_2754 _ _ _ _ (fun π => w (ρ π)) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (hw.comp hρ)).imp_right
    And.left

include tr in
theorem combinatorics_graph_eq_lem_4712 {f} {c : P → ℝ} (hf : MatrixLinearRingNs2 V f) (hc : ArtinGaloisNs2378 c) (h : ∀ π, ∃ a : ℤ, c π = a) :
    MatrixLinearRingNs2 V fun π τ => c π * f π τ :=
  tr.smul (fun _ => 1) hf hc (.const 1) fun π => ⟨one_ne_zero, by simpa using h π⟩

include tr in
theorem combinatorics_graph_eq_lem_4116 {f} (hS : ArtinGaloisNs2378 S) (hf : MatrixLinearRingNs2 V f) : MatrixLinearRingNs2 V fun π τ => (2 * (S π).g - 2) * f π τ :=
  combinatorics_graph_eq_lem_4712 tr hf (((ArtinGaloisNs2378.const 2).polynomial_rings_eq_lem_2186 (submoduleMvpolyPolyDef hS).matrix_det_eq_lem_2).polynomial_rings_eq_lem_2912 (.const 2)) fun π => ⟨2 * (S π).g - 2, by simp⟩

variable (z : ∀ π, CombinatoricsGraphNs (V π) (S π)) (hS : ArtinGaloisNs2378 S)

include al mvpolyPolyDef_182 tr hS

theorem combinatorics_graph_eq_lem_3634 {n : P → ℕ} (hn : ArtinGaloisNs2378 n) :
    MatrixLinearRingNs2 V fun π τ => artin_galois_exists_lem_16 τ.v ((z π).map τ.φ).b ((z π).map τ.φ).u (n π) := by
  refine tr.log (mvpolyPolyDef_182.many (I := fun π => Fin (n π + 1))
    (f := fun π τ q => ⨆ σ : (Fin q → Fin (S π).r) × (Fin q → Fin (S π).s × Fin (S π).s),
      τ.v (Matrix.of fun i j => convex_measure_le_lem_54 ((z π).map τ.φ).b (((z π).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (FewOptimal.fin (hn.add (.const 1))) fun _ _ ρ hρ q => ?_).1
  have hq : ArtinGaloisNs2378 fun π => (q π : ℕ) := (hn.comp hρ).core_arithmetic_le_lem_78 fun π => Nat.lt_succ_iff.1 (q π).2
  have fs := FewOptimal.fin ((core_arithmetic_eq_lem_17954 hS).comp hρ)
  refine (mvpolyPolyDef_182.many (I := fun π => (Fin (q π) → Fin (S (ρ π)).r) × (Fin (q π) → Fin (S (ρ π)).s × Fin (S (ρ π)).s))
    (f := fun π τ σ =>
      τ.v (Matrix.of fun i j => convex_measure_le_lem_54 ((z (ρ π)).map τ.φ).b (((z (ρ π)).map τ.φ).u (σ.1 i)) (σ.2 j)).det)
    (((FewOptimal.fin hq).polynomial_rings_eq_lem_20 (FewOptimal.fin ((core_arithmetic_eq_lem_2118 hS).comp hρ))).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin hq).polynomial_rings_eq_lem_20 (fs.sum_prod_mem_of_mvpoly_poly_lem fs)))
    fun _ _ ρ' h_le_hyp_10960 σ => mvpolyPolyDef_182.atom (al.det (hq.comp h_le_hyp_10960) fun _ _ h_step_hyp_6558 _ j => ?_)).1
  simp only [Matrix.of_apply, convex_measure_le_lem_54, CombinatoricsGraphNs.map]
  exact al.div (al.sub (al.atom _) (al.atom _)) (al.sub (al.atom _) (al.atom _))

include mm matrix_linear_mem_lem_2754

theorem combinatorics_graph_eq_lem_6038 {J : P → ℕ} (matrix_eq_zero_lem_168 : ArtinGaloisNs2378 J) (x : ∀ π, Fin (S π).g × WittSubspaceNs18 (S π).g (J π)) :
    MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).artinGaloisDef_322 (J π) τ.v (x π) := by
  have h1 := combinatorics_graph_eq_lem_3634 al mvpolyPolyDef_182 tr z hS (ArtinGaloisNs2378.const 1)
  have h2 := combinatorics_graph_eq_lem_3634 al mvpolyPolyDef_182 tr z hS (core_arithmetic_eq_lem_2118 hS)
  have ConvexMeasureNs1344 := matrix_eq_zero_lem_168.add (ArtinGaloisNs2378.const 1)
  have d {w : P → ℕ} (hw : ArtinGaloisNs2378 w) (A) :=
    (combinatorics_graph_eq_of_matrix_lem_18 al mm matrix_linear_mem_lem_2754 (core_arithmetic_eq_lem_6082 hS hw) (core_arithmetic_eq_lem_17954 hS) (core_arithmetic_eq_lem_10966 hS) hw A (fun π => (z π).b) fun π => (z π).ξ).2
  have c1 := core_arithmetic_eq_lem_10594 al mvpolyPolyDef_182 tr mm (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS
  have c2 : MatrixLinearRingNs2 V fun π τ => (((z π).c (x π).1).map τ.φ).delta τ.v (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ) :=
    tr.log (mvpolyPolyDef_182.mul (mvpolyPolyDef_182.mul (mvpolyPolyDef_182.mul (mvpolyPolyDef_182.mul (d (.const 2) fun π => ((z π).c (x π).1).A)
      (d (core_arithmetic_eq_lem_12440 hS) fun π => ((z π).c (x π).1).B)) (d (core_arithmetic_eq_lem_12842 hS) fun π => ((z π).c (x π).1).C))
      (d (core_arithmetic_eq_lem_25656 hS) fun π => ((z π).c (x π).1).D)) (d (core_arithmetic_eq_lem_19922 hS) fun π => ((z π).c (x π).1).E))
  have matrix_linear_eq_lem_12938 : MatrixLinearRingNs2 V fun π τ => tau_2 τ.v (((z π).c (x π).1).map τ.φ).q :=
    tr.max tr.zero (tr.neg (tr.log (mvpolyPolyDef_182.atom (al.atom fun π => ((z π).c (x π).1).q))))
  have combinatoricsGraphDef_634 := tr.smul (c := fun π => (x π).2.α) _ matrix_linear_eq_lem_12938 ((ArtinGaloisNs2378.const 1).polynomial_rings_eq_of_abs_lem_12 fun π =>
    abs_le.2 ⟨by linarith [(combinatorics_graph_le_lem_1400 (x π).2).1], (combinatorics_graph_le_lem_1400 _).2⟩) ConvexMeasureNs1344 fun π => ⟨by omega, _, abs_le_lem_1502 _⟩
  have combinatoricsGraphDef_290 := tr.smul (c := fun π => 3 * (x π).2.z) _ matrix_linear_eq_lem_12938
    (((ArtinGaloisNs2378.const 3).mul (core_arithmetic_eq_lem_6082 hS (.const 2))).matrix_det_eq_lem_2.polynomial_rings_eq_of_abs_lem_12 fun π => core_arithmetic_le_lem_4808 _)
    ((ConvexMeasureNs1344.pow (.const 2)).mul ConvexMeasureNs1344.factorial_2) fun π => ⟨by positivity, sum_mem_lem_1554 _⟩
  have polynomial_rings_prop_lem_1164 := core_arithmetic_eq_lem_13296 al mvpolyPolyDef_182 tr (fun π => (z π).c (x π).1) (fun π => (x π).2.ν) hS (fun π => (x π).2.m) ConvexMeasureNs1344
    fun π => combinatorics_graph_le_lem_680 _
  exact tr.add (tr.add (combinatorics_graph_eq_lem_4116 tr hS (tr.sub (tr.add (tr.max c1 (tr.sub h1 combinatoricsGraphDef_634)) h2) h1)) combinatoricsGraphDef_290)
    (combinatorics_graph_eq_lem_4712 tr (tr.add c2 polynomial_rings_prop_lem_1164) (artinGaloisDef_970 hS).matrix_det_eq_lem_2 fun π => ⟨(S π).A, by simp⟩)

theorem combinatorics_graph_eq_lem_4866 {J : P → ℕ} (matrix_eq_zero_lem_168 : ArtinGaloisNs2378 J) : MatrixLinearRingNs2 V fun π τ => ((z π).map τ.φ).artinGaloisDef_808 (J π) τ.v :=
  have d := core_arithmetic_eq_lem_6082 hS (ArtinGaloisNs2378.const 2)
  tr.min (combinatorics_graph_eq_lem_4116 tr hS (combinatorics_graph_eq_lem_3634 al mvpolyPolyDef_182 tr z hS (core_arithmetic_eq_lem_2118 hS)))
    (tr.inf (f := fun π τ x => ((z π).map τ.φ).artinGaloisDef_322 (J π) τ.v x)
      ((FewOptimal.fin (submoduleMvpolyPolyDef hS)).sum_prod_mem_of_mvpoly_poly_lem ((FewOptimal.fin (d.add (.const 1))).sum_prod_mem_of_mvpoly_poly_lem
        (((FewOptimal.fin d).polynomial_rings_eq_lem_20 (FewOptimal.fin (matrix_eq_zero_lem_168.add (.const 1)))).sum_prod_mem_of_mvpoly_poly_lem (FewOptimal.fin (matrix_eq_zero_lem_168.add (.const 2))))))
      fun _ _ ρ hρ x => combinatorics_graph_eq_lem_6038 al mvpolyPolyDef_182 tr mm matrix_linear_mem_lem_2754 (fun π => z (ρ π)) (hS.comp hρ) (matrix_eq_zero_lem_168.comp hρ) x)

end CombinatoricsGraphNs382

open CombinatoricsGraphNs382 in
theorem combinatorics_graph_eq_lem_5734 : IsArtinGaloisEqPred878 := fun al mvpolyPolyDef_182 tr mm matrix_linear_mem_lem_2754 _ _ _ S z _ hS matrix_eq_zero_lem_168 =>
  tr.sub (tr.add
    (combinatorics_graph_eq_lem_4712 tr (c := fun π => (S π).m * ((S π).m - 1) / 2) (combinatorics_graph_eq_lem_4866 al mvpolyPolyDef_182 tr mm matrix_linear_mem_lem_2754 z hS matrix_eq_zero_lem_168)
      (((polynomial_rings_eq_lem_48 hS).matrix_det_eq_lem_2.polynomial_rings_eq_lem_2186 ((polynomial_rings_eq_lem_48 hS).matrix_det_eq_lem_2.polynomial_rings_eq_lem_2912 (.const 1))).log_eq_lem 2)
      fun π => ⟨(S π).m.choose 2, by simp [Nat.cast_choose_two]⟩)
    (tr.log (combinatorics_graph_eq_of_matrix_lem_18 al mm matrix_linear_mem_lem_2754 (core_arithmetic_eq_lem_6082 hS (polynomial_rings_eq_lem_48 hS)) (core_arithmetic_eq_lem_17954 hS) (core_arithmetic_eq_lem_16610 hS) (polynomial_rings_eq_lem_48 hS) (fun π => (z π).V) (fun π => (z π).b)
      fun π => (z π).val_fld_48).1))
    (tr.log (combinatorics_graph_eq_of_matrix_lem_18 al mm matrix_linear_mem_lem_2754 (submoduleMvpolyPolyDef hS) (core_arithmetic_eq_lem_17954 hS) (core_arithmetic_eq_lem_24412 hS) (.const 1) (fun π => (z π).V₁) (fun π => (z π).b)
      fun π => (z π).ξ₁).1)

end Arithmetic2.EffectiveForm
