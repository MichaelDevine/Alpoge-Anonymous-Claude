module
public import Proofs.WittSubspace.ArtinGaloisNs2802PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

section Values
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem _)]; exact map_zero z.φ

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (add_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_add]; rfl

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, ← map_mul]; rfl

theorem sum_mem_lem (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [polynomial_rings_eq_lem_4206 z (natCast_mem _ k), hk, map_natCast]

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by simpa using sum_mem_lem z 1

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_eq_zero_lem_6 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      artin_galois_mem_lem_22 z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_liouville_eq_zero_lem_2 z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      artin_galois_mem_lem_24 z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem artin_galois_eq_zero_lem_8 {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using prod_mem_lem_162 z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem artin_galois_ne_zero_lem_328 [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [sum_mem_lem, artin_galois_eq_zero_lem_6] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := artin_galois_mem_lem_24 z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, tensor_liouville_eq_zero_lem_2, sum_mem_lem] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem artin_galois_exists_of_fin_place_sum_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨val_fld_6330, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨val_fld_6330, fun s => ?_⟩
  rw [hf s]
  refine WittSubspaceNs418.sum_le_of_fin_place_lem_8 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : MatrixLinearNs708) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem artin_galois_mem_lem_28 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : coreArithmeticDef_646 S θ lam y j b l ε ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem := by
  simp only [mvpolyPolyCoeffDef, IsCardAbsSumLePred2, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem artin_galois_mem_lem_538 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    artinGaloisDef_940 S θ lam y hθ j b i l ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem := by
  simp only [mvpolyPolyCoeffDef, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem artin_galois_mem_lem_226 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (j : Fin N) : ((n j : gen (mvpolyPolyAbsDef θ lam y)))⁻¹ ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem := by
  simp only [mvpolyPolyCoeffDef, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem artin_galois_mem_lem_426 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (β : Fin d → gen (mvpolyPolyAbsDef θ lam y)) (hβ : ∀ i, β i ∈ IsCardAbsSumLePred2 S θ lam y)
    (h0 : matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem β ≠ 0) : β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem ∧
      matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem β ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem := by
  have hF : β ∈ frames S θ lam y deriv_sum_eq_of_coeff_lem := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [mvpolyPolyCoeffDef, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem polynomial_rings_eq_lem_5072 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    {F : Type} [Field F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F) (hA : ∀ t ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, t ∈ z.A)
    (hx : ∀ b, combinatorics_graph_eq_of_finrank_lem (mvpolyPolyAbsDef θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) :
    z.val (coreArithmeticDef_646 S θ lam y j b l ε) =
      z.val (core_arithmetic_nonempty_lem S θ lam y j l) / z.val (core_arithmetic_nonempty_lem S θ lam y j b) + ((ε : ℕ) : F) := by
  have h_step_hyp_36432 := hA _ (artin_galois_mem_lem_28 S θ lam y hθ n deriv_sum_eq_of_coeff_lem j b l ε)
  have matrix_linear_eq_lem_8968 := witt_subspace_mem_lem_104 S θ lam y z hx j l
  have hpb := witt_subspace_mem_lem_104 S θ lam y z hx j b
  have hyb : core_arithmetic_nonempty_lem S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, artin_galois_eq_zero_lem_6])
  have hq : coreArithmeticDef_646 S θ lam y j b l ε - ((ε : ℕ) : gen (mvpolyPolyAbsDef θ lam y)) ∈ z.A := sub_mem h_step_hyp_36432 (natCast_mem _ _)
  have hK : (coreArithmeticDef_646 S θ lam y j b l ε - ((ε : ℕ) : gen (mvpolyPolyAbsDef θ lam y))) * core_arithmetic_nonempty_lem S θ lam y j b =
      core_arithmetic_nonempty_lem S θ lam y j l := by
    simp [coreArithmeticDef_646, div_mul_cancel₀ _ hyb]
  have h1 := artin_galois_mem_lem_24 z hq hpb
  rw [hK] at h1
  have h2 : z.val (coreArithmeticDef_646 S θ lam y j b l ε) =
      z.val (coreArithmeticDef_646 S θ lam y j b l ε - ((ε : ℕ) : gen (mvpolyPolyAbsDef θ lam y))) + ((ε : ℕ) : F) := by
    rw [← sum_mem_lem z (K := gen (mvpolyPolyAbsDef θ lam y)) (ε : ℕ), ← artin_galois_mem_lem_22 z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem artin_galois_prop_of_sum_lem_10 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : CoreArithmeticNs62 (gen (mvpolyPolyAbsDef θ lam y)) F)
    (hA : ∀ t ∈ mvpolyPolyCoeffDef S θ lam y hθ n deriv_sum_eq_of_coeff_lem, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (core_arithmetic_nonempty_lem S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (coreArithmeticDef_646 S θ lam y j b l (ε l)) ≠ 0) :
    z.val (mvpolyPolyMvpolyDef S θ lam y hθ n o j₀ deriv_sum_eq_of_coeff_lem J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (artinGaloisDef_940 S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show core_arithmetic_nonempty_lem S θ lam y j b = 0 from Subtype.ext h0, artin_galois_eq_zero_lem_6])
  have h_step_hyp_1248 : ∀ l ∉ S.ω.Λ b, coreArithmeticDef_646 S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, artin_galois_eq_zero_lem_6])
  rw [artin_galois_prop_of_sum_lem_6 S θ lam y hθ n o w hy j₀ deriv_sum_eq_of_coeff_lem J j b hyb ε hε0 h_step_hyp_1248]
  have hc : ∀ i l, artinGaloisDef_940 S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (artin_galois_mem_lem_538 S θ lam y hθ n deriv_sum_eq_of_coeff_lem j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else coreArithmeticDef_646 S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (artin_galois_mem_lem_28 S θ lam y hθ n deriv_sum_eq_of_coeff_lem j b l (ε l))
  have h_step_hyp_15664 : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else coreArithmeticDef_646 S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (coreArithmeticDef_646 S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact tensor_liouville_eq_zero_lem_2 z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem (fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem (fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (artin_galois_mem_lem_426 S θ lam y hθ n deriv_sum_eq_of_coeff_lem _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (artin_galois_mem_lem_226 S θ lam y hθ n deriv_sum_eq_of_coeff_lem j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, artinGaloisDef_940 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have h_abs_hyp_36 : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, artinGaloisDef_940 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i)))) *
      matrixDetMatrixDef_8 S θ lam y deriv_sum_eq_of_coeff_lem (fun i => coreArithmeticDef_646 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [artin_galois_mem_lem_24 z (pow_mem hinv _) (sum_mem fun τ _ => h_abs_hyp_36 τ), artin_galois_eq_zero_lem_8 z hinv,
    artin_galois_ne_zero_lem_328 z _ (hy j).1 hinv, sum_mem_lem_4 z _ _ fun τ _ => h_abs_hyp_36 τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [artin_galois_mem_lem_24 z (hp τ) (hlj τ), prod_mem_lem_162 z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [artin_galois_mem_lem_24 z (hc _ _) (hg _), h_step_hyp_15664]]
  ring

end Corollaries.LogCotangent.ArtinGaloisNs2802
