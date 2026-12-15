module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open Finset

namespace MatrixLinearPolyNs6

section ConvexMeasureNs2232

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : MatrixLinearDefsNs4 R M)

theorem witt_subspace_mem_of_witt_lem_2 {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem prime_abs_mem_lem_2 {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end ConvexMeasureNs2232

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : MatrixLinearDefsNs4 A M} {wt : J → M → ℤ}
  {S' : MatrixLinearDefsNs4 (MvPolynomial J A) M}

theorem coeff_le_lem_66 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem mvpoly_poly_mem_lem_184 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : MatrixLinearDefsNs4 A M} {s : ℕ}
  {S' : MatrixLinearDefsNs4 (PowerSeries A) M}

theorem matrix_linear_mem_lem_2060 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.WittSubspaceNs56 s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem matrix_linear_mem_lem_106 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.WittSubspaceNs56 s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    matrixLinearDef_1572 a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [matrixLinearDef_1572, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (prime_abs_mem_lem_2 S h m))

theorem matrix_det_coeff_dvd_lem (a : A) : PowerSeries.constantCoeff (matrixLinearDef_1572 a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, matrixLinearDef_1572, PowerSeries.coeff_mk]
  simp

end Series

section CoreArithmeticNs3032

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem ideal_det_iff_of_matrix_lem (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem matrix_det_card_mem_lem_2 (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply ideal_det_iff_of_matrix_lem
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have h_step_hyp_1538 : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [h_step_hyp_1538]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem witt_det_eq_of_matrix_lem (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have mvpoly_poly_coeff_eq_lem_106 : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, mvpoly_poly_coeff_eq_lem_106, Matrix.det_one]

end CoreArithmeticNs3032

section Quotient

variable {B : Type} [CommRing B]

theorem matrix_linear_dvd_lem_72 (x : B) {K Θ N₀ h_step_hyp_24934 c E₀ h_step_hyp_43092 T₀ h_step_hyp_56718 f h_step_hyp_48026 h_step_hyp_61374 h_step_hyp_52276 h_step_hyp_14988 : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ h_step_hyp_24934 * h_step_hyp_48026 - h_step_hyp_43092 * h_step_hyp_56718) (h₂ : x ∣ N₀ * h_step_hyp_61374 - E₀ * T₀) (h₃ : x ∣ Θ * h_step_hyp_48026 - K * h_step_hyp_52276)
    (h₄ : x ∣ Θ * h_step_hyp_61374 - K * h_step_hyp_14988) (h₅ : h_step_hyp_56718 = f * T₀) (h₆ : h_step_hyp_24934 = c * N₀) :
    x ∣ h_step_hyp_43092 * h_step_hyp_14988 * f - c * h_step_hyp_52276 * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π h_step_hyp_43092 * π f * π N₀)) * h₄ + (π Θ * π h_step_hyp_43092 * π f) * h₂ - (π Θ * π h_step_hyp_43092 * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π h_step_hyp_24934) * h₃ + (π E₀ * π K * π h_step_hyp_52276) * h₆

end Quotient

theorem det_card_mem_of_submodule_matrix_lem (h_step_hyp_27950 : MatrixDetSumStruct12) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : MatrixLinearDefsNs4 B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have h_step_hyp_1538 : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact witt_subspace_mem_of_witt_lem_2 S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact witt_subspace_mem_of_witt_lem_2 S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := h_step_hyp_27950 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => witt_subspace_mem_of_witt_lem_2 S (h_step_hyp_1538 a b) (by simp) (by simp)
  exact witt_subspace_mem_of_witt_lem_2 S h (by simp) (le_of_eq (by simp; ring))

end MatrixLinearPolyNs6

open MatrixLinearPolyNs6 in
theorem matrix_linear_eq_lem_732 : MatrixLinearPolyNs6 := by
  classical
  intro h_step_hyp_45170 h_step_hyp_10462 h_step_hyp_27950 h_step_hyp_8452 h_step_hyp_32700 h_step_hyp_44832 h_step_hyp_39984 k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, log_height_le_lem_26, hsize⟩ := h_step_hyp_45170 k K hK 𝓑 ι M P p (Fintype.card 𝓑.WittSubspaceNs16)
  obtain ⟨⟨T, hT, -⟩, -⟩ := h_step_hyp_10462 k K 𝓑 ι P
  have hmul : ∀ x y : P.L, mvpolyPolyDef_1348 P p (x * y) = mvpolyPolyDef_1348 P p x * mvpolyPolyDef_1348 P p y := by
    have h_mem_hyp_672 : ∀ x, mvpolyPolyDef_1348 P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (suppCoeffDef P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [mvpolyPolyDef_1348, mvpolyPolyDerivDef_50, PowerSeries.coeff_map, hT]
    intro x y
    rw [h_mem_hyp_672, h_mem_hyp_672, h_mem_hyp_672, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : deriv_eq_lem_12 P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have h_step_hyp_46566 : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (matrixLinearDef_1362 (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, matrixLinearDef_1362, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.WittSubspaceNs16 + 1)).image fun e => deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have h_le_hyp_496 : MatrixLinearStruct220 P p Γ S :=
    ⟨fun g hg => hS.sumDef_256 g (Finset.mem_union_left _ hg), hS.primeDef_174, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S h_le_hyp_496
  obtain ⟨S', hS'⟩ := h_step_hyp_8452 P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := h_step_hyp_32700 (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using mvpoly_poly_mem_lem_184 hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := h_step_hyp_44832 (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => coeff_le_lem_66 hS' (witt_subspace_mem_of_witt_lem_2 S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => witt_subspace_mem_of_witt_lem_2 S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have h_mem_hyp_26 : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      witt_subspace_mem_of_witt_lem_2 S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, h_step_hyp_46566, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have diff_det_eq_of_matrix_lem_6 : ∀ e' ≤ Fintype.card 𝓑.WittSubspaceNs16, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' matrix_linear_eq_zero_lem_1192 =>
    witt_subspace_mem_of_witt_lem_2 S'' (det_card_mem_of_submodule_matrix_lem h_step_hyp_27950 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ h_mem_hyp_26
      fun l j a b => by simpa using matrix_linear_mem_lem_2060 hS'' (coeff_le_lem_66 hS' (hW e' matrix_linear_eq_zero_lem_1192 l j a b))) rfl
      (le_of_eq (by simp))
  have matrix_linear_eq_lem_5150 : ∀ e' : ℕ, matrixLinearDef_1572 (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine matrix_linear_mem_lem_106 hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.core_arithmetic_prop_lem_12 (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.primeDef_174 i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.prop_fld_2364] at h
      simp only [↓reduceIte, 𝓑.prop_fld_716, map_one] at h
      convert h using 1
      ring
    exact witt_subspace_mem_of_witt_lem_2 S' (S'.mul_mem _ _ _ _ _ _ (coeff_le_lem_66 hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ S.V 0 1 :=
    hS.sumDef_256 _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (matrix_linear_mem_lem_2060 hS'' (coeff_le_lem_66 hS' hφ))
    (diff_det_eq_of_matrix_lem_6 e he)) (matrix_linear_eq_lem_5150 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (matrix_linear_eq_lem_5150 e) (diff_det_eq_of_matrix_lem_6 0 (Nat.zero_le _))
  have h_le_hyp_1094 : IsUnit (PowerSeries.C (MvPolynomial.C (deriv_eq_lem_12 P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := matrix_linear_dvd_lem_72 _ (hκ.pow _) h_le_hyp_1094 (log_height_le_lem_26 e (2 * D)) (log_height_le_lem_26 0 (2 * D))
    (matrix_det_card_mem_lem_2 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (matrix_det_card_mem_lem_2 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := h_step_hyp_39984 (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, matrix_det_coeff_dvd_lem, witt_det_eq_of_matrix_lem _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (witt_subspace_mem_of_witt_lem_2 S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (witt_subspace_mem_of_witt_lem_2 S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : mvpolyPolyDerivDef_50 (fun i => suppCoeffDef P (.inr (p i))) (mvpolyPolyDef_744 P e D) =
      matrixDetDef_28 (fun m => PowerSeries.coeff m (mvpolyPolyDef_1348 P p (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0))) D := by
    rw [mvpolyPolyDef_744, matrixDetDef_28, matrixDetDef_28, mvpolyPolyDerivDef_50, AlgHom.map_det]
    congr 1
    ext i j
    simp [mvpolyPolyDef_1348, mvpolyPolyDerivDef_50]
  rw [hH]
  refine witt_subspace_mem_of_witt_lem_2 S' H rfl ?_
  have h_le_hyp_11532 : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have h_lt_hyp_964 : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at h_le_hyp_11532
  have h_val_hyp_260 : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have h_lt_hyp_1232 : (0 : ℝ) < s := by positivity
  have h_eq_hyp_3386 : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left h_val_hyp_260 h_eq_hyp_3386]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ h_lt_hyp_1232]
    nlinarith [mul_le_mul_of_nonneg_right h_lt_hyp_964.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end Corollaries.Curves
