import Proofs.MatrixLinear.GMatrixLinearNs718
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def EuclideanPlaneR2 (g r : ℕ) : artinGaloisDef_1040 (g + r) ⊕ artinGaloisDef_1040 (g + r) ≃ artinGaloisDef_1040 ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((convex_measure_eq_lem_4402 g r g r).sumCongr (convex_measure_eq_lem_4402 g r g r))
def matrixLinearDef_166 (s : Bool) (a : artinGaloisDef_1040 (g + r)) : artinGaloisDef_1040 ((g + g) + (r + r)) := EuclideanPlaneR2 g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def artin_galois_le_lem_2234 (s t : Bool) (Y : AbelianHeightsNs14 ((g + g) + (r + r)) R) : AbelianHeightsNs14 (g + r) R := Y.submatrix (matrixLinearDef_166 s) (matrixLinearDef_166 t)
def polynomial_rings_exists_lem_690 (Y : Bool → Bool → AbelianHeightsNs14 (g + r) R) : AbelianHeightsNs14 ((g + g) + (r + r)) R :=
  reindex (EuclideanPlaneR2 g r) (EuclideanPlaneR2 g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem matrix_linear_lt_lem_136 (s t : Bool) (Y : Bool → Bool → AbelianHeightsNs14 (g + r) R) : artin_galois_le_lem_2234 s t (polynomial_rings_exists_lem_690 Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [artin_galois_le_lem_2234, polynomial_rings_exists_lem_690, matrixLinearDef_166]
theorem matrix_linear_eq_lem_8482 {Y Z : AbelianHeightsNs14 ((g + g) + (r + r)) R} (h : ∀ s t, artin_galois_le_lem_2234 s t Y = artin_galois_le_lem_2234 s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (EuclideanPlaneR2 g r).surjective a
  obtain ⟨b, rfl⟩ := (EuclideanPlaneR2 g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def mvpoly_poly_eq_lem_12 (A : Bool → AbelianHeightsNs14 (g + r) R) : AbelianHeightsNs14 ((g + g) + (r + r)) R := matrixLinearDef_806 (A false) (A true)
theorem matrix_linear_eq_lem_1220 (s t : Bool) (A : Bool → AbelianHeightsNs14 (g + r) R) : artin_galois_le_lem_2234 s t (mvpoly_poly_eq_lem_12 A) = if s = t then A s else 0 :=
  matrix_linear_lt_lem_136 s t fun s t => if s = t then A s else 0
theorem matrix_linear_eq_lem_10842 (s t : Bool) (Y Z : AbelianHeightsNs14 ((g + g) + (r + r)) R) :
    artin_galois_le_lem_2234 s t (Y * Z) = artin_galois_le_lem_2234 s false Y * artin_galois_le_lem_2234 false t Z + artin_galois_le_lem_2234 s true Y * artin_galois_le_lem_2234 true t Z := by
  ext a b
  simp only [artin_galois_le_lem_2234, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (EuclideanPlaneR2 g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem matrix_linear_lt_lem_386 (s t : Bool) (A : Bool → AbelianHeightsNs14 (g + r) R) (Y) : artin_galois_le_lem_2234 s t (mvpoly_poly_eq_lem_12 A * Y) = A s * artin_galois_le_lem_2234 s t Y := by
  rw [matrix_linear_eq_lem_10842, matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220]; cases s <;> simp
theorem matrix_linear_lt_lem_326 (s t : Bool) (A : Bool → AbelianHeightsNs14 (g + r) R) (Y) : artin_galois_le_lem_2234 s t (Y * mvpoly_poly_eq_lem_12 A) = artin_galois_le_lem_2234 s t Y * A t := by
  rw [matrix_linear_eq_lem_10842, matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220]; cases t <;> simp
def matrixLinearDef_456 (s t : Bool) : AbelianHeightsNs14 ((g + g) + (r + r)) R →ₗ[R] AbelianHeightsNs14 (g + r) R := ⟨⟨artin_galois_le_lem_2234 s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem matrix_linear_eq_lem_5876 (s t : Bool) (Y Z : AbelianHeightsNs14 ((g + g) + (r + r)) R) : artin_galois_le_lem_2234 s t (Y - Z) = artin_galois_le_lem_2234 s t Y - artin_galois_le_lem_2234 s t Z := rfl
theorem matrix_linear_eq_lem_12376 (s t : Bool) (Y Z : AbelianHeightsNs14 ((g + g) + (r + r)) R) : artin_galois_le_lem_2234 s t (Y + Z) = artin_galois_le_lem_2234 s t Y + artin_galois_le_lem_2234 s t Z := rfl
theorem matrix_linear_eq_zero_lem_876 (s t : Bool) (c : R) (Y : AbelianHeightsNs14 ((g + g) + (r + r)) R) : artin_galois_le_lem_2234 s t (c • Y) = c • artin_galois_le_lem_2234 s t Y := rfl
theorem matrix_linear_eq_lem_3138 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → AbelianHeightsNs14 (g + r) R) :
    (mvpoly_poly_eq_lem_12 A).map f = mvpoly_poly_eq_lem_12 fun j => (A j).map f := matrix_linear_eq_lem_8482 fun s t => by
  change (artin_galois_le_lem_2234 s t (mvpoly_poly_eq_lem_12 A)).map f = _
  rw [matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem abs_lt_lem_162 : J (Fin ((g + g) + (r + r))) R = mvpoly_poly_eq_lem_12 fun _ => J (Fin (g + r)) R := matrix_linear_eq_lem_8482 fun s t => by
  rw [matrix_linear_eq_lem_1220]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [artin_galois_le_lem_2234, matrixLinearDef_166, EuclideanPlaneR2, J, one_apply]
theorem matrix_linear_eq_lem_12208 : primeDef (g + g) (r + r) R = mvpoly_poly_eq_lem_12 fun _ => primeDef g r R := matrix_linear_eq_lem_8482 fun s t => by
  have h1 : ∀ a, mvpoly_poly_det_exists_lem_2 (g + g) (r + r) R (convex_measure_eq_lem_4402 g r g r (.inl a)) = mvpoly_poly_det_exists_lem_2 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [convex_measure_eq_lem_4402, mvpoly_poly_det_exists_lem_2]
  have h2 : ∀ a, mvpoly_poly_det_exists_lem_2 (g + g) (r + r) R (convex_measure_eq_lem_4402 g r g r (.inr a)) = mvpoly_poly_det_exists_lem_2 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [convex_measure_eq_lem_4402, mvpoly_poly_det_exists_lem_2]
  rw [matrix_linear_eq_lem_1220]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [artin_galois_le_lem_2234, matrixLinearDef_166, EuclideanPlaneR2, primeDef, diagonal_apply, h1, h2]
theorem matrix_linear_iff_lem_758 {c : R} {Y : AbelianHeightsNs14 ((g + g) + (r + r)) R} : MatrixLinearSpanNs2 c Y ↔ ∀ s t,
    (artin_galois_le_lem_2234 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * artin_galois_le_lem_2234 s t Y = 0 ∧
      artin_galois_le_lem_2234 s t Y * primeDef g r R = c • if s = t then primeDef g r R else 0 := by
  have e1 : ∀ s t, artin_galois_le_lem_2234 s t (Yᵀ * J _ R + J _ R * Y) = (artin_galois_le_lem_2234 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * artin_galois_le_lem_2234 s t Y :=
    fun s t => by rw [abs_lt_lem_162, matrix_linear_eq_lem_12376, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326]; rfl
  have e2 : ∀ s t, artin_galois_le_lem_2234 s t (Y * primeDef _ _ R) = artin_galois_le_lem_2234 s t Y * primeDef g r R := fun s t => by rw [matrix_linear_eq_lem_12208, matrix_linear_lt_lem_326]
  have matrix_linear_eq_lem_9940 : ∀ s t, artin_galois_le_lem_2234 s t (c • primeDef (g + g) (r + r) R) = c • if s = t then primeDef g r R else 0 := fun s t => by
    rw [matrix_linear_eq_lem_12208, matrix_linear_eq_zero_lem_876, matrix_linear_eq_lem_1220]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, matrix_linear_eq_lem_9940]⟩,
    fun h => ⟨matrix_linear_eq_lem_8482 fun s t => by rw [e1, (h s t).1]; rfl, matrix_linear_eq_lem_8482 fun s t => by rw [e2, matrix_linear_eq_lem_9940, (h s t).2]⟩⟩
theorem matrix_linear_eq_lem_6046 {c : R} {A : Bool → AbelianHeightsNs14 (g + r) R} (h : ∀ j, MatrixLinearSpanNs2 c (A j)) : MatrixLinearSpanNs2 c (mvpoly_poly_eq_lem_12 A) := matrix_linear_iff_lem_758.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [matrix_linear_eq_lem_1220, if_true]; exact h s
  · simp [matrix_linear_eq_lem_1220, e, Ne.symm e]
theorem MatrixLinearSpanNs2.artin_galois_le_lem_2234 {c : R} {Y : AbelianHeightsNs14 ((g + g) + (r + r)) R} (h : MatrixLinearSpanNs2 c Y) (s : Bool) : MatrixLinearSpanNs2 c (artin_galois_le_lem_2234 s s Y) := by
  have := matrix_linear_iff_lem_758.1 h s s
  rwa [if_pos rfl] at this
theorem matrix_linear_mem_lem_2208 : MatrixLinearSpanNs2 (-1 : R) (pp g r R - primeDef g r R) :=
  ⟨by rw [PolynomialRingsNs660, transpose_sub, matrix_linear_eq_lem_800, matrix_linear_eq_lem_8566, mul_sub, abs_iff_lem_92, abs_lt_lem_70]; noncomm_ring, by rw [sub_mul, abs_eq_zero_lem_160, abs_lt_lem_206]; simp⟩
end
theorem MatrixLinearNs718.core_arithmetic_eq_lem_19562 (F : MatrixLinearNs718) {T : Bool → ArtinGaloisNs1088 (g + r)} (h : ∀ j, T j ∈ absDef_574 g r) :
    zmodDef_96 (T false) (T true) ∈ absDef_574 (g + g) (r + r) ∧ matrixLinearDef_1292 (zmodDef_96 (T false) (T true)) = mvpoly_poly_eq_lem_12 fun j => matrixLinearDef_1292 (T j) :=
  have k := (F.val_fld_146 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)} {π : Bool → G →* IsMultiplicativeSpectrumPoint g} {𝒯 : Set (Bool → ArtinGaloisNs1088 (g + r))}
theorem mvpoly_poly_eq_zero_of_coeff_lem_2 (F : MatrixLinearNs718) (M : AbelianHeightsStruct12 ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, IsTensorLiouvilleExistsPred10 Y → ∀ s t, (matrixLinearDef_1292 (T s) - matrixLinearDef_1292 (T' s)) * coreArithmeticDef_926 ℂ (artin_galois_le_lem_2234 s t Y) - coreArithmeticDef_926 ℂ (artin_galois_le_lem_2234 s t Y) * (matrixLinearDef_1292 (T t) - matrixLinearDef_1292 (T' t)) =
      ∑ i, c i • (complexAnalyticDef_30 ℂ (ρ s (γ i)) * coreArithmeticDef_926 ℂ (artin_galois_le_lem_2234 s t Y) * complexAnalyticDef_30 ℂ (ρ t (γ i))⁻¹ - coreArithmeticDef_926 ℂ (artin_galois_le_lem_2234 s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (matrixLinearDef_456 s t) (k Y hY)
  rw [map_sum, (F.core_arithmetic_eq_lem_19562 (M.mem T h)).2, (F.core_arithmetic_eq_lem_19562 (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = artin_galois_le_lem_2234 s t _
    simp only [sub_mul, mul_sub, matrix_linear_eq_lem_5876, matrix_linear_lt_lem_386, matrix_linear_lt_lem_326]; rfl
  · change c i • coreArithmeticDef_926 ℂ (artin_galois_le_lem_2234 s t ((mvpoly_poly_eq_lem_12 fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (mvpoly_poly_eq_lem_12 fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [matrix_linear_eq_lem_3138 _ Int.cast_zero, matrix_linear_eq_lem_3138 _ Int.cast_zero, matrix_linear_eq_lem_5876, matrix_linear_lt_lem_326, matrix_linear_lt_lem_386, matrix_eq_lem_770, matrix_eq_lem_2582, matrix_eq_lem_2582,
      ← submodule_matrix_mem_lem_28 (K := ℂ), ← submodule_matrix_mem_lem_28 (K := ℂ)]
    rfl

theorem matrix_linear_exists_lem_1036 (F : MatrixLinearNs718) (M : AbelianHeightsStruct12 ρ π 𝒯) {𝔲 : Sub r} (u : PolynomialRingsNs2078 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, OptimalSubvarieties.ArtinGaloisNs1668 (IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true))) (T true) := fun T hT => by
  have le : IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) ≤ combinatorics_graph_mem_lem_360 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, core_arithmetic_eq_lem_23376] at this
  have st : ∀ γ, ∀ A ∈ IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)), complexAnalyticDef_136 ℚ (ρ true γ) A ∈ IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) :=
    fun γ A h δ => by rw [← core_arithmetic_eq_lem_6512, ← map_mul]; exact h _
  have linear_recurrence_eq_lem_486 : ∀ T ∈ 𝒯, ∀ A ∈ IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)), (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (s true)) * coreArithmeticDef_926 ℂ A -
      coreArithmeticDef_926 ℂ A * (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (s true)) ∈ OptimalSubvarieties.core_arithmetic_le_lem (IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := mvpoly_poly_eq_zero_of_coeff_lem_2 F M hT hs
    obtain ⟨d, hd⟩ := polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 (le hA)).2
    have := k (mvpoly_poly_eq_lem_12 fun _ => A) (polynomial_rings_ne_zero_lem_164.2 ⟨d, matrix_linear_eq_lem_6046 fun _ => hd⟩) true true
    rw [matrix_linear_eq_lem_1220, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (submodule_le_lem_112 hA))
    have := submodule_le_lem_112 (st (γ i) A hA)
    rwa [submodule_matrix_iff_lem_24] at this
  refine ⟨M.mem T hT _, fun A hA => (matrix_linear_iff_lem_1000.1 (le hA)).2, fun A hA => ?_⟩
  have linear_recurrence_eq_lem_500 : matrixLinearDef_1292 (s true) * coreArithmeticDef_926 ℂ A - coreArithmeticDef_926 ℂ A * matrixLinearDef_1292 (s true) ∈ OptimalSubvarieties.core_arithmetic_le_lem (IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true))) :=
    mvpoly_poly_iff_lem_178.2 fun l γ => by
      rw [← matrix_linear_eq_lem_7408]
      refine mvpoly_poly_iff_lem_178.1 ?_ l
      rw [matrix_linear_eq_lem_964, ← submodule_matrix_iff_lem_24, ← (F.matrix_linear_mem_lem_830 (M.mem s hs _) (M.prop_fld_1120 true γ).1).2]
      convert add_mem (submodule_le_lem_38 le (linear_recurrence_eq_lem_486 _ (M.artin_galois_exists_of_submodule_lem γ s hs) _ (st γ A hA)))
        ((F.matrix_linear_prop_lem_2132 (F.matrix_linear_mem_lem_1506 (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * coreArithmeticDef_926 ℂ _ - coreArithmeticDef_926 ℂ _ * _)
      noncomm_ring
  convert add_mem (linear_recurrence_eq_lem_486 T hT A hA) linear_recurrence_eq_lem_500 using 1
  change _ * coreArithmeticDef_926 ℂ _ - coreArithmeticDef_926 ℂ _ * _ = _
  noncomm_ring
end
theorem artin_galois_exists_lem_268 (F : MatrixLinearNs718) : AbelianHeightsStruct196 := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)), fun _ => Iff.rfl,
  matrix_linear_exists_lem_1036 F M u hs, fun _ hT => F.finrank_submodule_subset_lem (M.mem s hs _) u ⟨hT.1, submodule_le_lem_38 (fun A h => by
    have := h 1
    rwa [map_one, core_arithmetic_eq_lem_23376] at this) hT.2⟩, fun _ => F.matrix_linear_mem_lem_2378 (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (polynomialRingsDef_1072 : p * q = 0) (qp : q * p = 0)
theorem matrix_linear_prop_of_sum_lem_110 {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq polynomialRingsDef_1072 qp
theorem matrix_linear_prop_of_sum_lem_20 {u D₁ D₂ : A} {c : ℂ} (cont_eq_zero_lem : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (h_step_hyp_13094 : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (h_step_hyp_13280 : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, polynomialRingsDef_1072, qp, cont_eq_zero_lem, pu, matrix_linear_prop_of_sum_lem_110 pp, matrix_linear_prop_of_sum_lem_110 qq,
      matrix_linear_prop_of_sum_lem_110 polynomialRingsDef_1072, matrix_linear_prop_of_sum_lem_110 qp, matrix_linear_prop_of_sum_lem_110 cont_eq_zero_lem, matrix_linear_prop_of_sum_lem_110 pu, d₁.1, d₁.2, d₂.1, d₂.2, matrix_linear_prop_of_sum_lem_110 d₁.1, matrix_linear_prop_of_sum_lem_110 d₁.2, matrix_linear_prop_of_sum_lem_110 d₂.1, matrix_linear_prop_of_sum_lem_110 d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, h_step_hyp_13094, h_step_hyp_13280, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, polynomial_rings_le_lem_1128⟩, ⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩, a7, core_arithmetic_le_lem_6554⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, polynomialRingsDef_1072, qp, cont_eq_zero_lem, pu, matrix_linear_prop_of_sum_lem_110 pp, matrix_linear_prop_of_sum_lem_110 qq,
    matrix_linear_prop_of_sum_lem_110 polynomialRingsDef_1072, matrix_linear_prop_of_sum_lem_110 qp, matrix_linear_prop_of_sum_lem_110 cont_eq_zero_lem, matrix_linear_prop_of_sum_lem_110 pu, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, matrix_linear_prop_of_sum_lem_110 a1, matrix_linear_prop_of_sum_lem_110 a2, matrix_linear_prop_of_sum_lem_110 a3, matrix_linear_prop_of_sum_lem_110 polynomial_rings_le_lem_1128, matrix_linear_prop_of_sum_lem_110 polynomial_rings_le_lem_1056, matrix_linear_prop_of_sum_lem_110 polynomial_rings_exists_lem_148,
    matrix_linear_prop_of_sum_lem_110 a7, matrix_linear_prop_of_sum_lem_110 core_arithmetic_le_lem_6554, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem matrix_linear_eq_lem_1610 {y w : A} (h_eq_hyp_6448 : y * q = 0) (polynomial_rings_eq_of_mvpoly_poly_lem_1356 : p * y = 0) (hy : y = y * p + q * y - q * y * p) (matrixLinearDef_1020 : w * q = -q)
    (tensorPower : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, polynomialRingsDef_1072, qp, h_eq_hyp_6448, polynomial_rings_eq_of_mvpoly_poly_lem_1356, matrixLinearDef_1020, tensorPower, matrix_linear_prop_of_sum_lem_110 pp, matrix_linear_prop_of_sum_lem_110 qq,
    matrix_linear_prop_of_sum_lem_110 polynomialRingsDef_1072, matrix_linear_prop_of_sum_lem_110 qp, matrix_linear_prop_of_sum_lem_110 h_eq_hyp_6448, matrix_linear_prop_of_sum_lem_110 polynomial_rings_eq_of_mvpoly_poly_lem_1356, matrix_linear_prop_of_sum_lem_110 matrixLinearDef_1020, matrix_linear_prop_of_sum_lem_110 tensorPower, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def matrixLinearDef_526 (R : Type) [CommRing R] : AbelianHeightsNs14 (g + r) R →ₗ[R] AbelianHeightsNs14 g R := ⟨⟨artin_galois_mem_lem_1100, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem matrix_linear_eq_lem_10482 {γ δ : IsMultiplicativeSpectrumPoint (g + r)} {γ₀ δ₀ : IsMultiplicativeSpectrumPoint g} (h : MatrixLinearNs1276 γ) (k : MatrixLinearNs1276 δ) (e : γ₀.1 = artin_galois_mem_lem_1100 γ.1) (f : δ₀.1 = artin_galois_mem_lem_1100 δ.1) :
    (γ₀ * δ₀).1 = artin_galois_mem_lem_1100 (γ * δ).1 := by
  have z : complexAnalyticDef_30 ℤ δ = δ.1 := by ext; simp [complexAnalyticDef_30]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    matrix_linear_eq_lem_5092 (X := 1) (Y := 1) (by rw [matrix_linear_iff_lem_364.1 h, mul_one]) (by rw [← z, matrix_linear_eq_lem_8662 k, one_mul])]
theorem core_arithmetic_mem_of_matrix_lem_40 {𝔥 : Lie (g + r)} {w : AbelianHeightsNs14 (g + r) ℚ} (hw : w ∈ 𝔥) (abelianHeightsDef_260 : MatrixLinearSpanNs2 (-1) w) (complexAnalyticDef_38 : artin_galois_mem_lem_1100 w = 0) {y : AbelianHeightsNs14 (g + r) ℂ}
    (core_arithmetic_le_lem_1694 : MatrixLinearSpanNs2 0 y) (y2 : artin_galois_mem_lem_1100 y = 0) (k : y * coreArithmeticDef_926 ℂ w - coreArithmeticDef_926 ℂ w * y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥) : y ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔥 := by
  have complexAnalyticDef_128 := abelianHeightsDef_260.coreArithmeticDef_926 (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [matrix_linear_eq_lem_1610 (matrix_linear_eq_lem_7698 g r ℂ) (abs_lt_lem_206 g r ℂ) (abs_eq_zero_lem_160 g r ℂ) (abs_eq_zero_lem_110 g r ℂ) (by simpa using core_arithmetic_le_lem_1694.2) (by simpa using core_arithmetic_le_lem_1694.p) (matrix_linear_eq_lem_1522 core_arithmetic_le_lem_1694 y2)
    (by simpa using complexAnalyticDef_128.2) (by simpa using complexAnalyticDef_128.p) (matrix_linear_eq_lem_1522 complexAnalyticDef_128 (by change coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 w) = 0; rw [complexAnalyticDef_38, matrix_eq_zero_lem_274]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (linear_recurrence_eq_zero_lem_28 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ k _ (submodule_le_lem_112 hw))

theorem abelian_heights_lt_lem_46 (F : MatrixLinearNs718) : IsFinrankLePred58 := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs val_lt_lem_128 T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.prop_fld_1120 j γ).1
  have key : ∀ T' ∈ 𝒯, matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, MatrixLinearSpanNs2 0 (matrixLinearDef_1292 (T j) - matrixLinearDef_1292 (T' j)) := fun j => by
      simpa using (F.matrix_linear_mem_lem_2684 (M.mem T hT j)).core_arithmetic_prop_lem_12 (F.matrix_linear_mem_lem_2684 (M.mem T' hT' j))
    have x1 : MatrixLinearSpanNs2 0 (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false))) := by simpa using (d true).core_arithmetic_prop_lem_12 (d false)
    have core_arithmetic_le_lem_5742 : artin_galois_mem_lem_1100 (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false))) =
        matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (T true)) - artinGaloisDef_132 (tau_2 (T' true)) - (artinGaloisDef_132 (tau_2 (T false)) - artinGaloisDef_132 (tau_2 (T' false)))) := by
      simp only [matrix_linear_eq_lem_5698, matrix_eq_lem_682, F.matrix_linear_eq_lem_10328 (M.mem T hT _), F.matrix_linear_eq_lem_10328 (M.mem T' hT' _)]
    have s1 : ∀ y ∈ combinatorics_graph_mem_lem_360 𝔲 (s true), artin_galois_mem_lem_1100 y = 0 → (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false))) * coreArithmeticDef_926 ℂ y -
        coreArithmeticDef_926 ℂ y * (matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false))) ∈ OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 (s true)) := by
      intro y hy sumDef_200
      obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := mvpoly_poly_eq_zero_of_coeff_lem_2 F M hT hT'
      have linear_recurrence_eq_lem_486 := k (mvpoly_poly_eq_lem_12 fun _ => pp g r ℚ - primeDef g r ℚ) (polynomial_rings_ne_zero_lem_164.2 ⟨_, matrix_linear_eq_lem_6046 fun _ => matrix_linear_mem_lem_2208⟩)
      have linear_recurrence_eq_lem_500 := k (polynomial_rings_exists_lem_690 fun s t => cond s (cond t 0 (1 - pp g r ℚ - primeDef g r ℚ)) (cond t (pp g r ℚ + primeDef g r ℚ - 1) 0))
        (polynomial_rings_ne_zero_lem_164.2 ⟨0, matrix_linear_iff_lem_758.2 fun s t => by
          cases s <;> cases t <;>
            simp [matrix_linear_lt_lem_136, matrix_linear_eq_lem_800, matrix_linear_eq_lem_8566, sub_mul, add_mul, mul_sub, mul_add, abs_iff_lem_92, abs_lt_lem_70, abs_eq_zero_lem_160, abs_lt_lem_206] <;> abel⟩)
      have h_step_hyp_13094 := linear_recurrence_eq_lem_486 false false
      have h_step_hyp_13280 := linear_recurrence_eq_lem_486 true true
      have h21 := linear_recurrence_eq_lem_500 true false
      have h12 := linear_recurrence_eq_lem_500 false true
      simp only [matrix_linear_eq_lem_1220, matrix_linear_lt_lem_136, if_true, cond_true, cond_false, matrix_eq_lem_770, matrix_eq_lem_2126, matrix_eq_lem_2794, matrix_linear_eq_lem_12232, matrix_linear_eq_lem_9756] at h_step_hyp_13094 h_step_hyp_13280 h21 h12
      have c' := hc.coreArithmeticDef_926 (K := ℂ)
      rw [matrix_linear_prop_of_sum_lem_20 (matrix_linear_eq_lem_7698 g r ℂ) (abs_lt_lem_206 g r ℂ) (abs_eq_zero_lem_160 g r ℂ) (abs_eq_zero_lem_110 g r ℂ) c'.2 c'.p
        (matrix_linear_eq_lem_1522 c' (by change coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 y) = 0; rw [sumDef_200, matrix_eq_zero_lem_274])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨matrix_linear_eq_lem_12212 (hP _ _), matrix_linear_eq_lem_8662 (hP _ _)⟩,
          ⟨matrix_linear_eq_lem_12212 (matrix_linear_eq_lem_3084 (hP _ _)), matrix_linear_eq_lem_8662 (matrix_linear_eq_lem_3084 (hP _ _))⟩, ⟨matrix_linear_eq_lem_12212 (hP _ _), matrix_linear_eq_lem_8662 (hP _ _)⟩,
          matrix_linear_eq_lem_12212 (matrix_linear_eq_lem_3084 (hP _ _)), matrix_linear_eq_lem_8662 (matrix_linear_eq_lem_3084 (hP _ _))⟩) h_step_hyp_13094 h_step_hyp_13280 h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (submodule_le_lem_112 hy))
      have := (matrix_linear_iff_lem_180 (val_lt_lem_128 (γ i)) _).1 (submodule_le_lem_112 hy)
      rwa [complexAnalyticDef_136, _root_.mul_inv_rev, inv_inv, matrix_eq_lem_660, matrix_eq_lem_660] at this
    have linear_recurrence_eq_lem_476 := M.pure.key false true (IsMatrixLinearMemPred30 (π true) (π false) Set.univ 1)
      (fun γ => matrix_linear_mem_lem_1312 (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (submodule_mem_lem_328 matrix_linear_le_lem_1484)
    rw [matrix_eq_lem_2916, core_arithmetic_eq_lem_20202, mul_one, one_mul, ← core_arithmetic_eq_lem_17614] at linear_recurrence_eq_lem_476
    obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38⟩ := F.complex_analytic_eq_of_exp_lem ms'
    have hw : w ∈ combinatorics_graph_mem_lem_360 𝔲 (s true) := F.artin_galois_le_lem_2424 ms' u ((le_sup_left : OptimalSubvarieties.submoduleDef_14 _ ≤ tensorLiouvilleDef_70 𝔲 _) polynomial_rings_lt_lem_158)
    generalize matrixLinearDef_1292 (T true) - matrixLinearDef_1292 (T' true) - (matrixLinearDef_1292 (T false) - matrixLinearDef_1292 (T' false)) = x at *
    generalize artinGaloisDef_132 (tau_2 (T true)) - artinGaloisDef_132 (tau_2 (T' true)) - (artinGaloisDef_132 (tau_2 (T false)) - artinGaloisDef_132 (tau_2 (T' false))) = x₀ at *
    have witt_subspace_eq_lem_2272 : ∀ A ∈ combinatorics_graph_mem_lem_360 𝔲 (s true), x * coreArithmeticDef_926 ℂ A - coreArithmeticDef_926 ℂ A * x ∈ OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := polynomial_rings_ne_zero_lem_164.1 (matrix_linear_iff_lem_1000.1 hA).2
      have c' := hc.coreArithmeticDef_926 (K := ℂ)
      have s2 : matrix_linear_exists_lem_20 (complexAnalyticDef_68 x₀) (coreArithmeticDef_926 ℝ (artin_galois_mem_lem_1100 A)) ∈ submoduleMatrixSubmoduleDef ℝ ((combinatorics_graph_mem_lem_360 𝔲 (s true)).toSubmodule.map (matrixLinearDef_526 ℚ)) :=
        matrix_linear_mem_of_submodule_lem_68 ⟨⟨fun y => matrix_linear_exists_lem_20 y (coreArithmeticDef_926 ℝ (artin_galois_mem_lem_1100 A)), fun _ _ => abelian_heights_eq_lem_1074 _ _ _⟩, fun _ _ => artin_galois_eq_lem_66 _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change matrix_linear_exists_lem_20 (Matrix.map (complexAnalyticDef_70 _ * 1 * complexAnalyticDef_70 _) _) _ ∈ _
          rw [mul_one, ← core_arithmetic_eq_lem_994, core_arithmetic_eq_lem_4806, ← submodule_matrix_iff_lem_24, ← matrix_linear_eq_lem_2514 hc (matrix_linear_eq_lem_10010 (hP true γ) (matrix_linear_eq_lem_3084 (hP false γ)))
            (matrix_linear_eq_lem_10482 (hP _ _) (matrix_linear_eq_lem_3084 (hP _ _)) (M.prop_fld_1120 _ _).2 (by simpa only [map_inv] using (M.prop_fld_1120 false γ⁻¹).2))]
          exact submodule_matrix_mem_lem_40 ⟨_, (matrix_linear_iff_lem_1280 (val_lt_lem_128 γ) A).1 hA, rfl⟩) _ linear_recurrence_eq_lem_476
      rw [core_arithmetic_eq_lem_22550, ← matrix_linear_iff_of_submodule_matrix_lem, matrix_eq_lem_682, matrix_eq_lem_692, matrix_eq_lem_692, matrix_linear_eq_of_matrix_lem_1142, ← core_arithmetic_le_lem_5742] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (OptimalSubvarieties.core_arithmetic_le_lem (combinatorics_graph_mem_lem_360 𝔲 (s true))).map (matrixLinearDef_526 ℂ) :=
        matrix_linear_mem_of_submodule_matrix_lem_44 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, submodule_le_lem_112 hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := submodule_abs_exists_lem_10 (fun _ h => (matrix_linear_iff_lem_1000.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (submodule_le_lem_112 hw))
      have complexAnalyticDef_128 := abelianHeightsDef_260.coreArithmeticDef_926 (K := ℂ)
      have := core_arithmetic_mem_of_matrix_lem_40 hw abelianHeightsDef_260 complexAnalyticDef_38 (y := x * coreArithmeticDef_926 ℂ A - coreArithmeticDef_926 ℂ A * x - (A' + e • coreArithmeticDef_926 ℂ w))
        (by simpa using (x1.matrix_linear_le_of_matrix_lem_2 c').core_arithmetic_prop_lem_12 (he.add (complexAnalyticDef_128.smul e)))
        (by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_5698, matrix_linear_eq_lem_8096, matrix_linear_eq_lem_3496, matrix_linear_eq_lem_13980 x1 c', matrix_linear_eq_lem_13980 c' x1, show artin_galois_mem_lem_1100 A' = _ from a2,
              show artin_galois_mem_lem_1100 (coreArithmeticDef_926 ℂ w) = coreArithmeticDef_926 ℂ (artin_galois_mem_lem_1100 w) from rfl, complexAnalyticDef_38, matrix_eq_zero_lem_274, smul_zero, add_zero]; exact sub_self _)
        (by
          have mvpoly_poly_eq_lem_1986 := s1 _ (matrix_linear_mem_of_submodule_lem_232 hA hw) (by rw [matrix_linear_eq_lem_5698, matrix_linear_eq_lem_13980 hc abelianHeightsDef_260, matrix_linear_eq_lem_13980 abelianHeightsDef_260 hc, complexAnalyticDef_38]; simp)
          have polynomial_rings_eq_lem_4406 := linear_recurrence_eq_zero_lem_28 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ (s1 w hw complexAnalyticDef_38) _ (submodule_le_lem_112 hA)
          have polynomial_rings_eq_lem_3516 := linear_recurrence_eq_zero_lem_28 (fun _ a _ b => matrix_linear_mem_of_submodule_lem_232 a b) _ a3 _ (submodule_le_lem_112 hw)
          rw [matrix_eq_lem_770, matrix_eq_lem_2582, matrix_eq_lem_2582] at mvpoly_poly_eq_lem_1986
          convert sub_mem (add_mem mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) polynomial_rings_eq_lem_3516 using 1
          generalize A' + e • coreArithmeticDef_926 ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact mvpoly_poly_iff_lem_178.2 fun l => F.matrix_linear_mem_lem_2378 ms' u (polynomial_rings_ne_zero_lem_164.2 ⟨_, x1.artin_galois_le_lem_818 l⟩) (matrix_linear_iff_lem_1230.2 fun A hA => by
      have := mvpoly_poly_iff_lem_178.1 (witt_subspace_eq_lem_2272 A hA) l
      rwa [matrix_eq_lem_2644, matrix_eq_lem_2970, matrix_eq_lem_2876] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → ArtinGaloisNs1088 (g + r) => matrixLinearDef_1292 (τ j)) {τ | ∀ j, τ j ∈ absDef_574 g r} := fun j =>
    F.cont_eq_of_det_lem.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(OptimalSubvarieties.core_arithmetic_le_lem _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end OptimalSubvarieties.MatrixLinearNs1842.G
