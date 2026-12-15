import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart5

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

def matrix_linear_exists_lem_470 (N : ℕ) : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrix_eq_lem_1104 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} : TensorLiouvilleNs68 N A B ↔ matrix_linear_exists_lem_470 N A = matrix_linear_exists_lem_470 N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem polynomial_rings_eq_lem_5264 (N : ℕ) (A : AbelianHeightsNs14 g ℤ) : TensorLiouvilleNs68 N A A := matrix_eq_lem_1104.2 rfl
theorem polynomial_rings_eq_lem_6244 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) : TensorLiouvilleNs68 N B A := matrix_eq_lem_1104.2 (matrix_eq_lem_1104.1 h).symm
theorem polynomial_rings_dvd_lem_58 {N : ℕ} {A B C : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) (h' : TensorLiouvilleNs68 N B C) : TensorLiouvilleNs68 N A C :=
  matrix_eq_lem_1104.2 ((matrix_eq_lem_1104.1 h).trans (matrix_eq_lem_1104.1 h'))
theorem matrix_linear_eq_lem_9064 {N N' : ℕ} {A B : AbelianHeightsNs14 g ℤ} (d : N ∣ N') (h : TensorLiouvilleNs68 N' A B) : TensorLiouvilleNs68 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem matrix_linear_prop_of_matrix_lem_262 {N : ℕ} {A B C D : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) (h' : TensorLiouvilleNs68 N C D) : TensorLiouvilleNs68 N (A * C) (B * D) := by
  rw [matrix_eq_lem_1104] at *; rw [map_mul, map_mul, h, h']

theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem polynomial_rings_eq_lem_2668 (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (-A) = -combinatoricsGraphDef_32 A := by ext i j; simp [combinatoricsGraphDef_32]
theorem matrix_linear_eq_lem_11938 (γ : IsMultiplicativeSpectrumPoint g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem matrix_linear_exists_lem_144 (γ : IsMultiplicativeSpectrumPoint g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem matrix_mem_lem_264 (γ : IsMultiplicativeSpectrumPoint g) : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← matrix_eq_lem_772, matrix_linear_eq_lem_11938, matrix_eq_lem_1702])

section
variable (h2 : ArtinGaloisNs94)
include h2
theorem matrix_linear_eq_lem_6006 (γ : AbelianHeightsNs14 g ℤ) : arithmeticAction γ = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ) := funext fun τ => (h2 g).1 γ τ
theorem polynomial_rings_mem_lem_578 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ.1 τ ∈ absDef_314 g := by
  rw [matrix_linear_eq_lem_6006 h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem core_arithmetic_eq_lem_24950 (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  simp only [matrix_linear_eq_lem_6006 h2]
  have : combinatoricsGraphDef_32 (δ * γ).1 = combinatoricsGraphDef_32 δ.1 * combinatoricsGraphDef_32 γ.1 := matrix_eq_lem_772 _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem core_arithmetic_eq_lem_248 (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  rw [matrix_linear_eq_lem_6006 h2]
  have : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := matrix_eq_lem_1702
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem core_arithmetic_iff_lem_162 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction (γ⁻¹).1 (arithmeticAction γ.1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 h2 _ _ h, inv_mul_cancel, core_arithmetic_eq_lem_248 h2]
theorem matrix_linear_eq_lem_4446 (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : arithmeticAction γ.1 (arithmeticAction (γ⁻¹).1 τ) = τ := by
  rw [← core_arithmetic_eq_lem_24950 h2 _ _ h, mul_inv_cancel, core_arithmetic_eq_lem_248 h2]
theorem polynomial_rings_mem_lem_470 {K : ℕ} (ε : IsMultiplicativeSpectrumPoint g) (h : TensorLiouvilleNs68 K ε.1 1 ∨ TensorLiouvilleNs68 K ε.1 (-1)) :
    ∃ ε' : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 K ε'.1 1 ∧ ∀ τ ∈ absDef_314 g, arithmeticAction ε'.1 τ = arithmeticAction ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : IsMultiplicativeSpectrumPoint g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 K (-1 : AbelianHeightsNs14 g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [core_arithmetic_eq_lem_24950 h2 _ _ hτ, matrix_linear_eq_lem_6006 h2 m.1]
      have : combinatoricsGraphDef_32 m.1 = -1 := by rw [← matrix_eq_lem_1702, ← polynomial_rings_eq_lem_2668]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem witt_subspace_eq_of_matrix_lem_54 (δ γ : IsMultiplicativeSpectrumPoint g) {X : Set (ArtinGaloisNs1088 g)} (h : X ⊆ absDef_314 g) :
    arithmeticAction (δ * γ).1 '' X = arithmeticAction δ.1 '' (arithmeticAction γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => core_arithmetic_eq_lem_24950 h2 _ _ (h hτ)
theorem matrix_eq_lem_2962 (X : Set (ArtinGaloisNs1088 g)) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => core_arithmetic_eq_lem_248 h2 τ, Set.image_id']
theorem polynomial_rings_subset_lem_52 (γ : IsMultiplicativeSpectrumPoint g) {X : Set (ArtinGaloisNs1088 g)} (h : X ⊆ absDef_314 g) : arithmeticAction γ.1 '' X ⊆ absDef_314 g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact polynomial_rings_mem_lem_578 h2 γ (h hτ)
theorem polynomial_rings_eq_lem_5726 {γ : IsMultiplicativeSpectrumPoint g} {X Y : Set (ArtinGaloisNs1088 g)} (h : X ⊆ absDef_314 g) (e : arithmeticAction γ.1 '' X = Y) :
    arithmeticAction (γ⁻¹).1 '' Y = X := by
  rw [← e, ← witt_subspace_eq_of_matrix_lem_54 h2 _ _ h, inv_mul_cancel, matrix_eq_lem_2962 h2]
theorem polynomial_rings_mem_lem_546 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (X : Set (ArtinGaloisNs1088 g)) : X ⊆ abelian_heights_le_lem_94 Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (core_arithmetic_eq_lem_248 h2 τ).symm⟩
theorem polynomial_rings_eq_lem_3604 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {γ : IsMultiplicativeSpectrumPoint g} (hγ : γ ∈ Γ) {X : Set (ArtinGaloisNs1088 g)} (h : X ⊆ absDef_314 g) :
    abelian_heights_le_lem_94 Γ (arithmeticAction γ.1 '' X) = abelian_heights_le_lem_94 Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (core_arithmetic_eq_lem_24950 h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← core_arithmetic_eq_lem_24950 h2 _ _ (h hy), inv_mul_cancel_right]
theorem abs_exists_lem_504 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (hΓ : Γ.FiniteIndex) {X : Set (ArtinGaloisNs1088 g)} (h : X ⊆ absDef_314 g) :
    {Z | ∃ γ : IsMultiplicativeSpectrumPoint g, Z = abelian_heights_le_lem_94 Γ (arithmeticAction γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : IsMultiplicativeSpectrumPoint g ⧸ Γ => abelian_heights_le_lem_94 Γ (arithmeticAction (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [witt_subspace_eq_of_matrix_lem_54 h2 _ _ h, polynomial_rings_eq_lem_3604 h2 (Γ.inv_mem δ.2) (polynomial_rings_subset_lem_52 h2 γ h)]
theorem move (h12 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) (𝔩 : Lie g) : ∃ h_step_hyp_27536 : Lie g, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536 ∧
    Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ absDef_314 g, (ArtinGaloisNs1668 𝔩 τ → ArtinGaloisNs1668 h_step_hyp_27536 (arithmeticAction γ.1 τ)) ∧
      (CoreArithmeticNs236 𝔩 τ → CoreArithmeticNs236 h_step_hyp_27536 (arithmeticAction γ.1 τ)) ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ = submoduleAbsDef h_step_hyp_27536 (arithmeticAction γ.1 τ) ∧
      finrankDef_12 h_step_hyp_27536 (arithmeticAction γ.1 τ) = finrankDef_12 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨h_step_hyp_27536, h⟩ := a 𝔩
  obtain ⟨c1, -, matrix_linear_eq_lem_12938⟩ := c 𝔩 h_step_hyp_27536 h
  refine ⟨h_step_hyp_27536, h, c1, fun τ hτ => ?_⟩
  rw [matrix_linear_eq_lem_6006 h2]
  exact ⟨(matrix_linear_eq_lem_12938 τ hτ).1, (matrix_linear_eq_lem_12938 τ hτ).2.1, (matrix_linear_eq_lem_12938 τ hτ).2.2.2⟩
end

theorem matrix_linear_subset_lem_24 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) {X Y : Set (ArtinGaloisNs1088 g)} (h : X ⊆ Y) : abelian_heights_le_lem_94 Γ X ⊆ abelian_heights_le_lem_94 Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem polynomial_rings_subset_lem_30 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : submoduleAbsDef 𝔩 τ ⊆ absDef_314 g := fun _ h => h.1

theorem polynomial_rings_eq_lem_6134 (h4 : IsArtinGaloisMemPred24) {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) (δ : IsMultiplicativeSpectrumPoint g)
    (h : TensorLiouvilleNs68 4 δ.1 1 ∨ TensorLiouvilleNs68 4 δ.1 (-1)) : SchemesCurvesNs244 ρ a (arithmeticAction δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem polynomial_rings_eq_lem_7314 (h4 : IsArtinGaloisMemPred24) {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (ha : a ∈ absDef_314 g) (δ : IsMultiplicativeSpectrumPoint g)
    (h : TensorLiouvilleNs68 4 δ.1 1 ∨ TensorLiouvilleNs68 4 δ.1 (-1)) (m : SchemesCurvesNs244 ρ (arithmeticAction δ.1 a) b u) : SchemesCurvesNs244 ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem polynomial_rings_prop_lem_326 {ρ : ℂ ≃+* ℂ} {a b x y : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : IsMatrixLinearExistsPred124 ρ u N' x y) : IsMatrixLinearExistsPred124 ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, polynomial_rings_dvd_lem_58 (mv.core_arithmetic_ne_zero_lem_468 N N' h0 d) (polynomial_rings_dvd_lem_58 (matrix_linear_eq_lem_9064 d c) (polynomial_rings_eq_lem_6244 (m.core_arithmetic_ne_zero_lem_468 N N' h0 d)))⟩
theorem polynomial_rings_mem_lem_138 {ρ : ℂ ≃+* ℂ} {a b : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (m : SchemesCurvesNs244 ρ a b u) (N : ℕ) : IsMatrixLinearExistsPred124 ρ u N a b :=
  ⟨u, m, polynomial_rings_eq_lem_5264 _ _⟩

theorem polynomial_rings_prop_lem_1294 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (l : ConvexMeasureCellNs8 g M 𝒯) {γ : IsMultiplicativeSpectrumPoint g} (h : γ ∈ artin_galois_exists_of_submodule_lem g M) :
    TensorLiouvilleNs68 (2 * M) γ.1 1 ∨ TensorLiouvilleNs68 (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ h
theorem polynomial_rings_prop_lem_1970 {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (l : ConvexMeasureCellNs8 g M 𝒯) {γ : IsMultiplicativeSpectrumPoint g} (h : γ ∈ artin_galois_exists_of_submodule_lem g M) :
    TensorLiouvilleNs68 4 γ.1 1 ∨ TensorLiouvilleNs68 4 γ.1 (-1) :=
  (polynomial_rings_prop_lem_1294 l h).imp (matrix_linear_eq_lem_9064 (l.2.1.mul_left 2)) (matrix_linear_eq_lem_9064 (l.2.1.mul_left 2))

theorem norm_abs_exists_of_card_lem {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, h_step_hyp_49020⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) h_step_hyp_49020)

theorem matrix_linear_eventually_of_submodule_prod_lem (M : ℕ) : (fun _ => 1 : ArtinGaloisNs1088 g → ℂ) ∈ artinGaloisDef_872 M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem polynomial_rings_mem_lem_238 {M : ℕ} {f f' : ArtinGaloisNs1088 g → ℂ} (h : f ∈ artinGaloisDef_872 M) (h' : f' ∈ artinGaloisDef_872 M) :
    (fun τ => f τ * f' τ) ∈ artinGaloisDef_872 M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem abs_eq_zero_lem_300 {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} {f : ArtinGaloisNs1088 g → ℂ} (h : f ∈ 𝓕) : Closed2 𝓕 {τ ∈ absDef_314 g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem polynomial_rings_subset_lem_70 {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} {W : Set (ArtinGaloisNs1088 g)} (h : Closed2 𝓕 W) : W ⊆ absDef_314 g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem polynomial_rings_exists_lem_474 {M : ℕ} {B : Set (ArtinGaloisNs1088 g)} (hB : B ⊆ absDef_314 g) (ne : B.Nonempty)
    (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ f ∈ artinGaloisDef_872 M, ∀ f' ∈ artinGaloisDef_872 M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (ArtinGaloisNs1088 g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, Closed2 (artinGaloisDef_872 M) Y) (polynomial_rings_iff_lem_290 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ artinGaloisDef_872 M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear polynomial_rings_iff_lem_290 hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, matrix_linear_eventually_of_submodule_prod_lem M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, linear_recurrence_eq_lem_96, f1⟩ := ih (fun Z IsConvexMeasureExistsPred82 => cl Z (Set.mem_insert_of_mem _ IsConvexMeasureExistsPred82))
        (fun Z IsConvexMeasureExistsPred82 => hc' Z (Set.mem_insert_of_mem _ IsConvexMeasureExistsPred82))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, polynomial_rings_mem_lem_238 hf (hT hf'), ?_, fun h => (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | IsConvexMeasureExistsPred82) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [linear_recurrence_eq_lem_96 Z IsConvexMeasureExistsPred82 τ hτ]
  obtain ⟨f, -, linear_recurrence_eq_lem_96, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := polynomial_rings_iff_lem_290 hτ; linear_recurrence_eq_lem_96 Y hY τ h

end PolynomialRingsNs244
end MatrixLinearNs2372
