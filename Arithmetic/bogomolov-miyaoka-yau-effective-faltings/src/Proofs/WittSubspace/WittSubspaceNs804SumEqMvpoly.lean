module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.WittSubspaceNs804
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_of_mvpoly_poly_lem_52 {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∃ D : γ ⊕ Fin s → S, ∀ z, 𝒮.MatrixLinearNs108 c t ϑ z f = ∑ k, z k * D k := by
  refine ⟨fun k => mvpolyPolyDef_1352 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) -
    mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative f) * mvpolyPolyDef_1352 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) /
      mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W), fun z => ?_⟩
  simp only [MatrixLinearNs598.MatrixLinearNs108, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_566 {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (l : σ ⊕ Fin r) : ∃ L : γ ⊕ Fin s → S, ∀ z, 𝒮.polynomialRingsDef_630 c t ϑ z l = ∑ k, z k * L k := by
  obtain ⟨D, hD⟩ := sum_eq_of_mvpoly_poly_lem_52 𝒮 c t ϑ (𝒮.A l)
  obtain ⟨D', hD'⟩ := sum_eq_of_mvpoly_poly_lem_52 𝒮 c t ϑ 𝒮.B
  refine ⟨fun k => D k / mvpolyPolyDef_1352 c t ϑ (𝒮.A l) - D' k / mvpolyPolyDef_1352 c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [MatrixLinearNs598.polynomialRingsDef_630, hD, hD', Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem sum_eq_lem_2190 {S : Type} [CommRing S] (L : γ ⊕ Fin s → S) (u : γ → S) (y : Fin s → S) :
    ∑ k, Sum.elim u y k * L k = ∑ k, u k * L (.inl k) + ∑ j, y j * L (.inr j) := by
  rw [Fintype.sum_sum_type]; rfl

theorem prime_abs_lt_lem_8 (w : Option Nat.Primes) {q : ℚ} (hq : q ≠ 0) : 0 < padicNormAbsPrimeDef w q := by
  rcases w with _ | p
  · simpa [padicNormAbsPrimeDef] using hq
  · have : Fact p.1.Prime := ⟨p.2⟩
    simp only [padicNormAbsPrimeDef, Option.elim]
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg q) (padicNorm.nonzero hq).symm

theorem prime_eq_zero_lem_14 (w : Option Nat.Primes) : padicNormAbsPrimeDef w 0 = 0 := by
  rcases w with _ | p <;> simp [padicNormAbsPrimeDef]

theorem witt_subspace_prop_of_mvpoly_poly_lem_6 (𝓛 : PolynomialRingsNs116 σ r) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (hρ : ∀ i, 𝓛.ρ i = rename .inr (ρ i)) (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : ℚ)
    (h_step_hyp_46074 : 𝒮.artinGaloisDef_50 c (fun i => x (.inl (𝓛.e i))) ϑ = x)
    (hA : ∀ j l, 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single j 1)) l = A j l / x l)
    (z' : Fin (card σ) → γ → ℤ) (m₀ m₁ : ℕ) (h0 : 0 < m₀) (h1 : 0 < m₁) (Λ : ℝ) (hΛ : Real.log (m₀ * m₁) ≤ Λ)
    (h_mem_hyp_2074 : 𝒮.IsMvpolyPolySumExistsPred c (fun i => x (.inl (𝓛.e i))) ϑ fun b k => (z' b k : ℚ))
    (hdir : ∀ b, 𝒮.IsDerivSumEqZeroPred2 ρ c (fun i => x (.inl (𝓛.e i))) ϑ (fun k => z' b k) ∧ ∀ w I v,
        𝒮.mvpolyPolyMvpolyDef c (fun i => x (.inl (𝓛.e i))) ϑ I ≠ 0 →
        (∀ I', padicNormAbsPrimeDef w (𝒮.mvpolyPolyMvpolyDef c (fun i => x (.inl (𝓛.e i))) ϑ I') ≤
          padicNormAbsPrimeDef w (𝒮.mvpolyPolyMvpolyDef c (fun i => x (.inl (𝓛.e i))) ϑ I)) →
        (∀ j, 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) (I j) = 0) → ∀ l,
          padicNormAbsPrimeDef w (m₀ * 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim (fun k => z' b k) v) l) ≤
            w.elim (m₀ * m₁ : ℝ) fun _ => 1) :
    𝓛.PolynomialRingsNs74 x A (fun b l => x l * 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ
      (Sum.elim (fun k => (z' b k : ℚ)) 0) l) Λ := by
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with ht
  choose L hL using fun l => sum_eq_lem_566 𝒮 c t ϑ l
  have hx := h_le_hyp_8720.ne_zero
  have h_le_hyp_11758 : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, sum_eq_lem_2190] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → ℚ) l,
      x l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, sum_eq_lem_2190, h_le_hyp_11758, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h_step_hyp_22058 : ∀ I, 𝒮.mvpolyPolyMvpolyDef c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [MatrixLinearNs598.mvpolyPolyMvpolyDef]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.mvpolyPolyMvpolyDef c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have matrix_linear_le_lem_796 : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, h_le_hyp_8720.submodule_exists_of_sum_prod_lem]
    rw [h_step_hyp_22058, matrix_linear_le_lem_796, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  refine ⟨fun b i => ?_, fun artinGaloisDef_98 => ?_, m₀, m₁, h0, h1, hΛ, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [h_step_hyp_46074] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [Arithmetic2.V.abelianHeightsDef_36, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', h_step_hyp_19990⟩ := h_mem_hyp_2074 fun i => artinGaloisDef_98 i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := h_step_hyp_19990 i
    rw [hL, sum_eq_lem_2190, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, sum_eq_lem_2190, h_le_hyp_11758, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, -, h_step_hyp_41578⟩ := Finset.exists_max_image Finset.univ (fun I => padicNormAbsPrimeDef w (𝒮.mvpolyPolyMvpolyDef c t ϑ I))
      ⟨_, Finset.mem_univ (fun i => Sum.inl (𝓛.e i))⟩
    have hI : 𝒮.mvpolyPolyMvpolyDef c t ϑ I ≠ 0 := by
      intro witt_subspace_eq_zero_lem_174
      have h := h_step_hyp_41578 _ (Finset.mem_univ (fun i => .inl (𝓛.e i)))
      simp only [witt_subspace_eq_zero_lem_174, prime_eq_zero_lem_14] at h
      exact absurd h (not_le.2 (prime_abs_lt_lem_8 w hI₀))
    refine ⟨I, fun diff_det_eq_of_matrix_lem_6 => hI (by rw [h_step_hyp_22058, diff_det_eq_of_matrix_lem_6, mul_zero]), fun b y witt_subspace_eq_zero_lem_174 l => ?_⟩
    have key := (hdir b).2 w I y hI (fun I' => h_step_hyp_41578 I' (Finset.mem_univ _)) (fun j => ?_) l
    · simp only [Pi.add_apply] at key ⊢
      rwa [hsplit, mul_div_cancel_left₀ _ (hx l)]
    · have h := witt_subspace_eq_zero_lem_174 j
      simp only [Pi.add_apply] at h
      rw [hsplit] at h
      exact (mul_eq_zero.1 h).resolve_left (hx _)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.WittSubspaceNs804
