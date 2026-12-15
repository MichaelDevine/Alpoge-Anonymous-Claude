module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.WittSubspace.WittSubspaceNs276NormSumLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm Module
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem witt_subspace_eq_of_mvpoly_poly_lem_240 {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (mvpolyPolyDef_1352 c x Θ W) = mvpolyPolyDef_1352 (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [mvpolyPolyDef_1352, mvpolyPolyDef_1352, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [abelianHeightsDef_36]
  · cases i <;> simp [abelianHeightsDef_36]

private theorem sum_eq_of_mvpoly_poly_lem_48 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.MatrixLinearNs108 c t ϑ z f = ∑ k, z k * 𝒮.MatrixLinearNs108 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [MatrixLinearNs598.MatrixLinearNs108, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem sum_eq_lem_216 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ z l = ∑ k, z k * 𝒮.polynomialRingsDef_630 c t ϑ (Pi.single k 1) l := by
  simp only [MatrixLinearNs598.polynomialRingsDef_630, sum_eq_of_mvpoly_poly_lem_48 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem witt_subspace_eq_lem_1732 [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.polynomialRingsDef_630 c t ϑ z l) = 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [MatrixLinearNs598.polynomialRingsDef_630, MatrixLinearNs598.MatrixLinearNs108, map_div₀, map_sub, map_mul, map_sum, witt_subspace_eq_of_mvpoly_poly_lem_240]

private theorem witt_subspace_eq_lem_2704 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.artinGaloisDef_50 c t ϑ l) = 𝒮.artinGaloisDef_50 (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [MatrixLinearNs598.artinGaloisDef_50, map_div₀, witt_subspace_eq_of_mvpoly_poly_lem_240]

private theorem witt_subspace_prop_lem_56 {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular2 c t ϑ) : 𝒮.Regular2 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← witt_subspace_eq_of_mvpoly_poly_lem_240, h1, map_zero]
  · rw [← witt_subspace_eq_of_mvpoly_poly_lem_240]; exact (map_ne_zero φ).2 h2
  · rw [← witt_subspace_eq_lem_2704]; exact (map_ne_zero φ).2 (h3 l)


private theorem witt_subspace_eq_lem_772 [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem sum_eq_lem_2286 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.polynomialRingsDef_630 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.polynomialRingsDef_630 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [sum_eq_lem_216, Fintype.sum_sum_type]
  rfl

private theorem polynomial_rings_eq_lem_3164 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.mvpolyPolyMvpolyDef c t ϑ I = (Matrix.of fun j i => 𝒮.polynomialRingsDef_630 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold MatrixLinearNs598.mvpolyPolyMvpolyDef
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, sum_eq_lem_2286]
  simp [Pi.single_apply]

private theorem witt_subspace_eq_lem_3090 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.polynomialRingsDef_630 c t ϑ (Pi.single k 1) l) := by
  rw [witt_subspace_eq_lem_1732, witt_subspace_eq_lem_772]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem witt_subspace_eq_lem_2612 [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.polynomialRingsDef_630 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.polynomialRingsDef_630 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [sum_eq_lem_216, sum_eq_lem_216 (z := x)]
  simp_rw [witt_subspace_eq_lem_3090]
  rw [WittSubspaceNs276.sum_eq_lem_1628, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem witt_subspace_eq_of_mvpoly_poly_lem_298 [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.IsDerivSumEqZeroPred2 ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.IsDerivSumEqZeroPred2 ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.polynomialRingsDef_630 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← witt_subspace_eq_lem_2612]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.artinGaloisDef_50 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.artinGaloisDef_50 c t ϑ :=
    funext fun l => (witt_subspace_eq_lem_2704 _ _ _ _ _ l).symm
  rw [hc, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.artinGaloisDef_50 c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.artinGaloisDef_50 c t ϑ l) *
      𝒮.polynomialRingsDef_630 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.artinGaloisDef_50 c t ϑ) (pderiv l (ρ i)) * 𝒮.artinGaloisDef_50 c t ϑ l) • (ω *
      𝒮.polynomialRingsDef_630 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem witt_subspace_eq_lem_1642 [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.mvpolyPolyMvpolyDef (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.mvpolyPolyMvpolyDef c t ϑ I) := by
  rw [polynomial_rings_eq_lem_3164, polynomial_rings_eq_lem_3164, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, witt_subspace_eq_lem_3090]

private theorem witt_subspace_eq_lem_2916 {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem log_height_finrank_le_of_abs_lem_4 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem finrank_le_lem_178 : FinrankCardCoeffStruct2 := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ h_step_hyp_47282 hW hd hy hN h1 hyh hz hq
  classical
  have core_arithmetic_eq_lem_3242 : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast core_arithmetic_eq_lem_3242.trans hd
  set R : ℝ := Real.exp (N * h) with h_eq_hyp_7114
  have h_eq_hyp_7904 : (N : ℝ) ≤ N * h := by nlinarith
  have h_le_hyp_668 : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have h_le_hyp_11796 : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (WittSubspaceNs276.norm_le_lem_464 x τ).trans (hmul x hx)
  choose IsCombinatoricsGraphLePred60 h_le_hyp_15142 h_step_hyp_13394 h_step_hyp_26566 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, IsCombinatoricsGraphLePred60 x with h_step_hyp_27828
  have h_mem_hyp_1838 : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [h_step_hyp_27828, ← Finset.mul_prod_erase y IsCombinatoricsGraphLePred60 hx, Nat.cast_mul, mul_comm (IsCombinatoricsGraphLePred60 x : E), mul_assoc]
    exact (witt_subspace_eq_lem_2916 _).mul (h_step_hyp_26566 x)
  have h_le_hyp_1864 : (D₀ : ℝ) ≤ R ^ N := by
    rw [h_step_hyp_27828, Nat.cast_prod]
    calc ∏ x ∈ y, (IsCombinatoricsGraphLePred60 x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (h_step_hyp_13394 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, h_lt_hyp_170, hj⟩ := WittSubspaceNs276.finrank_exists_of_submodule_lem_10 M (Submodule.subset_span (Set.mem_insert _ _))
  have h_le_hyp_8252 : j ≤ N := h_lt_hyp_170.trans hd
  set F := M ^ j with h_step_hyp_33128
  have h_le_hyp_9956 : F * M ≤ F := by rw [h_step_hyp_33128, ← pow_succ, hj]
  have h_mem_hyp_2840 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    WittSubspaceNs276.witt_subspace_le_of_submodule_lem_4 h_le_hyp_9956 j (Submodule.mul_mem_mul ha hb)
  have h_mem_hyp_3122 : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have polynomial_rings_eq_lem_5492 : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using h_le_hyp_9956 (Submodule.mul_mem_mul h_mem_hyp_3122 (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => h_mem_hyp_2840 _ ha _ hb
        one_mem' := h_mem_hyp_3122
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a h_mem_hyp_3122 }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, h_log_height_hyp_6, hrec⟩ := WittSubspaceNs276.SumSubmoduleStruct F _ (Submodule.span_pow _ j).symm hinv
  have h_step_hyp_28932 : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨h_eq_hyp_8490, h2'⟩ := WittSubspaceNs276.norm_le_lem_1190 Y D₀ hR1 (fun x hx => ⟨hconj x hx, h_mem_hyp_1838 x hx⟩) j (ω i) (h_log_height_hyp_6 i)
    refine ⟨fun τ => (h_eq_hyp_8490 τ).trans (pow_le_pow_right₀ hR1 h_le_hyp_8252), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h_le_hyp_8252]]
    exact ((witt_subspace_eq_lem_2916 D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have h_submodule_mem_hyp_74 : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (polynomial_rings_eq_lem_5492 _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.polynomialRingsDef_630 (φ ∘ c) t₀ h_step_hyp_47282 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.polynomialRingsDef_630 (φ ∘ c) t₀ h_step_hyp_47282 (Pi.single (.inr j) 1) (.inl i)
  have mvpoly_poly_submodule_exists_lem_6 : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.polynomialRingsDef_630 (φ ∘ c) t₀ h_step_hyp_47282 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [sum_eq_lem_2286]
    rfl
  obtain ⟨e, he⟩ := WittSubspaceNs276.core_arithmetic_exists_lem_312 A T U z h_submodule_mem_hyp_74 fun v => by
    obtain ⟨artinGaloisDef_864, y', core_arithmetic_eq_lem_15176⟩ := hW.2.2.1 v
    exact ⟨artinGaloisDef_864, y', funext fun i => by rw [core_arithmetic_eq_lem_15176 i, mvpoly_poly_submodule_exists_lem_6, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have h_mem_hyp_2146 : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have h_step_hyp_4344 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using h_step_hyp_28932 p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have h_le_hyp_3118 : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_1864 _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := WittSubspaceNs276.witt_subspace_eq_lem_1162 ((h_step_hyp_4344 b).2.mul (h_mem_hyp_1838 _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, WittSubspaceNs276.witt_subspace_eq_lem_2616]
  choose z' hz' using hint
  have h_step_hyp_29170 : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (WittSubspaceNs276.norm_prop_of_abs_sum_lem _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ h_step_hyp_22570 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have h_lt_hyp_346 : 0 ≤ R := by linarith
  have h_exp_le_hyp_80 : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have h_eq_hyp_562 : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrix_linear_eq_lem_5150 : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul h_exp_le_hyp_80 (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have h_step_hyp_37910 : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, h_eq_hyp_7114, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have h_lt_hyp_604 : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have h_le_hyp_13210 : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have h_eq_hyp_8490 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, h_lt_hyp_604, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast h_lt_hyp_604) h_le_hyp_13210
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := h_step_hyp_37910 _
      _ ≤ _ := matrix_linear_eq_lem_5150
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have matrix_linear_mem_lem_1702 := h_step_hyp_29170 (ω' b) (z (b' b) k) (pow_nonneg h_lt_hyp_346 N) h_lt_hyp_346 (h_step_hyp_4344 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul h_le_hyp_3118 matrix_linear_mem_lem_1702 (abs_nonneg _) (pow_nonneg h_lt_hyp_346 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := log_height_finrank_le_of_abs_lem_4 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := h_step_hyp_37910 _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := matrix_linear_eq_lem_5150
  · intro v
    obtain ⟨artinGaloisDef_864, y', core_arithmetic_eq_lem_15176⟩ := he v
    have h_lt_hyp_2262 : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (h_le_hyp_15142 x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos h_lt_hyp_2262 _).ne'
    refine ⟨artinGaloisDef_864, fun b => y' b / K, fun i => ?_⟩
    rw [mvpoly_poly_submodule_exists_lem_6, congrFun core_arithmetic_eq_lem_15176 i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h_mem_hyp_2146]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have h_eq_hyp_6888 := witt_subspace_prop_lem_56 φ 𝒮 c t ϑ hreg
    obtain ⟨h_step_hyp_43010, h_zmod_eq_hyp_14⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) h_eq_hyp_6888 (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact witt_subspace_eq_of_mvpoly_poly_lem_298 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) h_step_hyp_43010
    intro w I v artin_galois_exists_of_submodule_matrix_lem hmax core_arithmetic_eq_lem_15176 l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.polynomialRingsDef_630 c t ϑ (Pi.single k 1) l with h_le_hyp_7376
    let MatrixLinearNs2724 : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have h_det_ne_zero_hyp_14 : MatrixLinearNs2724.det ≠ 0 := by rw [← polynomial_rings_eq_lem_3164]; exact artin_galois_exists_of_submodule_matrix_lem
    let MatrixLinearNs832 : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have h_det_ne_zero_hyp_54 : MatrixLinearNs832.det ≠ 0 := by
      have : MatrixLinearNs832 = φ.mapMatrix MatrixLinearNs2724 := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 h_det_ne_zero_hyp_14
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [sum_eq_lem_2286]
      simp only [witt_subspace_eq_lem_3090, h_le_hyp_7376]
    let prod_eq_lem_152 : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let norm_le_lem_508 : Fin s → E := Matrix.vecMul (-prod_eq_lem_152) MatrixLinearNs832⁻¹
    have h_submodule_mem_hyp_62 : Matrix.vecMul norm_le_lem_508 MatrixLinearNs832 = -prod_eq_lem_152 := by
      simp only [norm_le_lem_508, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_54), Matrix.vecMul_one]
    have witt_subspace_eq_zero_lem_174 : ∀ i, 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) norm_le_lem_508) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun h_submodule_mem_hyp_62 i
      simp only [Matrix.vecMul, dotProduct, MatrixLinearNs832, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [prod_eq_lem_152]
    have h_step_hyp_958 : ∀ I', 𝒮.mvpolyPolyMvpolyDef (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.mvpolyPolyMvpolyDef c t ϑ I') := fun I' =>
      witt_subspace_eq_lem_1642 φ 𝒮 c t ϑ I'
    have h_step_hyp_49468 : 𝒮.mvpolyPolyMvpolyDef (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [h_step_hyp_958]; exact (map_ne_zero φ).2 artin_galois_exists_of_submodule_matrix_lem
    have h_eq_hyp_68 := h_zmod_eq_hyp_14 I norm_le_lem_508 h_step_hyp_49468 witt_subspace_eq_zero_lem_174 l
    set h_eq_hyp_5206 : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.mvpolyPolyMvpolyDef c t ϑ I' / 𝒮.mvpolyPolyMvpolyDef c t ϑ I with h_step_hyp_26342
    have h_eq_hyp_4880 : (fun I' => 𝒮.mvpolyPolyMvpolyDef (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.mvpolyPolyMvpolyDef (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (h_eq_hyp_5206 I') := by
      funext I'
      rw [h_step_hyp_26342, map_div₀, h_step_hyp_958, h_step_hyp_958]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at h_eq_hyp_68
    simp only [h_eq_hyp_4880] at h_eq_hyp_68
    set VojtaEffective := 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) norm_le_lem_508) l with h_step_hyp_23248
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * norm_le_lem_508 j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) norm_le_lem_508) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have zmodDef_48 : ∀ l', 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.polynomialRingsDef_630 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) norm_le_lem_508) l') := by
      intro l'
      rw [hdir, witt_subspace_eq_lem_2612]
    have hv' : ∀ i, 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [zmodDef_48, witt_subspace_eq_zero_lem_174, mul_zero, map_zero, mul_zero]
    have h_eq_hyp_9068 : v = v' := by
      have hdiff : Matrix.vecMul (v - v') MatrixLinearNs2724 = 0 := by
        funext i
        have h1 := core_arithmetic_eq_lem_15176 i
        have h2 := hv' i
        rw [sum_eq_lem_2286] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, MatrixLinearNs2724,
          Matrix.of_apply, h_le_hyp_7376]
        linarith
      have := congrArg (fun x => Matrix.vecMul x MatrixLinearNs2724⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_det_ne_zero_hyp_14), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [h_eq_hyp_9068, zmodDef_48]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [padicNormAbsPrimeDef, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(h_eq_hyp_5206 I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [padicNormAbsPrimeDef, Option.elim] at this
        rw [h_step_hyp_26342, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast artin_galois_exists_of_submodule_matrix_lem))]
        exact this
      have h_step_hyp_38376 : ∀ τ : E →+* ℂ, ‖τ VojtaEffective‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ h_eq_hyp_68
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := WittSubspaceNs276.norm_sum_le_lem_30 (τ VojtaEffective) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := WittSubspaceNs276.supp_coeff_le_of_mvpoly_poly_lem_78 (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ h_lt_hyp_346
                  (fun x hx => hconj x hx τ) h_eq_hyp_5206 hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard h_lt_hyp_346
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right h_le_hyp_11796 h_lt_hyp_346
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * VojtaEffective) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * VojtaEffective) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul h_le_hyp_3118 (h_step_hyp_29170 _ _ (pow_nonneg h_lt_hyp_346 _) (pow_nonneg h_lt_hyp_346 _) (h_step_hyp_4344 b).1 h_step_hyp_38376) (abs_nonneg _)
              (pow_nonneg h_lt_hyp_346 _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [padicNormAbsPrimeDef, Option.elim, Nat.cast_one, one_mul]
      have h_padic_norm_hyp : ∀ I', padicNorm p (h_eq_hyp_5206 I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [padicNormAbsPrimeDef, Option.elim] at h'
        have h'' : padicNorm p (𝒮.mvpolyPolyMvpolyDef c t ϑ I') ≤ padicNorm p (𝒮.mvpolyPolyMvpolyDef c t ϑ I) := by exact_mod_cast h'
        rw [h_step_hyp_26342, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero artin_galois_exists_of_submodule_matrix_lem).symm)]
        exact h''
      set β : ℕ := ∏ I', (h_eq_hyp_5206 I').den with h_step_hyp_31898
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have h_eq_hyp_8490 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have h_prime_eq_hyp_6 := (Nat.Prime.prime p.2).dvd_of_dvd_pow h_eq_hyp_8490
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 h_prime_eq_hyp_6
          have h2' := WittSubspaceNs276.padic_norm_dvd_of_prime_lem (h_padic_norm_hyp I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have h_step_hyp_39136 : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k)) := fun k =>
        WittSubspaceNs276.prod_eq_of_mvpoly_poly_lem_40 _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ h_mem_hyp_1838 h_eq_hyp_5206
      have h_step_hyp_31552 : IsIntegral ℤ μ := ((witt_subspace_eq_lem_2916 _).pow _).mul (witt_subspace_eq_lem_2916 _)
      have h_step_hyp_54352 : IsIntegral ℤ (μ * VojtaEffective) := by
        refine WittSubspaceNs276.witt_subspace_prop_of_sum_lem_24 (μ * VojtaEffective)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k)))
          (fun k => (h_step_hyp_31552.pow _).mul (h_step_hyp_39136 k)) ?_
        have e : (μ * VojtaEffective) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k)) *
            (μ * VojtaEffective) ^ (k : ℕ) = μ ^ n * (VojtaEffective ^ n + ∑ k : Fin n, aeval (fun I' => φ (h_eq_hyp_5206 I')) (q (b' b) I l k) *
              VojtaEffective ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, h_eq_hyp_68, mul_zero]
      obtain ⟨m, hm⟩ := WittSubspaceNs276.witt_subspace_eq_lem_1162 ((h_step_hyp_4344 b).2.mul h_step_hyp_54352)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * VojtaEffective)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * VojtaEffective) = ((β ^ n * K : ℕ) : E) * (ω' b * VojtaEffective) by
          rw [hμ, hK]; push_cast; ring, WittSubspaceNs276.witt_subspace_eq_lem_2616]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * VojtaEffective)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end Arithmetic2.V.WittSubspaceNs66
