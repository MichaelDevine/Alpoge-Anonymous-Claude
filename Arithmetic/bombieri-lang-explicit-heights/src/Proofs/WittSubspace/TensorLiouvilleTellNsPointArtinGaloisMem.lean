module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.ArtinGalois.CoreArithmeticNs24CoreArithmeticInj
public import Proofs.PolynomialRings.CoreArithmeticNs24PolynomialRingsEqPart2
public import Proofs.PolynomialRings.CoreArithmeticNs24PolynomialRingsEq
public import Proofs.PolynomialRings.CoreArithmeticNs24MatrixDetEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
namespace WittSubspacePointNs2
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem artin_galois_mem_lem_24 {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z hp, PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z hq,
    PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact z.φ.map_one

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_100 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have := artin_galois_mem_lem_24 z hp hi
  rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, tensor_liouville_eq_zero_lem_2, h, zero_mul] at this
  exact one_ne_zero this

theorem abs_ne_zero_lem {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := artin_galois_mem_lem_24 z hp hi
    rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [PolynomialRingsNs594.polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem witt_subspace_eq_of_inf_place_fin_place_lem_6 {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    infPlaceFinPlaceDef_4 j u a b = infPlaceFinPlaceDef_4 j' u' a' b' := by
  unfold infPlaceFinPlaceDef_4
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem polynomial_rings_prop_of_mvpoly_poly_lem_240 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) : Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem core_arithmetic_prop_lem_1010 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : AlgOfSize e y p) : AlgOfSize e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, polynomial_rings_prop_of_mvpoly_poly_lem_240 h hPb, hPe⟩

theorem log_height_le_lem_88 {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def mvpolyPolySuppDef_20 {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_890 {ι : Type} (n : ℕ) (α : Fin n → ι) : Bounded2 (n + n) (mvpolyPolySuppDef_20 n α) := by
  obtain ⟨-, -, hX, -⟩ := combinatorics_graph_eq_lem_6106 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have h_abs_hyp_36 : ∀ k : Fin n, Bounded2 n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, deriv_coeff_nat_deg_le_lem_6, -⟩ := combinatorics_graph_eq_lem_6106 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      combinatorics_graph_eq_lem_6106 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := combinatorics_graph_eq_lem_6106 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (deriv_coeff_nat_deg_le_lem_6 (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := combinatorics_graph_eq_lem_6106 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => h_abs_hyp_36 k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem poly_deriv_eq_of_coeff_lem {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (mvpolyPolySuppDef_20 n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (mvpolyPolySuppDef_20 n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [mvpolyPolySuppDef_20, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [mvpolyPolySuppDef_20, hc, mul_assoc]

theorem witt_subspace_mem_lem_188 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : CoreArithmeticNs62 K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (core_arithmetic_eq_lem_15176 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    matrixDetDef_4 x' v' I ∈ z.A ∧ z.val (matrixDetDef_4 x' v' I) = matrixDetDef_4 x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (core_arithmetic_eq_lem_15176 _ _).1 (hxi _), ?_⟩
    rw [artin_galois_mem_lem_24 z (core_arithmetic_eq_lem_15176 _ _).1 (hxi _), abs_ne_zero_lem z (hx _).1 (hxi _), (core_arithmetic_eq_lem_15176 _ _).2, (hx _).2]
  have h := PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [PolynomialRingsNs824.matrix_det_eq_of_mvpoly_poly_lem_32, PolynomialRingsNs824.matrix_det_eq_of_mvpoly_poly_lem_32] at h
  simpa [matrixDetDef_4, W] using h

theorem witt_subspace_prop_of_mvpoly_poly_lem_214 (h_step_hyp_44922 : Field.PolynomialRingsStruct82) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (deriv_sum_eq_of_coeff_lem : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      Tangent2 ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x' ∘ I ∘ (Fintype.equivFin σ).symm)) = matrixDetDef_4 x' v' I := by
  open ArtinGaloisNs918 in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := core_arithmetic_prop_of_inj_lem x'
  have hcomp : ι ∘ x₀ = x' := artin_galois_eq_lem_4504 x'
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, hcomp]
  have witt_subspace_eq_zero_lem_174 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hzero', map_zero])
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have h_step_hyp_53206 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := h_step_hyp_44922 σ ν (gen x') ρ x₀ (artin_galois_eq_lem_9660 x') witt_subspace_eq_zero_lem_174 diff_det_eq_of_matrix_lem_6 h_step_hyp_53206
  obtain ⟨-, -, hδ, hsum⟩ := diff_deriv_eq_lem_12
  refine ⟨fun s l => ι (deriv_sum_eq_of_coeff_lem s (x₀ l)), deriv_sum_eq_of_coeff_lem.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, matrix_linear_eq_of_mvpoly_poly_lem_12]
  · rw [abelianHeightsDef_608, RingHom.map_det, matrixDetDef_4, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end WittSubspacePointNs2

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.Variants.PolynomialRingsNs966.Field.CoreArithmeticNs24 WittSubspacePointNs2
open Fintype (card)

theorem witt_subspace_eq_lem_3358 : IsWittSubspaceEqPred380 := by
  classical
  intro h_step_hyp_44440 h_exists_hyp_322 hMin h_step_hyp_44922 G G₁ H G' h_step_hyp_28524 witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_5246 h_ne_zero_hyp_1558 h_step_hyp_55354 h_step_hyp_47036 g σ ν _ _ _ _ ρ hcard hρ F _ _ IsPolyCoeffNatDegLePred6 x v a b hT
    hS h_ne_hyp_46 h_step_hyp_15650 h_step_hyp_43232
  obtain ⟨val_fld_5668, hGH, hL2⟩ := h_step_hyp_28524
  have hG : CoreArithmeticNs3170 G := val_fld_5668.1
  have hH : CoreArithmeticNs3170 H := hL2.1
  have h_step_hyp_11644 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((val_fld_5668.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with h_step_hyp_51578
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.core_arithmetic_le_lem_36 g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.witt_subspace_le_lem_236 g)
    exact hH.tensor_liouville_le_lem_8 (hH.tensor_liouville_le_lem_8 h2 h1) (hH.up h1 (by norm_num))
  have h_le_hyp_1188 : H g₀ ≤ H^[4] g := hH.abelian_heights_le_lem_2 hg₀
  set S : ℝ := ∑ l, ht (x l) with h_step_hyp_29150
  have h_step_hyp_10084 : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up h_le_hyp_1188 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.witt_subspace_le_lem_236 g₀; omega : 1 ≤ H g₀)) h_step_hyp_10084
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => log_height_le_lem_88 _) (Finset.mem_univ l)
  have h_step_hyp_31686 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast IsPolyCoeffNatDegLePred6
    have hx0 := log_height_le_lem_88 (x t.1)
    have hxt := hxS t.1
    have h_eq_hyp_4340 : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [h_step_hyp_51578]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [h_eq_hyp_4340]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, h_step_hyp_40824⟩ := h_exists_hyp_322
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, h_step_hyp_13062, hg₁, hX⟩ := h_step_hyp_47036 X₀ g₀ S _ ω hτ hω (h_step_hyp_40824 H g₀ S h_step_hyp_10084)
  have h_le_hyp_9780 : g ≤ g₁ := le_trans (by nlinarith) h_step_hyp_13062
  have h_le_hyp_4144 : g₁ ≤ H^[4] g := hg₁.trans h_le_hyp_1188
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (h_step_hyp_11644 k g₁).trans ((hH.1.iterate k h_le_hyp_4144).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.core_arithmetic_le_lem_2330 (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.PolynomialRingsNs10 g₁ := hX.1
  have h_step_hyp_62416 : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => poly_deriv_eq_of_coeff_lem (minpoly ℚ (x l)) (g + 1) (h_step_hyp_62416 l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, val_fld_1804, hD, hx', zmodDef_48, hgen⟩ := h_ne_zero_hyp_1558 X g₁ (σ ⊕ ν) F x
    (fun l => mvpolyPolySuppDef_20 (g + 1) fun k => α (l, k)) hXs
    (fun l => polynomial_rings_prop_of_mvpoly_poly_lem_240 (by nlinarith) (polynomial_rings_prop_of_mvpoly_poly_lem_890 _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans h_le_hyp_9780)
  set g₂ := G^[3] g₁
  have h_le_hyp_13234 : ∀ k, k ≤ 96 → X.IsMatrixLinearPropPred40 G (G^[k] g₁) S := fun k hk =>
    h_step_hyp_44440 G G₁ X g₁ (G^[k] g₁) k S hG (hG.core_arithmetic_le_lem_262 k g₁) le_rfl
      (fun c _ => (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl).trans (val_fld_5668.2 c)) hX
  have hX₂ : X.IsMatrixLinearPropPred40 G g₂ S := h_le_hyp_13234 3 (by norm_num)
  have coeff_ne_zero_of_val_lem : ¬ Exceptional (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, h_eq_hyp_3552⟩ := h_le_hyp_13234 4 (by norm_num)
    exact fun h => h_eq_hyp_3552 (Or.inl h)
  have h_step_hyp_20206 : IsWittSubspaceMemPred14 (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.core_arithmetic_le_lem_262 4 g₁)).resolve_left coeff_ne_zero_of_val_lem
  have h_eq_hyp_3784 : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : ArtinGaloisNs758 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, h_eq_hyp_3784⟩
  have h_le_hyp_2358 : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, AlgOfSize (G g₁) E.y (x' l) := fun l => (hx' l).1
  have h_step_hyp_19078 : ∀ l, AlgOfSize (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have matrix_linear_le_lem_796 : Bounded2 (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (combinatorics_graph_eq_lem_6106 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, AlgOfSize (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, polynomial_rings_prop_of_mvpoly_poly_lem_240 (h_le_hyp_9780.trans (hG.core_arithmetic_le_lem_262 1 g₁)) (hρ i), matrix_linear_le_lem_796, by simp, by simp⟩
  have hri : ∀ i, AlgOfSize (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → AlgOfSize (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    h_step_hyp_20206 p (core_arithmetic_prop_lem_1010 (hG.core_arithmetic_le_lem_2330 (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have h_mem_hyp_786 : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (h_step_hyp_19078 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    matrix_linear_eq_zero_of_mvpoly_poly_lem_100 z (PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : Specialises x' x := fun p hp => by
    rw [← (PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z x' x hxA p).2, hp, artin_galois_eq_zero_lem_6]
  have hdet' := polynomial_rings_eq_lem_4592 σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨h_le_hyp_2358.trans (hG.core_arithmetic_le_lem_262 1 g₁), h_step_hyp_31686.trans (h_le_hyp_9780.trans (hG.core_arithmetic_le_lem_262 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, polynomial_rings_prop_of_mvpoly_poly_lem_240 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (PolynomialRingsNs594.polynomial_rings_mem_of_mvpoly_poly_lem_264 z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, artin_galois_eq_zero_lem_6] at this
    exact this.symm
  exfalso
  obtain ⟨v', deriv_sum_eq_of_coeff_lem, h_eq_hyp_8550, diff_on_diff_exists_lem_8⟩ := witt_subspace_prop_of_mvpoly_poly_lem_214 h_step_hyp_44922 ρ x' hzero' hdet' hind
  obtain ⟨-, h_le_hyp_120, h_mem_hyp_2638⟩ := h_step_hyp_5246 g₁ σ ν K₁ ρ x' v' (hcard.trans h_le_hyp_9780) (fun i => polynomial_rings_prop_of_mvpoly_poly_lem_240 h_le_hyp_9780 (hρ i)) h_eq_hyp_8550
  have artin_galois_eq_lem_4258 : ∀ s l, AlgOfSize (G (G g₁)) E.y (v' s l) := fun s l =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_le_hyp_120 s l)
  have hsj : ∀ I, AlgOfSize (G (G g₁)) E.y (matrixDetDef_4 x' v' I) := fun I =>
    (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_mem_hyp_2638 I)
  have h_det_lt_hyp_2 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (artin_galois_eq_lem_4258 s l)
  have h_eq_hyp_9068 := polynomial_rings_eq_lem_278 polynomial_rings_eq_zero_lem_112 σ ν K₁ F ρ z x' v' x v h_eq_hyp_8550 hT hxA h_det_lt_hyp_2
  have matrix_eq_zero_lem_168 := fun I => witt_subspace_mem_lem_188 z x' v' x v hxA h_mem_hyp_786 (fun s l => ⟨h_det_lt_hyp_2 s l, h_eq_hyp_9068 s l⟩) I
  let B := {I : σ → σ ⊕ ν // matrixDetDef_4 x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have h_step_hyp_24332 : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 h_le_hyp_9780
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.log_le_lem_14 (i := 0) (h_step_hyp_31686.trans h_le_hyp_9780) (hcard.trans h_le_hyp_9780)
    exact hG.up (hG.log_le_lem_14 h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → AlgOfSize (G^[k] g₁) E.y p → AlgOfSize g₂ E.y p := fun hk hp =>
    core_arithmetic_prop_lem_1010 (hG.core_arithmetic_le_lem_2330 hk le_rfl) hp
  have hfr := h_step_hyp_55354 X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x')
    (card σ) deriv_sum_eq_of_coeff_lem B u hX₂ val_fld_1804 hD (ArtinGaloisNs918.artin_galois_eq_lem_9660 x') h_step_hyp_24332
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (matrix_eq_zero_lem_168 β.1).2
        rw [← diff_on_diff_exists_lem_8 β.1] at h
        change z.val (algebraMap (gen x') K₁ (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))) = _ at h
        rw [h0, map_zero, artin_galois_eq_zero_lem_6] at h
        exact h.symm), by
      change AlgOfSize g₂ E.y (algebraMap (gen x') K₁ (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x' ∘ β.1 ∘ _)))
      rw [diff_on_diff_exists_lem_8 β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z h_step_hyp_20206 (fun y hy => (zmodDef_48 y hy).2) (fun w => ⟨a w, h_ne_hyp_46 w⟩) (fun w => ⟨b w, h_step_hyp_15650 w⟩)
  have heq : infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b =
      infPlaceFinPlaceDef_4 (fun β => z.val (algebraMap (gen x') K₁ (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, h_ne_hyp_46 w⟩) (fun w => ⟨b w, h_step_hyp_15650 w⟩) := by
    refine witt_subspace_eq_of_inf_place_fin_place_lem_6 _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x' ∘ a w ∘ _)))
      rw [diff_on_diff_exists_lem_8, (matrix_eq_zero_lem_168 _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (ArtinGaloisNs918.core_arithmetic_prop_of_inj_lem x' ∘ b w ∘ _)))
      rw [diff_on_diff_exists_lem_8, (matrix_eq_zero_lem_168 _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [h_step_hyp_29150, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast h_le_hyp_9780.trans (hG.core_arithmetic_le_lem_262 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_step_hyp_20084 : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h_step_hyp_20084
  rw [heq, hsum] at h_step_hyp_43232
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
