import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138 PolynomialRingsNs1930.AbelianHeightsNs338
open Fintype (card)

namespace PolynomialRingsNs1134

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvpolyPolyDef_56 c x P = aeval (Sum.elim c x) P := by
  rw [mvpolyPolyDef_56, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add q q' hq hq' => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem deriv_eq_of_mvpoly_poly_lem_6 {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (MatrixLinearNs1236.PolynomialRingsNs14.subst c q) = MatrixLinearNs1236.PolynomialRingsNs14.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add q q' hq hq' => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem deriv_eq_of_mvpoly_poly_lem_76 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (MatrixLinearNs1236.PolynomialRingsNs14.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [deriv_eq_of_mvpoly_poly_lem_6, polynomial_rings_eq_of_mvpoly_poly_lem_232]

theorem artin_galois_prop_lem_1126 (hB : CombinatoricsGraphNs518) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem mvpoly_poly_le_lem_90 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem deriv_prop_of_mvpoly_poly_lem_30 (hB : CombinatoricsGraphNs518) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hB : CombinatoricsGraphNs518) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem mvpoly_poly_prop_lem_316 (hB : CombinatoricsGraphNs518) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact mvpoly_poly_le_lem_90 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r)

def mvpolyPolyMatrixDef_36 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyPolyMatrixDef_84 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def mvpolyPolyMatrixDef_32 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def IsMvpolyPolyMatrixEqZeroPred16 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem polynomial_rings_eq_zero_of_matrix_deriv_lem {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with matrix_eq_zero_lem_168
  have diff_det_eq_of_matrix_lem_6 : J.det ≠ 0 := by
    have h := h_le_hyp_8720.prop_fld_1786
    rw [matrixDetDerivDef, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [matrix_eq_zero_lem_168, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [deriv_eq_of_mvpoly_poly_lem_76]
  have core_arithmetic_eq_lem_15176 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, matrix_eq_zero_lem_168, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 core_arithmetic_eq_lem_15176
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_600 (hB : CombinatoricsGraphNs518) {g : ℕ} (hS : 𝓛.PolynomialRingsNs10 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_36 𝓛 a l) := by
  rcases a with j | i
  · simp only [mvpolyPolyMatrixDef_36, Matrix.of_apply, Sum.elim_inl]
    exact mvpoly_poly_prop_lem_316 hB _ _
  · exact deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem abs_eq_lem_940 (hB : CombinatoricsGraphNs518) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_84 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_poly_prop_lem_316 hB _ _
  · exact mvpoly_poly_le_lem_90 hB _

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_172 (hB : CombinatoricsGraphNs518) {g : ℕ} (hS : 𝓛.PolynomialRingsNs10 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (mvpolyPolyMatrixDef_32 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact mvpoly_poly_prop_lem_316 hB _ _
    · simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 hB (deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.1 j) (.inr l')) _
      · exact mvpoly_poly_le_lem_90 hB _
  · exact deriv_prop_of_mvpoly_poly_lem_30 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem polynomial_rings_prop_lem_1872 (hB : CombinatoricsGraphNs518) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k a) := by
  rcases a with j | i'
  · exact mvpoly_poly_prop_lem_316 hB _ _
  · exact mvpoly_poly_le_lem_90 hB _

theorem sum_eq_lem_1446 (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_36 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_84 𝓛 i a) := by
  rcases a with j | i'
  · simp [mvpolyPolyMatrixDef_36, mvpolyPolyMatrixDef_84, apply_ite, h_le_hyp_8720.dual i j]
  · simpa [mvpolyPolyMatrixDef_36, mvpolyPolyMatrixDef_84, polynomial_rings_eq_of_mvpoly_poly_lem_400] using h_le_hyp_8720.tangent i i'

theorem polynomial_rings_eq_zero_of_sum_lem_6 (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_36 𝓛 a l) * u l = 0) : u = 0 := by
  refine polynomial_rings_eq_zero_of_matrix_deriv_lem 𝓛 h_le_hyp_8720 u (fun j => ?_) (fun i => ?_)
  · simpa [mvpolyPolyMatrixDef_36, apply_ite] using hu (.inl j)
  · simpa only [mvpolyPolyMatrixDef_36, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem sum_eq_lem_828 (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_32 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [mvpolyPolyMatrixDef_32, IsMvpolyPolyMatrixEqZeroPred16, apply_ite, h_le_hyp_8720.submodule_exists_of_sum_prod_lem k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have coeff_ne_zero_of_val_lem : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_le_hyp_8720.prop_fld_1704 k).2 j hj
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_400] at h
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [IsMvpolyPolyMatrixEqZeroPred16, coeff_ne_zero_of_val_lem, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [mvpolyPolyMatrixDef_32, IsMvpolyPolyMatrixEqZeroPred16, polynomial_rings_eq_of_mvpoly_poly_lem_400] using (h_le_hyp_8720.prop_fld_1704 k).1 i'

theorem polynomial_rings_eq_zero_of_sum_lem_16 (h_le_hyp_8720 : 𝓛.ArtinGaloisNs1958 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_32 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_le_hyp_8720.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [deriv_eq_of_mvpoly_poly_lem_76, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact polynomial_rings_eq_zero_of_matrix_deriv_lem 𝓛 h_le_hyp_8720 u (fun j => congrFun hσ j)
    (fun i => by simpa only [mvpolyPolyMatrixDef_32, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end PolynomialRingsNs1134

open PolynomialRingsNs1134 in
theorem polynomial_rings_le_lem_1542 : PolynomialRingsNs1134 := by
  intro hB hC σ _ _ r g 𝓛 x V A hS h_le_hyp_8720 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      polynomialRingsDef_74 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, polynomialRingsDef_74]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact artin_galois_prop_lem_1126 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_36 𝓛)
      (mvpolyPolyMatrixDef_84 𝓛 i) (V i) (polynomial_rings_prop_lem_600 hB hS) (abs_eq_lem_940 hB g i) (polynomial_rings_eq_zero_of_sum_lem_6 h_le_hyp_8720)
          (sum_eq_lem_1446 h_le_hyp_8720 i) l)
  · exact artin_galois_prop_lem_1126 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (mvpolyPolyMatrixDef_32 𝓛)
      (IsMvpolyPolyMatrixEqZeroPred16 𝓛 k) (A k) (polynomial_rings_prop_lem_172 hB hS) (polynomial_rings_prop_lem_1872 hB g k) (polynomial_rings_eq_zero_of_sum_lem_16 h_le_hyp_8720)
          (sum_eq_lem_828 h_le_hyp_8720 k) l)

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
