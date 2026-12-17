module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix117
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix39
public import Proofs.MvPolynomial.MvpolyRingHomFinsetEq3
public import Proofs.MvPolynomial.MvpolyMatrixDetEqZero5
public import Proofs.MvPolynomial.MvpolyMatrixDetEq40

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
namespace AuxNs6852
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_lem_585 {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [MvpolyRingHomNs.aux_sym_6400 z hp, MvpolyRingHomNs.aux_sym_6400 z hq,
    MvpolyRingHomNs.aux_sym_6400 z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem aux_lem_319 : z.val 1 = 1 := by
  rw [MvpolyRingHomNs.aux_sym_6400 z z.A.one_mem]
  exact z.φ.map_one

theorem aux_eq_zero_lem_1432 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra aux_sym_8036
  have := aux_lem_585 z hp hi
  rw [mul_inv_cancel₀ aux_sym_8036, aux_lem_319, h, zero_mul] at this
  exact one_ne_zero this

theorem aux_sym_63 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [MvpolyRingHomNs.aux_sym_6400 z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := aux_lem_585 z hp hi
    rw [mul_inv_cancel₀ h0, aux_lem_319] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem aux_sym_290 : z.val 0 = 0 := by
  rw [MvpolyRingHomNs.aux_sym_6400 z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem eq_of_number_field_place_lem_12 {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    aux_sym_5267 j u a b = aux_sym_5267 j' u' a' b' := by
  unfold aux_sym_5267
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem aux_lem_6966 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : aux_sym_388 e P) : aux_sym_388 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_lem_8610 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : aux_sym_9536 e y p) : aux_sym_9536 e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, aux_lem_6966 h hPb, hPe⟩

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def sumDef_50 {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem aux_lem_26524 {ι : Type} (n : ℕ) (α : Fin n → ι) : aux_sym_388 (n + n) (sumDef_50 n α) := by
  obtain ⟨-, -, hX, -⟩ := aux_lem_31905 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have h_step_12338 : ∀ k : Fin n, aux_sym_388 n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, aux_sym_5406, -⟩ := aux_lem_31905 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      aux_lem_31905 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := aux_lem_31905 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (aux_sym_5406 (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := aux_lem_31905 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => h_step_12338 k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem mvpoly_poly_eq_of_coeff_lem {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (sumDef_50 n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (sumDef_50 n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [sumDef_50, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [sumDef_50, hc, mul_assoc]

theorem aux_lem_10297 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : AuxStruct13 K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (aux_sym_6589 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    matrixDetDef_2 x' v' I ∈ z.A ∧ z.val (matrixDetDef_2 x' v' I) = matrixDetDef_2 x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (aux_sym_6589 _ _).1 (hxi _), ?_⟩
    rw [aux_lem_585 z (aux_sym_6589 _ _).1 (hxi _), aux_sym_63 z (hx _).1 (hxi _), (aux_sym_6589 _ _).2, (hx _).2]
  have h := MvpolyRingHomNs.aeval_eq_lem_158 z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [MvpolyMatrixNs10.det_aeval_eq_lem_2, MvpolyMatrixNs10.det_aeval_eq_lem_2] at h
  simpa [matrixDetDef_2, W] using h

theorem derivation_alg_hom_eq_of_mvpoly_lem (h_step_39657 : Field.auxDef_1953) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (aux_sym_1508 : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      AuxNs332 ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (aux_sym_7846 aux_sym_1508 (IntermediateFieldMvpolyNs18.aux_decl_105 x' ∘ I ∘ (Fintype.equivFin σ).symm)) = matrixDetDef_2 x' v' I := by
  open IntermediateFieldMvpolyNs18 in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := aux_decl_105 x'
  have hcomp : ι ∘ x₀ = x' := alg_hom_eq_lem_168 x'
  have aux_sym_398 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [aeval_of_mvpoly_lem_11, hcomp]
  have aux_sym_6647 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [aux_sym_398, hzero', map_zero])
  have aux_sym_6395 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [aux_sym_398]
  have h_step_47101 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := h_step_39657 σ ν (gen x') ρ x₀ (aux_eq_lem_15195 x') aux_sym_6647 aux_sym_6395 h_step_47101
  obtain ⟨-, -, hδ, hsum⟩ := aux_sym_2511
  refine ⟨fun s l => ι (aux_sym_1508 s (x₀ l)), aux_sym_1508.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aux_sym_398]
  · rw [aux_sym_7846, RingHom.map_det, matrixDetDef_2, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end AuxNs6852

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57 AuxNs6852
open Fintype (card)

theorem aux_lem_31234 : auxDef_3327 := by
  classical
  intro h_step_39252 h_step_39148 hMin h_step_39657 G G₁ H G' h_step_25218 aux_sym_8186 h_step_4604 h_step_42701 h_step_49013 h_step_41562 g σ ν _ _ _ _ ρ hcard hρ F _ _ aux_sym_8921 x v a b hT
    hS h_step_6138 h_step_13812 h_step_38176
  obtain ⟨aux_sym_9303, hGH, hL2⟩ := h_step_25218
  have hG : aux_sym_8606 G := aux_sym_9303.1
  have hH : aux_sym_8606 H := hL2.1
  have h_step_10239 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.aux_sym_3857 (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((aux_sym_9303.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with h_step_45673
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.aux_sym_117 g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.aux_le_lem_2123 g)
    exact hH.aux_sym_351 (hH.aux_sym_351 h2 h1) (hH.up h1 (by norm_num))
  have h_step_4280 : H g₀ ≤ H^[4] g := hH.aux_le_lem_6 hg₀
  set S : ℝ := ∑ l, ht (x l) with h_step_25761
  have h_step_8873 : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up h_step_4280 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.aux_le_lem_2123 g₀; omega : 1 ≤ H g₀)) h_step_8873
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => aux_sym_6339 _) (Finset.mem_univ l)
  have h_step_27942 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast aux_sym_8921
    have hx0 := aux_sym_6339 (x t.1)
    have hxt := hxS t.1
    have h_step_24636 : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [h_step_45673]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [h_step_24636]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, h_step_36059⟩ := h_step_39148
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, h_step_11516, hg₁, hX⟩ := h_step_41562 X₀ g₀ S _ ω hτ hω (h_step_36059 H g₀ S h_step_8873)
  have h_step_34859 : g ≤ g₁ := le_trans (by nlinarith) h_step_11516
  have h_step_15109 : g₁ ≤ H^[4] g := hg₁.trans h_step_4280
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (h_step_10239 k g₁).trans ((hH.1.iterate k h_step_15109).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.aux_sym_3857 (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.AuxNs32 g₁ := hX.1
  have h_step_55261 : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => mvpoly_poly_eq_of_coeff_lem (minpoly ℚ (x l)) (g + 1) (h_step_55261 l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, aux_sym_3171, hD, hx', aux_sym_1515, hgen⟩ := h_step_42701 X g₁ (σ ⊕ ν) F x
    (fun l => sumDef_50 (g + 1) fun k => α (l, k)) hXs
    (fun l => aux_lem_6966 (by nlinarith) (aux_lem_26524 _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans h_step_34859)
  set g₂ := G^[3] g₁
  have h_step_47722 : ∀ k, k ≤ 96 → X.aux_decl_607 G (G^[k] g₁) S := fun k hk =>
    h_step_39252 G G₁ X g₁ (G^[k] g₁) k S hG (hG.aux_sym_582 k g₁) le_rfl
      (fun c _ => (hG.aux_sym_3857 (by omega) le_rfl).trans (aux_sym_9303.2 c)) hX
  have hX₂ : X.aux_decl_607 G g₂ S := h_step_47722 3 (by norm_num)
  have aux_sym_8036 : ¬ aux_sym_6190 (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, h_step_20195⟩ := h_step_47722 4 (by norm_num)
    exact fun h => h_step_20195 (Or.inl h)
  have h_step_17875 : auxDef_12161 (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.aux_sym_582 4 g₁)).resolve_left aux_sym_8036
  have h_step_21468 : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : AuxNs1828 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, h_step_21468⟩
  have h_step_8679 : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, aux_sym_9536 (G g₁) E.y (x' l) := fun l => (hx' l).1
  have h_step_16878 : ∀ l, aux_sym_9536 (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (aux_sym_8186.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have aux_sym_3753 : aux_sym_388 (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (aux_lem_31905 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, aux_sym_9536 (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (aux_sym_8186.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, aux_lem_6966 (h_step_34859.trans (hG.aux_sym_582 1 g₁)) (hρ i), aux_sym_3753, by simp, by simp⟩
  have hri : ∀ i, aux_sym_9536 (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (aux_sym_8186.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → aux_sym_9536 (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    h_step_17875 p (aux_lem_8610 (hG.aux_sym_3857 (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have h_step_9631 : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (h_step_16878 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    aux_eq_zero_lem_1432 z (MvpolyRingHomNs.aeval_eq_lem_158 z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(MvpolyRingHomNs.aeval_eq_lem_158 z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : AuxNs3351 x' x := fun p hp => by
    rw [← (MvpolyRingHomNs.aeval_eq_lem_158 z x' x hxA p).2, hp, aux_sym_290]
  have hdet' := aux_lem_20849 σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := aux_sym_8186.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨h_step_8679.trans (hG.aux_sym_582 1 g₁), h_step_27942.trans (h_step_34859.trans (hG.aux_sym_582 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, aux_lem_6966 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (MvpolyRingHomNs.aeval_eq_lem_158 z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, aux_sym_290] at this
    exact this.symm
  exfalso
  obtain ⟨v', aux_sym_1508, h_step_48908, aux_sym_5417⟩ := derivation_alg_hom_eq_of_mvpoly_lem h_step_39657 ρ x' hzero' hdet' hind
  obtain ⟨-, h_step_508, h_step_33973⟩ := h_step_4604 g₁ σ ν K₁ ρ x' v' (hcard.trans h_step_34859) (fun i => aux_lem_6966 h_step_34859 (hρ i)) h_step_48908
  have aux_sym_4750 : ∀ s l, aux_sym_9536 (G (G g₁)) E.y (v' s l) := fun s l =>
    (aux_sym_8186.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_step_508 s l)
  have hsj : ∀ I, aux_sym_9536 (G (G g₁)) E.y (matrixDetDef_2 x' v' I) := fun I =>
    (aux_sym_8186.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (h_step_33973 I)
  have h_step_3190 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (aux_sym_4750 s l)
  have h_step_51869 := aux_lem_1401 aux_lem_6580 σ ν K₁ F ρ z x' v' x v h_step_48908 hT hxA h_step_3190
  have aux_sym_5952 := fun I => aux_lem_10297 z x' v' x v hxA h_step_9631 (fun s l => ⟨h_step_3190 s l, h_step_51869 s l⟩) I
  let B := {I : σ → σ ⊕ ν // matrixDetDef_2 x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => IntermediateFieldMvpolyNs18.aux_decl_105 x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have h_step_21567 : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 h_step_34859
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.aux_sym_266 (i := 0) (h_step_27942.trans h_step_34859) (hcard.trans h_step_34859)
    exact hG.up (hG.aux_sym_266 h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → aux_sym_9536 (G^[k] g₁) E.y p → aux_sym_9536 g₂ E.y p := fun hk hp =>
    aux_lem_8610 (hG.aux_sym_3857 hk le_rfl) hp
  have hfr := h_step_49013 X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (IntermediateFieldMvpolyNs18.aux_decl_105 x')
    (card σ) aux_sym_1508 B u hX₂ aux_sym_3171 hD (IntermediateFieldMvpolyNs18.aux_eq_lem_15195 x') h_step_21567
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (aux_sym_5952 β.1).2
        rw [← aux_sym_5417 β.1] at h
        change z.val (algebraMap (gen x') K₁ (aux_sym_7846 aux_sym_1508 (u β))) = _ at h
        rw [h0, map_zero, aux_sym_290] at h
        exact h.symm), by
      change aux_sym_9536 g₂ E.y (algebraMap (gen x') K₁ (aux_sym_7846 aux_sym_1508 (IntermediateFieldMvpolyNs18.aux_decl_105 x' ∘ β.1 ∘ _)))
      rw [aux_sym_5417 β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z h_step_17875 (fun y hy => (aux_sym_1515 y hy).2) (fun w => ⟨a w, h_step_6138 w⟩) (fun w => ⟨b w, h_step_13812 w⟩)
  have heq : aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b =
      aux_sym_5267 (fun β => z.val (algebraMap (gen x') K₁ (aux_sym_7846 aux_sym_1508 (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, h_step_6138 w⟩) (fun w => ⟨b w, h_step_13812 w⟩) := by
    refine eq_of_number_field_place_lem_12 _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (aux_sym_7846 aux_sym_1508 (IntermediateFieldMvpolyNs18.aux_decl_105 x' ∘ a w ∘ _)))
      rw [aux_sym_5417, (aux_sym_5952 _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (aux_sym_7846 aux_sym_1508 (IntermediateFieldMvpolyNs18.aux_decl_105 x' ∘ b w ∘ _)))
      rw [aux_sym_5417, (aux_sym_5952 _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [h_step_25761, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast h_step_34859.trans (hG.aux_sym_582 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_step_17771 : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h_step_17771
  rw [heq, hsum] at h_step_38176
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end aux_sym_5167.V.AuxNs1934.aux_sym_340
