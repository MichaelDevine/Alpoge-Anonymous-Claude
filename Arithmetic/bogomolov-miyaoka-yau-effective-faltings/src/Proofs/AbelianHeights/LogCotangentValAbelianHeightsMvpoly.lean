module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1916SubmoduleEqSum
public import Proofs.PolynomialRings.MatrixLinearNs1916LawsMvpolyPolyLe
public import Proofs.AbelianHeights.MatrixLinearNs1916MvpolyPolySupp
public import Proofs.CoreArithmetic.MatrixLinearNs1916AbelianHeightsLe
public import Proofs.WittSubspace.MatrixLinearNs1916FinPlaceIdeal
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm
open scoped Pointwise

namespace MatrixLinearNs1916

theorem abelian_heights_prop_of_mvpoly_poly_lem_52 (S : MatrixLinearNs708) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k}
    (hσ : Homogeneous2 σ) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {P₀ : S.G.CoreArithmeticNs62 K₀} {h_poly_hyp_58 : Fin (S.r + 1) → K₀} (h₀ : P₀.ConvexMeasureNs74 h_poly_hyp_58) (h_step_hyp_41162 : ∀ i, aeval h_poly_hyp_58 (σ i) = 0)
    {p : S.G.CoreArithmeticNs62 S.E} (hp : P₀.Specialises S.E p) : p.ArtinGaloisNs2186 σ := by
  intro i
  obtain ⟨e, he⟩ := hσ i
  have mvpoly_poly_coeff_eq_lem_106 : (map (algebraMap S.k S.E) (σ i)).IsHomogeneous e := he.map _
  have hE : Homogeneous2 fun i => map (algebraMap S.k S.E) (σ i) := fun i =>
    ⟨(hσ i).choose, (hσ i).choose_spec.map _⟩
  have h1 : aeval P₀.1.rep (map (algebraMap S.k S.E) (σ i)) = 0 :=
    ((PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hE h₀).2 fun j => by rw [aeval_map_algebraMap]; exact h_step_hyp_41162 j) i
  have h2 := hp _ e mvpoly_poly_coeff_eq_lem_106 h1
  rwa [aeval_map_algebraMap] at h2

section Val
variable {K F : Type} [Field K] [Field F] (zp : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem polynomial_rings_eq_lem_4206 {a : K} (h : a ∈ zp.A) : zp.val a = zp.φ ⟨a, h⟩ := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val, h]

theorem mvpoly_poly_mem_lem_304 {σ : Type} (P : MvPolynomial σ ℤ) {u : σ → K} (hu : ∀ j, u j ∈ zp.A) :
    aeval u P ∈ zp.A ∧ zp.val (aeval u P) = aeval (fun j => zp.val (u j)) P := by
  let u' : σ → zp.A := fun j => ⟨u j, hu j⟩
  have h1 : aeval u P = zp.A.subtype (aeval u' P) := by
    have := MvPolynomial.comp_aeval_apply (f := u') zp.A.subtype.toIntAlgHom P
    simpa [u'] using this.symm
  refine ⟨h1 ▸ (aeval u' P).2, ?_⟩
  rw [polynomial_rings_eq_lem_4206 zp (h1 ▸ (aeval u' P).2)]
  have h2 : (⟨aeval u P, h1 ▸ (aeval u' P).2⟩ : zp.A) = aeval u' P := Subtype.ext h1
  rw [h2]
  have := MvPolynomial.comp_aeval_apply (f := u') zp.φ.toIntAlgHom P
  simp only [RingHom.toIntAlgHom_apply] at this
  rw [this]
  congr 2
  funext j
  simp [u', polynomial_rings_eq_lem_4206 zp (hu j)]

theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a + b ∈ zp.A ∧ zp.val (a + b) = zp.val a + zp.val b := by
  have := mvpoly_poly_mem_lem_304 zp (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a * b ∈ zp.A ∧ zp.val (a * b) = zp.val a * zp.val b := by
  have := mvpoly_poly_mem_lem_304 zp (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem artin_galois_mem_lem_14 {a b : K} (ha : a ∈ zp.A) (hb : b ∈ zp.A) : a - b ∈ zp.A ∧ zp.val (a - b) = zp.val a - zp.val b := by
  have := mvpoly_poly_mem_lem_304 zp (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) (u := ![a, b]) (fun j => by fin_cases j <;> simpa)
  simpa using this

theorem artin_galois_eq_zero_lem_6 : zp.val 0 = 0 := by
  have := (mvpoly_poly_mem_lem_304 zp (0 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem tensor_liouville_eq_zero_lem_2 : zp.val 1 = 1 := by
  have := (mvpoly_poly_mem_lem_304 zp (1 : MvPolynomial (Fin 0) ℤ) (u := Fin.elim0) (fun j => j.elim0)).2
  simpa using this

theorem abs_ne_zero_lem {a : K} (ha : a ∈ zp.A) (hi : a⁻¹ ∈ zp.A) : zp.val a⁻¹ = (zp.val a)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0, artin_galois_eq_zero_lem_6]
  · have h := (artin_galois_mem_lem_24 zp ha hi).2
    rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

theorem sum_mem_lem_4 {β : Type} (s : Finset β) (f : β → K) (hf : ∀ j ∈ s, f j ∈ zp.A) :
    ∑ j ∈ s, f j ∈ zp.A ∧ zp.val (∑ j ∈ s, f j) = ∑ j ∈ s, zp.val (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [artin_galois_eq_zero_lem_6] using zp.A.zero_mem
  | insert j s hj ih =>
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h := artin_galois_mem_lem_22 zp (hf j (Finset.mem_insert_self j s)) ih'.1
    exact ⟨h.1, by rw [h.2, ih'.2]⟩

theorem det_mem_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ zp.A) :
    M.det ∈ zp.A ∧ zp.val M.det = (Matrix.of fun i j => zp.val (M i j)).det := by
  let M' : Matrix n n zp.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = zp.A.subtype M'.det := by
    rw [RingHom.map_det]; rfl
  refine ⟨h1 ▸ M'.det.2, ?_⟩
  rw [polynomial_rings_eq_lem_4206 zp (h1 ▸ M'.det.2)]
  have h2 : (⟨M.det, h1 ▸ M'.det.2⟩ : zp.A) = M'.det := Subtype.ext h1
  rw [h2, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, polynomial_rings_eq_lem_4206 zp (hM i j)]
  rfl

end Val

theorem mvpoly_poly_prop_lem_314 {σ : Type} (i : σ) : Bounded2 1 (X i - 1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), ?_⟩
  have hs : (X i - 1 : MvPolynomial σ ℤ).support ⊆ {Finsupp.single i 1, 0} := by
    intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_X', coeff_one] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    simp [Ne.symm h.1, Ne.symm h.2] at ha
  rw [Finset.sum_subset hs (fun a _ ha => by rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero])]
  have coeff_ne_zero_of_val_lem : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  rw [Finset.sum_pair coeff_ne_zero_of_val_lem]
  simp [coeff_sub, coeff_X', coeff_one, coeff_ne_zero_of_val_lem, Ne.symm coeff_ne_zero_of_val_lem]

theorem artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hz⟩


theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 0 :=
  ⟨X none, X_ne_zero _, mvpoly_poly_le_lem_296 (mvpoly_poly_inj_le_lem_8 none) hg, by simp⟩

theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize g y 1 := by
  classical
  refine ⟨X none - 1, fun h => ?_, mvpoly_poly_le_lem_296 (mvpoly_poly_prop_lem_314 none) hg, by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

theorem abelian_heights_mem_lem_64 {K F : Type} [Field K] [Field F] (zp : Arithmetic2.V.CoreArithmeticNs62 K F) {r : ℕ} (Λ : Finset (Fin (r + 1)))
    (b : Fin (r + 1)) (ξ cf : Fin (r + 1) → K) (D : K → K) (D₀ : F → F) (hξ : ∀ l, ξ l ∈ zp.A)
    (hb : (ξ b)⁻¹ ∈ zp.A) (hl : ∀ l ∈ Λ, (ξ l)⁻¹ ∈ zp.A) (hc : ∀ l, cf l ∈ zp.A)
    (hD : ∀ a ∈ zp.A, D a ∈ zp.A ∧ zp.val (D a) = D₀ (zp.val a)) :
    mvpolyPolyDef_402 Λ b ξ cf D ∈ zp.A ∧
      zp.val (mvpolyPolyDef_402 Λ b ξ cf D) = mvpolyPolyDef_402 Λ b (fun l => zp.val (ξ l)) (fun l => zp.val (cf l)) D₀ := by
  have hq : ∀ l, ξ l / ξ b ∈ zp.A ∧ zp.val (ξ l / ξ b) = zp.val (ξ l) / zp.val (ξ b) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← abs_ne_zero_lem zp (hξ b) hb]
    exact artin_galois_mem_lem_24 zp (hξ l) hb
  have h_abs_hyp_36 : ∀ l, (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) ∈ zp.A ∧
      zp.val (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
        if l ∈ Λ then D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b))
        else D₀ (zp.val (ξ l) / zp.val (ξ b)) := fun l => by
    obtain ⟨hDA, h_step_hyp_43102⟩ := hD _ (hq l).1
    split_ifs with h_step_hyp_22598
    · have hinv : (ξ l / ξ b)⁻¹ = ξ b * (ξ l)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      have h_step_hyp_3272 : (ξ l / ξ b)⁻¹ ∈ zp.A := hinv ▸ (artin_galois_mem_lem_24 zp (hξ b) (hl l h_step_hyp_22598)).1
      rw [show D (ξ l / ξ b) / (ξ l / ξ b) = D (ξ l / ξ b) * (ξ l / ξ b)⁻¹ from div_eq_mul_inv _ _,
        show D₀ (zp.val (ξ l) / zp.val (ξ b)) / (zp.val (ξ l) / zp.val (ξ b)) =
          D₀ (zp.val (ξ l) / zp.val (ξ b)) * (zp.val (ξ l) / zp.val (ξ b))⁻¹ from div_eq_mul_inv _ _]
      refine ⟨(artin_galois_mem_lem_24 zp hDA h_step_hyp_3272).1, ?_⟩
      rw [(artin_galois_mem_lem_24 zp hDA h_step_hyp_3272).2, abs_ne_zero_lem zp (hq l).1 h_step_hyp_3272, h_step_hyp_43102, (hq l).2]
    · exact ⟨hDA, by rw [h_step_hyp_43102, (hq l).2]⟩
  unfold mvpolyPolyDef_402
  have hs := sum_mem_lem_4 zp Finset.univ
    (fun l => cf l * (if l ∈ Λ then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)))
    (fun l _ => (artin_galois_mem_lem_24 zp (hc l) (h_abs_hyp_36 l).1).1)
  refine ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  rw [(artin_galois_mem_lem_24 zp (hc l) (h_abs_hyp_36 l).1).2, (h_abs_hyp_36 l).2]

end MatrixLinearNs1916

open MatrixLinearNs1916 in
theorem abelian_heights_eq_lem_1778 : MatrixLinearNs1916 := by
  intro hSI G G' G'' matrix_eq_zero_lem_168 hJ' hT h_step_hyp_21180 h_step_hyp_3308 S g p ι' _ σ c hσ h_computable_hyp_72 hcard h_eq_hyp_4294 hdc z P hPz h_step_hyp_23300
  classical
  obtain ⟨o, h_step_hyp_7720, h_coeff_ne_hyp⟩ := hPz.polynomial_rings_eq_lem_40
  have h_step_hyp_36248 : z o ≠ 0 := fun h => h_coeff_ne_hyp (by simp [h])
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  let π : ι' ⊕ (Fin p × Fin (S.r + 1) × Fin (S.r + 1)) → MvPolynomial (Fin (S.r + 1)) S.k :=
    Sum.elim σ fun h_step_hyp_54502 => c h_step_hyp_54502.1 h_step_hyp_54502.2.1 h_step_hyp_54502.2.2
  have h_step_hyp_10542 : ∀ i, (π i).totalDegree ≤ g := by
    rintro (i | ⟨i, b, l⟩)
    · exact h_eq_hyp_4294 i
    · exact hdc i b l
  let x : Fin (S.r + 1) → S.k := fun l => z l / z o
  let IsSumEqPred54 : MvpolyPolySuppStruct10 π → S.E := fun j => algebraMap S.k S.E (mvpolyPolyCoeffDef_42 π j)
  let h_step_hyp_17430 : Fin (S.r + 1) → S.E := fun l => algebraMap S.k S.E (x l)
  have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (g + 2) ^ (g + 2) := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, K, K₀, _, _, _, _, W, U, T, h_poly_hyp_58, D, D₀, zp, hgm, h_measurable_hyp_90, hgen, hind, hsize, hD, hspec, h_eq_hyp_1274,
      hadj, val_prod_le_lem_4, h_step_hyp_60656, deriv_card_coeff_prop_lem, h_step_hyp_38032, h_step_hyp_12788, h_mem_hyp_1534⟩ :=
    h_step_hyp_21180 (Fintype.card (MvpolyPolySuppStruct10 π) + g + (g + 2) ^ (g + 2)) (MvpolyPolySuppStruct10 π) (Fin (S.r + 1)) S.E IsSumEqPred54 h_step_hyp_17430
      (by simp only [Fintype.card_fin]; omega)
  letI : Algebra S.k K₀ := ((algebraMap S.E K₀).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_55074 : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  obtain ⟨hlt, -, -, hmono, h_step_hyp_16020, h_step_hyp_48100, -⟩ := core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  have h_le_hyp_3680 : m ≤ G^[25] m := by simpa using hmono 0 25 m m (by norm_num) le_rfl
  have h_step_hyp_45492 : ∀ i, W i ∈ zp.A := fun i => (h_mem_hyp_1534 _ (artin_galois_prop_lem_278 (hsize i) h_le_hyp_3680)).1
  have h_step_hyp_8462 : ∀ i, zp.val (W i) = Sum.elim (fun j => algebraMap S.E K₀ (IsSumEqPred54 j)) h_poly_hyp_58 i := by
    rintro (j | l)
    exacts [deriv_card_coeff_prop_lem j, h_step_hyp_38032 l]
  have witt_subspace_eq_zero_lem_174 : ∀ h, Bounded2 (G^[30] m) h → aeval (Sum.elim IsSumEqPred54 h_step_hyp_17430) h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun coeff_ne_zero_of_val_lem => h_eq_hyp_1274 h hb coeff_ne_zero_of_val_lem h0
  have hxE : P.ConvexMeasureNs74 h_step_hyp_17430 := by
    have h := hPz.smul (inv_ne_zero h_coeff_ne_hyp)
    convert h using 1
    funext l
    simp [h_step_hyp_17430, x, div_eq_inv_mul]
  have h_step_hyp_4216 : h_step_hyp_17430 o = 1 := by simp [h_step_hyp_17430, x, h_step_hyp_36248]
  have h_val_hyp_156 : ∀ i, aeval h_step_hyp_17430 (σ i) = 0 := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 hσ hxE).1 h_step_hyp_23300
  have h_step_hyp_20460 : ∀ {e}, e ≤ m → e ≤ G^[30] m := fun he => he.trans (by simpa using hmono 0 30 m m (by norm_num) le_rfl)
  have h_step_hyp_53530 : S.r ≤ g := by omega
  have hbu : ∀ i, Bounded2 m (mvpolyPolyDef_1390 π i) := fun i =>
    mvpoly_poly_le_lem_296 (abelian_heights_prop_of_mvpoly_poly_lem_60 π h_step_hyp_10542 i)
      ((Nat.pow_le_pow_right (by omega : g + 2 > 0) (show S.r + 2 ≤ g + 2 by omega)).trans (by omega))
  have h_step_hyp_59752 : W (.inr o) = 1 := by
    have h := witt_subspace_eq_zero_lem_174 (X (.inr o) - 1) (mvpoly_poly_le_lem_296 (mvpoly_poly_prop_lem_314 _) (h_step_hyp_20460 (by omega))) (by simp [h_step_hyp_4216])
    simpa [sub_eq_zero] using h
  have h_step_hyp_30960 : ∀ i, aeval W (mvpolyPolyDef_1390 π (.inl i)) = 0 := fun i => by
    refine witt_subspace_eq_zero_lem_174 _ (mvpoly_poly_le_lem_296 (hbu _) (h_step_hyp_20460 le_rfl)) ?_
    · rw [show Sum.elim IsSumEqPred54 h_step_hyp_17430 = Sum.elim (fun j => algebraMap S.k S.E (mvpolyPolyCoeffDef_42 π j)) h_step_hyp_17430 from rfl,
        abelian_heights_eq_of_mvpoly_poly_lem_30]
      exact h_val_hyp_156 i
  have h_step_hyp_21656 : ∀ i, zp.val (aeval W (mvpolyPolyDef_1390 π i)) = aeval h_poly_hyp_58 (π i) := fun i => by
    rw [(mvpoly_poly_mem_lem_304 zp _ h_step_hyp_45492).2, ← abelian_heights_eq_of_mvpoly_poly_lem_30 π i K₀ h_poly_hyp_58]
    congr 2
    funext j
    rcases j with j | l
    · rw [h_step_hyp_8462]; rfl
    · rw [h_step_hyp_8462]; rfl
  have h_step_hyp_48264 : h_poly_hyp_58 o = 1 := by rw [← h_step_hyp_38032 o, h_step_hyp_59752, tensor_liouville_eq_zero_lem_2]
  have h_step_hyp_41162 : ∀ i, aeval h_poly_hyp_58 (σ i) = 0 := fun i => by
    have h := h_step_hyp_21656 (.inl i)
    rw [h_step_hyp_30960 i, artin_galois_eq_zero_lem_6] at h
    exact h.symm
  obtain ⟨μ, hμ⟩ := h_computable_hyp_72
  have h_step_hyp_4904 := hμ K₀ o h_poly_hyp_58 h_step_hyp_7720 h_step_hyp_48264 h_step_hyp_41162
  obtain ⟨P₀, hP₀⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 S.homogeneous h_step_hyp_4904.1.2.2 ⟨o, h_step_hyp_7720, by rw [h_step_hyp_48264]; exact one_ne_zero⟩
  by_cases hst : ∃ D' : Derivation S.E K₀ K₀, D' ≠ 0 ∧
      MatrixLinearNs836 (fun D : Derivation S.E K₀ K₀ => S.artinGaloisDef_1510 D (P₀ : S.G.CoreArithmeticNs62 K₀)) D'
  · left
    obtain ⟨D', h_step_hyp_608, hD'⟩ := hst
    have hinf := hSI S K₀ P₀ ⟨o, h_poly_hyp_58, h_step_hyp_4904.1, hP₀, hadj⟩ D' h_step_hyp_608 hD'
    refine ⟨S.artinGaloisDef_1462 P₀, hinf, fun b hb => ?_⟩
    have hPl : P ∈ S.abelianHeightsDef_224 P₀ := (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hP₀ hxE h_step_hyp_48264 h_step_hyp_4216).2 h_step_hyp_60656
    have h : b +ᵥ P ∈ S.abelianHeightsDef_224 P₀ := by
      rw [← AddAction.mem_stabilizer_iff.1 hb]
      exact Set.vadd_mem_vadd_set hPl
    rw [add_comm]
    exact abelian_heights_prop_of_mvpoly_poly_lem_52 S hσ hP₀ h_step_hyp_41162 h
  · right
    push_neg at hst
    have h_sum_hyp_218 : ∀ t t' : T, D₀ t (h_poly_hyp_58 t') = if t = t' then 1 else 0 := by
      intro t t'
      have h := (h_step_hyp_12788 t (W (.inr t')) (h_step_hyp_45492 _)).2
      rw [h_step_hyp_38032, (hD t).2 t'] at h
      rw [← h]
      split_ifs
      · exact tensor_liouville_eq_zero_lem_2 zp
      · exact artin_galois_eq_zero_lem_6 zp
    have diff_det_eq_of_matrix_lem_6 : ∀ D' : Derivation S.E K₀ K₀, (∀ t : T, D' (h_poly_hyp_58 t) = 0) → D' = 0 := by
      intro D' h0
      have halg := val_prod_le_lem_4.isAlgebraic_field
      ext a
      rw [Derivation.zero_apply]
      exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D' (by rintro _ ⟨t, rfl⟩; exact h0 t)
        (halg.isAlgebraic a)
    let V : Fin p → Fin (S.r + 1) → K₀ := fun i l => aeval h_poly_hyp_58 (c i o l)
    have sumDef_264 : ∀ (D' : Derivation S.E K₀ K₀) a, S.ω.value_2 a o h_poly_hyp_58 D' = ∑ i, μ a i • ∑ l, V i l * D' (h_poly_hyp_58 l) :=
      fun D' a => (h_step_hyp_4904.2 D').1 a
    have h_step_hyp_54974 : ∀ (D' : Derivation S.E K₀ K₀) a,
        S.artinGaloisDef_1510 D' (P₀ : S.G.CoreArithmeticNs62 K₀) a = ∑ i, μ a i • ∑ l, V i l * D' (h_poly_hyp_58 l) :=
      fun D' a => (S.G.zmod_eq_lem_400 S.homogeneous a (D'.restrictScalars S.k) hP₀ h_step_hyp_4904.1).trans (sumDef_264 D' a)
    have hinj : ∀ D' : Derivation S.E K₀ K₀, (∀ i, ∑ l, V i l * D' (h_poly_hyp_58 l) = 0) → D' = 0 := by
      intro D' h0
      refine diff_det_eq_of_matrix_lem_6 D' fun t => ?_
      exact S.spanning K₀ o h_poly_hyp_58 h_step_hyp_4904.1 (D'.restrictScalars S.k) (fun a => (sumDef_264 D' a).trans (by simp [h0])) t
    have h_scheme_eq_hyp_10 : ∀ D' : Derivation S.E K₀ K₀, (∀ u : Derivation S.E K₀ K₀, ∃ s : Derivation S.E K₀ K₀,
        ∀ i, D' (∑ l, V i l * u (h_poly_hyp_58 l)) = ∑ l, V i l * s (h_poly_hyp_58 l)) → D' = 0 := by
      intro D' h
      by_contra coeff_ne_zero_of_val_lem
      refine hst D' coeff_ne_zero_of_val_lem fun u => ?_
      obtain ⟨s, hs⟩ := h u
      refine ⟨s, funext fun a => ?_⟩
      show D' (S.artinGaloisDef_1510 u (P₀ : S.G.CoreArithmeticNs62 K₀) a) = S.artinGaloisDef_1510 s (P₀ : S.G.CoreArithmeticNs62 K₀) a
      rw [h_step_hyp_54974, h_step_hyp_54974, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, hs i]
    obtain ⟨J, h_lt_hyp_1466, h_exists_hyp_344⟩ := matrix_linear_prop_of_sum_lem_58 (fun t : T => h_poly_hyp_58 t) D₀ h_sum_hyp_218 diff_det_eq_of_matrix_lem_6 V h_poly_hyp_58 hinj h_scheme_eq_hyp_10
    let q : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1)) ℤ :=
      fun i b l => mvpolyPolyDef_1390 π (.inr (i, b, l))
    obtain ⟨⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩, -⟩ := hT
    let B : ArtinGaloisNs758 :=
      { K := K, τ := U ⊕ T, y := Sum.elim (fun j : U => W (.inl j)) fun t : T => W (.inr t), indep := hind }
    have hlift : ∀ {i j x : ℕ}, i ≤ j → x ≤ G^[i] m → x ≤ G^[j] m := fun hij hx =>
      hx.trans (hmono _ _ m m hij le_rfl)
    have hm1 : 1 ≤ m := by omega
    have h_finrank_hyp_70 : Fintype.card (U ⊕ T) ≤ m := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      have h1 := Finset.card_le_univ U
      have h2 := Finset.card_le_univ T
      simp only [Fintype.card_fin] at h2
      omega
    let w : (MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1)) ⊕ (T × (MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1))) → K :=
      Sum.elim W fun p => D p.1 (W p.2)
    have h_step_hyp_25526 : ∀ i, QuotOfSize 1 w (W i) := fun i => by
      simpa [w] using witt_subspace_prop_of_mvpoly_poly_lem_352 (w := w) (mvpoly_poly_inj_le_lem_8 (Sum.inl i))
    have h_step_hyp_62858 : ∀ (t : T) i, QuotOfSize 1 w (D t (W i)) := fun t i => by
      simpa [w] using witt_subspace_prop_of_mvpoly_poly_lem_352 (w := w) (mvpoly_poly_inj_le_lem_8 (Sum.inr (t, i)))
    have h_step_hyp_18748 : ∀ j, AlgOfSize (G m) B.y (w j) := by
      rintro (i | ⟨t, i⟩)
      · exact artin_galois_prop_lem_278 (hsize i) (hlt m).le
      · refine h_step_hyp_12012 B m (D t) (W i) ⟨h_finrank_hyp_70, h_finrank_hyp_70, ?_⟩ (hsize i)
        rintro (j | t')
        · simp only [B, Sum.elim_inl, (hD t).1 j]
          exact matrix_linear_le_lem_1434 _ hm1
        · simp only [B, Sum.elim_inr, (hD t).2 t']
          split_ifs
          exacts [polynomial_rings_prop_lem_778 _ hm1, matrix_linear_le_lem_1434 _ hm1]
    have h_le_hyp_14222 : ∀ {i : ℕ}, i ≤ 24 → G (G^[i] m) ≤ G^[25] m := fun hi => by
      rw [← Function.iterate_succ_apply' G]
      exact hmono _ _ m m (by omega) le_rfl
    have h_eq_hyp_6796 : ∀ e N, N ≤ G^[8] m → QuotOfSize N w e → AlgOfSize (G (G^[9] m)) B.y e := fun e N hN hq =>
      (h_step_hyp_56674 B (G^[9] m) _).1 w e (fun j => artin_galois_prop_lem_278 (h_step_hyp_18748 j) (hlift (i := 1) (by omega) le_rfl))
        (artin_galois_prop_lem_1126 hq (hlift (i := 8) (by omega) hN))
    have hA : ∀ e, AlgOfSize (G (G^[9] m)) B.y e → e ∈ zp.A ∧ (e ≠ 0 → zp.val e ≠ 0) := fun e he =>
      h_mem_hyp_1534 e (artin_galois_prop_lem_278 he (h_le_hyp_14222 (by omega)))
    set C₁ := 2 ^ m * (m * 2 + m + 1) with hC₁
    have hN : 2 * ((S.r + 1) * (C₁ + 10)) + 1 ≤ G^[8] m := by
      have a0 : m ≤ G^[0] m := le_rfl
      have matrix_linear_eq_lem_4104 : 1 ≤ G^[0] m := hm1
      have a1 : 2 ^ m ≤ G^[1] m := (h_step_hyp_16020 0 m m m a0 a0).2.2.2.1
      have h_le_hyp_4932 : m + m ≤ G^[1] m := (h_step_hyp_16020 0 m m m a0 a0).1
      have a2 : m + m + m ≤ G^[2] m := (h_step_hyp_16020 1 m _ _ h_le_hyp_4932 (hlift (by norm_num) a0)).1
      have a3 : m * 2 + m + 1 ≤ G^[3] m := by
        have := (h_step_hyp_16020 2 m _ 1 a2 (hlift (by norm_num) matrix_linear_eq_lem_4104)).1
        calc m * 2 + m + 1 = m + m + m + 1 := by ring
          _ ≤ _ := this
      have polynomial_rings_le_lem_1128 : C₁ ≤ G^[4] m := (h_step_hyp_16020 3 m _ _ (hlift (by norm_num) a1) a3).2.1
      have polynomial_rings_le_lem_1056 : C₁ + 10 ≤ G^[5] m :=
        (h_step_hyp_16020 4 m _ _ polynomial_rings_le_lem_1128 (hlift (i := 3) (by norm_num) ((by norm_num : 10 ≤ 10 ^ 9).trans (h_step_hyp_48100 m)))).1
      have polynomial_rings_exists_lem_148 : S.r + 1 ≤ G^[5] m := hlift (i := 1) (by norm_num) ((by omega : S.r + 1 ≤ m + m).trans h_le_hyp_4932)
      have a7 : (S.r + 1) * (C₁ + 10) ≤ G^[6] m := (h_step_hyp_16020 5 m _ _ polynomial_rings_exists_lem_148 polynomial_rings_le_lem_1056).2.1
      have core_arithmetic_le_lem_6554 : 2 * ((S.r + 1) * (C₁ + 10)) ≤ G^[7] m := by
        have := (h_step_hyp_16020 6 m _ _ a7 a7).1
        rwa [← two_mul] at this
      exact (h_step_hyp_16020 7 m _ 1 core_arithmetic_le_lem_6554 (hlift (by norm_num) matrix_linear_eq_lem_4104)).1
    have h_step_hyp_14888 : ∀ (P : MvPolynomial (MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1)) ℤ), Bounded2 m P →
        ∀ u : MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1) → K, (∀ j, QuotOfSize 2 w (u j)) → QuotOfSize C₁ w (aeval u P) :=
      fun P hP u hu => polynomial_rings_prop_of_mvpoly_poly_lem_554 hP u hu
    have h_step_hyp_46866 : ∀ i (t : T), QuotOfSize ((S.r + 1) * (C₁ + 10)) w
        (∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) := fun i t => by
      have h := card_sum_prop_of_mvpoly_poly_lem_2 (N := C₁ + 9) Finset.univ
        (fun l => aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) fun l _ =>
          artin_galois_prop_lem_1126 (polynomial_rings_prop_lem_2034 (h_step_hyp_14888 _ (hbu _) W fun j => artin_galois_prop_lem_1126 (h_step_hyp_25526 j) (by norm_num))
            (h_step_hyp_62858 t _)) (by omega)
      simpa using h
    have hentry : ∀ i (t : T), (∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) ∈ zp.A ∧
        zp.val (∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) =
          ∑ l, V i l * D₀ t (h_poly_hyp_58 l) := fun i t => by
      have hm : ∀ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l)) ∈ zp.A ∧
          zp.val (aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) = V i l * D₀ t (h_poly_hyp_58 l) := fun l => by
        have h1 := (mvpoly_poly_mem_lem_304 zp (mvpolyPolyDef_1390 π (.inr (i, o, l))) h_step_hyp_45492).1
        have h2 := h_step_hyp_12788 t _ (h_step_hyp_45492 (.inr l))
        refine ⟨(artin_galois_mem_lem_24 zp h1 h2.1).1, ?_⟩
        rw [(artin_galois_mem_lem_24 zp h1 h2.1).2, h2.2, h_step_hyp_38032, h_step_hyp_21656]
        rfl
      have hs := sum_mem_lem_4 zp Finset.univ _ fun l _ => (hm l).1
      exact ⟨hs.1, hs.2.trans (Finset.sum_congr rfl fun l _ => (hm l).2)⟩
    let artinGaloisDef_710 : Option T → K := fun s =>
      (Matrix.of fun t t' : T => ∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (J s t, o, l))) * D t' (W (.inr l))).det
    let f₀ : Option T → K₀ := fun s => (Matrix.of fun t t' : T => ∑ l, V (J s t) l * D₀ t' (h_poly_hyp_58 l)).det
    have hfA : ∀ s, artinGaloisDef_710 s ∈ zp.A ∧ zp.val (artinGaloisDef_710 s) = f₀ s := fun s => by
      have h := det_mem_of_matrix_lem_30 zp _ fun t t' => (hentry (J s t) t').1
      refine ⟨h.1, h.2.trans ?_⟩
      congr 1
      ext t t'
      exact (hentry _ _).2
    have core_arithmetic_eq_zero_lem_46 : artinGaloisDef_710 none ≠ 0 := fun h0 => h_lt_hyp_1466 ((hfA none).2.symm.trans (by rw [h0, artin_galois_eq_zero_lem_6]))
    have h_step_hyp_62490 : (artinGaloisDef_710 none)⁻¹ ∈ zp.A := by
      have he : ∀ t t' : T, AlgOfSize (G (G^[9] m)) B.y
          (∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (J none t, o, l))) * D t' (W (.inr l))) := fun t t' =>
        h_eq_hyp_6796 _ ((S.r + 1) * (C₁ + 10)) (le_trans (by omega) hN) (h_step_hyp_46866 _ _)
      have diff_det_eq_of_matrix_lem_6 := (h_step_hyp_56674 B (G (G^[9] m)) T).2 (Matrix.of fun t t' : T =>
        ∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (J none t, o, l))) * D t' (W (.inr l)))
        (by
          have h1 := Finset.card_le_univ T
          simp only [Fintype.card_fin] at h1
          have h2 : m ≤ G (G^[9] m) := by
            rw [← Function.iterate_succ_apply' G]
            exact hlift (i := 0) (Nat.zero_le _) le_rfl
          rw [Fintype.card_coe]
          omega)
        fun t t' => he t t'
      have hinv := (h_mem_hyp_2498 B _ _ _ diff_det_eq_of_matrix_lem_6 diff_det_eq_of_matrix_lem_6).2.2.2.1
      exact (h_mem_hyp_1534 _ (artin_galois_prop_lem_278 hinv (by
        rw [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply' G]
        exact hmono _ _ m m (by omega) le_rfl))).1
    have h_step_hyp_5298 : (Matrix.of fun s t : T => D t (artinGaloisDef_710 (some s) / artinGaloisDef_710 none)).det ≠ 0 := by
      have hq : ∀ (s t : T), D t (artinGaloisDef_710 (some s) / artinGaloisDef_710 none) ∈ zp.A ∧
          zp.val (D t (artinGaloisDef_710 (some s) / artinGaloisDef_710 none)) = D₀ t (f₀ (some s) / f₀ none) := fun s t => by
        have h1 : artinGaloisDef_710 (some s) / artinGaloisDef_710 none ∈ zp.A ∧ zp.val (artinGaloisDef_710 (some s) / artinGaloisDef_710 none) = f₀ (some s) / f₀ none := by
          rw [div_eq_mul_inv, div_eq_mul_inv, ← (hfA _).2, ← (hfA none).2, ← abs_ne_zero_lem zp (hfA none).1 h_step_hyp_62490]
          exact artin_galois_mem_lem_24 zp (hfA _).1 h_step_hyp_62490
        have h2 := h_step_hyp_12788 t _ h1.1
        exact ⟨h2.1, h2.2.trans (by rw [h1.2])⟩
      intro h0
      have h2 := (det_mem_of_matrix_lem_30 zp (Matrix.of fun s t : T => D t (artinGaloisDef_710 (some s) / artinGaloisDef_710 none)) fun s t => (hq s t).1).2
      rw [h0, artin_galois_eq_zero_lem_6] at h2
      refine h_exists_hyp_344 (Eq.trans ?_ h2.symm)
      congr 1
      ext s t
      exact ((hq s t).2).symm
    have h_step_hyp_63328 : ∀ b, W (.inr b) ≠ 0 → (∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0) ∧ ∀ i (t : T),
        ∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l)) =
          mvpolyPolyDef_402 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (mvpolyPolyDef_1390 π (.inr (i, b, l)))) (D t) := by
      intro b hb
      have polynomial_rings_eq_lem_496 : h_poly_hyp_58 b ≠ 0 := by
        rw [← h_step_hyp_38032 b]
        exact (h_mem_hyp_1534 _ (artin_galois_prop_lem_278 (hsize _) h_le_hyp_3680)).2 hb
      have hunit := S.ω.unit K₀ h_poly_hyp_58 h_step_hyp_4904.1.2.2 ⟨o, h_step_hyp_7720, by rw [h_step_hyp_48264]; exact one_ne_zero⟩ b polynomial_rings_eq_lem_496
      have h_ne_zero_hyp_608 : ∀ l ∈ S.ω.Λ b, W (.inr l) ≠ 0 := fun l hl h0 => hunit l hl (by rw [← h_step_hyp_38032 l, h0, artin_galois_eq_zero_lem_6])
      have h_eq_hyp_3218 : ∀ j, (W (.inr j))⁻¹ ∈ zp.A := fun j =>
        (h_mem_hyp_1534 _ (artin_galois_prop_lem_278 (h_mem_hyp_2498 B m _ _ (hsize (.inr j)) (hsize (.inr j))).2.2.2.1
          (hlift (i := 1) (by omega) le_rfl))).1
      refine ⟨h_ne_zero_hyp_608, fun i t => ?_⟩
      by_contra coeff_ne_zero_of_val_lem
      have h_step_hyp_61688 : ∀ l, aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (mvpolyPolyDef_1390 π (.inr (i, b, l))) ∈ zp.A ∧
          zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
            (mvpolyPolyDef_1390 π (.inr (i, b, l)))) = aeval (fun j => h_poly_hyp_58 j / h_poly_hyp_58 b) (c i b l) := fun l => by
        have hu : ∀ j, (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j ∈ zp.A ∧
            zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j) =
              Sum.elim (fun j => algebraMap S.k K₀ (mvpolyPolyCoeffDef_42 π j)) (fun j => h_poly_hyp_58 j / h_poly_hyp_58 b) j := by
          rintro (j | j)
          · exact ⟨h_step_hyp_45492 _, by rw [Sum.elim_inl, deriv_card_coeff_prop_lem]; rfl⟩
          · simp only [Sum.elim_inr]
            rw [div_eq_mul_inv, div_eq_mul_inv, ← h_step_hyp_38032, ← h_step_hyp_38032, ← abs_ne_zero_lem zp (h_step_hyp_45492 _) (h_eq_hyp_3218 b)]
            exact artin_galois_mem_lem_24 zp (h_step_hyp_45492 _) (h_eq_hyp_3218 b)
        have h := mvpoly_poly_mem_lem_304 zp (mvpolyPolyDef_1390 π (.inr (i, b, l))) (fun j => (hu j).1)
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show (fun j => zp.val ((Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) j)) =
          Sum.elim (fun j => algebraMap S.k K₀ (mvpolyPolyCoeffDef_42 π j)) (fun j => h_poly_hyp_58 j / h_poly_hyp_58 b) from funext fun j => (hu j).2]
        exact abelian_heights_eq_of_mvpoly_poly_lem_30 π _ K₀ _
      have h_le_hyp_3174 := abelian_heights_mem_lem_64 zp (S.ω.Λ b) b (fun l => W (.inr l)) _ (D t) (D₀ t) (fun l => h_step_hyp_45492 _)
        (h_eq_hyp_3218 b) (fun l _ => h_eq_hyp_3218 l) (fun l => (h_step_hyp_61688 l).1) (fun a ha => h_step_hyp_12788 t a ha)
      have h_step_hyp_25724 := hentry i t
      have h_exp_le_hyp_16 : ∀ l, zp.val (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
          (mvpolyPolyDef_1390 π (.inr (i, b, l)))) = aeval (fun j => h_poly_hyp_58 j / h_poly_hyp_58 b) (c i b l) := fun l => (h_step_hyp_61688 l).2
      have zmodDef_48 : zp.val ((∑ l, aeval W (mvpolyPolyDef_1390 π (.inr (i, o, l))) * D t (W (.inr l))) -
          mvpolyPolyDef_402 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (mvpolyPolyDef_1390 π (.inr (i, b, l)))) (D t)) = 0 := by
        rw [(artin_galois_mem_lem_14 zp h_step_hyp_25724.1 h_le_hyp_3174.1).2, h_step_hyp_25724.2, h_le_hyp_3174.2]
        simp only [h_step_hyp_38032, h_exp_le_hyp_16]
        rw [sub_eq_zero]
        exact (h_step_hyp_4904.2 (D₀ t)).2 i b polynomial_rings_eq_lem_496
      have h_step_hyp_9328 : ∀ l, QuotOfSize 2 w (W (.inr l) / W (.inr b)) := fun l => polynomial_rings_prop_lem_1580 (h_step_hyp_25526 _) (h_step_hyp_25526 _) hb
      have h_le_hyp_12776 : ∀ l, QuotOfSize 7 w (D t (W (.inr l) / W (.inr b))) := fun l => by
        rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_inv_mul]
        exact polynomial_rings_prop_lem_1580 (polynomial_rings_prop_lem_558 (polynomial_rings_prop_lem_2034 (h_step_hyp_25526 _) (h_step_hyp_62858 t _)) (polynomial_rings_prop_lem_2034 (h_step_hyp_25526 _) (h_step_hyp_62858 t _)))
          (by simpa [pow_two] using polynomial_rings_prop_lem_2034 (h_step_hyp_25526 (.inr b)) (h_step_hyp_25526 (.inr b))) (pow_ne_zero 2 hb)
      have h2 : QuotOfSize ((S.r + 1) * (C₁ + 10)) w (mvpolyPolyDef_402 (S.ω.Λ b) b (fun l => W (.inr l))
            (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b))
              (mvpolyPolyDef_1390 π (.inr (i, b, l)))) (D t)) := by
        have h_abs_hyp_36 : ∀ l, QuotOfSize (C₁ + 9) w
            (aeval (Sum.elim (fun j => W (.inl j)) fun j => W (.inr j) / W (.inr b)) (mvpolyPolyDef_1390 π (.inr (i, b, l))) *
              (if l ∈ S.ω.Λ b then D t (W (.inr l) / W (.inr b)) / (W (.inr l) / W (.inr b))
                else D t (W (.inr l) / W (.inr b)))) := fun l => by
          refine polynomial_rings_prop_lem_2034 (h_step_hyp_14888 _ (hbu _) _ ?_) ?_
          · rintro (j | j)
            · exact artin_galois_prop_lem_1126 (h_step_hyp_25526 _) (by norm_num)
            · exact h_step_hyp_9328 j
          · split_ifs with hl
            · exact polynomial_rings_prop_lem_1580 (h_le_hyp_12776 l) (h_step_hyp_9328 l) (div_ne_zero (h_ne_zero_hyp_608 l hl) hb)
            · exact artin_galois_prop_lem_1126 (h_le_hyp_12776 l) (by norm_num)
        have h := card_sum_prop_of_mvpoly_poly_lem_2 Finset.univ _ fun l _ => h_abs_hyp_36 l
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact artin_galois_prop_lem_1126 h (le_of_eq (by ring))
      have hq := artin_galois_prop_lem_1126 (polynomial_rings_prop_lem_558 (h_step_hyp_46866 i t) h2)
        (by omega : (S.r + 1) * (C₁ + 10) + (S.r + 1) * (C₁ + 10) + 1 ≤ 2 * ((S.r + 1) * (C₁ + 10)) + 1)
      exact (hA _ (h_eq_hyp_6796 _ _ hN hq)).2 (sub_ne_zero.2 coeff_ne_zero_of_val_lem) zmodDef_48
    have key := h_step_hyp_3308 m S.r p (MvpolyPolySuppStruct10 π) K W U T D S.ω.Λ o q J
    dsimp only at key
    obtain ⟨h, h_step_hyp_32836, h_log_height_hyp_20, hbound⟩ := key (by omega) hgen hind hsize hD (fun i b l => hbu _) h_step_hyp_59752 h_step_hyp_63328 core_arithmetic_eq_zero_lem_46 h_step_hyp_5298
    have hcomp : ∀ f : MvPolynomial (MvpolyPolySuppStruct10 π ⊕ Fin (S.r + 1)) ℤ,
        aeval (Sum.elim IsSumEqPred54 h_step_hyp_17430) f = algebraMap S.k S.E (aeval (Sum.elim (mvpolyPolyCoeffDef_42 π) x) f) := fun f => by
      have := MvPolynomial.comp_aeval_apply (f := Sum.elim (mvpolyPolyCoeffDef_42 π) x) (algebraMap S.k S.E).toIntAlgHom f
      simp only [RingHom.toIntAlgHom_apply] at this
      rw [this]
      congr 2
      funext j
      rcases j with j | l <;> rfl
    have h_step_hyp_38164 : Specialises W (Sum.elim (mvpolyPolyCoeffDef_42 π) x) := fun f hf => by
      have h1 := hspec f hf
      rw [hcomp] at h1
      exact (map_eq_zero_iff _ (algebraMap S.k S.E).injective).1 h1
    have h_le_hyp_7442 : G m ≤ G^[30] m := by simpa using hmono 1 30 m m (by norm_num) le_rfl
    have h_step_hyp_39132 : aeval (Sum.elim (mvpolyPolyCoeffDef_42 π) x) h ≠ 0 := by
      intro h0
      exact h_eq_hyp_1274 h ⟨h_step_hyp_32836.1.trans h_le_hyp_7442, h_step_hyp_32836.2.trans (Nat.pow_le_pow_right two_pos h_le_hyp_7442)⟩ h_log_height_hyp_20
        (by rw [hcomp, h0, map_zero])
    obtain ⟨V, h_step_hyp_33630, hV⟩ := fin_place_ideal_norm_ideal_le_lem S.ω z h_step_hyp_7720 h_step_hyp_36248
    have hb := hbound S.k (mvpolyPolyCoeffDef_42 π) x h_step_hyp_38164 h_step_hyp_39132 V hV
    have hz : logHeight z = logHeight x := by
      rw [show x = (z o)⁻¹ • z from funext fun l => by simp [x, div_eq_inv_mul]]
      exact (logHeight_smul_eq_logHeight z (inv_ne_zero h_step_hyp_36248)).symm
    have hsum : ∑ j, logHeight₁ (mvpolyPolyCoeffDef_42 π j) =
        ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l) := by
      rw [log_height_sum_eq_of_mvpoly_poly_lem, Fintype.sum_sum_type]
      simp only [π, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    obtain ⟨val_fld_2938, val_fld_4718⟩ := core_arithmetic_le_lem_1294 (d := finrank ℚ S.k) matrix_eq_zero_lem_168 hJ' (core_arithmetic_le_lem_3598 hcard (by
      have := card_le_of_mvpoly_poly_lem_6 π h_step_hyp_10542
      simpa [π, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using this)) h_measurable_hyp_90
    have hch : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, 0 ≤ coeffHeight q := fun q =>
      Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have hB : 0 ≤ ∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => hch _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hch _)
    have hbc := abelian_heights_le_of_mvpoly_poly_lem_22 S.ω z
    have hd := discr_log_abs_le_lem_16 S.k
    rw [hz, add_assoc (S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z)]
    refine hb.trans (add_le_add ?_ ?_)
    · rw [hsum]
      calc (G m : ℝ) * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + _)
          ≤ G m * (S.ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + (∑ i, coeffHeight (σ i) + ∑ a, ∑ b, ∑ l, coeffHeight (c a b l))) :=
            mul_le_mul_of_nonneg_left (add_le_add h_step_hyp_33630 le_rfl) (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast val_fld_2938) (add_nonneg hbc hB)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast val_fld_4718) hd

end Corollaries.LogCotangent
