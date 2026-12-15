module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.WittSubspace.WittSubspaceNs574MatrixDetNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.ArtinGaloisValuesNs6
open AbcStatement MvPolynomial Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.WittSubspaceNs574
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : CoreArithmeticNs62 K ℚ)

theorem polynomial_rings_eq_lem_4206 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [CoreArithmeticNs62.val, hx]

theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (add_mem hx hy), ← map_add]
  rfl

theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (mul_mem hx hy), ← map_mul]
  rfl

theorem artin_galois_mem_lem_14 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (sub_mem hx hy), ← map_sub]
  rfl

theorem artin_galois_eq_lem_28 (k : ℤ) : z.val (k : K) = k := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem artin_galois_eq_zero_lem_6 : z.val (0 : K) = 0 := by simpa using artin_galois_eq_lem_28 z 0

theorem tensor_liouville_eq_zero_lem_2 : z.val (1 : K) = 1 := by simpa using artin_galois_eq_lem_28 z 1

theorem abs_ne_zero_lem (hl : MatrixLinearNs82 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (artin_galois_eq_zero_lem_6 z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← artin_galois_mem_lem_24 z hx hi, mul_inv_cancel₀ hx0, tensor_liouville_eq_zero_lem_2]

theorem polynomial_rings_mem_lem_6 (hl : MatrixLinearNs82 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := abs_ne_zero_lem z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← core_arithmetic_eq_lem_15176]
  exact ⟨mul_mem hx hi, artin_galois_mem_lem_24 z hx hi⟩

theorem val_lt_lem_6 (hl : MatrixLinearNs82 z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using tensor_liouville_eq_zero_lem_2 z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, artin_galois_mem_lem_24 z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using deriv_coeff_nat_deg_le_lem_6 n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(deriv_coeff_nat_deg_le_lem_6 n).2]; exact pow_ne_zero n h
    obtain ⟨hi, core_arithmetic_eq_lem_15176⟩ := abs_ne_zero_lem z hl (deriv_coeff_nat_deg_le_lem_6 n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (deriv_coeff_nat_deg_le_lem_6 n).2]
    exact ⟨hi, core_arithmetic_eq_lem_15176⟩

end Values

section ConvexMeasureNs2232
variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

def artinGaloisDef_576 (X : ComplexAnalyticNs64) (h : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem artin_galois_prop_lem_2558 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) {x : X.K} (hx : AlgOfSize g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : AlgOfSize (G g) X.y (m : X.K) :=
  (sz.1 (artinGaloisDef_576 X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem combinatorics_graph_prop_lem_818 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) {a b : X.K}
    (ha : AlgOfSize g X.y a) (hb : AlgOfSize g X.y b) : AlgOfSize (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (artinGaloisDef_576 X hX.indep) g b b hb hb).2.2.2.1
  have ha' := artin_galois_prop_lem_3028 ha (hG.core_arithmetic_le_lem_36 g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (artinGaloisDef_576 X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem artin_galois_prop_lem_1552 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) {a : X.K}
    (ha : AlgOfSize g X.y a) : AlgOfSize (G (G g)) X.y (1 + a) := by
  have h1 := artin_galois_prop_lem_2558 sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := artin_galois_prop_lem_3028 ha (hG.core_arithmetic_le_lem_36 g).le
  have h := (sz.1 (artinGaloisDef_576 X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem artin_galois_prop_lem_292 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize g X.y x) : AlgOfSize (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have h_le_hyp_13138 := (hG.core_arithmetic_le_lem_36 g).le
  refine (sz.2.2.2.2.2.2.2.1 (artinGaloisDef_576 X hX.indep) (G g) (X.D a) x ⟨hcard.trans h_le_hyp_13138, hcard.trans h_le_hyp_13138, fun i => ?_⟩
    (artin_galois_prop_lem_3028 hx h_le_hyp_13138))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [ComplexAnalyticNs64.y] using X.vertical a _ hc
    show AlgOfSize (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact artin_galois_prop_lem_2558 sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [ComplexAnalyticNs64.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show AlgOfSize (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact artin_galois_prop_lem_2558 sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem matrix_linear_prop_lem_2232 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize g X.y x) : AlgOfSize (G^[4] g) X.y (X.D a x / x) :=
  combinatorics_graph_prop_lem_818 sz hG (polynomial_rings_le_lem_1326 hX ((hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 (G g)).le)) (artin_galois_prop_lem_292 sz hG hX a hx)
    (artin_galois_prop_lem_3028 hx ((hG.core_arithmetic_le_lem_36 g).le.trans (hG.core_arithmetic_le_lem_36 (G g)).le))

theorem polynomial_rings_prop_lem_1102 {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    Bounded2 g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem artin_galois_prop_lem_888 (sz : PolynomialRingsNs10.CoreArithmeticNs134 G) {X : ComplexAnalyticNs64} {g : ℕ} (hX : X.PolynomialRingsNs10 g) {f y : X.K} (hf : AlgOfSize g X.y f)
    (hy : AlgOfSize g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : AlgOfSize (G g) X.y (f / y ^ k) := by
  have hq : QuotOfSize g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine polynomial_rings_prop_lem_1102 _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine polynomial_rings_prop_lem_1102 _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (artinGaloisDef_576 X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end ConvexMeasureNs2232

section ConvexMeasureNs1754

def norm_iff_lem {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem matrix_lt_lem_6 {s s' : ℕ} (e : Fin s ↪ Fin s') : (norm_iff_lem e)ᵀ * norm_iff_lem e = 1 := by
  ext a c
  simp [norm_iff_lem, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem artin_galois_eq_lem_8638 (ext : MatrixLinearNs2526.PolynomialRingsStruct226) {X X' : ComplexAnalyticNs64} (ε : X.ArtinGaloisDefsNs X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = norm_iff_lem ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := sum_eq_lem_1128 ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [ComplexAnalyticNs64.row, mulVec, dotProduct, norm_iff_lem, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, artin_galois_eq_zero_lem_6]

theorem core_arithmetic_eq_of_inj_lem_68 {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (matrix_linear_eq_zero_lem_1192 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (norm_iff_lem ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := matrix_det_ne_zero_of_sum_lem_12 (e' * norm_iff_lem ι) ((norm_iff_lem ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 matrix_linear_eq_zero_lem_1192), matrix_lt_lem_6])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end ConvexMeasureNs1754

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem artin_galois_le_lem_142 (hA : IsWittSubspaceLePred52 G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.core_arithmetic_le_lem_2330 hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem core_arithmetic_le_lem_6780 (hA : IsWittSubspaceLePred52 G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.core_arithmetic_le_lem_2330 (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.core_arithmetic_le_lem_2330 (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.core_arithmetic_le_lem_2840 g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.core_arithmetic_le_lem_36 g).trans_le (hH.core_arithmetic_le_lem_2330 (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.artin_galois_le_lem_3310 i g)
  have a1 := hH.tensor_liouville_le_lem_8 h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.tensor_liouville_le_lem_8 a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.tensor_liouville_le_lem_8 a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.log_le_lem_14 (hH.log_le_lem_14 a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem matrix_linear_prop_of_poly_inj_lem (hG : CoreArithmeticNs3170 G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.artin_galois_le_lem_3310 i b)
  have a1 := hG.log_le_lem_14 (i := 0) hR hR
  have a2 := hG.log_le_lem_14 a1 (one 1 le_rfl)
  have a3 := hG.tensor_liouville_le_lem_8 (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.log_le_lem_14 (one 3 (by norm_num)) a3

end Bounds

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs.ArtinGaloisValuesNs6

namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.WittSubspaceNs574 ArtinGaloisValuesNs6

theorem artin_galois_eq_lem_9134 : IsWittSubspaceEqPred1056 := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : CoreArithmeticNs3170 G := hA.1.1
  have hH : CoreArithmeticNs3170 H := hA.2.2.1
  have matrix_eq_zero_lem_168 : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have h_eq_hyp_1560 : X.IsMatrixLinearPropPred40 G (G g) J := mono G G' X g (G g) 1 J hG (hG.core_arithmetic_le_lem_36 g).le le_rfl
        (fun b _ => artin_galois_le_lem_142 hA (by norm_num) b) hD
  have h_eq_hyp_2772 : X.IsMatrixLinearPropPred40 G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.core_arithmetic_le_lem_262 4 g) le_rfl (fun b _ => artin_galois_le_lem_142 hA (by norm_num) b) hD
  have h_eq_hyp_8782 := (values X (G g) J).1 h_eq_hyp_1560
  have zmodDef_48 := (values X g J).2 ⟨hD.1, hD.2.1, h_eq_hyp_8782.2.2.1, h_eq_hyp_8782.2.2.2⟩
  have h_log_hyp_334 : ∀ x, AlgOfSize (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 h_eq_hyp_2772).2.2.2
  have log_height_finrank_log_le_lem_8 : ∀ f ∈ Φ, AlgOfSize g X.y f := hΦ.2
  have h_mem_hyp_4174 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => h_log_hyp_334 f (artin_galois_prop_lem_3028 (log_height_finrank_log_le_lem_8 f hf) (hG.core_arithmetic_le_lem_262 4 g))
  have h_mem_hyp_740 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => h_log_hyp_334 _ (matrix_linear_prop_lem_2232 sz hG hD.1 a (log_height_finrank_log_le_lem_8 f hf))
  have coeff_ne_zero_of_val_lem : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (zmodDef_48 f (log_height_finrank_log_le_lem_8 f f.2)).1 (h0 f f.2)
  have h_eq_hyp_7622 : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (zmodDef_48 f (log_height_finrank_log_le_lem_8 f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) matrix_eq_zero_lem_168)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := padic_norm_padic_val_log_exists_lem (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨h_log_hyp_118, h_step_hyp_52504, h_step_hyp_58940⟩ := hB coeff_ne_zero_of_val_lem
  have val_fld_2436 : 2 * (g + 1) * mass_2 B ≤ J := by
    have hm0 : 0 ≤ mass_2 B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * mass_2 B ≤ 2 * (g * G g * J) := h_step_hyp_52504.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * mass_2 B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h_step_hyp_35234 := core_arithmetic_le_lem_6780 hA g
  have h_mvpoly_poly_ne_zero_hyp_8 : X.IsMatrixLinearPropPred40 H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.core_arithmetic_le_lem_262 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [log_abs_le_lem_140 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 matrix_eq_zero_lem_168]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, h_le_hyp_2706, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) h_mvpoly_poly_ne_zero_hyp_8
  have h_le_hyp_8822 : g ≤ g₂ := (hH.core_arithmetic_le_lem_262 7 g).trans h_le_hyp_2706
  have hX' : X'.PolynomialRingsNs10 g₂ := hD'.1
  have h_step_hyp_6190 : AlgOfSize g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, artin_galois_eq_zero_lem_6] at hyv; exact hu0 hyv.symm
  have h_mem_hyp_966 : ∀ f ∈ Φ, AlgOfSize g₂ X'.y (ε.j f) := fun f hf => artin_galois_prop_lem_3028 (ε.size g f (log_height_finrank_log_le_lem_8 f hf)) h_le_hyp_8822
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have h_step_hyp_39190 : FewOptimal (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have h_step_hyp_51620 := matrix_linear_prop_of_poly_inj_lem hG (hΦ.1.trans h_le_hyp_8822) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact artin_galois_prop_lem_3028 (artin_galois_prop_lem_1552 sz hG hX' h_step_hyp_6190) (hG.core_arithmetic_le_lem_2330 (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact artin_galois_prop_lem_3028 (artin_galois_prop_lem_888 sz hX' (h_mem_hyp_966 f f.2) h_step_hyp_6190 hy0 k (by omega))
          (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.core_arithmetic_le_lem_2840 g₂).trans (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    have a1 := hG.tensor_liouville_le_lem_8 h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.log_le_lem_14 a1 (le_trans (by norm_num) (hG.artin_galois_le_lem_3310 8 g₂))
  have h_step_hyp_27502 : X'.IsMatrixLinearPropPred40 G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.core_arithmetic_le_lem_262 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', h_step_hyp_24042, hsub⟩ := level X' (G^[6] g₂) S (polynomial_rings_le_lem_1326 hX' (hG.core_arithmetic_le_lem_262 6 g₂)) h_step_hyp_39190
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, h_step_hyp_61588⟩ := free X' (E ∪ B) Φ' _ J trivial h_step_hyp_27502 h_step_hyp_24042
  have hA' : ∀ x, AlgOfSize (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 h_step_hyp_27502).2.2.2
  have hle : ∀ x, AlgOfSize (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (artin_galois_prop_lem_3028 hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (artin_galois_prop_lem_3028 h_step_hyp_6190 (hG.core_arithmetic_le_lem_262 6 g₂))
  have h_inj_hyp_84 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (h_mem_hyp_4174 f hf)
  have h_le_hyp_9114 : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have h_eq_hyp_9214 : X'.z.val (1 + y) = 1 + u := by rw [artin_galois_mem_lem_22 _ (one_mem _) hyA, tensor_liouville_eq_zero_lem_2, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, artin_galois_eq_zero_lem_6] at h_eq_hyp_9214
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne h_eq_hyp_9214
  have hq := polynomial_rings_mem_lem_6 _ X'.isLocal h_le_hyp_9114 hyA (by rw [hyv]; exact hu0)
  rw [h_eq_hyp_9214, hyv] at hq
  have h_log_le_hyp_1004 : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (matrix_linear_prop_lem_2232 sz hG (polynomial_rings_le_lem_1326 hX' ((hG.core_arithmetic_le_lem_36 g₂).le.trans (hG.core_arithmetic_le_lem_36 (G g₂)).le)) b (artin_galois_prop_lem_1552 sz hG hX' h_step_hyp_6190))
  have h_mem_hyp_1470 : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (artin_galois_prop_lem_3028 (matrix_linear_prop_lem_2232 sz hG hX' b (h_mem_hyp_966 f hf)) (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
  have log_height_le_lem_26 : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨h_step_hyp_53576, h_step_hyp_45388⟩ := val_lt_lem_6 _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(polynomial_rings_mem_lem_6 _ X'.isLocal (h_inj_hyp_84 f hf).1 h_step_hyp_53576 (by rw [h_step_hyp_45388, hyv]; exact zpow_ne_zero _ hu0)).2, h_step_hyp_45388, hyv, (h_inj_hyp_84 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have h_step_hyp_34690 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (h_log_le_hyp_1004 b)
    simp only [ComplexAnalyticNs64.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [witt_subspace_eq_lem_908 _ h_step_hyp_34690 hy0, witt_subspace_eq_lem_3220 _ hy0 hy1, artin_galois_mem_lem_14 _ (h_mem_hyp_1470 f hf b)
      (mul_mem (intCast_mem _ k) hm), artin_galois_mem_lem_24 _ (intCast_mem _ k) hm, artin_galois_eq_lem_28, artin_galois_mem_lem_24 _ hq.1 (h_log_le_hyp_1004 b), hq.2]
    ring
  obtain ⟨e, σ, he, h_prod_mem_hyp_4⟩ := core_arithmetic_eq_of_inj_lem_68 ε.e e' matrix_linear_eq_zero_lem_1192
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [artin_galois_eq_lem_8638 ext ε f (h_mem_hyp_740 f hf)]
    exact h_prod_mem_hyp_4 _ a
  have h_mem_hyp_3684 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : mass_2 (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ mass_2 E + J / (g + 1) := by
    have h_eq_hyp_3718 : mass_2 (E ∪ B) ≤ mass_2 E + mass_2 B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have h_deriv_hyp_28 : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [mass_2]
      linarith
    have h_le_hyp_6324 : g ≤ G^[6] g₂ := h_le_hyp_8822.trans (hG.core_arithmetic_le_lem_262 6 g₂)
    have h_le_hyp_4722 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast h_le_hyp_6324
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (by positivity) (by push_cast; linarith)
    have hb : mass_2 B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, witt_subspace_prop_of_padic_norm_padic_val_lem (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) h_step_hyp_58940⟩
  · rw [hm f f.2 a]
    have h := h_step_hyp_61588 none (ε.j f) (h_mem_hyp_3684 f f.2) (fun q h => by cases h) (σ a)
    simp only [padicNormAbsPrimeDef, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := h_step_hyp_61588 (some q) (ε.j f) (h_mem_hyp_3684 f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [padicNormAbsPrimeDef, bound, Option.elim] at h
    exact_mod_cast h
  · have h_mem_hyp_2954 : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, h_mem_hyp_2954⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := h_step_hyp_61588 (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [padicNormAbsPrimeDef, Option.elim]
      rw [log_height_le_lem_26 f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [padicNormAbsPrimeDef, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := h_step_hyp_61588 (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [padicNormAbsPrimeDef, Option.elim]
      rw [h_eq_hyp_9214, hq, Rat.cast_one]) (σ a)
    simp only [padicNormAbsPrimeDef, bound, Option.elim] at h
    exact_mod_cast h

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
