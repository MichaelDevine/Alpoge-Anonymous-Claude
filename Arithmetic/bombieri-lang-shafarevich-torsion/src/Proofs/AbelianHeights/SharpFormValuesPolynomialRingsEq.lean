module
public import Proofs.MatrixLinear.SharpFormCoreArithmeticNs3768
public import Proofs.PolynomialRings.PolynomialRingsSizedNsSizedPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open MvPolynomial Matrix Height Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.SharpForm.PolynomialRingsSizedNs
open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 (ConvexMeasurePermNs mvpolyPolySuppDef_48)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem polynomial_rings_eq_lem_4206 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [CoreArithmeticNs62.val, hx]

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]; exact z.φ.map_zero

private theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]; exact z.φ.map_one

private theorem artin_galois_mem_lem_22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem artin_galois_mem_lem_24 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem artin_galois_eq_lem_28 (n : ℤ) : z.val (n : K) = n := by
  rw [polynomial_rings_eq_lem_4206 z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using artin_galois_eq_zero_lem_6 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      artin_galois_mem_lem_22 z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem abs_ne_zero_lem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [artin_galois_eq_zero_lem_6]
  have h := artin_galois_mem_lem_24 z hx hx'
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_mem_of_matrix_lem_30 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (polynomial_rings_eq_lem_4206 z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [polynomial_rings_eq_lem_4206 z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem sum_mem_lem_2000 {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section ConvexMeasureNs2232
variable {σ : Type}

private theorem coeff_sum_mem_of_mvpoly_poly_lem_64 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    mvpolyPolySuppDef_48 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_64 (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_64 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_64 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_48 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef_48]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

private theorem mvpoly_poly_supp_le_lem_154 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_64 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem sum_prop_lem_110 {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    ConvexMeasurePermNs X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (sum_le_of_mvpoly_poly_lem_54 _ _).trans ((Finset.sum_le_sum fun i _ => mvpoly_poly_supp_le_lem_154 _ _).trans hc)

private theorem sum_eq_lem_1418 {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem abs_le_lem_356 (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem abelian_heights_le_lem_816 (n : ℕ) : n + n ≤ size n := by
  exact (abs_le_lem_356 n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem abelian_heights_le_lem_686 {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (abelian_heights_le_lem_816 L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem abelian_heights_le_lem_498 (a : ℕ) : sumDef_256 a 3 + 3 * sumDef_256 a 1 + 1 ≤ sumDef_256 a 4 := by
  simp only [sumDef_256]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end ConvexMeasureNs2232

section Laws
variable {𝒢 : Germ ℚ}

private theorem matrix_linear_prop_lem_1478 {a X L k L' k' : ℕ} (h : 𝒢.SchemesCurvesNs180 a X L k) (ha : a ≤ L')
    (hle : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) : 𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H h_ne_zero_hyp_280 hS => hH H h_ne_zero_hyp_280 ⟨hS.1.trans (polynomial_rings_le_lem_1326 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (polynomial_rings_le_lem_1326 hle)

private theorem matrix_linear_prop_of_mvpoly_poly_lem_456 (h_step_hyp_21180 : MvpolyPolySumStruct8) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.SchemesCurvesNs180 a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.MatrixLinearNs2330 X L (y l))
    (hP : ConvexMeasurePermNs X (size L) P) : 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) (aeval y P) :=
  (h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem matrix_linear_ne_zero_lem_680 (h_step_hyp_21180 : MvpolyPolySumStruct8) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.SchemesCurvesNs180 a X L 0)
    (hf : 𝒢.MatrixLinearNs2330 X L f) :
    𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 1) f⁻¹ :=
  polynomial_rings_le_lem_1544 (by have := hr.2.2.1; omega) le_rfl (by have := polynomial_rings_le_lem_1688 a 1; omega)
    ((h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem polynomial_rings_ne_zero_lem_4 (h_step_hyp_21180 : MvpolyPolySumStruct8) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.SchemesCurvesNs180 a X L 0)
    (hf : 𝒢.MatrixLinearNs2330 X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem log_height_sum_le_of_abs_lem {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (coeff_ne_zero_of_val_lem : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine coeff_ne_zero_of_val_lem (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have abelianHeightsDef_556 : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have h_step_hyp_10668 : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have h_log_le_hyp_1004 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, abelianHeightsDef_556]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at diff_on_diff_exists_lem_8
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem abelian_heights_le_of_det_lem {I : κ → ι}
    (hI : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra coeff_ne_zero_of_val_lem
  exact hI (det_zero_of_column_eq coeff_ne_zero_of_val_lem fun k => by simp [abelianHeightsDef_496, hij])

private theorem matrix_linear_exists_lem_1376 (h_step_hyp_21180 : MvpolyPolySumStruct8) (hDF : MatrixStruct2) (hr : 𝒢.SchemesCurvesNs180 a X L 4)
    (hf : 𝒢.WittSubspaceNs36 a X L f) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) (hg : ∀ i, 𝒢.MatrixLinearNs2330 X L (g i)) (I : κ → ι)
    (hI : (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3 + sumDef_256 a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, sumDef_378 (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (abelian_heights_le_of_det_lem hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have h_mem_hyp_2002 : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have coeff_ne_zero_of_val_lem : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact artin_galois_eq_zero_lem_6 _)
  have norm_le_lem_480 : 𝒢.SchemesCurvesNs180 a X L 2 :=
    matrix_linear_prop_lem_1478 hr hr.2.1 (by have := abelian_heights_le_lem_308 a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((h_step_hyp_21180 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) norm_le_lem_480 (hf.2 l).1 fun i => core_arithmetic_eq_lem_15176.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have h_mem_hyp_1550 : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (h_mem_hyp_2002 _)
  have h_step_hyp_36680 : M.map 𝒢.z.val = abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, abelianHeightsDef_496, Germ.polynomial_rings_eq_lem_4394, Function.comp_apply,
      div_eq_mul_inv]
    rw [artin_galois_mem_lem_24 _ (hvf b _) (h_mem_hyp_2002 _), abs_ne_zero_lem _ (hmem _) (h_mem_hyp_2002 _)]
  have matrix_eq_zero_lem_168 : abelianHeightsDef_608 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (det_mem_of_matrix_lem_30 𝒢.z M h_mem_hyp_1550).2
    rw [show M.det = abelianHeightsDef_608 v (f ∘ I) from rfl, h0, artin_galois_eq_zero_lem_6, h_step_hyp_36680] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (matrix_linear_prop_lem_1478 hr hr.2.1 (by have := abelian_heights_le_lem_308 a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168
  obtain ⟨h_step_hyp_16968, h_step_hyp_5184, -, -, h_sum_hyp_218, -⟩ := hP
  have h_eq_hyp_5400 : P * M = 1 := by
    ext i k
    have h := h_sum_hyp_218 i k
    simp only [Function.comp_apply, sum_mem_lem_2000, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [coeff_ne_zero_of_val_lem]
  have h_le_hyp_6798 : M * P = 1 := mul_eq_one_comm.mp h_eq_hyp_5400
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (abs_le_lem_356 a)
    have hL : L ≤ L + sumDef_256 a 3 := Nat.le_add_right _ _
    have h := matrix_linear_prop_of_mvpoly_poly_lem_456 h_step_hyp_21180 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (matrix_linear_prop_lem_1478 hr (hr.2.1.trans hL) (by have := abelian_heights_le_lem_498 a; rw [polynomial_rings_eq_lem_1754]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact h_step_hyp_16968 i b
        | inr b => exact polynomial_rings_le_lem_1544 (by omega) le_rfl hL (hg b))
      (sum_prop_lem_110 _ _ _ (polynomial_rings_le_lem_734 _) ?_)
    · rw [sum_eq_lem_1418] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (abelian_heights_le_lem_686 (hr.2.1.trans hL) hX))
  · funext i
    have h_step_hyp_24742 : P.map 𝒢.z.val = (abelianHeightsDef_496 (𝒢.z.val ∘ f) (𝒢.polynomial_rings_eq_lem_4394 v f) I)⁻¹ := h_step_hyp_5184
    rw [← h_step_hyp_24742]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [sum_mem_lem_4 _ _ _ fun b => 𝒢.z.A.mul_mem (h_step_hyp_16968 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => artin_galois_mem_lem_24 _ (h_step_hyp_16968 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, h_le_hyp_6798, one_mulVec]) j
    simpa [sumDef_378, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem sum_ne_zero_of_abs_lem_2 (h_step_hyp_21180 : MvpolyPolySumStruct8) {R : ℕ} (hr : 𝒢.SchemesCurvesNs180 a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3 + sumDef_256 a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (coeff_ne_zero_of_val_lem : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := abelian_heights_le_lem_498 a
  have h1 := polynomial_rings_le_lem_1688 a 1
  set L₂ := L + sumDef_256 a 3 + sumDef_256 a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := matrix_linear_ne_zero_lem_680 h_step_hyp_21180 (matrix_linear_prop_lem_1478 hr ha (by rw [polynomial_rings_eq_lem_1754]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.MatrixLinearNs2330 X (L₂ + sumDef_256 a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact polynomial_rings_le_lem_1544 (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : ConvexMeasurePermNs X (size (L₂ + sumDef_256 a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine sum_prop_lem_110 _ _ _ (polynomial_rings_le_lem_734 _) ?_
    refine le_trans ?_ (abelian_heights_le_lem_686 (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := matrix_linear_prop_of_mvpoly_poly_lem_456 h_step_hyp_21180
    (matrix_linear_prop_lem_1478 hr (ha.trans (Nat.le_add_right _ _)) (by rw [polynomial_rings_eq_lem_1754]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [sum_eq_lem_1418] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨polynomial_rings_le_lem_1544 (by omega) le_rfl (by omega) hreg,
    polynomial_rings_ne_zero_lem_4 h_step_hyp_21180 (matrix_linear_prop_lem_1478 hr (ha.trans (by omega)) (by rw [polynomial_rings_eq_lem_1754]; omega)) hreg coeff_ne_zero_of_val_lem, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [sum_mem_lem_4 _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [artin_galois_mem_lem_24 _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), artin_galois_eq_lem_28,
    artin_galois_mem_lem_24 _ (hm i) hinv.1, abs_ne_zero_lem _ (hm l) hinv.1]
end Frame

theorem det_exists_lem_26 : IsMatrixLinearEqPred110 := by
  intro h_step_hyp_21180 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf core_arithmetic_eq_lem_15176 hg hH
  classical
  have key : ∀ I : κ → ι, (abelianHeightsDef_496 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3 + sumDef_256 a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (abelianHeightsDef_496 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, sumDef_378 (f ∘ I) γ (v i) = g i :=
    fun I hI => matrix_linear_exists_lem_1376 h_step_hyp_21180 hDF hr hf core_arithmetic_eq_lem_15176 hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (abelianHeightsDef_496 x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (abelianHeightsDef_496 x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let matrix_linear_mem_lem_244 : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (abelianHeightsDef_496 x V t.1).det ≠ 0 ∧ matrix_linear_mem_lem_244 t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 4) (matrix_linear_mem_lem_244 t.1) ∧ 𝒢.z.val (matrix_linear_mem_lem_244 t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (matrix_linear_mem_lem_244 t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, coeff_ne_zero_of_val_lem⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (abelian_heights_le_of_det_lem hI).trans hf.1
    simp only [matrix_linear_mem_lem_244, hΓ I hI] at coeff_ne_zero_of_val_lem ⊢
    obtain ⟨hreg, zmodDef_48, sumDef_264⟩ :=
      sum_ne_zero_of_abs_lem_2 h_step_hyp_21180 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) coeff_ne_zero_of_val_lem
    refine ⟨hreg, zmodDef_48, ?_⟩
    rw [sumDef_264] at zmodDef_48 ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (log_height_sum_le_of_abs_lem (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) zmodDef_48).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => matrix_linear_mem_lem_244 ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => polynomial_rings_le_lem_1544 (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := abelian_heights_le_lem_498 a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : matrix_linear_mem_lem_244 (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [matrix_linear_mem_lem_244, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end Arithmetic2.V.SharpForm
