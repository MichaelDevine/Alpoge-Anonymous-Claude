module
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceEq
public import Proofs.WittSubspace.PolynomialRingsNs1904SuppCoeffLe
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsMvpolyPart2
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspaceMvpolyPart2
public import Proofs.WittSubspace.PolynomialRingsNs1904MvpolyPolyLe
public import Proofs.WittSubspace.PolynomialRingsNs1904ArtinGaloisLe
public import Proofs.MatrixLinear.PolynomialRingsNs1904IdealLeMvpoly
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : PolynomialRingsNs1488 a q)
    (hab : a ≤ b) : PolynomialRingsNs1488 b q :=
  ⟨h.1.trans hab, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hab⟩

private theorem mvpoly_poly_le_lem_90 {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem witt_subspace_prop_of_inj_lem_10 {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : WittSubspaceStruct272 s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : WittSubspaceStruct272 S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hsS, hz⟩

private def IsWittSubspaceLtPred2 {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem witt_subspace_prop_lem_82 {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (IsWittSubspaceLtPred2 f m j) := by
  unfold IsWittSubspaceLtPred2
  split_ifs
  exacts [hf _, h0]

private theorem witt_subspace_subset_lem {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (IsWittSubspaceLtPred2 f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [IsWittSubspaceLtPred2]⟩

private theorem ideal_eq_lem_342 {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (IsWittSubspaceLtPred2 f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact witt_subspace_prop_lem_82 (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (witt_subspace_subset_lem f hnm)

private theorem witt_subspace_mem_of_ideal_lem {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem witt_subspace_dvd_lem_12 {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem witt_subspace_eq_lem_3186 : IsWittSubspaceEqPred1446 := by
  intro G G' hL hT h_step_hyp_16184 g M s P h_step_hyp_58940 hP
  have hG : CoreArithmeticNs3170 G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := h_step_hyp_58940.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have h_step_hyp_39358 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have h_step_hyp_18118 : card (CoreArithmeticNs3768 g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, h_step_hyp_18170, hn₂⟩ := h_step_hyp_16184 g M s P h_step_hyp_58940 hP
  obtain ⟨c, hc, hcs, W, h_step_hyp_24238, hW, D, h_eq_hyp_6942, hD⟩ := mvpoly_poly_weighted_homog_prop_lem_12 hG hT hP h_step_hyp_58940
  obtain ⟨r, ch, hr, h_step_hyp_27886, h_step_hyp_61516, hch, h_mem_hyp_4310, h_step_hyp_18338, k₁, k₂, hk₁, hk₂⟩ :=
    mvpoly_poly_weighted_homog_exists_lem_6 P n₂ h_step_hyp_18170.2.1 h_step_hyp_18170.2.2.2.1 hn₂ σ₀ h_step_hyp_18170.1 h_step_hyp_18170.2.2.1
  obtain ⟨f₀, hf₀, h_step_hyp_46812, h_step_hyp_32014⟩ := mvpoly_poly_prop_lem_8 hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.core_arithmetic_le_lem_770 (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.tensor_liouville_le_lem_8 h2g h2g
  have val_fld_1540 : card (CoreArithmeticNs3768 g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.tensor_liouville_le_lem_8 h2g h2g
  have ht : card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.artin_galois_le_of_nat_deg_lem (hG.up (i := 0) h_step_hyp_18118 (by norm_num)) val_fld_1540
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.core_arithmetic_le_lem_262 1 s)
  have h_le_hyp_6126 : G s + 1 ≤ G^[3] s := hG.up (hG.log_le_lem_14 (i := 1) le_rfl h1) (by norm_num)
  have h_step_hyp_55584 : 4 ^ g + card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) * (G s + 1) ≤ G^[5] s :=
    hG.log_le_lem_14 (hG.up h4 (by norm_num)) (hG.tensor_liouville_le_lem_8 ht h_le_hyp_6126)
  set B := G^[5] s with h_step_hyp_21066
  have hsB : s ≤ B := hG.core_arithmetic_le_lem_262 5 s
  have h2B : G^[2] s ≤ B := hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
  have h_step_hyp_11080 : ∀ f, Bounded2 B (W f) := fun f => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_24238 f).2 h2B
  have h_step_hyp_40508 : ∀ E, Bounded2 B (D E) := fun E => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_eq_hyp_6942 E).2 h2B
  have h_step_hyp_48584 : ∀ k, Bounded2 B (ch k) := fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_27886 k) h_step_hyp_55584
  set f := IsWittSubspaceLtPred2 f₀ B with h_step_hyp_24744
  have hf : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.mvpolyPolyIdealDef e :=
    witt_subspace_prop_lem_82 (p := fun F => F ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 B F ∧ ∃ e, F.IsWeightedHomogeneous P.mvpolyPolyIdealDef e)
      ⟨Ideal.zero_mem _, mvpoly_poly_le_lem_90 B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, witt_subspace_prop_of_mvpoly_poly_lem_190 (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have h_exists_hyp_278 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [h_step_hyp_24744, ideal_eq_lem_342 f₀ h2B]
    exact witt_subspace_mem_of_ideal_lem h2B (h_step_hyp_46812 F hF)
  obtain ⟨N₁, hN₁, h_step_hyp_25720, h_integral_hyp_2⟩ :=
    polynomial_rings_prop_of_mvpoly_poly_lem_450 hG hT hP hsB h_step_hyp_58940 hc W hW h_step_hyp_11080 D hD h_step_hyp_40508 ch hch h_step_hyp_48584
  obtain ⟨Nf, h_step_hyp_60142, h_step_hyp_54592, h_step_hyp_26934⟩ := witt_subspace_prop_of_mvpoly_poly_lem_290 hG hT hP hsB h_step_hyp_58940 h_step_hyp_18170 hc W hW h_step_hyp_11080 D hD h_step_hyp_40508 ch hch
    h_step_hyp_48584 k₁ k₂ hk₁ hk₂ (h_step_hyp_61516 k₁) (h_step_hyp_61516 k₂)
  have h_step_hyp_9524 : G^[7] B = G^[12] s := by rw [h_step_hyp_21066, ← Function.iterate_add_apply]
  have h_dvd_hyp_30 : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl)
  have h_step_hyp_146 : G^[3] (G^[7] B) ≤ G' s := by
    rw [h_step_hyp_9524, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, artin_galois_eq_lem_7100, eqn, Δ, hm, h_mem_hyp_2504, h_eq_hyp_5818, h_step_hyp_22058, h_mem_hyp_2074, hcd, h_step_hyp_3916, h_step_hyp_63328⟩ :=
    matrix_linear_prop_of_mvpoly_poly_lem_340 hG hT hP hsB le_rfl h_step_hyp_146 h_step_hyp_58940 f hf h_exists_hyp_278 hc W hW h_step_hyp_11080 D hD h_step_hyp_40508 ch hch h_step_hyp_48584
      (fun f => (h_step_hyp_24238 f).1) (fun E => (h_eq_hyp_6942 E).1) h_step_hyp_61516
  have het := witt_subspace_prop_of_mvpoly_poly_lem_52 hG hT hP hsB h_step_hyp_58940 hc W hW h_step_hyp_11080 D hD h_step_hyp_40508 ch hch h_step_hyp_48584
    (fun f => (h_step_hyp_24238 f).1) (fun E => (h_eq_hyp_6942 E).1) h_step_hyp_61516 (G^[7] B)! h_dvd_hyp_30
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have h_step_hyp_6958 : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have val_fld_2980 : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [h_step_hyp_9524]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.log_le_lem_14 le_rfl le_rfl
    have h_step_hyp_27294 : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.log_le_lem_14 h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le h_step_hyp_27294 (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.tensor_liouville_le_lem_8 (hG.core_arithmetic_le_lem_2840 s |>.trans' (by norm_num))
      (hG.up (hG.artin_galois_le_of_nat_deg_lem (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.log_le_lem_14 ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : SchemesCurvesNs318 P :=
    { c := c, artin_galois_lt_lem_414 := hc, W := W, weighted_homog_eq_fld := fun f => (h_step_hyp_24238 f).1, prop_fld_804 := hW,
      D := D, weighted_homog_fld_2 := fun E => (h_eq_hyp_6942 E).1, prop_fld_1628 := hD,
      r := r, ch := ch, weighted_homog_fld := h_step_hyp_61516, prop_fld_122 := hch, prop_fld_2286 := h_mem_hyp_4310, matrix_linear_mem_lem_1000 := h_step_hyp_18338,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, artin_galois_eq_lem_7100 := artin_galois_eq_lem_7100, eqn := eqn, Δ := Δ, abs_mem_lem_180 := h_mem_hyp_2504, weighted_homog_exists_fld := h_eq_hyp_5818, matrix_det_dvd_fld := h_step_hyp_22058,
      span := h_mem_hyp_2074, prop_fld_2314 := hcd, ideal_mem_fld := h_step_hyp_3916, etale := het,
      N₁ := N₁, val_fld_1736 := hN₁, matrix_linear_iff_of_submodule_lem_22 := h_integral_hyp_2, Nf := Nf, val_fld_132 := h_step_hyp_60142, fibre := h_step_hyp_26934 }
  have hd : d.Sized2 (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.log_le_lem_14 (i := 0) hs h_step_hyp_39358) (by norm_num)
    · have heq : (Sum.elim (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) (wittSubspaceDef_970 g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) (coreArithmeticDef_2682 M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact witt_subspace_prop_of_inj_lem_10 hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact witt_subspace_dvd_lem_12 dvd_rfl (h_step_hyp_25720.trans h_dvd_hyp_30) (h_step_hyp_54592.trans h_dvd_hyp_30) val_fld_2980
    · exact ⟨fun f => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_24238 f).2 h_step_hyp_6958, fun E => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_eq_hyp_6942 E).2 h_step_hyp_6958,
        fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_27886 k) (h_step_hyp_55584.trans (hL.le (i := 5) le_rfl (by norm_num))),
        mvpoly_poly_inj_le_lem_8 (le_trans (by omega) hsS) _⟩
    · refine ⟨IsWittSubspaceLtPred2 f (G' s), witt_subspace_prop_lem_82 (p := fun F => F ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.mvpolyPolyIdealDef e)
          ⟨Ideal.zero_mem _, mvpoly_poly_le_lem_90 _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, witt_subspace_prop_of_mvpoly_poly_lem_190 (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [ideal_eq_lem_342 f hBS]
        exact witt_subspace_mem_of_ideal_lem hBS (h_exists_hyp_278 F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := h_step_hyp_32014 y
        refine ⟨q, hq, witt_subspace_prop_of_mvpoly_poly_lem_18 hqb h_step_hyp_6958, ?_⟩
        rw [ideal_eq_lem_342 f hBS, h_step_hyp_24744, ideal_eq_lem_342 f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨core_arithmetic_prop_lem_2620, n, Δ', hn, hΔ, hb, diff_det_eq_of_matrix_lem_6, mvpoly_poly_submodule_exists_lem_6⟩ := h_step_hyp_63328 α
        exact ⟨fun i => witt_subspace_subset_lem f hBS (core_arithmetic_prop_lem_2620 i), n, Δ', hn, hΔ, hb, diff_det_eq_of_matrix_lem_6,
          witt_subspace_prop_lem_82 (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) mvpoly_poly_submodule_exists_lem_6⟩
  exact SchemesCurvesNs318.schemes_curves_prop_lem_1650 d hd h_step_hyp_58940

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
