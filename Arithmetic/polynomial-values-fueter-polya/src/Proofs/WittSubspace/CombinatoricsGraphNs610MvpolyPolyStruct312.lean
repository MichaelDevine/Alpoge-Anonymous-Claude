module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open NumberField Height Real Module MvPolynomial IsDedekindDomain Arithmetic2.AbelianHeightsRootsNs Arithmetic2.AbelianHeightsNs152 Arithmetic2.V.EffectiveForm
  Corollaries.CoreArithmeticNs1128 Corollaries.CoreArithmeticNs462

namespace WittSubspaceNs98

abbrev MvpolyPolyStruct312 (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def polynomial_rings_exists_of_prime_lem (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (MvpolyPolyStruct312 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def mvpoly_poly_tot_deg_exists_lem (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : MvpolyPolyStruct312 k n → L :=
  Sum.elim (fun p => InjMvpolyPolyStruct ρ p.1 - InjMvpolyPolyStruct ρ p.2) (Sum.elim (fun a => x₀ - InjMvpolyPolyStruct ρ a) z)

def core_arithmetic_nonempty_lem (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - InjMvpolyPolyStruct ρ a)

def tangent_2 (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem matrix_det_mem_lem_16 (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    matrixDetDef_4 y (tangent_2 L k) I = (y (I ()))⁻¹ := by
  rw [matrixDetDef_4, Matrix.det_unique]
  simp [tangent_2]

theorem witt_subspace_eq_lem_742 {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : Bounded2 g (polynomial_rings_exists_of_prime_lem k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (MvpolyPolyStruct312 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (MvpolyPolyStruct312 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold polynomial_rings_exists_of_prime_lem
    omega
  · have hs : (polynomial_rings_exists_of_prime_lem k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((polynomial_rings_exists_of_prime_lem k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [polynomial_rings_exists_of_prime_lem, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (polynomial_rings_exists_of_prime_lem k n a).support, ((polynomial_rings_exists_of_prime_lem k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((polynomial_rings_exists_of_prime_lem k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem abelian_heights_eq_zero_lem (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    IsMatrixLinearEqZeroPred40 (polynomial_rings_exists_of_prime_lem k n) (mvpoly_poly_tot_deg_exists_lem ρ z x₀) (core_arithmetic_nonempty_lem ρ x₀ x) (tangent_2 L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [polynomial_rings_exists_of_prime_lem, mvpoly_poly_tot_deg_exists_lem, core_arithmetic_nonempty_lem]
  · have : (Matrix.of fun i j => aeval (Sum.elim (mvpoly_poly_tot_deg_exists_lem ρ z x₀) (core_arithmetic_nonempty_lem ρ x₀ x))
        (pderiv (.inr (.inr j)) (polynomial_rings_exists_of_prime_lem k n i))) = 1 := by
      ext i j
      simp [polynomial_rings_exists_of_prime_lem, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [tangent_2]
  · simp [tangent_2, polynomial_rings_exists_of_prime_lem, pderiv_X, Pi.single_apply]


theorem poly_card_le_of_mvpoly_lem (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem witt_subspace_eq_of_card_lem (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    ConvexMeasureNs58 N ((fun x => (core_arithmetic_nonempty_lem ρ x₀ x, tangent_2 L k)) '' (X : Set L)) := by
  classical
  intro H hH IsPolyCoeffNatDegLePred6
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  set P := uniqueAlgEquiv L Unit H with h_step_hyp_50862
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := core_arithmetic_eq_lem_7230 _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [core_arithmetic_nonempty_lem] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (witt_subspace_prop_of_mvpoly_poly_lem_138 x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := poly_card_le_of_mvpoly_lem H
  omega

theorem log_height_le_lem_68 {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (InjMvpolyPolyStruct ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [InjMvpolyPolyStruct] using matrix_eq_zero_lem_168
  · simpa [InjMvpolyPolyStruct] using hρ j

theorem log_height_le_of_finrank_lem_14 [NumberField L] {J : ℝ} (IsPolyCoeffNatDegLePred6 : finrank ℚ L ≤ n) (matrix_eq_zero_lem_168 : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (core_arithmetic_eq_lem_15176 : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast IsPolyCoeffNatDegLePred6) (diff_on_diff_exists_lem_8.trans matrix_eq_zero_lem_168) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem fin_place_ideal_val_iff_lem [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ valPrimeSpectrumDef_6 (FinitePlace.maximalIdeal w) y = 0 := by
  have zmodDef_48 : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [valPrimeSpectrumDef_6, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [valPrimeSpectrumDef_6] using h
    rw [← WithZero.exp_log zmodDef_48, h', WithZero.exp_zero]

theorem sum_le_of_prime_spectrum_fin_place_lem [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then Arithmetic2.V.WittSubspaceNs1084.logNorm w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ sumPrimeSpectrumDef_2 S + E := by
  have hG : ∀ w, (if c w then Arithmetic2.V.WittSubspaceNs1084.logNorm w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases h_step_hyp_22396 : c w
    · exact (hc w h_step_hyp_22396).1
    · simp [h_step_hyp_22396] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then Arithmetic2.V.WittSubspaceNs1084.logNorm w else 0) ≤
      S.indicator logNorm (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases h_step_hyp_22396 : c w
    · simp only [h_step_hyp_22396, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w h_step_hyp_22396).2]
      rfl
    · simp only [h_step_hyp_22396, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then Arithmetic2.V.WittSubspaceNs1084.logNorm w else 0) ≤ sumPrimeSpectrumDef_2 S := by
    calc _ ≤ ∑ᶠ w, S.indicator logNorm (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator logNorm v := finsum_comp_equiv _
      _ = sumPrimeSpectrumDef_2 S := (finsum_mem_def _ _).symm
  linarith

end WittSubspaceNs98

open WittSubspaceNs98 in
theorem card_le_lem_548 (wittSubspaceDef_676 : InfPlaceFinPlaceLogHeightStruct2) (G : ℕ → ℕ) (fibre : IsWittSubspaceLePred134 G) : WittSubspaceNs98 G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X matrix_linear_eq_lem_14132 hL hg matrix_eq_zero_lem_168 hθ h_le_hyp_10488 hρ h_step_hyp_11380 h_step_hyp_22656 h_step_hyp_48532 hx₀ hX hcard
  classical
  have h_card_eq_hyp_66 : Fintype.card (MvpolyPolyStruct312 k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (MvpolyPolyStruct312 k n) Unit (Fin (k + 2)) (polynomial_rings_exists_of_prime_lem k n) h_card_eq_hyp_66
    (fun a => witt_subspace_eq_lem_742 (by nlinarith) a) L (hL.1.trans (by nlinarith)) (mvpoly_poly_tot_deg_exists_lem ρ z x₀)
    ((fun x => (core_arithmetic_nonempty_lem ρ x₀ x, tangent_2 L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact abelian_heights_eq_zero_lem ρ z x₀ x)
    (witt_subspace_eq_of_card_lem ρ x₀ X _ hcard)
  obtain ⟨x, h_step_hyp_58126, rfl⟩ := hpT
  refine ⟨x, h_step_hyp_58126, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x h_step_hyp_58126
  have coeff_ne_zero_of_val_lem : ∀ a, x - InjMvpolyPolyStruct ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have h_nonempty_hyp_30 : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨galoisPrimeDef_2, bL, hH⟩ := wittSubspaceDef_676 L (k + 1) (fun a => (x - InjMvpolyPolyStruct ρ a)⁻¹) (fun a => inv_ne_zero (coeff_ne_zero_of_val_lem a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (galoisPrimeDef_2 w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, matrixDetDef_4 (core_arithmetic_nonempty_lem ρ x₀ x) (tangent_2 L k) (a' w) ≠ 0 := by
    intro w
    rw [matrix_det_mem_lem_16]
    simp only [a']
    split_ifs <;> simp [core_arithmetic_nonempty_lem, h_nonempty_hyp_30, coeff_ne_zero_of_val_lem]
  have hb' : ∀ w, matrixDetDef_4 (core_arithmetic_nonempty_lem ρ x₀ x) (tangent_2 L k) (b' w) ≠ 0 := by
    intro w
    rw [matrix_det_mem_lem_16]
    simp [b', core_arithmetic_nonempty_lem, coeff_ne_zero_of_val_lem]
  have key := hp a' b' ha' hb'
  simp only [matrix_det_mem_lem_16, b', core_arithmetic_nonempty_lem, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - InjMvpolyPolyStruct ρ (galoisPrimeDef_2 w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - InjMvpolyPolyStruct ρ a) (a' w ()))⁻¹) := by
    have h_abs_hyp_36 : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - InjMvpolyPolyStruct ρ (galoisPrimeDef_2 w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - InjMvpolyPolyStruct ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr h_nonempty_hyp_30
        have hB : 0 < w (x - InjMvpolyPolyStruct ρ (galoisPrimeDef_2 w)) := w.pos_iff.mpr (coeff_ne_zero_of_val_lem _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - InjMvpolyPolyStruct ρ (galoisPrimeDef_2 w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le h_le_hyp_10488
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h_abs_hyp_36 w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - InjMvpolyPolyStruct ρ a) with h_step_hyp_7584
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (coeff_ne_zero_of_val_lem a)
  have h_mem_hyp_3358 : ∀ w (a : Fin (k + 2)), w (x - InjMvpolyPolyStruct ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := sum_le_of_prime_spectrum_fin_place_lem key (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀ ∪ IsPrimeSpectrumAbsExistsPred z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine h_mem_hyp_3358 w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨h_step_hyp_40776, -, hs⟩
    refine ⟨h_mem_hyp_3358 w _ hs, ⟨bL w, fun h0 => hs ((fin_place_ideal_val_iff_lem w (coeff_ne_zero_of_val_lem _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, h_step_hyp_30152⟩
      have hnz : InjMvpolyPolyStruct ρ a - InjMvpolyPolyStruct ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact h_step_hyp_30152 ((fin_place_ideal_val_iff_lem w hnz).mp (h_step_hyp_40776 (.inl (a, b)) hnz))
    · rintro ⟨a, h_step_hyp_30152⟩
      have hnz : x₀ - InjMvpolyPolyStruct ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact h_step_hyp_30152 ((fin_place_ideal_val_iff_lem w hnz).mp (h_step_hyp_40776 (.inr (.inl a)) hnz))
    · rintro ⟨j, h_step_hyp_30152⟩
      by_cases hz : z j = 0
      · exact h_step_hyp_30152 (by simp [hz, valPrimeSpectrumDef_6])
      · exact h_step_hyp_30152 ((fin_place_ideal_val_iff_lem w hz).mp (h_step_hyp_40776 (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, h_step_hyp_30152⟩, -⟩
    exact h_mem_hyp_3358 w a fun h1 => h_step_hyp_30152 ((fin_place_ideal_val_iff_lem w (coeff_ne_zero_of_val_lem a)).mp h1)
  have hr := log_height_le_lem_68 (by linarith) h_step_hyp_11380
  have hcf : ∀ j, logHeight₁ (mvpoly_poly_tot_deg_exists_lem ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact log_height_le_of_finrank_lem_14 hL.1 matrix_eq_zero_lem_168 (hr a) (hr b)
    · exact log_height_le_of_finrank_lem_14 hL.1 matrix_eq_zero_lem_168 h_step_hyp_48532 (hr a)
    · have := h_step_hyp_22656 j
      simp only [mvpoly_poly_tot_deg_exists_lem, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - InjMvpolyPolyStruct ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact log_height_le_of_finrank_lem_14 hL.1 matrix_eq_zero_lem_168 hxh h_step_hyp_48532
    · exact log_height_le_of_finrank_lem_14 hL.1 matrix_eq_zero_lem_168 hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have det_eq_lem_132 := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 det_eq_lem_132
  push_cast at hs1 det_eq_lem_132
  have h_le_hyp_9938 : (k : ℝ) ≤ n := by exact_mod_cast matrix_linear_eq_lem_14132
  have h_step_hyp_51620 : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have h_mem_hyp_1250 : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (mvpoly_poly_tot_deg_exists_lem ρ z x₀ j) with hS1
  set CoreArithmeticNs2740 := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - InjMvpolyPolyStruct ρ a) l) with hS2
  have hsum : S1 + CoreArithmeticNs2740 ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_51620 h_mem_hyp_1250
    nlinarith
  have hA : S1 + CoreArithmeticNs2740 + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + CoreArithmeticNs2740) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + CoreArithmeticNs2740) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + CoreArithmeticNs2740 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + CoreArithmeticNs2740 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : logHeightDef_10 ρ x = logHeight fun a => (x - InjMvpolyPolyStruct ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end Corollaries.CombinatoricsGraphNs610
