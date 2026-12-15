module
public import Proofs.MatrixLinear.PolynomialRingsLinearNsLinearSumEq566

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.ArtinGaloisNs1996
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.PolynomialRingsLinearNs

section h_step_hyp_41240

theorem matrix_linear_iff_lem_590 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem matrix_linear_iff_lem_1084 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, matrix_linear_iff_lem_590]

theorem schemes_curves_eq_lem_3380 {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end h_step_hyp_41240

section ArtinGaloisNs1996
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (coreArithmeticDef_926 : γ → k)

abbrev MvpolyPolyStruct124 (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def IsMvpolyPolyExistsPred306 : Fin s → MvpolyPolyStruct124 k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem polynomial_rings_eq_lem_4298 (h_step_hyp_15350 : MatrixLinearNs2526.PolynomialRingsStruct130) (h_step_hyp_15928 : MatrixLinearNs2526.PolynomialRingsStruct226)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := schemes_curves_eq_lem_3380 (G : Set k) hG
  obtain ⟨t, h_le_hyp_7066, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset h_le_hyp_7066).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← matrix_linear_iff_lem_1084] at hx
  obtain ⟨part, core_arithmetic_le_lem_6836⟩ := h_step_hyp_15350 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using core_arithmetic_le_lem_6836.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := h_step_hyp_15928 k ⊥ K t (↑) ((matrix_linear_iff_lem_1084 _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem polynomial_rings_eq_of_poly_deriv_lem_2 {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : MatrixLinearNs598 γ' s' (σ' ⊕ Fin r')) (h_step_hyp_21262 : PolynomialRingsNs1412) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : mvpolyPolyDef_1352 c t ϑ 𝒯.W = 0) (hW' : mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : mvpolyPolyDef_1352 c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : mvpolyPolyDef_1352 c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.polynomialRingsDef_630 c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.artinGaloisDef_50 c t ϑ l) / 𝒯.artinGaloisDef_50 c t ϑ l := by
  unfold MatrixLinearNs598.polynomialRingsDef_630 MatrixLinearNs598.artinGaloisDef_50
  rw [← h_step_hyp_21262 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← h_step_hyp_21262 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem polynomial_rings_prop_lem_946 {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem polynomial_rings_prop_lem_332 (hLog : MatrixLinearNs2526.PolynomialRingsStruct376) (h_step_hyp_21262 : PolynomialRingsNs1412) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (core_arithmetic_nonempty_lem t ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)))
      (aeval (core_arithmetic_nonempty_lem t ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 (fun g => D (coreArithmeticDef_926 g)) I l) /
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)) := by
  classical
  have hP : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [mvpolyPolyDerivDef_64, map_mul, map_prod] at hP'
  have hW' : mvpolyPolyDef_1352 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_506]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : mvpolyPolyDef_1352 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ 𝒮.B ≠ 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_506]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', mvpolyPolyDef_1352 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [matrix_linear_eq_of_mvpoly_poly_lem_506]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have h_prod_ne_zero_hyp_6 : mvpolyPolyDef_1352 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ 𝒮.W = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_506]; exact hW
  have artin_galois_exists_of_submodule_matrix_lem : ∀ J, 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ J * aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ s =
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 J) := fun J => matrix_linear_eq_lem_11630 𝒮 coreArithmeticDef_926 t ϑ hP J
  have h_ne_zero_hyp_884 : 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← artin_galois_exists_of_submodule_matrix_lem I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (coreArithmeticDef_926 g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0 := by
    funext x; cases x <;> simp
  have diff_on_diff_exists_lem_8 : ∀ l', 𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0) l' *
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) = aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMvpolyDef_30 𝒮 coreArithmeticDef_926 (Sum.elim (fun g => D (coreArithmeticDef_926 g)) 0) l') := by
    intro l'; rw [← hz]; exact matrix_linear_eq_lem_5418 𝒮 coreArithmeticDef_926 t ϑ _ hP l'
  have hV : aeval (core_arithmetic_nonempty_lem t ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 (fun g => D (coreArithmeticDef_926 g)) I l) /
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) =
      (𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0) l *
          𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I -
        ∑ i, 𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0) (I i) *
          𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Function.update I i l)) / 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I := by
    have hnum : aeval (core_arithmetic_nonempty_lem t ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 (fun g => D (coreArithmeticDef_926 g)) I l) =
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ (s + 1) *
        (𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0) l *
          𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I -
        ∑ i, 𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) 0) (I i) *
          𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Function.update I i l)) := by
      simp only [IsMvpolyPolySumNeZeroPred6, map_sub, map_mul, map_sum, ← diff_on_diff_exists_lem_8, ← artin_galois_exists_of_submodule_matrix_lem]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) =
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926) ^ (s + 1) * 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I := by
      rw [map_mul, ← artin_galois_exists_of_submodule_matrix_lem]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)))
      (aeval (core_arithmetic_nonempty_lem t ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 (fun g => D (coreArithmeticDef_926 g)) I l) /
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)) :=
    fun h => hnot (polynomial_rings_prop_lem_946 κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have h_eq_hyp_1480 : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, h_step_hyp_18290, h_step_hyp_55614, h_mem_hyp_2402⟩ := hLog K κ' hfg _ h_eq_hyp_1480 _ hnot'
  have hpres : MatrixLinearNs2526.IsPolynomialRingsMemPred κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, h_step_hyp_38904⟩ := h_mem_hyp_2402 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ coreArithmeticDef_926) =
      algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.polynomialRingsDef_630 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (coreArithmeticDef_926 g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, polynomial_rings_eq_of_poly_deriv_lem_2 𝒮 h_step_hyp_21262 _ _ t ϑ h_prod_ne_zero_hyp_6 hW' hB l' (hA l')]
    exact h_step_hyp_38904 _
  apply h_step_hyp_55614
  rw [hV, sum_eq_lem_2296 𝒮 (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self h_ne_zero_hyp_884, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ (Function.update I i l) / 𝒮.mvpolyPolyMvpolyDef (algebraMap k K ∘ coreArithmeticDef_926) t ϑ I =
        aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 (Function.update I i l)) / aeval (core_arithmetic_nonempty_lem t ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) := by
      rw [← artin_galois_exists_of_submodule_matrix_lem, ← artin_galois_exists_of_submodule_matrix_lem, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact h_step_hyp_18290 _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev polynomialRingsDef_440 (ϑ : MvpolyPolyStruct124 k s) : IntermediateField k (MvpolyPolyStruct124 k s) :=
  IntermediateField.adjoin k (Set.range IsMvpolyPolyExistsPred306 ∪ {ϑ})

def polynomialRingsDef_594 (ϑ : MvpolyPolyStruct124 k s) : Fin s → polynomialRingsDef_440 ϑ :=
  fun i => ⟨IsMvpolyPolyExistsPred306 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def polynomialRingsDef_550 (ϑ : MvpolyPolyStruct124 k s) : polynomialRingsDef_440 ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem polynomial_rings_eq_lem_350 (ϑ : MvpolyPolyStruct124 k s) :
    (polynomialRingsDef_440 ϑ).val ∘ core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ) = core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_716 (ϑ : MvpolyPolyStruct124 k s) (p : MvPolynomial (Option (Fin s)) k) :
    (polynomialRingsDef_440 ϑ).val (aeval (core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ)) p) = aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← polynomial_rings_eq_lem_350 ϑ]
  rfl

abbrev polynomialRingsDef_26 (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem polynomial_rings_mem_lem_486 {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ polynomialRingsDef_26 (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem polynomial_rings_prop_lem_1082 (ϑ : MvpolyPolyStruct124 k s) :
    (⊤ : IntermediateField (polynomialRingsDef_26 (k := k) (polynomialRingsDef_440 ϑ)) (polynomialRingsDef_440 ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (polynomialRingsDef_594 ϑ)) ∪ {polynomialRingsDef_550 ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : polynomialRingsDef_440 ϑ) ∈
    IntermediateField.adjoin (polynomialRingsDef_26 (k := k) (polynomialRingsDef_440 ϑ))
      (↑((Finset.univ.image (polynomialRingsDef_594 ϑ)) ∪ {polynomialRingsDef_550 ϑ}) : Set (polynomialRingsDef_440 ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [polynomialRingsDef_594])
    · exact IntermediateField.subset_adjoin _ _ (by simp [polynomialRingsDef_550])
  · intro a
    have hmem : (algebraMap k (polynomialRingsDef_440 ϑ) a) ∈ polynomialRingsDef_26 (k := k) (polynomialRingsDef_440 ϑ) :=
      (polynomial_rings_mem_lem_486 _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : polynomialRingsDef_26 (k := k) (polynomialRingsDef_440 ϑ))
  · intro y z hy hz polynomial_rings_eq_of_mvpoly_poly_lem_1356 core_arithmetic_eq_zero_lem_70
    exact IntermediateField.add_mem _ polynomial_rings_eq_of_mvpoly_poly_lem_1356 core_arithmetic_eq_zero_lem_70
  · intro y hy polynomial_rings_eq_of_mvpoly_poly_lem_1356
    exact IntermediateField.inv_mem _ polynomial_rings_eq_of_mvpoly_poly_lem_1356
  · intro y z hy hz polynomial_rings_eq_of_mvpoly_poly_lem_1356 core_arithmetic_eq_zero_lem_70
    exact IntermediateField.mul_mem _ polynomial_rings_eq_of_mvpoly_poly_lem_1356 core_arithmetic_eq_zero_lem_70

omit [CharZero k] in
theorem polynomial_rings_prop_lem_1544 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem polynomial_rings_eq_lem_3794 (hLog : MatrixLinearNs2526.PolynomialRingsStruct376) (h_step_hyp_15350 : MatrixLinearNs2526.PolynomialRingsStruct130)
    (h_step_hyp_15928 : MatrixLinearNs2526.PolynomialRingsStruct226) (h_step_hyp_21262 : PolynomialRingsNs1412) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : MvpolyPolyStruct124 k s) (hW : aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (subst coreArithmeticDef_926 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)))
      (aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (IsMvpolyPolySumNeZeroPred6 𝒮 coreArithmeticDef_926 (fun g => D (coreArithmeticDef_926 g)) I l) /
        aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)) := by
  obtain ⟨δ, hδ⟩ := polynomial_rings_eq_lem_4298 h_step_hyp_15350 h_step_hyp_15928 hfg D (polynomialRingsDef_440 ϑ)
  have hW' : aeval (core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ)) (subst coreArithmeticDef_926 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_716 ϑ _).trans hW
  have hd' : aeval (core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ)) (mvpolyPolyDerivDef_64 𝒮 coreArithmeticDef_926 * mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) ≠ 0 := by
    intro h
    apply hd
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_716, h]
    rfl
  have key := polynomial_rings_prop_lem_332 𝒮 coreArithmeticDef_926 hLog h_step_hyp_21262 (polynomialRingsDef_26 (k := k) (polynomialRingsDef_440 ϑ)) polynomial_rings_mem_lem_486
    (polynomial_rings_prop_lem_1082 ϑ) D δ hδ (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ) hW' I hd' l
  have mvpoly_poly_coeff_eq_lem_106 := polynomial_rings_prop_lem_1544 (polynomialRingsDef_440 ϑ).val _ key
  have h_closed_hyp_32 : (polynomialRingsDef_440 ϑ).val '' (Set.range fun I' =>
      aeval (core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ)) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') /
        aeval (core_arithmetic_nonempty_lem (polynomialRingsDef_594 ϑ) (polynomialRingsDef_550 ϑ)) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I)) =
      Set.range fun I' => aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I') / aeval (core_arithmetic_nonempty_lem IsMvpolyPolyExistsPred306 ϑ) (mvpolyPolyMatrixDef_142 𝒮 coreArithmeticDef_926 I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, polynomial_rings_eq_of_mvpoly_poly_lem_716, polynomial_rings_eq_of_mvpoly_poly_lem_716]
  rw [h_closed_hyp_32, map_div₀, polynomial_rings_eq_of_mvpoly_poly_lem_716, polynomial_rings_eq_of_mvpoly_poly_lem_716] at mvpoly_poly_coeff_eq_lem_106
  exact mvpoly_poly_coeff_eq_lem_106
end ArtinGaloisNs1996
end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.ArtinGaloisRelationNs.ArtinGaloisNs1996
