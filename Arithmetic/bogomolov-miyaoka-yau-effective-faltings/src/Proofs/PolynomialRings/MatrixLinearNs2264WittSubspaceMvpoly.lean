module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.PolynomialRings.PolynomialRingsNs52SubfieldPolynomialRingsLe
public import Proofs.WittSubspace.WittSubspaceNs58PrimeAbsNe
public import Proofs.AbelianHeights.WittSubspaceNs58HeightFinrankLt70
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs1714ValPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open AbcStatement Module MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.CoreArithmeticNs144
open Arithmetic2.V.MatrixLinearNs1664.ArtinGaloisNs1686.PolynomialRingsNs52
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

private theorem artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : QuotOfSize g w x)
    (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, witt_subspace_prop_of_mvpoly_poly_lem_190 ha hg, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, h0, he⟩

private theorem polynomial_rings_iff_of_inj_lem {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : Exceptional e (fun i => f (t i)) ↔ Exceptional e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem matrix_linear_iff_of_inj_lem_10 {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    AlgOfSize g (fun i => f (y i)) (f x) ↔ AlgOfSize g y x := by
  unfold AlgOfSize
  rw [← polynomial_rings_iff_of_inj_lem f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem polynomial_rings_prop_lem_1850 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (h_mem_hyp_3272 : ∀ i, u i ∈ κ) (core_arithmetic_eq_lem_15176 : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, h_mem_hyp_3272 i⟩, rfl⟩) core_arithmetic_eq_lem_15176
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def polynomialRingsDef_160 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : CoreArithmeticNs62 K ℚ) : CoreArithmeticNs62 A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem polynomial_rings_eq_lem_1440 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : CoreArithmeticNs62 K ℚ) (x : A) :
    (polynomialRingsDef_160 A z).val x = z.val x := by
  classical
  unfold CoreArithmeticNs62.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (polynomialRingsDef_160 A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (polynomialRingsDef_160 A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem prime_abs_ne_lem_2 (IsDisjointAbsPrimeEventuallyPred : IsFinPlaceIdealNormIdealExistsPred2) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | padicNormAbsPrimeDef (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := IsDisjointAbsPrimeEventuallyPred
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have h_closed_hyp_32 : {q : Nat.Primes | padicNormAbsPrimeDef (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_closed_hyp_32]
  exact h.preimage e.symm.injective.injOn

private theorem polynomial_rings_le_lem_1326 {X : ComplexAnalyticNs64} {g g' : ℕ} (h : X.PolynomialRingsNs10 g) (hg : g ≤ g') : X.PolynomialRingsNs10 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => artin_galois_prop_lem_3028 (h.size.1 j) hg,
    fun l => artin_galois_prop_lem_3028 (h.size.2.1 l) hg, fun i => artin_galois_prop_lem_3028 (h.size.2.2 i) hg⟩

private theorem abelian_heights_prop_lem_492 {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : IsMvpolyPolyExistsPred246 e r t) (he : e ≤ e')
    (hr : r ≤ r') : IsMvpolyPolyExistsPred246 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem convex_measure_eq_of_zmod_lem_594 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((core_arithmetic_eq_lem_4820 G hG).2.2.2.1 i j b b hij le_rfl)

private theorem polynomial_rings_le_lem_634 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 i b x y hx hy).1

private theorem polynomial_rings_le_lem_982 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem polynomial_rings_le_lem_314 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((core_arithmetic_eq_lem_4820 G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem abelian_heights_prop_lem_410 {G G' : ℕ → ℕ} (h_step_hyp_44440 : IsWittSubspaceLePred140) (hV : Arithmetic2.V.MatrixLinearNs768.SchemesCurvesNs258 G) (hL : Lift G G')
    {X : ComplexAnalyticNs64} {g : ℕ} {J : ℝ} (hd : X.IsMatrixLinearPropPred40 G' g J) {k matrixDef_32 : ℕ} (hk : k ≤ 95) (hg : g ≤ matrixDef_32)
    (h_eq_hyp_9244 : matrixDef_32 ≤ G^[k] g) : X.SchemesCurvesNs180 matrixDef_32 (G matrixDef_32) J := by
  have hG := hL.1
  have h_step_hyp_30772 := core_arithmetic_eq_lem_4820 G hG
  have hd' : X.IsMatrixLinearPropPred40 G (G matrixDef_32) J := by
    refine h_step_hyp_44440 G G' X g (G matrixDef_32) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (h_step_hyp_30772.1 matrixDef_32).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 h_eq_hyp_9244
    · intro b _
      exact (h_step_hyp_30772.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, h_step_hyp_30148, hgen⟩ := (hV X (G matrixDef_32) J).1 hd'
  obtain ⟨hsize, h_log_le_hyp_74, -⟩ := hd
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_hyp_30148.1
  refine ⟨polynomial_rings_le_lem_1326 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, h_step_hyp_30148, hgen⟩
  · exact (h_log_le_hyp_74.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) matrix_eq_zero_lem_168)
  · exact (h_log_le_hyp_74.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) matrix_eq_zero_lem_168)

private theorem inj_eq_lem_220 (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem polynomial_rings_le_lem_1644 {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (h_lt_hyp_1466 : 0 ≤ J)
    (log_le_fld_16 : 3 * p * p * a ≤ M) (h_le_hyp_4058 : 3 * p * a ≤ g₂) (h_lt_hyp_1556 : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (h_lt_hyp_2154 : 0 < M) (h_matrix_hyp_10 : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left h_lt_hyp_1466 ((div_le_one h_lt_hyp_1556).2 h_le_hyp_4058)
  have matrix_linear_le_lem_2088 : a * S * p * 3 ≤ J := by
    have linear_recurrence_eq_lem_486 : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have linear_recurrence_eq_lem_500 : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ h_lt_hyp_1466) (by positivity)
    have linear_recurrence_eq_lem_320 : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this h_lt_hyp_2154
  rw [le_div_iff₀ hp]
  nlinarith

theorem polynomial_rings_eq_lem_5370 : IsMatrixLinearEqPred1132 := by
  intro h_step_hyp_44440 hDE h_le_hyp_866 h_eq_hyp_7050 G G' hL hS hV hC h_step_hyp_37434 h_eq_hyp_3202 X b g t D J τ h_le_hyp_13234 hind h_step_hyp_58028 hD hτ
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have h_step_hyp_30772 := core_arithmetic_eq_lem_4820 G hG
  obtain ⟨hsize, h_log_le_hyp_74, g', hg', h_step_hyp_30148, h_eq_hyp_3552⟩ := id h_le_hyp_13234
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_step_hyp_30148.1
  have h_ne_zero_hyp_290 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold abelianHeightsDef_608
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | polynomial_rings_eq_lem_496
  · have h0 : ∀ w, IsLogPrimeExistsPred2 X D (τ w) w = 0 := by
      intro w
      have h1 : abelianHeightsDef_608 D (τ w) = 1 := by
        unfold abelianHeightsDef_608
        exact Matrix.det_isEmpty
      cases w <;> simp [IsLogPrimeExistsPred2, h1, Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1714.tensor_liouville_eq_zero_lem_2, padicNormAbsPrimeDef]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have norm_le_lem_26 : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let PolynomialRingsNs1206 : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have h_mem_hyp_1262 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let schemesCurvesDef_414 : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have h_step_hyp_17542 : AlgebraicIndependent ℚ schemesCurvesDef_414 :=
    polynomial_rings_prop_lem_1850 X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => h_mem_hyp_1262 _) hind
  let CoreArithmeticNs3744 : ArtinGaloisNs758 := { K := X.K, τ := Fin X.m ⊕ Fin b, y := schemesCurvesDef_414, indep := h_step_hyp_17542 }
  have h_step_hyp_50122 : ∀ x : X.K, AlgOfSize g X.y x → PolynomialRingsNs1206.ConvexMeasureNs1988 g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x schemesCurvesDef_414) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact h_step_hyp_58028 i
  have h_le_hyp_15204 : ∀ k, AlgOfSize (G g) schemesCurvesDef_414 (X.c k) := by
    intro k
    apply hS.2.2.1 PolynomialRingsNs1206 g (Option (Fin X.m ⊕ Fin b)) _ (h_step_hyp_50122 _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have core_arithmetic_eq_lem_7230 := polynomial_rings_prop_lem_1850 X.κ hu (by rintro (_ | i) <;> exact h_mem_hyp_1262 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have h_poly_mem_hyp_8 := core_arithmetic_eq_lem_7230.comp _ (inj_eq_lem_220 X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at h_poly_mem_hyp_8
    have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      h_poly_mem_hyp_8.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 IsConvexMeasureExistsPred82) H he)
  have cardSumDef_10 : ∀ k, AlgOfSize (G g) schemesCurvesDef_414 (t k) := by
    intro k
    apply hS.2.2.1 PolynomialRingsNs1206 g (Option (Fin X.m ⊕ Fin b)) _ (h_step_hyp_50122 _ (h_step_hyp_58028 k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have h_eq_hyp_9062 : gen (Sum.elim X.c t) = artinGaloisDef_1028 X.κ t := by
    unfold gen artinGaloisDef_1028
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have h_step_hyp_1538 : ∀ x : X.K, x ∈ artinGaloisDef_1028 X.κ t → AlgOfSize g X.y x → AlgOfSize (G (G g)) schemesCurvesDef_414 x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 PolynomialRingsNs1206 g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, h_step_hyp_58028 k]⟩ hx (h_eq_hyp_9062 ▸ hxA)
    exact (hS.2.1 CoreArithmeticNs3744 (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [h_le_hyp_15204 k, cardSumDef_10 k]) hq
  let A := artinGaloisDef_1028 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, polynomial_rings_le_lem_882 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := polynomial_rings_eq_lem_4128 X.κ t
  have h_inj_hyp_40 : AlgebraicIndependent κ' t' := polynomial_rings_eq_lem_4918 X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (h_inj_hyp_40.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_step_hyp_23160, h_sum_hyp_218⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    h_le_hyp_866 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_step_hyp_23160, h_sum_hyp_218⟩ hD
  have diff_on_diff_exists_lem_8 : ∀ u : Fin b → A, ((abelianHeightsDef_608 D' u : A) : X.K) = abelianHeightsDef_608 D fun k => (u k : X.K) := by
    intro u
    unfold abelianHeightsDef_608
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have h_mem_hyp_3782 : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have mvpoly_poly_coeff_eq_lem_106 : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← mvpoly_poly_coeff_eq_lem_106, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (h_mem_hyp_1262 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [h_mem_hyp_3782]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : PolynomialRingsNs44 :=
    { K := A, κ := κ'
      val_fld_5326 := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_step_hyp_23160, dual := h_sum_hyp_218 }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have log_height_finrank_log_le_lem_8 : ∀ n (x : A), AlgOfSize n y' x ↔ AlgOfSize n schemesCurvesDef_414 (x : X.K) := by
    intro n x
    rw [← matrix_linear_iff_of_inj_lem_10 (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = schemesCurvesDef_414 := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have val_fld_5668 : g ≤ G g := (h_step_hyp_30772.1 g).le
  have h2g : g + g ≤ G^[2] g := convex_measure_eq_of_zmod_lem_594 hG (polynomial_rings_le_lem_634 hG (i := 0) le_rfl le_rfl) (by norm_num)
  have h_le_hyp_10002 : G g ≤ G^[2] g := convex_measure_eq_of_zmod_lem_594 hG (i := 1) le_rfl (by norm_num)
  have h_step_hyp_32676 : Sized2 (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert h_step_hyp_17542 using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (h_mem_hyp_3782 _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, h_eq_hyp_9062]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (log_height_finrank_log_le_lem_8 _ _).2 (artin_galois_prop_lem_3028 (h_le_hyp_15204 k) h_le_hyp_10002),
        fun l => (log_height_finrank_log_le_lem_8 _ _).2 (artin_galois_prop_lem_3028 (cardSumDef_10 l) h_le_hyp_10002), fun i => (log_height_finrank_log_le_lem_8 _ _).2 (artin_galois_prop_lem_3028 (cardSumDef_10 i) h_le_hyp_10002)⟩ }

  have hg3 : g ≤ G^[3] g := convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num)
  have h_le_hyp_7930 : g ≤ G^[4] g := convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num)
  have h_le_hyp_12564 : G g ≤ G^[3] g := convex_measure_eq_of_zmod_lem_594 hG (i := 1) le_rfl (by norm_num)
  have h_step_hyp_16948 : ∀ x : A, AlgOfSize (G^[3] g) schemesCurvesDef_414 (x : X.K) → AlgOfSize (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 CoreArithmeticNs3744 (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [artin_galois_prop_lem_3028 (h_le_hyp_15204 k) h_le_hyp_12564, artin_galois_prop_lem_3028 (cardSumDef_10 k) h_le_hyp_12564]⟩ hx
        (by rw [h_eq_hyp_9062]; exact x.2)
    exact (hS.2.1 PolynomialRingsNs1206 (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [artin_galois_prop_lem_3028 (hsize.size.1 k) h_le_hyp_7930, artin_galois_prop_lem_3028 (h_step_hyp_58028 k) h_le_hyp_7930]) hq
  let coreArithmeticDef_2398 := Set.range τ
  have h_finite_hyp_166 := hC PolynomialRingsNs1206 g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have h_supp_finite_hyp_4 : coreArithmeticDef_2398.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | AlgOfSize g PolynomialRingsNs1206.y f}) fun _ => h_finite_hyp_166.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype coreArithmeticDef_2398 := h_supp_finite_hyp_4.fintype
  have h_step_hyp_24332 : card coreArithmeticDef_2398 ≤ G^[2] g := by
    have : Finite {f | AlgOfSize g PolynomialRingsNs1206.y f} := h_finite_hyp_166.1.to_subtype
    have h1 : Nat.card coreArithmeticDef_2398 ≤ Nat.card (Fin b → {f | AlgOfSize g PolynomialRingsNs1206.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | AlgOfSize g PolynomialRingsNs1206.y f}) = {f | AlgOfSize g PolynomialRingsNs1206.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card coreArithmeticDef_2398 = card coreArithmeticDef_2398 := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card coreArithmeticDef_2398 ≤ {f | AlgOfSize g PolynomialRingsNs1206.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left h_finite_hyp_166.2 b
      _ ≤ G^[2] g := polynomial_rings_le_lem_314 hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : coreArithmeticDef_2398 → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have h_step_hyp_63358 : ∀ β i, AlgOfSize (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [log_height_finrank_log_le_lem_8]
    show AlgOfSize (G^[2] g) schemesCurvesDef_414 (β.1 i)
    rw [← hw]
    exact h_step_hyp_1538 _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have h_step_hyp_33108 : ∀ β, ((abelianHeightsDef_608 Y.D (ξ β) : A) : X.K) = abelianHeightsDef_608 D β.1 := fun β => diff_on_diff_exists_lem_8 (ξ β)
  have h_step_hyp_45566 : ∀ β, abelianHeightsDef_608 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := h_step_hyp_33108 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := h_eq_hyp_3202 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' h_step_hyp_32676 polynomial_rings_eq_lem_496 coreArithmeticDef_2398 ξ h_step_hyp_24332
    h_step_hyp_63358 h_step_hyp_45566
  let z' := polynomialRingsDef_160 A X.z
  have h_step_hyp_20122 : ∀ x : A, z'.val x = X.z.val x := polynomial_rings_eq_lem_1440 A X.z
  have hR1 : X.SchemesCurvesNs180 (G^[5] g) (G (G^[5] g)) J :=
    abelian_heights_prop_lem_410 h_step_hyp_44440 hV hL h_le_hyp_13234 (k := 5) (by norm_num) (convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_le_hyp_13582 : X.SchemesCurvesNs180 (G^[7] g) (G (G^[7] g)) J :=
    abelian_heights_prop_lem_410 h_step_hyp_44440 hV hL h_le_hyp_13234 (k := 7) (by norm_num) (convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have h_mem_hyp_3270 : ∀ f ∈ 𝒢, AlgOfSize (G^[5] g) X.y (f : X.K) := fun f hf => h_step_hyp_16948 f ((log_height_finrank_log_le_lem_8 _ _).1 (h𝒢.2 f hf))
  have h_le_hyp_11342 : ∀ x : ℚ, 0 ≤ ht x := fun x => ((finrank_lt_lem_104.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with h_step_hyp_52200
  have h_le_hyp_6180 : G (G^[7] g) ≤ G^[8] g' := h_step_hyp_30772.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := convex_measure_eq_of_zmod_lem_594 hG (i := 1) (h_step_hyp_30772.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := convex_measure_eq_of_zmod_lem_594 hG (i := 3) (le_trans (by norm_num) (h_step_hyp_30772.2.2.2.2.2.1 g')) (by norm_num)
  have val_fld_2980 : 3 * (g' + 1) ≤ G^[9] g' := polynomial_rings_le_lem_982 hG h3 h1
  have val_fld_5392 : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := polynomial_rings_le_lem_982 hG val_fld_2980 (convex_measure_eq_of_zmod_lem_594 hG h1 (by norm_num))
  have val_fld_1626 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    polynomial_rings_le_lem_982 hG val_fld_5392 (convex_measure_eq_of_zmod_lem_594 hG h_le_hyp_6180 (by norm_num))
  have val_fld_3162 : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    polynomial_rings_le_lem_634 hG val_fld_1626 (show G^[6] g ≤ G^[11] g' from h_step_hyp_30772.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have val_fld_2138 : g2 ≤ G^[13] g' := polynomial_rings_le_lem_634 hG val_fld_3162 (convex_measure_eq_of_zmod_lem_594 hG (le_trans (by omega) h1) (by norm_num))
  have h_le_hyp_3580 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 val_fld_2138).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((h_step_hyp_30772.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (convex_measure_eq_of_zmod_lem_594 hG val_fld_1626 (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have val_fld_650 : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from h_step_hyp_30772.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_step_hyp_59376 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from convex_measure_eq_of_zmod_lem_594 hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from convex_measure_eq_of_zmod_lem_594 hG (i := 1) (h_step_hyp_30772.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have h_lt_hyp_1556 : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel h_lt_hyp_1556.ne']
  have h_step_hyp_56412 : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have h_mem_hyp_260 : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (artin_galois_prop_lem_3028 (h_mem_hyp_3270 f hf) (h_step_hyp_30772.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 h_le_hyp_3580).trans h_step_hyp_30148.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [h_step_hyp_20122]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_3580) (h_le_hyp_11342 _)).trans (h_step_hyp_30148.2 j)
  have h_mem_hyp_3174 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [h_step_hyp_20122]
    exact ((hV X _ J).2 hR1 _ (h_mem_hyp_3270 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) h_step_hyp_59376 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) h_step_hyp_56412
    hr z' J h_mem_hyp_260 hdisc hconst h_mem_hyp_3174

  have h_step_hyp_58416 : ¬ IsMvpolyPolyExistsPred246 (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have h_sum_hyp_324 : IsMvpolyPolyExistsPred246 (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => h_step_hyp_20122 (t' i)
      rw [this] at hrel
      exact hrel
    have h_step_hyp_31246 := h_step_hyp_37434 X (G^[7] g) b t (1 / (g2 : ℝ) * J) J h_le_hyp_13582 hind
      (fun k => artin_galois_prop_lem_3028 (h_step_hyp_58028 k) (convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num))) h_sum_hyp_324
    apply h_eq_hyp_3552
    right
    refine abelian_heights_prop_lem_492 h_step_hyp_31246 val_fld_650 ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => h_le_hyp_11342 _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have log_le_fld_16 : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have h_le_hyp_4058 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [h_step_hyp_52200]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact h_step_hyp_30148.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have h_lt_hyp_2154 : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((h_step_hyp_30772.1 g').trans_le
        (((h_step_hyp_30772.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have h_matrix_hyp_10 : (G' g' : ℝ) ≤ J := h_step_hyp_30148.1
    exact polynomial_rings_le_lem_1644 ha hp1 h_lt_hyp_1466 log_le_fld_16 h_le_hyp_4058 h_lt_hyp_1556 hSM hγ h_lt_hyp_2154 h_matrix_hyp_10
  let artinGaloisDef_1574 : coreArithmeticDef_2398 → ℚ := fun β => z'.val (abelianHeightsDef_608 Y.D (ξ β))
  let u : coreArithmeticDef_2398 → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → coreArithmeticDef_2398 := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [h_step_hyp_20122]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (artin_galois_prop_lem_3028 ((hτ w).2 k).2
      (convex_measure_eq_of_zmod_lem_594 hG (i := 0) le_rfl (by norm_num)))).1 (h_ne_zero_hyp_290 w k)
  have h_ne_hyp_74 : ∀ w, artinGaloisDef_1574 (cidx w) = X.z.val (abelianHeightsDef_608 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [h_step_hyp_20122, h_step_hyp_33108]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => h_step_hyp_20122 _
  have h_abs_hyp_36 : ∀ w, IsLogPrimeExistsPred2 X D (τ w) w = Real.log (padicNormAbsPrimeDef w (artinGaloisDef_1574 (cidx w))) -
      w.elim 0 fun q => if ∃ k, padicNormAbsPrimeDef w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [IsLogPrimeExistsPred2, h_ne_hyp_74, hu]
  obtain ⟨a, b', hsum⟩ := witt_subspace_eq_lem_1612 h_eq_hyp_7050 coreArithmeticDef_2398 (Fin b) artinGaloisDef_1574 u hu0 cidx
  refine ⟨?_, ?_⟩
  · let PolynomialRingsNs1186 : coreArithmeticDef_2398 → Set Nat.Primes := fun β => {q | artinGaloisDef_1574 β ≠ 0 ∧ padicNormAbsPrimeDef (some q) (artinGaloisDef_1574 β) ≠ 1}
    have val_fld_1424 : ∀ β, (PolynomialRingsNs1186 β).Finite := by
      intro β
      by_cases h : artinGaloisDef_1574 β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (prime_abs_ne_lem_2 h_eq_hyp_7050 h).subset fun q hq => hq.2
    have hF : (⋃ β, (PolynomialRingsNs1186 β ∪ ⋃ k, {q : Nat.Primes | padicNormAbsPrimeDef (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (val_fld_1424 β).union (Set.finite_iUnion fun k => prime_abs_ne_lem_2 h_eq_hyp_7050 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, padicNormAbsPrimeDef (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [h_abs_hyp_36]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : artinGaloisDef_1574 (cidx (some q)) = 0
      · rw [h0]
        simp [padicNormAbsPrimeDef]
      · have h3 : padicNormAbsPrimeDef (some q) (artinGaloisDef_1574 (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr h_abs_hyp_36]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply h_step_hyp_58416
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, padicNormAbsPrimeDef w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
