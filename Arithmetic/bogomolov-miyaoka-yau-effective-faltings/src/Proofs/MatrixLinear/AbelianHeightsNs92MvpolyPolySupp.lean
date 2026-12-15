module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.ArtinGaloisNs60InfPlaceFin
public import Proofs.PolynomialRings.PolynomialRingsNs496SchemesCurvesEq
public import Proofs.MatrixLinear.MatrixLinearNs2526FieldMatrixLinearIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AbelianHeightsNs92
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 AbcStatement NumberField Height MvPolynomial Module Filter

private theorem mvpoly_poly_supp_eventually_lem_6 {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, Bounded2 g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem mvpoly_poly_abs_eq_lem_76 (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have h_step_hyp_18768 : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' h_lt_hyp_1960 h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := h_step_hyp_18768 H' h_lt_hyp_1960 a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem convex_measure_eq_lem_2444 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 r hr
  obtain ⟨b, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem artin_galois_eq_zero_lem_914 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem mvpoly_poly_sum_exists_lem_16 {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra coeff_ne_zero_of_val_lem
  have IsConvexMeasureExistsPred82 : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => coeff_ne_zero_of_val_lem ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (IsConvexMeasureExistsPred82.extendScalars ℚ)).2 hy

private theorem polynomial_rings_prop_lem_1966 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem polynomial_rings_prop_lem_1366 (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := polynomial_rings_prop_lem_1966 P.adjoin_x
  obtain ⟨t, primeSpectrumIdealPrimeDef, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset primeSpectrumIdealPrimeDef).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have h_eq_hyp_2418 : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact PolynomialRingsNs496.polynomial_rings_not_lem_6 P.deriv_sum_eq_of_coeff_lem _ (hT.1.comp emb h_eq_hyp_2418)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact artin_galois_eq_zero_lem_914 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.deriv_sum_eq_of_coeff_lem
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.deriv_sum_eq_of_coeff_lem, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => primeSpectrumIdealPrimeDef u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have h_step_hyp_16180 : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [h_step_hyp_16180]
    exact hT.1.comp e e.injective
  · rw [h_step_hyp_16180, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

private theorem matrix_linear_eq_lem_10608 (h_sum_hyp_218 : AbelianHeightsStruct214) (schemes_curves_eq_lem_3492 : MatrixLinearNs2526.PolynomialRingsStruct226) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (MatrixLinearNs2526.MatrixLinearFieldNs2.matrix_linear_iff_lem_1084 t).2 ht
  obtain ⟨D, -, hD⟩ := h_sum_hyp_218 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine schemes_curves_eq_lem_3492 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem matrix_linear_eq_lem_3964 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.matrixDetDef_90 u = { P with deriv_sum_eq_of_coeff_lem := b }.matrixDetDef_90 u * (b.toMatrix P.deriv_sum_eq_of_coeff_lem).det := by
  rw [Pair.matrixDetDef_90, Pair.matrixDetDef_90, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.deriv_sum_eq_of_coeff_lem j]
  rw [MatrixLinearNs2526.MatrixLinearFieldNs2.sum_mem_lem_590, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma mvpoly_poly_mem_lem_304 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_hyp_23128 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_hyp_23128 P : K) = aeval w P := comp_aeval_apply h_step_hyp_23128 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_hyp_23128 P) = aeval (fun l ↦ z.φ (h_step_hyp_23128 l)) P :=
    comp_aeval_apply h_step_hyp_23128 z.φ.toIntAlgHom P
  have core_arithmetic_eq_lem_15176 : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [CoreArithmeticNs62.val]
  refine ⟨h1 ▸ (aeval h_step_hyp_23128 P).2, ?_⟩
  rw [← h1, core_arithmetic_eq_lem_15176, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (core_arithmetic_eq_lem_15176 (h_step_hyp_23128 l)).symm)

private lemma artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [CoreArithmeticNs62.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  simp only [CoreArithmeticNs62.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma polynomial_rings_ne_zero_lem_4 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← tensor_liouville_eq_zero_lem_2 z, ← mul_inv_cancel₀ h0, artin_galois_mem_lem_24 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem matrix_linear_prop_lem_1176 (h_sum_hyp_218 : AbelianHeightsStruct214) (schemes_curves_eq_lem_3492 : MatrixLinearNs2526.PolynomialRingsStruct226) {G : ℕ → ℕ}
    (hF : AbelianHeightsPointNs4 G) : AbelianHeightsNs92 := by
  classical
  intro d P B _ u hu matrix_eq_zero_lem_168 ε hε
  obtain ⟨T, hind, halg⟩ := polynomial_rings_prop_lem_1366 P
  obtain ⟨b, hb⟩ := matrix_linear_eq_lem_10608 h_sum_hyp_218 schemes_curves_eq_lem_3492 (hind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨halg⟩)
  let P' : Pair := { P with deriv_sum_eq_of_coeff_lem := b }
  set c := (b.toMatrix P.deriv_sum_eq_of_coeff_lem).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.deriv_sum_eq_of_coeff_lem).ne_zero
  have h_mem_hyp_1720 : ∀ β, P.matrixDetDef_90 (u β) = P'.matrixDetDef_90 (u β) * c :=
    fun β => matrix_linear_eq_lem_3964 P b (u β)
  have hJ' : ∀ β, P'.matrixDetDef_90 (u β) ≠ 0 := fun β h => matrix_eq_zero_lem_168 β (by rw [h_mem_hyp_1720 β, h, zero_mul])
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, QuotOfSize g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := convex_measure_eq_lem_2444 P.adjoin_x w
    exact ((mvpoly_poly_supp_eventually_lem_6 a).and (mvpoly_poly_supp_eventually_lem_6 a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, AlgOfSize g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, h_ne_zero_hyp_280, hH⟩ := mvpoly_poly_sum_exists_lem_16 (halg (P.x l))
    exact (mvpoly_poly_supp_eventually_lem_6 H).mono fun g h => ⟨H, h_ne_zero_hyp_280, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨hM, h_step_hyp_23074, h_tot_deg_le_hyp_60⟩, hB, hu', h_lt_hyp_1080⟩ : ∃ g, (P.M + P.r ≤ g ∧
      (∀ l, AlgOfSize g (P.x ∘ T) (P.x l)) ∧ ∀ j, Bounded2 g (P.g j)) ∧ Fintype.card B ≤ g ∧
      (∀ β i, QuotOfSize g P.x (u β i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    (((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => mvpoly_poly_supp_eventually_lem_6 (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun β => eventually_all.2 fun i => hquot _).and hε'))).exists
  obtain ⟨h_step_hyp_54960, -, h_step_hyp_1746⟩ := hF g P' T B u ⟨hM, hind, h_step_hyp_23074, h_tot_deg_le_hyp_60⟩ (fun i j => hb i j) hB hu' hJ'
  have hS := mvpoly_poly_abs_eq_lem_76 (Fin P.n) (G g)
  let gen : Set P.K := Set.range P.x ∪ {c, c⁻¹} ∪ Set.range (fun β => P'.matrixDetDef_90 (u β)) ∪
    Set.range (fun β => (P.matrixDetDef_90 (u β))⁻¹) ∪ Set.range (fun p : B × Fin P.n => u p.1 p.2) ∪
    Set.range (fun p : B × Fin P.n => (u p.1 p.2)⁻¹) ∪
    ((fun H => (aeval (P.x ∘ T) H)⁻¹) '' {H | Bounded2 (G g) H})
  have hgen : gen.Finite :=
    (((((((Set.finite_range _).union (Set.toFinite _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (hS.image _))
  refine ⟨h_step_hyp_54960 ∪ hgen.toFinset, fun d' hd' => ⟨G (g + d) + d, fun F _ _ h_eq_hyp_4166 z hz _ a b' => ?_⟩⟩
  obtain rfl : d' = d := hd'
  have hmem : ∀ y ∈ gen, y ∈ z.A := fun y hy => hz y (Finset.mem_union_right _ (hgen.mem_toFinset.2 hy))
  have hx : ∀ l, P.x l ∈ z.A := fun l => hmem _ (by simp [gen])
  have h_step_hyp_61688 : c ∈ z.A := hmem _ (by simp [gen])
  have h_step_hyp_11444 : c⁻¹ ∈ z.A := hmem _ (by simp [gen])
  have h_step_hyp_60158 : ∀ β, P'.matrixDetDef_90 (u β) ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩)))))
  have h_mem_hyp_3576 : ∀ β, P.matrixDetDef_90 (u β) ∈ z.A := fun β => h_mem_hyp_1720 β ▸ mul_mem (h_step_hyp_60158 β) h_step_hyp_61688
  have h_step_hyp_30664 : ∀ β, (P.matrixDetDef_90 (u β))⁻¹ ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))
  have h_abs_le_hyp_170 : ∀ β i, u β i ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)))
  have h_step_hyp_29152 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inr ⟨(β, i), rfl⟩))
  rcases h_step_hyp_1746 F z fun f hf => hz f (Finset.mem_union_left _ hf) with ⟨H, h_ne_zero_hyp_280, h_eq_hyp_7700, hH⟩ | hineq
  · exfalso
    obtain ⟨h_log_height_hyp_28, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_mem_lem_304 z (P.x ∘ T) (fun i => hx (T i)) H
    have coeff_ne_zero_of_val_lem : aeval (P.x ∘ T) H ≠ 0 := fun h =>
      h_ne_zero_hyp_280 ((hind.restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h)
    exact polynomial_rings_ne_zero_lem_4 z h_log_height_hyp_28 (hmem _ (Or.inr ⟨H, h_eq_hyp_7700, rfl⟩)) coeff_ne_zero_of_val_lem (core_arithmetic_eq_lem_15176.trans hH)
  set γ := z.val c
  have hγ : γ ≠ 0 := polynomial_rings_ne_zero_lem_4 z h_step_hyp_61688 h_step_hyp_11444 hc0
  have hj : ∀ β, γ⁻¹ * z.val (P.matrixDetDef_90 (u β)) = z.val (P'.matrixDetDef_90 (u β)) := fun β => by
    rw [h_mem_hyp_1720 β, artin_galois_mem_lem_24 z (h_step_hyp_60158 β) h_step_hyp_61688, mul_comm, mul_assoc, mul_inv_cancel₀ hγ, mul_one]
  obtain ⟨a', b'', hle⟩ := Arithmetic2.V.ArtinGaloisNs60.witt_subspace_le_lem_1142 F B B (Fin P.n) (Fin P.n) Empty
    (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i))
    (fun β => z.val (P'.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) Empty.elim γ⁻¹ 1 (inv_ne_zero hγ)
    (fun β => polynomial_rings_ne_zero_lem_4 z (h_mem_hyp_3576 β) (h_step_hyp_30664 β) (matrix_eq_zero_lem_168 β)) (fun β i => polynomial_rings_ne_zero_lem_4 z (h_abs_le_hyp_170 β i) (h_step_hyp_29152 β i) (hu β i))
    (fun w μ hμ _ β => ⟨β, fun i' => ⟨i', rfl⟩, by
      rw [hj β, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (w.nonneg _) hμ, fun _ => by
      rw [hj β]
      exact le_mul_of_one_le_left (w.nonneg _) hμ⟩) a b'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_one, mul_one] at hle
  have h_log_height_hyp_76 := hineq a' b''
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this)
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := logHeight_nonneg _
  have h_log_height_le_hyp : 1 / (g + 1 : ℝ) * logHeight (fun i => z.val (P.x i)) ≤ ε * logHeight fun i => z.val (P.x i) :=
    mul_le_mul_of_nonneg_right h_lt_hyp_1080 hH
  subst h_eq_hyp_4166
  show _ ≤ _ + (_ + _) * _
  nlinarith [hle, h_log_height_hyp_76, h_log_height_le_hyp, hL, (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]

end Corollaries.LogCotangent.AbelianHeightsNs92
