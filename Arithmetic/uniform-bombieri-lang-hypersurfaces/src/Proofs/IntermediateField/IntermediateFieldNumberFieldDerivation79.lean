import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero3

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial Module

def SizedDataExistInternal : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVarietyInternal k) (n : ℕ), IsGeneralTypeInternal k V.auxDef_212 n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.auxDef_212) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := aux_sym_2772 V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, aux_sym_7037.aux_sym_9536 g t (w o)) ∧
        (∀ i, aux_sym_7037.AuxNs6360 g w (f i)) ∧ BigDivisorialInternal k m t f

private theorem of_mvpoly_lem_82 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_7037.aux_sym_388 g P) : aux_sym_7037.aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_10441 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : aux_sym_7037.aux_sym_9536 g y x) : aux_sym_7037.aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, of_mvpoly_lem_82 h hB, he⟩

private theorem aux_lem_22067 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : aux_sym_7037.AuxNs6360 g w x) : aux_sym_7037.AuxNs6360 g' w x := by
  obtain ⟨a, c, ha, hc, aux_sym_8036, he⟩ := hx
  exact ⟨a, c, of_mvpoly_lem_82 h ha, of_mvpoly_lem_82 h hc, aux_sym_8036, he⟩

private theorem aux_lem_13398 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, aux_sym_7037.aux_sym_388 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem aux_ne_zero_lem_87 {k : Type} [Field k] (V : ProjVarietyInternal k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.aux_sym_271 j ≠ 0 := by
  rw [ProjVarietyInternal.aux_sym_271, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem intermediate_field_eq_lem_8 {k : Type} [Field k] (V : ProjVarietyInternal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => aux_sym_2772 V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => aux_sym_2772 V θ hb (some i))
  have hS : V.auxDef_212 ≤ L.map V.auxDef_212.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.aux_sym_271 i / V.aux_sym_271 j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : aux_sym_2772 V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : aux_sym_2772 V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨aux_sym_2772 V θ hb (some i) / aux_sym_2772 V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have aux_sym_989 := aux_ne_zero_lem_87 V hb
    have hj0 := aux_ne_zero_lem_87 V hj
    simp only [map_div₀]
    change (V.aux_sym_271 i / V.aux_sym_271 b) / (V.aux_sym_271 j / V.aux_sym_271 b) = V.aux_sym_271 i / V.aux_sym_271 j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem aux_exists_lem_552 {k : Type} [Field k] (V : ProjVarietyInternal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : HasTrdeg2 k V.auxDef_212 n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => aux_sym_2772 V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.auxDef_212 := fun i => aux_sym_2772 V θ hb (some i)
  have hadj := intermediate_field_eq_lem_8 V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.auxDef_212 :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.auxDef_212 :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.auxDef_212 :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, aux_sym_9599, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.auxDef_212) := fun l => aux_sym_9599 (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => aux_sym_2772 V θ hb (some (T l))) =
      (Subtype.val : u → V.auxDef_212) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem alg_hom_mem_of_intermediate_field_number_field_lem {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem intermediate_field_eq_of_number_field_lem {k : Type} [Field k] [NumberField k] (V : ProjVarietyInternal k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (aux_sym_2772 V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (aux_sym_2772 V θ hb))
  have h_step_14401 : algebraMap k V.auxDef_212 θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.auxDef_212 a ∈ L := fun a =>
    alg_hom_mem_of_intermediate_field_number_field_lem hθ L.toSubalgebra h_step_14401 a
  let L' : IntermediateField k V.auxDef_212 := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => aux_sym_2772 V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : aux_sym_2772 V θ hb (some i) ∈ L)
  rw [intermediate_field_eq_lem_8] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem aux_exists_lem_41 {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, aux_sym_7037.AuxNs6360 g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := aux_lem_13398 a
  obtain ⟨gc, aux_sym_8786⟩ := aux_lem_13398 c
  exact ⟨ga + gc, a, c, of_mvpoly_lem_82 (Nat.le_add_right _ _) hga,
    of_mvpoly_lem_82 (Nat.le_add_left _ _) aux_sym_8786, hc, hy⟩

private theorem aux_exists_lem_547 {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, aux_sym_7037.aux_sym_9536 g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, aux_sym_6778⟩
    exact aux_sym_6778 (ht.isAlgebraic.isAlgebraic _)
  have aux_sym_5944 : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at aux_sym_5944
  push Not at aux_sym_5944
  obtain ⟨H, hH, h_step_8519⟩ := aux_sym_5944
  obtain ⟨g, hg⟩ := aux_lem_13398 H
  exact ⟨g, H, h_step_8519, hg, hH⟩

private theorem mvpoly_lem_248 (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem derivation_eq_lem_12 (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ aux_sym_1508 : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => aux_sym_1508 j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have aux_sym_5060 : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [aux_sym_5060, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    mvpoly_lem_248 K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have h_step_46079 : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, h_step_46079, KaehlerDifferential.map_D, aux_sym_5060, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem exists_of_number_field_lem_5 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → PluriFormInternal k K n m) (hω : IndependentRatios2 k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), mvpolyAlgHomAevalDef_18 k n O →
      auxDef_11757 k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, BigDivisorialInternal k m t f := by
  obtain ⟨aux_sym_1508, aux_sym_2511⟩ := derivation_eq_lem_12 K t ht
  obtain ⟨ev, hinj, aux_sym_398⟩ := aux_lem_22658 k K n m aux_sym_1508
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m) = 1 := by
    rw [aux_sym_398 (fun _ => t), aux_sym_2511]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have h_step_22505 : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change IndependentRatios2 k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n t : PluriFormInternal k K n m)) ∧ _
  rw [h_step_22505]
  exact ⟨hω, hreg⟩

theorem sizedDataExist : SizedDataExistInternal := by
  intro k _ _ V n hgt
  obtain ⟨h_step_23456, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := aux_exists_lem_552 V θ hb h_step_23456
  have : IsScalarTower ℚ k V.auxDef_212 :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_step_4604 : IsTranscendenceBasis ℚ fun l => aux_sym_2772 V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := exists_of_number_field_lem_5 _ h_step_4604 ω hω hreg
  have hgen := intermediate_field_eq_of_number_field_lem V hθ hb
  choose ga hga using fun o => aux_exists_lem_547 _ h_step_4604 (aux_sym_2772 V θ hb o)
  choose aux_sym_4045 hgf using fun i => aux_exists_lem_41 (aux_sym_2772 V θ hb) hgen (f i)
  have h_step_48195 : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have h_step_49095 : ∀ i, aux_sym_4045 i ≤ ∑ i, aux_sym_4045 i := fun i =>
    Finset.single_le_sum (f := aux_sym_4045) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨θ, b, hb, m, T, f, V.M + m + ∑ o, ga o + ∑ i, aux_sym_4045 i, fun g hg => ⟨hθ, by omega, h_step_4604.1,
    fun o => aux_lem_10441 (by have := h_step_48195 o; omega) (hga o),
    fun i => aux_lem_22067 (by have := h_step_49095 i; omega) (hgf i), hf⟩⟩

end aux_sym_5167.V.aux_sym_956
