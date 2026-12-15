module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting.PolynomialRingsNs1392

open Arithmetic2.V.SchemeSetting MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm AbcStatement

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb he, hz⟩

theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x :=
  abelian_heights_prop_lem_178 h hg

theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem supp_coeff_mem_of_mvpoly_poly_lem_152 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : AlgOfSize g y x) : AlgOfSize g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (supp_coeff_mem_of_mvpoly_poly_lem_152 hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem supp_coeff_mem_of_mvpoly_poly_lem_126 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem supp_coeff_mem_of_mvpoly_poly_lem_2 {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, supp_coeff_mem_of_mvpoly_poly_lem_126, ih]

theorem supp_coeff_mem_of_mvpoly_poly_lem_16 {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, supp_coeff_mem_of_mvpoly_poly_lem_2, ih]

theorem mvpoly_poly_card_le_lem_52 {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem prod_prop_of_mvpoly_poly_lem_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : Bounded2 (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := mvpoly_poly_card_le_lem_52 j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [supp_coeff_mem_of_mvpoly_poly_lem_16]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem abelian_heights_le_lem_284 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem abs_le_lem_204 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (combinatorics_graph_le_lem_1332 hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev CardStruct116 {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def combinatorics_graph_eq_of_finrank_lem {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (CardStruct116 w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (CardStruct116 w)).symm j).1

def cardDef_94 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (CardStruct116 w) + 1) :=
  ((Finite.equivFin (CardStruct116 w)) ⟨i, h⟩).succ

theorem abelian_heights_eq_lem_2364 {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : combinatorics_graph_eq_of_finrank_lem w w' (cardDef_94 w i h) = w' i := by
  simp only [combinatorics_graph_eq_of_finrank_lem, cardDef_94, Fin.cons_succ, Equiv.symm_apply_apply]

theorem witt_subspace_ne_zero_lem_52 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    combinatorics_graph_eq_of_finrank_lem w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [combinatorics_graph_eq_of_finrank_lem]
  · simp only [combinatorics_graph_eq_of_finrank_lem, Fin.cons_succ]
    exact ((Finite.equivFin (CardStruct116 w)).symm j).2

theorem abelian_heights_eq_lem_358 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (combinatorics_graph_eq_of_finrank_lem w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [combinatorics_graph_eq_of_finrank_lem, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [combinatorics_graph_eq_of_finrank_lem, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← abelian_heights_eq_lem_2364 w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def polynomial_rings_eq_lem_1972 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (CardStruct116 w)
  x := combinatorics_graph_eq_of_finrank_lem w w
  x_zero := Fin.cons_zero _ _
  x_ne := witt_subspace_ne_zero_lem_52 w
  adjoin_x := (abelian_heights_eq_lem_358 w).trans hw
  n := n
  deriv_sum_eq_of_coeff_lem := deriv_sum_eq_of_coeff_lem
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem card_le_lem_408 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) :
    (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem abelian_heights_eq_zero_lem_156 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).M + 1) → F) :
    (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).IsPrimeSpectrumIdealNormIdealLtPred4 y = 0 := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).g j)) <
        v.valuation F (y b) ^ (polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).deg j) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 ⟨0, by simp [polynomial_rings_eq_lem_1972]⟩
    have h1 : aeval y ((polynomial_rings_eq_lem_1972 w hw deriv_sum_eq_of_coeff_lem).g ⟨0, by simp [polynomial_rings_eq_lem_1972]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [polynomial_rings_eq_lem_1972] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem abelian_heights_prop_lem_256 {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : Specialises w w') : Specialises (combinatorics_graph_eq_of_finrank_lem w w) (combinatorics_graph_eq_of_finrank_lem w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), combinatorics_graph_eq_of_finrank_lem w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (CardStruct116 w)).symm j).1 :
        Fin (Nat.card (CardStruct116 w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [combinatorics_graph_eq_of_finrank_lem]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem log_height_le_lem_8 {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (core_arithmetic_eq_lem_15176 : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (combinatorics_graph_eq_of_finrank_lem w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = combinatorics_graph_eq_of_finrank_lem w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := core_arithmetic_eq_lem_15176 l.1 l.2
    exact ⟨cardDef_94 w i hi, by rw [abelian_heights_eq_lem_2364, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = combinatorics_graph_eq_of_finrank_lem w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem mvpoly_poly_ideal_iff_lem_10 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (i : Fin (V.M + 1)) :
    V.artinGaloisDef_50 i = 0 ↔ X i ∈ V.ideal := by
  rw [PolynomialRingsNs1224.artinGaloisDef_50, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem abelian_heights_eq_lem_2726 {k : Type} [Field k] [NumberField k] (V : PolynomialRingsNs1224 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (IsCardAbsSumLePred2 V θ hb) = ⊤ := by
  set w := IsCardAbsSumLePred2 V θ hb with hw
  have hb' : V.artinGaloisDef_50 b ≠ 0 := fun h => hb ((mvpoly_poly_ideal_iff_lem_10 V b).1 h)
  have hk : ∀ c : k, algebraMap k V.SchemesCurvesStruct8 c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.SchemesCurvesStruct8).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let PolynomialRingsNs1332 : IntermediateField k V.SchemesCurvesStruct8 := (gen w).toSubfield.toIntermediateField hk
  have hle : V.SchemesCurvesStruct8 ≤ PolynomialRingsNs1332.map V.SchemesCurvesStruct8.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.artinGaloisDef_50 j ≠ 0 := fun h => hj ((mvpoly_poly_ideal_iff_lem_10 V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) = _
      rw [IntermediateField.coe_div]
      change V.artinGaloisDef_50 i / V.artinGaloisDef_50 b / (V.artinGaloisDef_50 j / V.artinGaloisDef_50 b) = V.artinGaloisDef_50 i / V.artinGaloisDef_50 j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem abelian_heights_iff_lem_176 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    IsCardAbsSumLePred2 V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.artinGaloisDef_50 b ≠ 0 := fun h => hb ((mvpoly_poly_ideal_iff_lem_10 V b).1 h)
  have key : ((IsCardAbsSumLePred2 V θ hb (some i) : V.SchemesCurvesStruct8) : V.MvpolyPolyStruct28) =
      V.artinGaloisDef_50 i / V.artinGaloisDef_50 b := rfl
  rw [← mvpoly_poly_ideal_iff_lem_10 V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : PolynomialRingsNs1224 k)

noncomputable def IsMvpolyPolyIdealIffPred2 : MvPolynomial (Fin (V.M + 1)) k →+* V.MvpolyPolyStruct28 :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.MvpolyPolyStruct28).comp
    (Ideal.Quotient.mk V.ideal)

theorem abelian_heights_iff_of_mvpoly_poly_lem_4 (P : MvPolynomial (Fin (V.M + 1)) k) :
    IsMvpolyPolyIdealIffPred2 V P = 0 ↔ P ∈ V.ideal := by
  rw [IsMvpolyPolyIdealIffPred2, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.MvpolyPolyStruct28), Ideal.Quotient.eq_zero_iff_mem]

theorem mvpoly_poly_ideal_ne_zero_lem_10 (c : k) : IsMvpolyPolyIdealIffPred2 V (C c) = algebraMap k V.MvpolyPolyStruct28 c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.MvpolyPolyStruct28,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem abelian_heights_ne_zero_of_mvpoly_poly_lem {x : Fin (V.M + 1) → F} (hx : V.IsWittSubspacePropPred52 x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : IsMvpolyPolyIdealIffPred2 V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((abelian_heights_iff_of_mvpoly_poly_lem_4 V Q).1 h))

theorem abelian_heights_eq_of_mvpoly_poly_lem_76 {x : Fin (V.M + 1) → F} (hx : V.IsWittSubspacePropPred52 x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q = IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ) (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, abelian_heights_iff_of_mvpoly_poly_lem_4] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def abelianHeightsDef_442 (x : Fin (V.M + 1) → F) (hx : V.IsWittSubspacePropPred52 x) :
    Subring V.MvpolyPolyStruct28 where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ) (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def mvpolyPolyDef_778 (x : Fin (V.M + 1) → F) (f : V.MvpolyPolyStruct28) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem abelian_heights_eq_of_mvpoly_poly_lem_56 {x : Fin (V.M + 1) → F} (hx : V.IsWittSubspacePropPred52 x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q = IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q' := ⟨P, Q, hQ, rfl⟩
  unfold mvpolyPolyDef_778
  split_ifs with h'
  · exact abelian_heights_eq_of_mvpoly_poly_lem_76 V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def abelianHeightsDef_36 (x : Fin (V.M + 1) → F) (hx : V.IsWittSubspacePropPred52 x) :
    abelianHeightsDef_442 V x hx →+* F where
  toFun f := mvpolyPolyDef_778 V x f
  map_one' := by
    have h := abelian_heights_eq_of_mvpoly_poly_lem_56 V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := abelian_heights_eq_of_mvpoly_poly_lem_56 V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_step_hyp_2524 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q * (IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q'))
      = mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q) *
        mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, abelian_heights_eq_of_mvpoly_poly_lem_56 V hx h_step_hyp_2524, abelian_heights_eq_of_mvpoly_poly_lem_56 V hx hQ,
      abelian_heights_eq_of_mvpoly_poly_lem_56 V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_step_hyp_2524 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q + IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q')
      = mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q) +
        mvpolyPolyDef_778 V x (IsMvpolyPolyIdealIffPred2 V P' / IsMvpolyPolyIdealIffPred2 V Q')
    rw [div_add_div _ _ (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ) (abelian_heights_ne_zero_of_mvpoly_poly_lem V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, abelian_heights_eq_of_mvpoly_poly_lem_56 V hx h_step_hyp_2524, abelian_heights_eq_of_mvpoly_poly_lem_56 V hx hQ,
      abelian_heights_eq_of_mvpoly_poly_lem_56 V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem abelian_heights_eq_of_mvpoly_poly_lem_12 {x : Fin (V.M + 1) → F} (hx : V.IsWittSubspacePropPred52 x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    abelianHeightsDef_36 V x hx ⟨IsMvpolyPolyIdealIffPred2 V P / IsMvpolyPolyIdealIffPred2 V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  abelian_heights_eq_of_mvpoly_poly_lem_56 V hx hQ

end Evaluation

theorem abelian_heights_eq_lem_2212 {k : Type} [Field k] (V : PolynomialRingsNs1224 k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.IsWittSubspacePropPred52 x) (hxb : x b ≠ 0) :
    Specialises (IsCardAbsSumLePred2 V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have h_le_hyp_11880 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → abelianHeightsDef_442 V x hx := fun o => o.elim
    ⟨IsMvpolyPolyIdealIffPred2 V (C θ) / IsMvpolyPolyIdealIffPred2 V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨IsMvpolyPolyIdealIffPred2 V (X i) / IsMvpolyPolyIdealIffPred2 V (X b), X i, X b, h_le_hyp_11880, rfl⟩
  have hz : ∀ o, (abelianHeightsDef_442 V x hx).subtype (z o) =
      (V.SchemesCurvesStruct8.val : V.SchemesCurvesStruct8 →+* V.MvpolyPolyStruct28) (IsCardAbsSumLePred2 V θ hb o) := by
    rintro (_ | i)
    · change IsMvpolyPolyIdealIffPred2 V (C θ) / IsMvpolyPolyIdealIffPred2 V 1 = _
      rw [mvpoly_poly_ideal_ne_zero_lem_10, map_one, div_one]
      rfl
    · rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ o, abelianHeightsDef_36 V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change abelianHeightsDef_36 V x hx ⟨IsMvpolyPolyIdealIffPred2 V (C θ) / IsMvpolyPolyIdealIffPred2 V 1, C θ, 1, h1, rfl⟩ = _
      rw [abelian_heights_eq_of_mvpoly_poly_lem_12 V hx _ _ h1]
      simp
    · change abelianHeightsDef_36 V x hx ⟨IsMvpolyPolyIdealIffPred2 V (X i) / IsMvpolyPolyIdealIffPred2 V (X b), X i, X b, h_le_hyp_11880, rfl⟩ = _
      rw [abelian_heights_eq_of_mvpoly_poly_lem_12 V hx _ _ h_le_hyp_11880]
      simp
  have h2 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (V.SchemesCurvesStruct8.val : V.SchemesCurvesStruct8 →+* V.MvpolyPolyStruct28)
    (IsCardAbsSumLePred2 V θ hb) f
  have h3 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (abelianHeightsDef_442 V x hx).subtype z f
  rw [show (fun i => (abelianHeightsDef_442 V x hx).subtype (z i)) =
    fun i => (V.SchemesCurvesStruct8.val : V.SchemesCurvesStruct8 →+* V.MvpolyPolyStruct28) (IsCardAbsSumLePred2 V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have witt_subspace_eq_zero_lem_174 : aeval z f = 0 := Subtype.ext h3
  have matrix_linear_eq_lem_9940 := polynomial_rings_eq_of_mvpoly_poly_lem_440 (abelianHeightsDef_36 V x hx) z f
  rw [witt_subspace_eq_zero_lem_174, map_zero] at matrix_linear_eq_lem_9940
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => abelianHeightsDef_36 V x hx (z i) from funext fun o => (matrix_linear_eq_of_mvpoly_poly_lem_12 o).symm]
  exact matrix_linear_eq_lem_9940.symm


end Arithmetic2.V.SchemeSetting.PolynomialRingsNs1392
