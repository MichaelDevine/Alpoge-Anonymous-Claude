import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.WittSubspaceNs1172

variable {s N d c : ℕ}

abbrev U (s N d : ℕ) : Type := MvPolynomial (IsMatrixSumEqPred s N d) ℤ

def coreArithmeticDef_62 {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) : U s N d →+* A :=
  eval₂Hom (Int.castRingHom A) fun α => F.coeff α.1

def IsMatrixDetPrimeExistsPred2 (s N d : ℕ) : PolynomialRingsNs1434 s N (U s N d) := sumDef_518 (d := d) (X : IsMatrixSumEqPred s N d → U s N d)

abbrev J (s N c d : ℕ) : Type := CoreArithmeticNs30 s N d ⊕ ((Fin c → CoreArithmeticNs30 s N d) × (Fin c → Fin N))

def SchemesCurvesNs400 {A : Type} [CommRing A] (c d : ℕ) (F : PolynomialRingsNs1434 s N A) : J s N c d → CombinatoricsGraphNs8 N A :=
  Sum.elim (mvpoly_poly_log_height_le_lem_8 d F) fun p : (Fin c → CoreArithmeticNs30 s N d) × (Fin c → Fin N) => mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) p.1 p.2

theorem matrix_linear_eq_lem_5626 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : IsMatrixSumEqPred s N d → A) :
    map f (sumDef_518 x) = sumDef_518 (f ∘ x) := by
  simp only [sumDef_518, map_sum, map_monomial, Function.comp]

theorem mvpoly_poly_tot_deg_eq_lem_6 {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) (α : IsMatrixSumEqPred s N d) : coreArithmeticDef_62 F (X α) = F.coeff α.1 := by
  simp [coreArithmeticDef_62]

theorem mvpoly_poly_coeff_lt_lem_20 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : PolynomialRingsNs1434 s N A) :
    coreArithmeticDef_62 (d := d) (map f F) = f.comp (coreArithmeticDef_62 F) := by
  apply MvPolynomial.ringHom_ext <;> intro <;> simp [coreArithmeticDef_62, coeff_map]

theorem matrix_linear_eq_lem_3364 (k : CoreArithmeticStruct302) {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) (hF : IsSuppSubsetPred d F) :
    map (coreArithmeticDef_62 F) (IsMatrixDetPrimeExistsPred2 s N d) = F := by
  rw [IsMatrixDetPrimeExistsPred2, matrix_linear_eq_lem_5626]
  have : (coreArithmeticDef_62 (d := d) F) ∘ (X : IsMatrixSumEqPred s N d → U s N d) = fun α => F.coeff α.1 := funext fun α => mvpoly_poly_tot_deg_eq_lem_6 F α
  rw [this]
  exact ((k.matrixSumMatrixDef_20 s N A F).2.2.2.1 d hF).2.2.2

theorem matrix_linear_eq_lem_7222 (k : CoreArithmeticStruct302) : IsSuppSubsetPred d (IsMatrixDetPrimeExistsPred2 s N d) :=
  ((k.matrixSumMatrixDef_20 s N (U s N d) 0).2.2.2.2.1 d (X : IsMatrixSumEqPred s N d → U s N d)).1

theorem matrix_linear_eq_lem_8564 (k : CoreArithmeticStruct302) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : PolynomialRingsNs1434 s N A)
    (β : CoreArithmeticNs30 s N d) : mvpoly_poly_log_height_le_lem_8 d (map f F) β = map f (mvpoly_poly_log_height_le_lem_8 d F β) := by
  obtain ⟨e, -, he⟩ := (k.mvpoly_poly_log_height_le_lem_8 s N d).1
  ext α
  rw [he, coeff_map, coeff_map, he]

theorem matrix_linear_eq_lem_10840 (k : CoreArithmeticStruct302) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : PolynomialRingsNs1434 s N A) :
    complexAnalyticDef_134 f (SchemesCurvesNs400 c d F) = SchemesCurvesNs400 c d (map f F) := by
  have ht : mvpoly_poly_log_height_le_lem_8 d (map f F) = complexAnalyticDef_134 f (mvpoly_poly_log_height_le_lem_8 d F) := funext fun β => matrix_linear_eq_lem_8564 k f F β
  funext j
  rcases j with β | p
  · exact (matrix_linear_eq_lem_8564 k f F β).symm
  · show map f (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) p.1 p.2) = mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d (map f F)) p.1 p.2
    rw [ht, ((k.gen N A (CoreArithmeticNs30 s N d) (mvpoly_poly_log_height_le_lem_8 d F)).2.2.2 B f).2.1 c p.1 p.2]

theorem coeff_eq_lem_618 (k : CoreArithmeticStruct302) {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) (hF : IsSuppSubsetPred d F) :
    SchemesCurvesNs400 c d F = complexAnalyticDef_134 (coreArithmeticDef_62 F) (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d)) := by
  rw [matrix_linear_eq_lem_10840 k, matrix_linear_eq_lem_3364 k F hF]

theorem matrix_linear_iff_lem_324 (k : CoreArithmeticStruct302) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : PolynomialRingsNs1434 s N A) (x : Fin N → K) :
    ArtinGaloisNs2186 (gen (SchemesCurvesNs400 c d F)) φ x ↔ ArtinGaloisNs2186 (gen (mvpoly_poly_log_height_le_lem_8 d F)) φ x ∧ ∀ (ι : Fin c → CoreArithmeticNs30 s N d) (κ : Fin c → Fin N), eval₂ φ x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) ι κ) = 0 := by
  rw [((k.gen N A (J s N c d) (SchemesCurvesNs400 c d F)).1 K φ x).1, ((k.gen N A (CoreArithmeticNs30 s N d) (mvpoly_poly_log_height_le_lem_8 d F)).1 K φ x).1]
  simp only [SchemesCurvesNs400, Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, and_assoc]

theorem matrix_linear_iff_lem_350 (k : CoreArithmeticStruct302) {A K : Type} [CommRing A] [Field K] (φ : A →+* K) (F : PolynomialRingsNs1434 s N A) (hF : IsSuppSubsetPred d F)
    (x : Fin N → K) : ArtinGaloisNs2186 (gen (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d))) (φ.comp (coreArithmeticDef_62 F)) x ↔ ArtinGaloisNs2186 (gen (SchemesCurvesNs400 c d F)) φ x := by
  rw [((k.gen N (U s N d) (J s N c d) (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d))).1 K (φ.comp (coreArithmeticDef_62 F)) x).1,
    ((k.gen N A (J s N c d) (SchemesCurvesNs400 c d F)).1 K φ x).1, coeff_eq_lem_618 k F hF]
  simp only [complexAnalyticDef_134, eval₂_map]

theorem det_eq_lem_306 (k : CoreArithmeticStruct302) {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) (hF : IsSuppSubsetPred d F)
    (I : Fin N × Fin N → ConvexMeasureNs106 s N →₀ ℕ) : coreArithmeticDef_62 F (matrixDerivCoeffDef_2 I (IsMatrixDetPrimeExistsPred2 s N d)).det = (matrixDerivCoeffDef_2 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply,
    ← ((k.matrixSumMatrixDef_20 s N (U s N d) (IsMatrixDetPrimeExistsPred2 s N d)).2.2.2.2.2.1 A (coreArithmeticDef_62 F)).2.2.1 I, matrix_linear_eq_lem_3364 k F hF]

theorem matrix_linear_eq_lem_1172 {A : Type} [CommRing A] (F : PolynomialRingsNs1434 s N A) (w : U s N d) :
    mvpolyPolyMatrixDef_16 F (rename Subtype.val w) = coreArithmeticDef_62 F w := by
  simp only [mvpolyPolyMatrixDef_16, coreArithmeticDef_62, coe_eval₂Hom, eval₂_rename]
  rfl

def MatrixLinearNs2200 (s N c d : ℕ) : Set (U s N d) :=
  {u | u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : CombinatoricsGraphNs8 N (U s N d)) * X l ^ e ∈ gen (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d))}

theorem matrix_linear_mem_lem_330 {u : U s N d} : u ∈ MatrixLinearNs2200 s N c d ↔
    u ≠ 0 ∧ ∃ e : ℕ, ∀ l : Fin N, (C u : CombinatoricsGraphNs8 N (U s N d)) * X l ^ e ∈ gen (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d)) := Iff.rfl

def MatrixLinearNs1520 (s N d : ℕ) : Set (U s N d) := {u | ∃ I, (matrixDerivCoeffDef_2 I (IsMatrixDetPrimeExistsPred2 s N d)).det = u}

theorem ideal_det_iff_lem {u : U s N d} : u ∈ MatrixLinearNs1520 s N d ↔ ∃ I, (matrixDerivCoeffDef_2 I (IsMatrixDetPrimeExistsPred2 s N d)).det = u := Iff.rfl

theorem ideal_subset_lem (S : Set (U s N d)) : ∃ T : Finset (U s N d), ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set _) := by
  obtain ⟨T, hT, h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (Submodule.span (U s N d) S))
  exact ⟨T, hT, h⟩

theorem IsCoreArithmeticExistsPred22 {A K : Type} [CommRing A] [Field K] (ρ : A →+* K) {S : Set A} {T : Finset A}
    (h : Ideal.span S = Ideal.span (T : Set A)) {u : A} (hu : u ∈ S) (hρ : ρ u ≠ 0) : ∃ t ∈ T, ρ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have hle : Ideal.span (T : Set A) ≤ RingHom.ker ρ := Ideal.span_le.2 fun t ht => RingHom.mem_ker.2 (hc t ht)
  have hu' : u ∈ Ideal.span (T : Set A) := by rw [← h]; exact Ideal.subset_span hu
  exact hρ (RingHom.mem_ker.1 (hle hu'))

abbrev ConvexMeasureNs564 (MatrixLinearNs862 IsPolynomialRingsExistsPred124 : Finset (U s N d)) : Type := {x // x ∈ MatrixLinearNs862} × {x // x ∈ IsPolynomialRingsExistsPred124}

def ArtinGaloisNs42 (s N : ℕ) (f : PolynomialRingsNs1434 s N ℂ → (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (F : PolynomialRingsNs1434 s N ℂ) (R : ℝ) (x : Fin N → ℂ), 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    (∀ i, ‖x i‖ ≤ 1) → ‖f F x‖ ≤ C * R ^ D

theorem ArtinGaloisNs42.mono {C C' R : ℝ} {D D' : ℕ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hC' : C ≤ C') (hD : D ≤ D') :
    C * R ^ D ≤ C' * R ^ D' :=
  mul_le_mul hC' (pow_le_pow_right₀ hR hD) (pow_nonneg (zero_le_one.trans hR) _) (hC.trans hC')

theorem ArtinGaloisNs42.add {f g : PolynomialRingsNs1434 s N ℂ → (Fin N → ℂ) → ℂ} (hf : ArtinGaloisNs42 s N f) (hg : ArtinGaloisNs42 s N g) :
    ArtinGaloisNs42 s N fun F x => f F x + g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C + C', D + D', add_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  calc ‖f F x + g F x‖ ≤ ‖f F x‖ + ‖g F x‖ := norm_add_le _ _
    _ ≤ C * R ^ D + C' * R ^ D' := add_le_add (h F R x hR hF hx) (h' F R x hR hF hx)
    _ ≤ C * R ^ (D + D') + C' * R ^ (D + D') :=
      add_le_add (ArtinGaloisNs42.mono hR hC le_rfl (Nat.le_add_right _ _)) (ArtinGaloisNs42.mono hR hC' le_rfl (Nat.le_add_left _ _))
    _ = (C + C') * R ^ (D + D') := by ring

theorem ArtinGaloisNs42.mul {f g : PolynomialRingsNs1434 s N ℂ → (Fin N → ℂ) → ℂ} (hf : ArtinGaloisNs42 s N f) (hg : ArtinGaloisNs42 s N g) :
    ArtinGaloisNs42 s N fun F x => f F x * g F x := by
  obtain ⟨C, D, hC, h⟩ := hf
  obtain ⟨C', D', hC', h'⟩ := hg
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun F R x hR hF hx => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h F R x hR hF hx) (h' F R x hR hF hx) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _))

theorem ArtinGaloisNs42.const (a : ℂ) : ArtinGaloisNs42 s N fun _ _ => a := ⟨‖a‖, 0, norm_nonneg _, fun F R x _ _ _ => by simp⟩

theorem ArtinGaloisNs42.coeff (α : ConvexMeasureNs106 s N →₀ ℕ) : ArtinGaloisNs42 s N fun F _ => F.coeff α :=
  ⟨1, 1, zero_le_one, fun F R x _ hF _ => by simpa using hF α⟩

theorem ArtinGaloisNs42.polynomialRingsDef_42 (i : Fin N) : ArtinGaloisNs42 s N fun _ x => x i := ⟨1, 0, zero_le_one, fun F R x _ _ hx => by simpa using hx i⟩

theorem ArtinGaloisNs42.spec (w : U s N d) : ArtinGaloisNs42 s N fun F _ => coreArithmeticDef_62 F w := by
  induction w using MvPolynomial.induction_on
  next a => simpa [coreArithmeticDef_62] using ArtinGaloisNs42.const (s := s) (N := N) (a : ℂ)
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p α hp => simpa only [map_mul, mvpoly_poly_tot_deg_eq_lem_6] using hp.mul (ArtinGaloisNs42.coeff α.1)

theorem ArtinGaloisNs42.ev (q : CombinatoricsGraphNs8 N (U s N d)) : ArtinGaloisNs42 s N fun F x => eval x (map (WittSubspaceNs1172.coreArithmeticDef_62 F) q) := by
  induction q using MvPolynomial.induction_on
  next a => simpa only [map_C, eval_C] using ArtinGaloisNs42.spec a
  next p q hp hq => simpa only [map_add] using hp.add hq
  next p i hp => simpa only [map_mul, map_X, eval_X] using hp.mul (ArtinGaloisNs42.polynomialRingsDef_42 i)

theorem ArtinGaloisNs42.deriv_norm_eventually_lem {ι : Type} [Fintype ι] (f : ι → PolynomialRingsNs1434 s N ℂ → (Fin N → ℂ) → ℂ) (h : ∀ i, ArtinGaloisNs42 s N (f i)) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ i F R x, 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → (∀ j, ‖x j‖ ≤ 1) →
      ‖f i F x‖ ≤ C * R ^ D := by
  choose C D hC h using h
  refine ⟨∑ i, C i, ∑ i, D i, Finset.sum_nonneg fun i _ => hC i, fun i F R x hR hF hx =>
    (h i F R x hR hF hx).trans (ArtinGaloisNs42.mono hR (hC i) (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
      (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)))⟩

end ProjectiveVarieties.WittSubspaceNs1172

namespace ProjectiveVarieties

open WittSubspaceNs1172

theorem mvpoly_poly_sum_exists_lem_22 : CoreArithmeticStruct302 → IsPolynomialRingsEqPred1062 := by
  intro k s N c d
  obtain ⟨MatrixLinearNs862, h_step_hyp_35408, h_step_hyp_94⟩ := ideal_subset_lem (MatrixLinearNs2200 s N c d)
  obtain ⟨IsPolynomialRingsExistsPred124, h_le_hyp_12414, h_step_hyp_61916⟩ := ideal_subset_lem (MatrixLinearNs1520 s N d)
  have good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : PolynomialRingsNs1434 s N L), IsSuppSubsetPred d F →
      (ArtinGaloisNs3078 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ p : ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124, O.valuation (coreArithmeticDef_62 F (p.1.1 * p.2.1)) = 1) := by
    intro L _ O F hF
    constructor
    · rintro ⟨F₀, rfl, hR, I, hI⟩
      have h₀ : IsSuppSubsetPred d F₀ := by
        have := hF
        rwa [IsSuppSubsetPred, support_map_of_injective F₀ (f := O.subtype) fun a b h => Subtype.ext h] at this
      refine ⟨fun α => by rw [coeff_map]; exact (F₀.coeff α).2, ?_⟩
      have hd : ∀ j, (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d) j).IsHomogeneous
          (Sum.elim (fun _ => d) (fun _ => c * (d - 1)) j : ℕ) := by
        rintro (β | ⟨ι, κ⟩)
        · exact ((k.mvpoly_poly_log_height_le_lem_8 s N d).2 (U s N d) (IsMatrixDetPrimeExistsPred2 s N d) (matrix_linear_eq_lem_7222 k)).1 β
        · exact (k.gen N (U s N d) (CoreArithmeticNs30 s N d) (mvpoly_poly_log_height_le_lem_8 d (IsMatrixDetPrimeExistsPred2 s N d))).2.2.1 d c
            ((k.mvpoly_poly_log_height_le_lem_8 s N d).2 (U s N d) (IsMatrixDetPrimeExistsPred2 s N d) (matrix_linear_eq_lem_7222 k)).1 ι κ
      obtain ⟨u, m, hu, hm⟩ := k.prop_fld_1726 N (U s N d) (J s N c d) (IsLocalRing.ResidueField O)
        (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d)) (Sum.elim (fun _ => d) (fun _ => c * (d - 1)))
        ((IsLocalRing.residue O).comp (coreArithmeticDef_62 F₀)) hd (by
          intro K _ ψ x hx
          have hx' := (matrix_linear_iff_lem_324 k _ F₀ x).1 ((matrix_linear_iff_lem_350 k (ψ.comp (IsLocalRing.residue O)) F₀ h₀ x).1 hx)
          obtain ⟨ι, κ, coeff_ne_zero_of_val_lem⟩ := hR K _ x hx'.1
          exact coeff_ne_zero_of_val_lem (hx'.2 ι κ))
      obtain ⟨ta, core_arithmetic_prop_lem_2528, h_ne_zero_hyp_278⟩ := IsCoreArithmeticExistsPred22 ((IsLocalRing.residue O).comp (coreArithmeticDef_62 F₀)) h_step_hyp_94
        (matrix_linear_mem_lem_330.2 ⟨by rintro rfl; exact hu (map_zero _), m, hm⟩) hu
      obtain ⟨tb, val_prod_le_lem_4, htb'⟩ := IsCoreArithmeticExistsPred22 ((IsLocalRing.residue O).comp (coreArithmeticDef_62 F₀)) h_step_hyp_61916 (ideal_det_iff_lem.2 ⟨I, rfl⟩) (by
        rw [RingHom.comp_apply, det_eq_lem_306 k F₀ h₀, IsLocalRing.residue_ne_zero_iff_isUnit]
        exact hI)
      refine ⟨(⟨ta, core_arithmetic_prop_lem_2528⟩, ⟨tb, val_prod_le_lem_4⟩), ?_⟩
      show O.valuation (coreArithmeticDef_62 (map O.subtype F₀) (ta * tb)) = 1
      rw [mvpoly_poly_coeff_lt_lem_20, RingHom.comp_apply]
      refine (O.valuation_eq_one_iff (coreArithmeticDef_62 F₀ (ta * tb))).1 ?_
      rw [map_mul]
      exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h_ne_zero_hyp_278).mul
        ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 htb')
    · rintro ⟨hO, ⟨⟨ta, core_arithmetic_prop_lem_2528⟩, ⟨tb, val_prod_le_lem_4⟩⟩, core_arithmetic_eq_lem_15176⟩
      have hv' : O.valuation (coreArithmeticDef_62 F (ta * tb)) = 1 := core_arithmetic_eq_lem_15176
      obtain ⟨-, m, hm⟩ := matrix_linear_mem_lem_330.1 (h_step_hyp_35408 core_arithmetic_prop_lem_2528)
      obtain ⟨I, rfl⟩ := ideal_det_iff_lem.1 (h_le_hyp_12414 val_prod_le_lem_4)
      obtain ⟨F₀, hF₀, h₀⟩ : ∃ F₀ : PolynomialRingsNs1434 s N O, map O.subtype F₀ = F ∧ IsSuppSubsetPred d F₀ :=
        ⟨sumDef_518 (d := d) fun α => ⟨F.coeff α.1, hO α.1⟩, by
          rw [matrix_linear_eq_lem_5626]
          exact ((k.matrixSumMatrixDef_20 s N L F).2.2.2.1 d hF).2.2.2, ((k.matrixSumMatrixDef_20 s N O 0).2.2.2.2.1 d _).1⟩
      subst hF₀
      rw [mvpoly_poly_coeff_lt_lem_20, RingHom.comp_apply] at hv'
      have hu := (O.valuation_eq_one_iff (coreArithmeticDef_62 F₀ (ta * (matrixDerivCoeffDef_2 I (IsMatrixDetPrimeExistsPred2 s N d)).det))).2 hv'
      rw [map_mul] at hu
      unfold ArtinGaloisNs3078 ConvexMeasureNs60
      refine ⟨F₀, rfl, fun K _ φ x hx => ?_, I, ?_⟩
      · by_contra hc
        push Not at hc
        have h_mem_hyp_1824 := (matrix_linear_iff_lem_350 k φ F₀ h₀ x).2 ((matrix_linear_iff_lem_324 k φ F₀ x).2 ⟨hx, hc⟩)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
        have h1 := h_mem_hyp_1824.2 _ (hm i)
        simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, RingHom.comp_apply] at h1
        exact mul_ne_zero ((isUnit_of_mul_isUnit_left hu).map φ).ne_zero (pow_ne_zero m hi) h1
      · rw [← det_eq_lem_306 k F₀ h₀]
        exact isUnit_of_mul_isUnit_right hu
  have arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (p : ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124) (F : PolynomialRingsNs1434 s N ℂ) (R : ℝ), IsSuppSubsetPred d F → 1 ≤ R →
      (∀ α, ‖F.coeff α‖ ≤ R) → ∀ x ∈ cone_2 (mvpoly_poly_log_height_le_lem_8 d F), ‖x‖ = 1 → ∃ (ι : Fin c → CoreArithmeticNs30 s N d) (κ : Fin c → Fin N),
        ‖coreArithmeticDef_62 F (p.1.1 * p.2.1)‖ ≤ B * R ^ e * ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) ι κ)‖ := by
    have h_sum_hyp_320 : ∀ p : ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124, p.1.1 ≠ 0 ∧ ∃ m, ∀ l : Fin N,
        (C p.1.1 : CombinatoricsGraphNs8 N (U s N d)) * X l ^ m ∈ gen (SchemesCurvesNs400 c d (IsMatrixDetPrimeExistsPred2 s N d)) := fun p => matrix_linear_mem_lem_330.1 (h_step_hyp_35408 p.1.2)
    choose coeff_ne_zero_of_val_lem m hm using h_sum_hyp_320
    choose q hq using fun (p : ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124) (i : Fin N) => Ideal.mem_span_range_iff_exists_fun.1 (hm p i)
    obtain ⟨C₁, D₁, hC₁, h₁⟩ := ArtinGaloisNs42.deriv_norm_eventually_lem (ι := ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124 × Fin N × J s N c d)
      (fun t F x => eval x (map (coreArithmeticDef_62 F) (q t.1 t.2.1 t.2.2))) fun t => ArtinGaloisNs42.ev (q t.1 t.2.1 t.2.2)
    obtain ⟨C₂, D₂, hC₂, h₂⟩ := ArtinGaloisNs42.deriv_norm_eventually_lem (ι := ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124) (fun p F _ => coreArithmeticDef_62 F p.2.1) fun p => ArtinGaloisNs42.spec p.2.1
    have hK : 0 ≤ (Fintype.card (J s N c d) : ℝ) * C₁ * C₂ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁) hC₂
    refine ⟨Fintype.card (J s N c d) * C₁ * C₂ + 1, D₁ + D₂, by linarith, fun p F R hF hR hc x hx hx1 => ?_⟩
    have h_step_hyp_14068 : 0 ≤ R := zero_le_one.trans hR
    have hx' : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx1.le
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖x i‖ := by
      by_contra h
      push Not at h
      exact absurd hx1 (ne_of_lt ((pi_norm_lt_iff zero_lt_one).2 h))
    have key : coreArithmeticDef_62 F p.1.1 * x i ^ m p = ∑ j, eval x (map (coreArithmeticDef_62 F) (q p i j)) * eval x (SchemesCurvesNs400 c d F j) := by
      have := congrArg (fun w => eval x (map (coreArithmeticDef_62 F) w)) (hq p i)
      simp only [map_sum, map_mul, map_C, map_pow, map_X, eval_C, eval_X] at this
      rw [← this, coeff_eq_lem_618 k F hF]
      rfl
    rcases isEmpty_or_nonempty ((Fin c → CoreArithmeticNs30 s N d) × (Fin c → Fin N)) with hE | hE
    · exfalso
      have : IsEmpty (J s N c d) :=
        ⟨fun j => j.elim (fun β => hE.false (fun _ => β, fun _ => i)) hE.false⟩
      have h0 := hq p i
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      rw [C_mul_X_pow_eq_monomial] at h0
      exact coeff_ne_zero_of_val_lem p (monomial_eq_zero.1 h0.symm)
    · obtain ⟨π, hπ⟩ := Finite.exists_max
        fun π : (Fin c → CoreArithmeticNs30 s N d) × (Fin c → Fin N) => ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖
      refine ⟨π.1, π.2, ?_⟩
      have hG : ∀ j, ‖eval x (SchemesCurvesNs400 c d F j)‖ ≤ ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖ := by
        rintro (β | π')
        · have h0 : eval x (SchemesCurvesNs400 c d F (Sum.inl β)) = 0 := hx.2 β
          rw [h0, norm_zero]
          exact norm_nonneg _
        · exact hπ π'
      have ha : ‖coreArithmeticDef_62 F p.1.1‖ ≤ Fintype.card (J s N c d) * C₁ * R ^ D₁ *
          ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖ := by
        calc ‖coreArithmeticDef_62 F p.1.1‖ ≤ ‖coreArithmeticDef_62 F p.1.1‖ * ‖x i‖ ^ m p := le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hi)
          _ = ‖∑ j, eval x (map (coreArithmeticDef_62 F) (q p i j)) * eval x (SchemesCurvesNs400 c d F j)‖ := by rw [← key, norm_mul, norm_pow]
          _ ≤ ∑ j, ‖eval x (map (coreArithmeticDef_62 F) (q p i j))‖ * ‖eval x (SchemesCurvesNs400 c d F j)‖ :=
            (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
          _ ≤ ∑ _j : J s N c d, C₁ * R ^ D₁ * ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul (h₁ (p, i, j) F R x hR hc hx') (hG j) (norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg h_step_hyp_14068 _))
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      have hb := h₂ p F R x hR hc hx'
      rw [map_mul, norm_mul]
      calc ‖coreArithmeticDef_62 F p.1.1‖ * ‖coreArithmeticDef_62 F p.2.1‖ ≤ (Fintype.card (J s N c d) * C₁ * R ^ D₁ *
            ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖) * (C₂ * R ^ D₂) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₁)
              (pow_nonneg h_step_hyp_14068 _)) (norm_nonneg _))
        _ = Fintype.card (J s N c d) * C₁ * C₂ * R ^ (D₁ + D₂) * ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖ := by ring
        _ ≤ (Fintype.card (J s N c d) * C₁ * C₂ + 1) * R ^ (D₁ + D₂) * ‖eval x (mvpolyPolyMvpolyDef (mvpoly_poly_log_height_le_lem_8 d F) π.1 π.2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_hyp_14068 _))
              (norm_nonneg _)
  refine ⟨⟨Fintype.card (ConvexMeasureNs564 MatrixLinearNs862 IsPolynomialRingsExistsPred124),
    fun l => rename Subtype.val (((Fintype.equivFin _).symm l).1.1 * ((Fintype.equivFin _).symm l).2.1),
    fun L _ O F hF => ?_, ?_⟩⟩
  · rw [good L O F hF]
    simp only [matrix_linear_eq_lem_1172]
    refine and_congr Iff.rfl ⟨fun ⟨p, hp⟩ => ⟨Fintype.equivFin _ p, by simpa using hp⟩, fun ⟨l, hl⟩ => ⟨_, hl⟩⟩
  · obtain ⟨B, e, hB, h⟩ := arch
    exact ⟨B, e, hB, fun l F R hF hR hc x hx hx1 => by
      simpa only [matrix_linear_eq_lem_1172] using h ((Fintype.equivFin _).symm l) F R hF hR hc x hx hx1⟩

end ProjectiveVarieties
