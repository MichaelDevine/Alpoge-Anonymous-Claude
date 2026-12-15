import Proofs.PolynomialRings.ArtinGaloisNs2148Flat

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

namespace ArtinGaloisNs2726

open MvPolynomial

def mvpolyPolySumDef_98 {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ IsPolynomialRingsLePred a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem artin_galois_eq_lem_3224 {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    CombinatoricsGraphNs350 a b c = mvpolyPolySumDef_98 a b c := rfl

theorem artin_galois_eq_lem_9684 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (mvpolyPolySumDef_98 a b c) = mvpolyPolySumDef_98 a b (fun p => φ (c p)) := by
  simp [mvpolyPolySumDef_98, map_sum]

theorem artin_galois_eq_lem_1368 {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ IsPolynomialRingsLePred a b, c p = c' p) : mvpolyPolySumDef_98 a b c = mvpolyPolySumDef_98 a b c' := by
  unfold mvpolyPolySumDef_98
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem polynomial_rings_eq_lem_3414 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def mvpolyPolyDef_170 {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem artin_galois_eq_of_mvpoly_poly_lem_196 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (mvpolyPolyDef_170 P o) = mvpolyPolyDef_170 (map φ P) o := by
  cases o <;> simp [mvpolyPolyDef_170, pderiv_map]

theorem artin_galois_iff_of_mvpoly_poly_lem_30 {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    IsMvpolyPolyDerivEqZeroPred2 f p ↔ ∀ o, eval p (mvpolyPolyDef_170 f o) = 0 := by
  simp [IsMvpolyPolyDerivEqZeroPred2, Option.forall, mvpolyPolyDef_170]


theorem abs_finite_of_coprime_lem (hPG : PlaneGenus) {k F : Type} [Field k] [Field F] [Algebra k F]
    [MatrixLinearNs232 k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : MatrixLinearNs1476 F a b c x y P) :
    {p : Fin 2 → k | IsMvpolyPolyDerivEqZeroPred2 (CombinatoricsGraphNs350 a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem artin_galois_prop_of_mvpoly_poly_lem_88 (hSub : PolynomialRingsStruct174) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | IsMvpolyPolyDerivEqZeroPred2 f p}.Finite) {p : Fin 2 → Ω} (hp : IsMvpolyPolyDerivEqZeroPred2 f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (artin_galois_iff_of_mvpoly_poly_lem_30 _ _).2 fun o => ?_
    have h1 := polynomial_rings_eq_lem_3414 (σ : Ω →+* Ω) s (mvpolyPolyDef_170 f o)
    rw [(artin_galois_iff_of_mvpoly_poly_lem_30 _ _).1 hs o, map_zero, artin_galois_eq_of_mvpoly_poly_lem_196, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have h_step_hyp_62364 : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (h_step_hyp_62364 σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have h_ne_zero_hyp_604 : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => h_ne_zero_hyp_604 (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem artin_galois_prop_lem_710 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have h_step_hyp_36432 : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, h_step_hyp_36432 l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, polynomial_rings_eq_lem_1442, h_step_hyp_50526⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 polynomial_rings_eq_lem_1442, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact h_step_hyp_50526
  exact hA.restrictScalars (R := E)

abbrev MatrixLinearStruct354 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(IsPolynomialRingsLePred a b) ⊕ (↥Z × Fin 2)

abbrev MatrixLinearNs122 (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def IsMvpolyPolyLtPred38 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (MatrixLinearStruct354 a b Z) ℂ :=
  if h : p ∈ IsPolynomialRingsLePred a b then X (Sum.inl ⟨p, h⟩) else 0

def mvpolyPolyDef_636 (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : MatrixLinearNs122 Z) : MvPolynomial (MatrixLinearStruct354 a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (mvpolyPolyDef_170 (mvpolyPolySumDef_98 a b (IsMvpolyPolyLtPred38 a b Z)) l.2)

def mvpolyPolyDef_1422 (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : MatrixLinearStruct354 a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun core_arithmetic_eq_of_matrix_lem_184 => core_arithmetic_eq_of_matrix_lem_184.1.1 core_arithmetic_eq_of_matrix_lem_184.2)

theorem artin_galois_eq_of_mvpoly_poly_lem_64 {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (MatrixLinearStruct354 a b Z) ℂ →+* S) (l : MatrixLinearNs122 Z) :
    φ (mvpolyPolyDef_636 a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (mvpolyPolyDef_170 (mvpolyPolySumDef_98 a b fun p => φ (IsMvpolyPolyLtPred38 a b Z p)) l.2) := by
  rw [mvpolyPolyDef_636, polynomial_rings_eq_lem_3414, artin_galois_eq_of_mvpoly_poly_lem_196, artin_galois_eq_lem_9684]

theorem core_arithmetic_mem_lem_160 {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ IsPolynomialRingsLePred a b := by
  simp [IsPolynomialRingsLePred]
  omega

end ArtinGaloisNs2726

open ArtinGaloisNs2726 MvPolynomial in
theorem artin_galois_eq_lem_4864 : IsPolynomialRingsEqPred158 := by
  classical
  intro h_step_hyp_54248 h_step_hyp_59958 h_ne_zero_hyp_1314 hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, IsConvexMeasureExistsPred82, h_step_hyp_5594⟩ := h_step_hyp_54248 a b ha hb hab
  obtain ⟨Z', h_step_hyp_35328, h_step_hyp_60146⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (mvpolyPolyDef_1422 a b c₀ Z') (mvpolyPolyDef_636 a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (artin_galois_iff_of_mvpoly_poly_lem_30 _ _).1 (h_step_hyp_5594 z (h_step_hyp_35328 z.2)) o
    rw [artin_galois_eq_of_mvpoly_poly_lem_64, artin_galois_eq_lem_1368 a b (c' := c₀) fun p hp => by
      simp [IsMvpolyPolyLtPred38, hp, mvpolyPolyDef_1422]]
    simp only [eval_X, mvpolyPolyDef_1422, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, matrix_linear_mem_lem_1702, h_mvpoly_poly_ne_zero_hyp_4⟩ :=
    h_step_hyp_59958 (MatrixLinearStruct354 a b Z') (MatrixLinearNs122 Z') (mvpolyPolyDef_636 a b Z') (mvpolyPolyDef_1422 a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ IsPolynomialRingsLePred a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (IsMvpolyPolyLtPred38 a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ IsPolynomialRingsLePred a b <;> simp [IsMvpolyPolyLtPred38, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have h_step_hyp_33510 : ∀ z, IsMvpolyPolyDerivEqZeroPred2 (CombinatoricsGraphNs350 a b c) (q z) := by
    intro z
    refine (artin_galois_iff_of_mvpoly_poly_lem_30 _ _).2 fun o => ?_
    have h1 := artin_galois_eq_of_mvpoly_poly_lem_64 (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [mvpolyPolyDef_1422, sub_eq_zero] using h1
  have h_ne_zero_hyp_144 : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), core_arithmetic_mem_lem_160 ha⟩)) (by simpa [c, core_arithmetic_mem_lem_160 ha] using h0)
    exact hc₀ (by simpa [mvpolyPolyDef_1422] using h1)
  obtain ⟨F, _, _, _, polynomial_rings_eq_lem_7034, artinGaloisDef_1050, P, hP⟩ := h_ne_zero_hyp_1314 Ω a b c ha hb hab h_ne_zero_hyp_144
  have h_step_hyp_43076 := hPG Ω F a b c polynomial_rings_eq_lem_7034 artinGaloisDef_1050 P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact h_step_hyp_33510 z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at h_step_hyp_43076
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at h_mvpoly_poly_ne_zero_hyp_4
  set E := IntermediateField.adjoin ℂ (c '' IsPolynomialRingsLePred a b)
  have h_step_hyp_39136 : ∀ p ∈ IsPolynomialRingsLePred a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := abs_finite_of_coprime_lem hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, h_step_hyp_39136 j.1 j.2⟩ : E)
    · refine artin_galois_prop_of_mvpoly_poly_lem_88 hSub E (CombinatoricsGraphNs350 a b c) (fun σ hσ => ?_) hfin (h_step_hyp_33510 z) i
      rw [artin_galois_eq_lem_3224, artin_galois_eq_lem_9684]
      exact artin_galois_eq_lem_1368 a b fun p hp => hσ _ (h_step_hyp_39136 p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, polynomial_rings_eq_lem_7034, artinGaloisDef_1050,
    P, s, hP, ?_, matrix_linear_mem_lem_1702, ?_, artin_galois_prop_lem_710 E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
