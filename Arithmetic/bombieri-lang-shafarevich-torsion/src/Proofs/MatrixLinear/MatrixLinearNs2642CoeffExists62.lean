import Proofs.PolynomialRings.FHom

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace ProjectiveVarieties.F.MatrixLinearNs2642
variable {N : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem coeff_exists_lem_62 (φ : A →+* B) (m : ℕ) (f : CombinatoricsGraphNs8 N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) := by
  ext α
  simp [coeff_map, coeff_homogeneousComponent, apply_ite φ]
theorem lift {φ : A →+* B} {m : ℕ} {g : CombinatoricsGraphNs8 N B} (h : g.IsHomogeneous m) (r : g ∈ Set.range (map φ)) : ∃ f : CombinatoricsGraphNs8 N A, f.IsHomogeneous m ∧ map φ f = g :=
  let ⟨f, e⟩ := r
  ⟨_, homogeneousComponent_isHomogeneous m f, by rw [coeff_exists_lem_62, e, homogeneousComponent_of_mem h, ite_eq_left rfl]⟩
theorem ideal_mem_lem_228 {I : Ideal (CombinatoricsGraphNs8 N A)} {f : CombinatoricsGraphNs8 N A} (h : ∀ m, homogeneousComponent m f ∈ I) : f ∈ I := f.sum_homogeneousComponent ▸ sum_mem fun m _ => h m
theorem matrix_linear_mem_of_ideal_lem_46 (φ : A →+* B) {I : Ideal (CombinatoricsGraphNs8 N A)} (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.map (map φ), ∀ m, homogeneousComponent m f ∈ I.map (map φ) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := B)
  have e : I.map (map φ) = Ideal.span {g | ∃ f ∈ I, ∃ m, map φ (homogeneousComponent m f) = g} := le_antisymm
    (Ideal.map_le_iff_le_comap.2 fun f p => ideal_mem_lem_228 fun m => Ideal.subset_span ⟨f, p, m, rfl⟩) (Ideal.span_le.2 (by
      rintro _ ⟨f, p, m, rfl⟩
      exact Ideal.mem_map_of_mem _ (h f p m)))
  rw [e]
  refine fun f p m => (decomposition.decompose'_apply f m) ▸ Ideal.homogeneous_span (homogeneousSubmodule (Fin N) B) _ ?_ m p
  rintro _ ⟨f, -, m, rfl⟩
  exact ⟨m, (homogeneousComponent_isHomogeneous m f).map φ⟩
theorem sum_iff_lem {φ : A →+* B} (s : Function.Surjective φ) {π : A} (k : RingHom.ker φ = Ideal.span {π}) (I : Ideal (CombinatoricsGraphNs8 N A)) :
    (I.map (map φ)).comap (map φ) = I ⊔ Ideal.span {C π} := by
  rw [Ideal.comap_map_of_surjective _ (map_surjective φ s), ← RingHom.ker_eq_comap_bot, ker_map, k, Ideal.map_span, Set.image_singleton]
theorem complexAnalyticDef_6 {D : Type} [CommRing D] (φ : A →+* B) (ψ : B →+* D) (I : Ideal (CombinatoricsGraphNs8 N A)) : (I.map (map φ)).map (map ψ) = I.map (map (ψ.comp φ)) :=
  (I.map_map _ _).trans (congrArg I.map (RingHom.ext (map_map φ ψ)))
theorem convex_measure_le_lem_1360 {I P : Ideal (CombinatoricsGraphNs8 N A)} (p : P.IsPrime) (h : I ≤ P) {l : Fin N} (n : X l ∉ P) : IsAbsExistsPred10 I ≤ P := fun _ m =>
  let ⟨e, q⟩ := m l
  (p.mem_or_mem (h q)).resolve_left fun r => n (p.mem_of_pow_mem e r)
theorem convex_measure_mem_lem_12 {R : Type} [CommRing R] {J : Ideal R} {t f : R} : f ∈ J ⊔ Ideal.span {t} ↔ ∃ g, f - t * g ∈ J := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact exists_congr fun g => ⟨fun ⟨u, m, e⟩ => by rwa [← e, mul_comm, add_sub_cancel_left], fun m => ⟨_, m, by ring⟩⟩
theorem nat_deg_exists_lem {R : Type} [CommRing R] {J P : Ideal R} {t x a h : R} (p : P.IsPrime) (le : J ⊔ Ideal.span {t} ≤ P) (c : ∀ f, t * f ∈ J → f ∈ J)
    (s : ∀ f ∈ P, ∃ E : ℕ, x ^ E * (a * f) ∈ J ⊔ Ideal.span {t}) (n : h ∉ P) (j : ℕ) (f w : R) (m : h * f - t ^ j * w ∈ J) : ∃ (E : ℕ) (g : R), x ^ E * a ^ j * f - t ^ j * g ∈ J := by
  induction j generalizing f w with
  | zero => exact ⟨0, f, by simp⟩
  | succ j ih =>
    obtain ⟨E, q⟩ := s f ((p.mem_or_mem (le (convex_measure_mem_lem_12.2 ⟨t ^ j * w, by rwa [← mul_assoc, ← pow_succ']⟩))).resolve_left n)
    obtain ⟨f', q⟩ := convex_measure_mem_lem_12.1 q
    obtain ⟨E', g, r⟩ := ih f' (x ^ E * a * w) (c _ (by convert sub_mem (J.mul_mem_left (x ^ E * a) m) (J.mul_mem_left h q) using 1; ring))
    exact ⟨E + E', g, by convert add_mem (J.mul_mem_left (x ^ E' * a ^ j) q) (J.mul_mem_left t r) using 1; ring⟩
theorem tac_step_30 {k : Type} [Field k] {φ : A →+* k} (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective φ) {π : A} (ke : RingHom.ker φ = Ideal.span {π}) {J P : Ideal (CombinatoricsGraphNs8 N A)}
    (matrix_eq_zero_lem_168 : ∀ f ∈ J, ∀ m, homogeneousComponent m f ∈ J) (c : ∀ f, C π * f ∈ J → f ∈ J) (p : P.IsPrime) (hP : ∀ f ∈ P, ∀ m, homogeneousComponent m f ∈ P)
    (le : J ⊔ Ideal.span {C π} ≤ P) {l : Fin N} (n : X l ∉ P) {e e₀ : ℕ} {a : Fin N → CombinatoricsGraphNs8 N A}
    (ha : ∀ l, (a l).IsHomogeneous e ∧ X l ^ e - a l ∈ P ∧ ∀ f ∈ P, IsSaturated (J ⊔ Ideal.span {C π}) (a l * f)) (reg : IsIdealExistsPred80 e₀ (P.map (map φ)))
    (IsPolynomialRingsIffPred36 : ∀ m, ∃ j₀, ∀ (f h : CombinatoricsGraphNs8 N A) (j : ℕ), f.IsHomogeneous m → f ∉ J ⊔ Ideal.span {C π} → h ∉ P → h * f ∈ J ⊔ Ideal.span {C π ^ j} → j ≤ j₀) :
    P = IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) := by
  refine le_antisymm (fun f₀ m => ideal_mem_lem_228 (I := IsAbsExistsPred10 _) fun m₀ l₀ => ⟨e₀, by_contra fun ho => ?_⟩) (convex_measure_le_lem_1360 p le n)
  have mvpoly_poly_eq_lem_1628 : ∀ f, map φ f ∈ P.map (map φ) → f ∈ P := fun f q => ((sum_iff_lem mvpoly_poly_ideal_mem_lem_34 ke P).trans (sup_eq_left.2 (le_sup_right.trans le))).le q
  have matrix_linear_eq_lem_6810 : ∀ E j : ℕ, X l ^ E * a l ^ j ∉ P := fun E j q => n ((p.mem_or_mem q).elim (p.mem_of_pow_mem E) fun r =>
    p.mem_of_pow_mem e (by simpa using add_mem (ha l).2.1 (p.mem_of_pow_mem j r)))
  have val_lt_lem_128 : ∀ (j : ℕ) f, C π ^ j * f ∈ J → f ∈ J := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun f q => c f (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨j₀, hj⟩ := IsPolynomialRingsIffPred36 (e₀ + m₀)
  suffices k : ∀ j : ℕ, ∃ f h w : CombinatoricsGraphNs8 N A, f.IsHomogeneous (e₀ + m₀) ∧ f ∉ J ⊔ Ideal.span {C π} ∧ h ∉ P ∧ h * f - C π ^ (j + 1) * w ∈ J by
    obtain ⟨f, h, w, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := k j₀
    exact (hj f h _ a1 a2 a3 (convex_measure_mem_lem_12.2 ⟨w, polynomial_rings_le_lem_1128⟩)).not_gt j₀.lt_succ_self
  intro j
  induction j with
  | zero =>
    obtain ⟨E, q⟩ := (ha l).2.2 _ (P.mul_mem_left (X l₀ ^ e₀) (hP f₀ m m₀)) l
    obtain ⟨w, q⟩ := convex_measure_mem_lem_12.1 q
    exact ⟨_, _, w, (isHomogeneous_X_pow l₀ e₀).mul (homogeneousComponent_isHomogeneous m₀ f₀), ho, matrix_linear_eq_lem_6810 E 1, by rwa [zero_add, pow_one, pow_one, mul_assoc]⟩
  | succ j ih =>
    obtain ⟨f, h, w, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := ih
    choose E' g' hg using fun i => nat_deg_exists_lem p le c (fun f q => (ha i).2.2 f q i) a3 _ f w polynomial_rings_le_lem_1128
    obtain ⟨E, hE⟩ := Finite.exists_le E'
    obtain ⟨b, hb⟩ : ∃ b : Fin N → CombinatoricsGraphNs8 N A, ∀ i, b i = X i ^ E * a i ^ (j + 1) := ⟨_, fun _ => rfl⟩
    have mvpoly_poly_eq_lem_1986 : ∀ i, X i ^ (E + e * (j + 1)) - b i ∈ P := fun i => by
      rw [hb, pow_add, ← mul_sub, pow_mul]
      exact P.mul_mem_left _ (P.mem_of_dvd (sub_dvd_pow_sub_pow _ _ _) (ha i).2.1)
    choose g g1 g2 using fun i => show ∃ g : CombinatoricsGraphNs8 N A, g.IsHomogeneous (E + e * (j + 1) + (e₀ + m₀)) ∧ b i * f - C π ^ (j + 1) * g ∈ J from by
      have := matrix_eq_zero_lem_168 _ (J.mul_mem_left (X i ^ (E - E' i)) (hg i)) (E + e * (j + 1) + (e₀ + m₀))
      rw [mul_sub, ← mul_assoc, ← mul_assoc, pow_sub_mul_pow _ (hE i), mul_left_comm, map_sub, ← map_pow, homogeneousComponent_C_mul, map_pow,
        homogeneousComponent_of_mem (((isHomogeneous_X_pow i E).mul ((ha i).1.pow _)).mul a1), ite_eq_left rfl, ← hb] at this
      exact ⟨_, homogeneousComponent_isHomogeneous _ _, this⟩
    obtain ⟨G, CoreArithmeticNs3954, G2⟩ := (reg _ le_self_add).2 _ (fun i => map φ (g i)) (fun i => (g1 i).map φ) fun i i' _ => ⟨0, by
      have q : b i' * g i - b i * g i' ∈ P := le (Ideal.mem_sup_left (val_lt_lem_128 (j + 1) _ (by
        convert sub_mem (J.mul_mem_left (b i) (g2 i')) (J.mul_mem_left (b i') (g2 i)) using 1; ring)))
      have : X i' ^ (E + e * (j + 1)) * g i - X i ^ (E + e * (j + 1)) * g i' ∈ P := by
        convert add_mem q (sub_mem (P.mul_mem_right (g i) (mvpoly_poly_eq_lem_1986 i')) (P.mul_mem_right (g i') (mvpoly_poly_eq_lem_1986 i))) using 1; ring
      simpa using Ideal.mem_map_of_mem (map φ) this⟩
    obtain ⟨G, ArtinGaloisNs2546, rfl⟩ := lift CoreArithmeticNs3954 (map_surjective φ mvpoly_poly_ideal_mem_lem_34 G)
    have q : g l - X l ^ (E + e * (j + 1)) * G ∈ P := convex_measure_le_lem_1360 p le_rfl n fun i => (G2 l i).imp fun r q => mvpoly_poly_eq_lem_1628 _ (by simpa using q)
    obtain ⟨E₁, q⟩ := (ha l).2.2 (g l - b l * G) (by convert add_mem q (P.mul_mem_right G (mvpoly_poly_eq_lem_1986 l)) using 1; ring) l
    obtain ⟨w', q⟩ := convex_measure_mem_lem_12.1 q
    have hh := IsHomogeneous.sub a1 (ArtinGaloisNs2546.C_mul (π ^ (j + 1)))
    rw [C_pow] at hh
    refine ⟨f - C π ^ (j + 1) * G, X l ^ (E₁ + E) * a l ^ (j + 2), w', hh, fun r => a2 ?_, matrix_linear_eq_lem_6810 (E₁ + E) (j + 2), ?_⟩
    · obtain ⟨u, r⟩ := convex_measure_mem_lem_12.1 r
      exact convex_measure_mem_lem_12.2 ⟨u + C π ^ j * G, by convert r using 1; ring⟩
    · convert add_mem (J.mul_mem_left (X l ^ E₁ * a l) (g2 l)) (J.mul_mem_left (C π ^ (j + 1)) q) using 1
      rw [hb]
      ring

variable {k : Type} [Field k] {J : Type}
theorem ideal_iff_lem_110 (φ : A →+* B) (G : J → CombinatoricsGraphNs8 N A) : gen (complexAnalyticDef_134 φ G) = (gen G).map (map φ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem matrix_linear_eq_lem_8384 (φ : A →+* B) {c : ℕ} {G : J → CombinatoricsGraphNs8 N A} (h : IdealStruct78 c G) : IdealStruct78 c (complexAnalyticDef_134 φ G) := fun k _ ψ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k (ψ.comp φ) x ⟨o.1, fun f m => (eval₂_map φ x ψ f).symm.trans (o.2 _ ((ideal_iff_lem_110 φ G).ge (Ideal.mem_map_of_mem _ m)))⟩
  refine ⟨ι, κ, map φ u, fun j => (ideal_iff_lem_110 φ (G ∘ ι)).ge ((map_mul (map φ) u (G j)) ▸ Ideal.mem_map_of_mem _ (a j)), ?_⟩
  rwa [show mvpolyPolyMvpolyDef (complexAnalyticDef_134 φ G) ι κ = map φ (mvpolyPolyMvpolyDef G ι κ) from ((RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun i j => pderiv_map.symm))).symm,
    ← map_mul, eval₂_map]
theorem matrix_linear_eq_of_ideal_lem_66 (φ : A →+* B) (ψ : B →+* k) (I : Ideal (CombinatoricsGraphNs8 N A)) {x : Fin N → k} (h : ∀ f ∈ I.map (map φ), eval₂ ψ x f = 0) :
    (∀ f ∈ I, eval₂ (ψ.comp φ) x f = 0) ∧ tangent_2 I (ψ.comp φ) x = tangent_2 (I.map (map φ)) ψ x := by
  refine ⟨fun f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), Set.ext fun w => ⟨fun t f m => ?_, fun t f m => ?_⟩⟩
  · induction m using Submodule.span_induction with
    | mem g q =>
      obtain ⟨g, q, rfl⟩ := q
      simpa only [pderiv_map, eval₂_map] using t g q
    | zero => simp
    | add a b _ _ p q => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, p, q, add_zero]
    | smul a b m q =>
      simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, h b m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, q, mul_zero]
  · simpa only [pderiv_map, eval₂_map] using t _ (Ideal.mem_map_of_mem _ m)
theorem tac_step_34 [IsAlgClosed k] (O : ValuationSubring k) : IsAlgClosed (IsLocalRing.ResidueField O) := IsAlgClosed.of_exists_root _ fun p mvpolyPolyDef_182 ir => by
  obtain ⟨q, rfl, d, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.map_surjective _ IsLocalRing.residue_surjective p) mvpolyPolyDef_182
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k q (d.trans_ne (Polynomial.degree_pos_of_irreducible ir).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral O x from ⟨q, m, hx⟩)
  refine ⟨IsLocalRing.residue O y, ?_⟩
  rw [Polynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective O k), Polynomial.coe_aeval_eq_eval] at hx
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
theorem IsConvexMeasureExistsPred2 [IsAlgClosed k] {I : Ideal (CombinatoricsGraphNs8 N k)} {k' : Type} [Field k'] {φ : k →+* k'} {x : Fin N → k'} (h : ArtinGaloisNs2186 I φ x) : ∃ y, ArtinGaloisNs2186 I (RingHom.id k) y := by
  by_contra n
  refine h.1 (funext fun l => ?_)
  have : X l ∈ I.radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) I).le (mem_vanishingIdeal_iff.2 fun y m => by_contra fun q =>
    n ⟨y, fun z => q (by simp [z]), m⟩)
  obtain ⟨r, m⟩ := this
  exact eq_zero_of_pow_eq_zero (n := r) (by simpa using h.2 _ m)
theorem mvpolyPolySumDef {P : Ideal (CombinatoricsGraphNs8 N k)} (p : P.IsPrime) {l : Fin N} (n : X l ∉ P) : ∃ (L : Type) (_ : Field L) (φ : k →+* L) (x : Fin N → L), ArtinGaloisNs2186 P φ x := by
  let ψ := (algebraMap _ (FractionRing (CombinatoricsGraphNs8 N k ⧸ P))).comp (Ideal.Quotient.mk P)
  have z : ∀ f, ψ f = 0 ↔ f ∈ P := fun f => (map_eq_zero_iff _ (IsFractionRing.injective (CombinatoricsGraphNs8 N k ⧸ P) _)).trans Ideal.Quotient.eq_zero_iff_mem
  exact ⟨_, inferInstance, ψ.comp C, fun i => ψ (X i), fun e => n ((z _).1 (congrFun e l)), fun f m => (map_mvPolynomial_eq_eval₂ ψ f).symm.trans ((z f).2 m)⟩

theorem matrix_linear_eq_lem_4656 : PolynomialRingsStruct168 → IsIdealExistsPred64 → IsIdealExistsPred82 → FixedDegree := by
  intro _ norm_le_lem_972 IsPolynomialRingsIffPred36 N n K _ _ O π I val_iff_lem_160 ir matrix_linear_le_lem_2338 polynomialRingsDef_692 ho sj P pt
  have k := IsPolynomialRingsIffPred36 N n K O π I val_iff_lem_160 ir matrix_linear_le_lem_2338 polynomialRingsDef_692 ho sj P pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  obtain ⟨e₀, reg⟩ := norm_le_lem_972 N _ _ (MatrixLinearNs2642.matrix_linear_mem_of_ideal_lem_46 (IsLocalRing.residue O) hP)
  refine MatrixLinearNs2642.tac_step_30 (J := I.comap (map O.subtype)) IsLocalRing.residue_surjective (IsLocalRing.ker_residue.trans ir.maximalIdeal_eq)
    (fun f m j => Ideal.mem_comap.2 ((MatrixLinearNs2642.coeff_exists_lem_62 O.subtype j f).symm ▸ ho _ m j)) (fun f m => ?_) p hP le hl ha reg k
  rw [Ideal.mem_comap, map_mul, map_C] at m
  exact (I.unit_mul_mem_iff_mem ((IsUnit.mk0 _ fun z => ir.ne_zero (Subtype.ext z)).map C)).1 m

open IsLocalRing in
theorem ideal_eq_lem_284 : PolynomialRingsStruct168 → IsPolynomialRingsEqPred1696 → MatrixLinearNs30 → FixedDegree → IsIdealPrimeEqPred2 → IsMvpolyPolyAbsNeZeroPred := by
  intro o matrixLinearDef_900 sp cl pu N n K _ _ O π I val_iff_lem_160 ir matrix_linear_le_lem_2338 polynomialRingsDef_692 ho sj _ k _ φ
  have fb : ∀ {k₁ k₂ : Type} [Field k₁] [Field k₂] (ψ : k₁ →+* k₂) (T : Ideal (CombinatoricsGraphNs8 N k₁)), (T.map (map ψ)).comap (map ψ) = T ∧ IsAbsExistsPred10 (T.map (map ψ)) = (IsAbsExistsPred10 T).map (map ψ) :=
    fun {k₁ k₂} _ _ ψ T => by
      let _ := ψ.toAlgebra
      exact (o.field N k₁ k₂ T).imp_right And.left
  obtain ⟨J, matrix_eq_zero_lem_168⟩ : ∃ J, J = I.comap (map O.subtype) := ⟨_, rfl⟩
  have h_step_hyp_54684 : J.map (map O.subtype) = I := matrix_eq_zero_lem_168 ▸ (o.closure N K K O O (RingHom.id O) I fun _ => rfl).1
  have hj : Hom J := matrix_eq_zero_lem_168 ▸ fun f m j => Ideal.mem_comap.2 ((coeff_exists_lem_62 O.subtype j f).symm ▸ ho _ m j)
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have sc := matrixLinearDef_900 N n K O π I val_iff_lem_160 ir matrix_linear_le_lem_2338 polynomialRingsDef_692 ho sj q G (hG.trans matrix_eq_zero_lem_168)
  rw [← matrix_eq_zero_lem_168] at sj ⊢
  by_cases i : RingHom.ker φ = ⊥
  · obtain ⟨ψ, rfl⟩ : ∃ ψ : K →+* k, ψ.comp O.subtype = φ :=
      ⟨IsFractionRing.lift ((RingHom.injective_iff_ker_eq_bot φ).2 i), RingHom.ext (IsFractionRing.lift_algebraMap ((RingHom.injective_iff_ker_eq_bot φ).2 i))⟩
    obtain ⟨P, p, h, -⟩ := matrix_linear_le_lem_2338.integral k ψ
    rw [← complexAnalyticDef_6, h_step_hyp_54684]
    exact (Ideal.ext h : P = IsAbsExistsPred10 _) ▸ p
  have : IsLocalHom φ := ⟨fun a u => by_contra fun z => u.ne_zero ((eq_maximalIdeal ((RingHom.ker_isPrime φ).isMaximal i)).ge z)⟩
  obtain ⟨O', h', lo⟩ := exists_factor_valuationRing ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  obtain ⟨f, lo, hf⟩ : ∃ f : O →+* O', IsLocalHom f ∧ ∀ x, (f x : AlgebraicClosure K) = algebraMap K _ x := ⟨_, lo, fun _ => rfl⟩
  have := tac_step_34 O'
  rw [← ResidueField.lift_comp_residue φ, ← complexAnalyticDef_6, (fb _ _).2]
  refine pu N _ _ k (ResidueField.map f) _ _ ?_
  rw [← (fb _ _).2, complexAnalyticDef_6, ResidueField.map_comp_residue]
  obtain ⟨y, hy⟩ : ∃ y, ArtinGaloisNs2186 (J.map (map ((residue O').comp f))) (RingHom.id _) y := by
    obtain ⟨P, p, h, h1⟩ := matrix_linear_le_lem_2338.integral _ (algebraMap K (AlgebraicClosure K))
    obtain ⟨l, hl⟩ : ∃ l, X l ∉ P := by_contra fun z => p.ne_top ((Ideal.eq_top_iff_one P).2 ((h 1).2 fun l =>
      (z ⟨l, fun m => X_ne_zero l (h1 _ m (isHomogeneous_X _ l))⟩).elim))
    obtain ⟨L, _, ψ, x, x0, hx⟩ := mvpolyPolySumDef p hl
    obtain ⟨k', _, φ', x', z, hz⟩ := o.proper N O' L (ψ.comp O'.subtype) x x0
    refine IsConvexMeasureExistsPred2 (φ := φ') ⟨z, fun g m => (Ideal.map_le_iff_le_comap (K := RingHom.ker (eval₂Hom φ' x'))).2 (fun g m => ideal_mem_lem_228 fun j => ?_) m⟩
    have := hz _ j ((homogeneousComponent_isHomogeneous j g).map f) (by
      have := hx (map _ (map O.subtype (homogeneousComponent j g))) ((h _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h_step_hyp_54684.le (Ideal.mem_map_of_mem _ (hj g m j))))⟩)
      rw [eval₂_map, eval₂_map] at this
      rw [eval₂_map]
      rwa [show (ψ.comp O'.subtype).comp f = (ψ.comp (algebraMap K _)).comp O.subtype from RingHom.ext fun a => congrArg ψ (hf a)])
    rw [eval₂_map] at this
    exact (eval₂_map _ _ _ _).trans this
  have h_le_hyp_10430 := (ideal_iff_lem_110 ((residue O').comp f) G).trans (congrArg _ hG)
  obtain ⟨P, pt⟩ := sp N _ _ _ _ y (h_le_hyp_10430.symm ▸ matrix_linear_mem_of_ideal_lem_46 _ hj) (matrix_linear_eq_lem_8384 _ sc) (h_le_hyp_10430.symm ▸ hy)
  rw [h_le_hyp_10430] at pt
  obtain ⟨p, hP, le, ⟨l, hl⟩, e, a, ha⟩ := pt
  suffices hle : P ≤ IsAbsExistsPred10 (J.map (map ((residue O').comp f))) from (congrArg Ideal.IsPrime (le_antisymm hle (convex_measure_le_lem_1360 p le hl))).mp p
  intro F m
  classical
  choose s hs using residue_surjective (R := O')
  let K' := IntermediateField.adjoin K ((fun c => (s c : AlgebraicClosure K)) '' ↑(F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs))
  have : FiniteDimensional K K' := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring K', ∀ x, x ∈ V ↔ x.1 ∈ O' := ⟨O'.comap K'.val.toRingHom, fun _ => Iff.rfl⟩
  let ι : V →+* O' := (K'.val.toRingHom.comp V.subtype).codRestrict O' fun x => (hV _).1 x.2
  let g : O →+* V := ((algebraMap K K').comp O.subtype).codRestrict V fun x => (hV _).2 ((congrArg (· ∈ O') (hf x)).mp (f x).2)
  have polynomial_rings_eq_lem_4404 : ((residue O').comp ι).comp g = (residue O').comp f := congrArg (residue O').comp (RingHom.ext fun x => Subtype.ext (hf x).symm : ι.comp g = f)
  have un : ∀ {L : Type} [Field L] (W : ValuationSubring L) (x : W), IsUnit x ↔ x.1 ≠ 0 ∧ x.1⁻¹ ∈ W := fun W x =>
    ⟨fun u => let ⟨y, e⟩ := u.exists_right_inv; have e' : x.1 * y.1 = 1 := congrArg Subtype.val e
      ⟨left_ne_zero_of_mul_eq_one e', eq_inv_of_mul_eq_one_right e' ▸ y.2⟩, fun ⟨z, m⟩ => .of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ z))⟩
  have : IsLocalHom ι := ⟨fun x u => (un V x).2 ⟨fun z => ((un O' _).1 u).1 (congrArg Subtype.val z), (hV _).2 ((un O' _).1 u).2⟩⟩
  have IsMvpolyPolyDerivEqPred2 : IsDiscreteValuationRing V := by
    rcases (o.val_fld_6310.2 K').1 V with t | ⟨v, t⟩
    · refine (ir.not_isUnit (lo.1 π ((un O' _).2 ?_))).elim
      rw [hf]
      exact ⟨(map_ne_zero _).2 fun z => ir.ne_zero (Subtype.ext z), (hV (algebraMap K K' π)⁻¹).1 (t.ge trivial)⟩
    · rw [t]
      infer_instance
  obtain ⟨ϖ, h_step_hyp_50162⟩ := IsDiscreteValuationRing.exists_irreducible V
  have h_step_hyp_43616 : (I.map (map (algebraMap K K'))).comap (map V.subtype) = J.map (map g) := matrix_eq_zero_lem_168 ▸ (o.closure N K K' O V g I fun _ => rfl).2
  have ce : ∀ u, map ((residue O').comp ι) u ∈ J.map (map ((residue O').comp f)) ↔ u ∈ J.map (map g) ⊔ Ideal.span {C ϖ} := fun u => by
    rw [← sum_iff_lem residue_surjective (ker_residue.trans h_step_hyp_50162.maximalIdeal_eq), ← polynomial_rings_eq_lem_4404, ← complexAnalyticDef_6, ← ResidueField.map_comp_residue, ← complexAnalyticDef_6, ← map_map, ← Ideal.mem_comap, (fb _ _).1]
    rfl
  have polynomial_rings_eq_lem_3886 : ∀ u : CombinatoricsGraphNs8 N _, u.coeffs ⊆ (F.coeffs ∪ Finset.univ.biUnion fun l => (a l).coeffs) → u ∈ Set.range (map ((residue O').comp ι)) := fun u h =>
    mem_range_map_iff_coeffs_subset.2 fun c m => ⟨⟨⟨s c, IntermediateField.subset_adjoin _ _ ⟨c, h m, rfl⟩⟩, (hV _).2 (s c).2⟩, hs c⟩
  obtain ⟨F', hF⟩ := polynomial_rings_eq_lem_3886 F Finset.subset_union_left
  choose a' a1 a2 using fun l => lift (ha l).1 (polynomial_rings_eq_lem_3886 _ ((Finset.subset_biUnion_of_mem (fun l => (a l).coeffs) (Finset.mem_univ l)).trans Finset.subset_union_right))
  have c := cl N n K' V ϖ (I.map (map (algebraMap K K'))) IsMvpolyPolyDerivEqPred2 h_step_hyp_50162 ⟨fun k _ ψ => (complexAnalyticDef_6 _ ψ I).symm ▸ matrix_linear_le_lem_2338.integral k _, fun k _ ψ x z h =>
      (matrix_linear_eq_of_ideal_lem_66 _ ψ I h).2 ▸ matrix_linear_le_lem_2338.smooth k _ x z (matrix_linear_eq_of_ideal_lem_66 _ ψ I h).1⟩ (by rw [(fb _ _).2, polynomialRingsDef_692]) (matrix_linear_mem_of_ideal_lem_46 _ ho)
    (h_step_hyp_43616.symm ▸ fun k _ ψ x z h => (matrix_linear_eq_of_ideal_lem_66 g ψ J h).2 ▸ sj k _ x z (matrix_linear_eq_of_ideal_lem_66 g ψ J h).1) (P.comap (map ((residue O').comp ι)))
  rw [h_step_hyp_43616] at c
  replace c := (c ⟨p.comap _, fun u m j => Ideal.mem_comap.2 ((coeff_exists_lem_62 ((residue O').comp ι) j u).symm ▸ hP _ m j), fun u m => le ((ce u).2 m), ⟨l, fun m => hl (by simpa using m)⟩, e, a',
    fun l => ⟨a1 l, Ideal.mem_comap.2 (by rw [map_sub, map_pow, map_X, a2]; exact (ha l).2.1), fun u m i => ((ha l).2.2 _ m i).imp fun r t => (ce _).1 (by
      rwa [map_mul, map_mul, map_pow, map_X, a2])⟩⟩).le (show F' ∈ _ from Ideal.mem_comap.2 (hF.symm ▸ m))
  exact fun i => (c i).imp fun r t => by simpa only [map_mul, map_pow, map_X, hF] using (ce _).2 t

end ProjectiveVarieties.F.MatrixLinearNs2642
