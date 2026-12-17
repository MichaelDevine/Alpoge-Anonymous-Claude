module
public import Proofs.MvPolynomial.MvpolyMatrixFinrank15
public import Proofs.MvPolynomial.MvpolyPolyMatrixIff3
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs1820

open MvPolynomial

section aux_sym_8613

variable {ι R : Type} [CommRing R]

def aux_sym_7374 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ Finset.range (N + 1), X i₀ ^ (N - d) * homogeneousComponent d P

theorem of_mvpoly_lem_149 (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    (aux_sym_7374 i₀ N P).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro d hd
  have hd' : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow i₀ (N - d)).mul (homogeneousComponent_isHomogeneous d P)
  rwa [Nat.sub_add_cancel hd'] at h

theorem aeval_of_mvpoly_lem_16 {S : Type} [CommRing S] [Algebra R S] (i₀ : ι) {N : ℕ} {P : MvPolynomial ι R}
    (hN : P.totalDegree ≤ N) (v : ι → S) (aux_sym_6589 : v i₀ = 1) : aeval v (aux_sym_7374 i₀ N P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp only [aux_sym_7374, map_sum, map_mul, map_pow, aeval_X, aux_sym_6589, one_pow, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hN), Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro d hd
  rw [homogeneousComponent_eq_zero d P (by simp at hd; omega), map_zero]

theorem eq_of_mvpoly_ring_hom_lem_29 {R' : Type} [CommRing R'] (f : R →+* R') (d : ℕ) (P : MvPolynomial ι R) :
    map f (homogeneousComponent d P) = homogeneousComponent d (map f P) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem eq_of_mvpoly_ring_hom_lem_46 {R' : Type} [CommRing R'] (f : R →+* R') (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    map f (aux_sym_7374 i₀ N P) = aux_sym_7374 i₀ N (map f P) := by
  simp only [aux_sym_7374, map_sum, map_mul, map_pow, map_X, eq_of_mvpoly_ring_hom_lem_29]

end aux_sym_8613

section Cone

variable {ι : Type}

theorem poly_coeff_of_mvpoly_lem_3 {L E : Type} [CommRing L] [CommRing E] (f : L →+* E) (v : ι → E) (P : MvPolynomial ι L)
    (d : ℕ) : (eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P).coeff d =
      eval₂ f v (homogeneousComponent d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hP : homogeneousComponent d (monomial m r) = if m.degree = d then monomial m r else 0 := by
      ext n
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hmn : m = n
      · subst hmn
        by_cases h : m.degree = d <;> simp [h, coeff_monomial]
      · by_cases h : m.degree = d <;> simp [h, hmn, coeff_monomial]
    have aux_sym_8921 : m.degree = ∑ i ∈ m.support, m i := rfl
    have aux_sym_8200 : (m.prod fun c e => (Polynomial.X * Polynomial.C (v c)) ^ e) =
        Polynomial.C (m.prod fun c e => v c ^ e) * Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
        ← map_prod, aux_sym_8921]
      ring
    rw [hP, eval₂_monomial, aux_sym_8200, RingHom.comp_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.degree = d
    · rw [if_pos h.symm, if_pos h, eval₂_monomial]
    · rw [if_neg (Ne.symm h), if_neg h, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]

theorem alg_hom_eval_iff_of_mvpoly_lem_2 {L E : Type} [Field L] [Field E] (f : L →+* E) (v : ι → E)
    (I : Ideal (MvPolynomial ι L)) (hhom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I)
    (hrel : ∀ P d, P.IsHomogeneous d → (eval₂ f v P = 0 ↔ P ∈ I)) (P : MvPolynomial ι L) :
    eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P = 0 ↔
      P ∈ I := by
  classical
  set Q := eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P with hQ
  have aux_sym_5060 : eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P =
      algebraMap (Polynomial E) (RatFunc E) Q := by
    rw [hQ, eval₂_comp_left]
    congr 1
    funext c
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [aux_sym_5060, map_eq_zero_iff _ (RatFunc.algebraMap_injective E)]
  constructor
  · intro h0
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ => (hrel _ d (homogeneousComponent_isHomogeneous d P)).1 ?_
    rw [← poly_coeff_of_mvpoly_lem_3, ← hQ, h0, Polynomial.coeff_zero]
  · intro hP
    ext d
    rw [Polynomial.coeff_zero, hQ, poly_coeff_of_mvpoly_lem_3]
    exact (hrel _ d (homogeneousComponent_isHomogeneous d P)).2 (hhom P hP d)

end Cone

section Constants

variable {ι : Type}

theorem mem_of_intermediate_field_alg_hom_lem_5 (L : IntermediateField ℚ aux_sym_7787) (c : aux_sym_7787)
    (h : ∀ σ : aux_sym_7787 ≃ₐ[ℚ] aux_sym_7787, (∀ l ∈ L, σ l = l) → σ c = c) : c ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun l hl => by simpa using (mem_fixingSubgroup_iff _).1 hσ l hl

theorem aux_mem_lem_1580 (L : IntermediateField ℚ aux_sym_7787) (G : Set (MvPolynomial ι aux_sym_7787)) (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L)
    (σ : aux_sym_7787 →+* aux_sym_7787) (hσ : ∀ l ∈ L, σ l = l) : ∀ P ∈ Ideal.span G, map σ P ∈ Ideal.span G := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    have h : map σ P = P := by
      ext m
      rw [coeff_map, hσ _ (hG P hP m)]
    rw [h]
    exact Ideal.subset_span hP
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul a P _ hP => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hP

theorem mem_of_intermediate_field_mvpoly_lem {E : Type} [Field E] [Algebra aux_sym_7787 E] (L : IntermediateField ℚ aux_sym_7787) (x : ι → E) (i₀ : ι)
    (hx₀ : x i₀ = 1) (I : Ideal (MvPolynomial ι aux_sym_7787)) (hI : ∀ P d, P.IsHomogeneous d → (aeval x P = 0 ↔ P ∈ I))
    (hstab : ∀ σ : aux_sym_7787 →+* aux_sym_7787, (∀ l ∈ L, σ l = l) → ∀ P ∈ I, map σ P ∈ I) (r s : MvPolynomial ι L) (c : aux_sym_7787)
    (hs : aeval x (map (algebraMap L aux_sym_7787) s) ≠ 0)
    (h : aeval x (map (algebraMap L aux_sym_7787) r) = algebraMap aux_sym_7787 E c * aeval x (map (algebraMap L aux_sym_7787) s)) :
    c ∈ L := by
  classical
  set a := algebraMap L aux_sym_7787
  set P : MvPolynomial ι aux_sym_7787 := map a r - C c * map a s with h_step_45036
  have hP0 : aeval x P = 0 := by simp [h_step_45036, h, aeval_C]
  set N := P.totalDegree
  have hH : aux_sym_7374 i₀ N P ∈ I :=
    (hI _ N (of_mvpoly_lem_149 i₀ N P)).1 (by rw [aeval_of_mvpoly_lem_16 i₀ le_rfl x hx₀, hP0])
  apply mem_of_intermediate_field_alg_hom_lem_5 L c
  intro σ hσ
  have hσ' : ∀ l ∈ L, (σ : aux_sym_7787 →+* aux_sym_7787) l = l := hσ
  have h_step_27075 := hstab _ hσ' _ hH
  rw [eq_of_mvpoly_ring_hom_lem_46] at h_step_27075
  have aux_sym_8921 : (map (σ : aux_sym_7787 →+* aux_sym_7787) P).totalDegree ≤ N :=
    totalDegree_le_of_support_subset (support_map_subset _ _)
  have h0 := (hI _ N (of_mvpoly_lem_149 i₀ N _)).2 h_step_27075
  rw [aeval_of_mvpoly_lem_16 i₀ aux_sym_8921 x hx₀] at h0
  have h_step_35766 : (σ : aux_sym_7787 →+* aux_sym_7787).comp a = a := by
    ext l
    exact hσ l l.2
  have h_step_28034 : map (σ : aux_sym_7787 →+* aux_sym_7787) P = map a r - C (σ c) * map a s := by
    simp only [h_step_45036, map_sub, map_mul, map_C, map_map, h_step_35766]
    rfl
  rw [h_step_28034] at h0
  simp only [map_sub, map_mul, aeval_C] at h0
  rw [h] at h0
  have h1 : (algebraMap aux_sym_7787 E c - algebraMap aux_sym_7787 E (σ c)) * aeval x (map a s) = 0 := by
    rw [← h0]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((algebraMap aux_sym_7787 E).injective (sub_eq_zero.1 h2)).symm
  · exact absurd h2 hs

end Constants

section Field

def intermediateFieldRingHomDef_3 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) : K →+* E where
  toFun k := (hK k).choose
  map_one' := e.injective (by rw [(hK 1).choose_spec, map_one]; rfl)
  map_mul' k l := e.injective (by rw [map_mul, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)
  map_zero' := e.injective (by rw [(hK 0).choose_spec, map_zero]; rfl)
  map_add' k l := e.injective (by rw [map_add, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)

theorem eq_of_intermediate_field_ring_hom_lem_2 {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) (k : K) : e (intermediateFieldRingHomDef_3 e K hK k) = k :=
  (hK k).choose_spec

end Field

section Relations

variable [Algebra aux_sym_7787 ℂ] {g M : ℕ}

theorem alg_hom_complex_iff_of_mvpoly_lem (τ : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Field L] (a : L →+* aux_sym_7787)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    P ∈ mvpolyMatrixIdealDef_10 L ((algebraMap aux_sym_7787 ℂ).comp a) τ M ↔
      map a P ∈ mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M := by
  simp only [mvpolyMatrixIdealDef_10, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_assoc]

theorem alg_hom_complex_of_intermediate_field_lem (τ : Matrix (Fin g) (Fin g) ℂ) (L : IntermediateField ℚ aux_sym_7787)
    (G : Set (MvPolynomial (aux_sym_10374 g M) aux_sym_7787))
    (hgen : Ideal.span G = mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M)
    (hC : mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M ≤
      Ideal.map (map (algebraMap aux_sym_7787 ℂ)) (mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M))
    (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L) :
    mvpolyMatrixIdealDef_3 L ((algebraMap aux_sym_7787 ℂ).comp (algebraMap L aux_sym_7787)) τ M := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [mvpolyMatrixIdealDef_10, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  · refine hC.trans ?_
    rw [← hgen, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    have h_step_36023 : (P.coeffs : Set aux_sym_7787) ⊆ Set.range (algebraMap L aux_sym_7787) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hG P hP m⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mem_range_map_iff_coeffs_subset.2 h_step_36023
    rw [map_map]
    apply Ideal.mem_map_of_mem
    rw [alg_hom_complex_iff_of_mvpoly_lem, ← hgen]
    exact Ideal.subset_span hP

end Relations

theorem aux_lem_5322 (hgen : mvpolyMatrixIdealDef_9) : auxDef_10844 := by
  intro h_step_31441 h_step_38448 _ g M hM τ hEven hτ E _ _ x hx hg S
  classical
  obtain ⟨aux_sym_8036, -, -, h_step_39047, -, hdiff⟩ := h_step_31441 g M hM τ hEven hτ
  have h_step_42995 := hgen g M τ hg hM hτ aux_sym_8036 h_step_39047 fun c => (hdiff c).1
  obtain ⟨G, hG⟩ : (mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M).FG := IsNoetherian.noetherian _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : aux_sym_10374 g M → aux_sym_7787, ringHomComplexDef_4 (algebraMap aux_sym_7787 ℂ) (matrixComplexDef_138 M τ) y₀ := by
    obtain ⟨y₀, hy₀⟩ := hτ.2 M 0 hM
    have hper : aux_sym_5201 τ 0 = 0 := by
      funext j
      simp [aux_sym_5201, Matrix.mulVec, dotProduct]
    rw [hper] at hy₀
    exact ⟨y₀, hy₀⟩
  obtain ⟨κ, hκ⟩ := hy₀
  obtain ⟨h_step_10285, h_step_48321⟩ : ∃ ζ : aux_sym_7787, IsPrimitiveRoot ζ (M ^ 2) := by
    haveI : NeZero ((M ^ 2 : ℕ) : aux_sym_7787) := ⟨by exact_mod_cast (pow_pos hM 2).ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (M ^ 2) aux_sym_7787)
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (pow_pos hM 2)).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩
  have hrep : ∀ e : E, ∃ r t : MvPolynomial (aux_sym_10374 g M) aux_sym_7787, e = aeval x r / aeval x t := fun e =>
    (IntermediateField.mem_adjoin_range_iff (F := aux_sym_7787) x e).1 (hx.1 ▸ IntermediateField.mem_top)
  choose num den hnd using hrep
  let T : Finset aux_sym_7787 := G.biUnion coeffs ∪ Finset.univ.image y₀ ∪ {h_step_10285} ∪
    S.biUnion fun e => (num e).coeffs ∪ (den e).coeffs
  let L : IntermediateField ℚ aux_sym_7787 := IntermediateField.adjoin ℚ (T : Set aux_sym_7787)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  haveI : NumberField L := {}
  have hT : ∀ c ∈ T, c ∈ L := fun c hc => IntermediateField.subset_adjoin ℚ _ hc
  have h_step_30665 : ∀ P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787, (∀ c ∈ P.coeffs, c ∈ T) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases h0 : P.coeff m = 0
    · rw [h0]
      exact zero_mem _
    · exact hT _ (hP _ (coeff_mem_coeffs m h0))
  have hlift : ∀ P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787, (∀ m, P.coeff m ∈ L) →
      ∃ P' : MvPolynomial (aux_sym_10374 g M) L, map (algebraMap L aux_sym_7787) P' = P := by
    intro P hP
    have h_step_36023 : (P.coeffs : Set aux_sym_7787) ⊆ Set.range (algebraMap L aux_sym_7787) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    exact mem_range_map_iff_coeffs_subset.2 h_step_36023
  have h_step_52494 : ∀ P ∈ (G : Set (MvPolynomial (aux_sym_10374 g M) aux_sym_7787)), ∀ m, P.coeff m ∈ L := fun P hP =>
    h_step_30665 P fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨P, hP, hc⟩)))
  letI h_step_24922 : Algebra L (RatFunc E) :=
    ((algebraMap E (RatFunc E)).comp ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787))).toAlgebra
  let ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] RatFunc E :=
    aeval fun c => RatFunc.X * algebraMap E (RatFunc E) (x c)
  have hcone : mvpolyMatrixRingHomDef_8 L ((algebraMap aux_sym_7787 ℂ).comp (algebraMap L aux_sym_7787)) τ M (RatFunc E) ρ := by
    ext P
    rw [RingHom.mem_ker]
    refine alg_hom_eval_iff_of_mvpoly_lem_2 ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x _ ?_ ?_ P
    · intro P hP d
      exact aux_lem_3337 g M hg L _ τ hτ.1 P hP d
    · intro P d h_step_28935
      rw [alg_hom_complex_iff_of_mvpoly_lem, ← hx.2.2 _ d (h_step_28935.map _), aeval_def, eval₂_map]
  have h_step_28292 : ∀ c, ρ (X c) / ρ (X (aux_sym_5276 hM)) = algebraMap E (RatFunc E) (x c) := by
    intro c
    simp only [ρ, aeval_X, hx.2.1, map_one, mul_one]
    exact mul_div_cancel_left₀ _ RatFunc.X_ne_zero
  have hi : (fun c => ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : aux_sym_10374 g M))) =
      fun c => algebraMap E (RatFunc E) (x c) := funext h_step_28292
  have h_step_16734 : ∀ k ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ r t : MvPolynomial (aux_sym_10374 g M) L,
      k = algebraMap E (RatFunc E) (eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x r) /
        algebraMap E (RatFunc E) (eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x t) := by
    intro k hk
    rw [intermediateFieldMvpolyAlgHomDef_5, hi] at hk
    obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := L) _ k).1 hk
    refine ⟨r, t, ?_⟩
    rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
    rfl
  have hK : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ b, algebraMap E (RatFunc E) b = k := by
    rintro ⟨k, hk⟩
    obtain ⟨r, t, rfl⟩ := h_step_16734 k hk
    exact ⟨_, map_div₀ _ _ _⟩
  let ψ : intermediateFieldMvpolyAlgHomDef_5 hM ρ →+* E := intermediateFieldRingHomDef_3 (algebraMap E (RatFunc E)) _ hK
  have hψ : ∀ k, algebraMap E (RatFunc E) (ψ k) = k := eq_of_intermediate_field_ring_hom_lem_2 _ _ hK
  have h_step_12703 : ψ.comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) = (algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787) := by
    ext l
    apply (algebraMap E (RatFunc E)).injective
    rw [RingHom.comp_apply, hψ]
    rfl
  have h_step_10311 : ∀ c, ψ (auxDef_13540 hM ρ c) = x c := by
    intro c
    apply (algebraMap E (RatFunc E)).injective
    rw [hψ]
    exact h_step_28292 c
  have h_step_42183 : ∀ P : MvPolynomial (aux_sym_10374 g M) L,
      ψ (aeval (auxDef_13540 hM ρ) P) = eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x P := by
    intro P
    rw [aeval_def, eval₂_comp_left, h_step_12703]
    congr 1
    funext c
    exact h_step_10311 c
  have h_step_914 : AuxNs3603 (algebraMap L aux_sym_7787) ψ := by
    refine h_step_38448 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) E (algebraMap L aux_sym_7787) ψ ?_ h_step_12703 ?_
    · intro k hk
      have hint : IsIntegral aux_sym_7787 (ψ k) := by
        obtain ⟨p, aux_sym_6094, hp⟩ := hk
        refine ⟨p.map (algebraMap L aux_sym_7787), aux_sym_6094.map _, ?_⟩
        rw [Polynomial.eval₂_map, ← h_step_12703, ← Polynomial.hom_eval₂, hp, map_zero]
      obtain ⟨c, hc⟩ : ψ k ∈ (algebraMap aux_sym_7787 E).range :=
        minpoly.mem_range_of_degree_eq_one (A := aux_sym_7787) (x := ψ k)
          (IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 (minpoly.irreducible hint))
      obtain ⟨r, t, aux_sym_1417⟩ := h_step_16734 k k.2
      have h_step_20450 : ψ k = eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x r /
          eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x t := by
        apply (algebraMap E (RatFunc E)).injective
        rw [hψ, map_div₀]
        exact aux_sym_1417
      by_cases ht : eval₂ ((algebraMap aux_sym_7787 E).comp (algebraMap L aux_sym_7787)) x t = 0
      · rw [ht, div_zero] at h_step_20450
        exact ⟨0, ψ.injective (by rw [h_step_20450, map_zero, map_zero])⟩
      · have aux_sym_10160 : c ∈ L := by
          refine mem_of_intermediate_field_mvpoly_lem L x (aux_sym_5276 hM) hx.2.1 _ (fun P d hP => hx.2.2 P d hP) ?_ r t c ?_ ?_
          · intro σ hσ P hP
            rw [← hG] at hP ⊢
            exact aux_mem_lem_1580 L _ h_step_52494 σ hσ P hP
          · rwa [aeval_def, eval₂_map]
          · rw [aeval_def, eval₂_map, aeval_def, eval₂_map]
            exact ((eq_div_iff ht).1 (hc.trans h_step_20450)).symm
        refine ⟨⟨c, aux_sym_10160⟩, ψ.injective ?_⟩
        rw [← RingHom.comp_apply ψ, h_step_12703]
        exact hc
    · rw [eq_top_iff, ← hx.1]
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨auxDef_13540 hM ρ c, h_step_10311 c⟩
  have hS : (S : Set E) ⊆ Set.range ψ := by
    intro e he
    have hmem : ∀ c ∈ (num e).coeffs ∪ (den e).coeffs, c ∈ T := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hc⟩)
    obtain ⟨r, hr⟩ := hlift _ (h_step_30665 _ fun c hc => hmem c (Finset.mem_union_left _ hc))
    obtain ⟨t, ht⟩ := hlift _ (h_step_30665 _ fun c hc => hmem c (Finset.mem_union_right _ hc))
    refine ⟨aeval (auxDef_13540 hM ρ) r / aeval (auxDef_13540 hM ρ) t, ?_⟩
    rw [map_div₀, h_step_42183, h_step_42183]
    conv_rhs => rw [hnd e, ← hr, ← ht, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have h_step_50794 : h_step_10285 ∈ L := hT _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hyL : ∀ c, y₀ c ∈ L := fun c =>
    hT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ c)))))
  refine ⟨L, inferInstance, inferInstance, algebraMap L aux_sym_7787, fun c => ⟨y₀ c, hyL c⟩, RatFunc E, inferInstance,
    h_step_24922, ρ, ψ, ⟨κ, hκ⟩, ⟨⟨h_step_10285, h_step_50794⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L aux_sym_7787) h_step_48321
      (algebraMap L aux_sym_7787).injective⟩,
    alg_hom_complex_of_intermediate_field_lem τ L _ hG h_step_42995 h_step_52494, hcone, h_step_914, hS, h_step_10311⟩

end aux_sym_5167.aux_sym_6953.Dual.AuxNs1820

namespace aux_sym_5167.aux_sym_6953.Dual

public theorem aux_lem_8690 : auxDef_10844 :=
  AuxNs1820.aux_lem_5322 AuxNs1820.aux_lem_15383

end aux_sym_5167.aux_sym_6953.Dual
