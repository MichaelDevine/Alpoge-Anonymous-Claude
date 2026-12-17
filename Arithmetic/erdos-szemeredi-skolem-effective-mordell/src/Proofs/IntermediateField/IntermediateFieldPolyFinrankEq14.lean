module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly58

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField aux_sym_5167.V AuxNs3019.AuxNs6255

namespace AuxNs6487

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem aux_eq_lem_1887 (hM : AuxNs6188 G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem aux_lem_142 (hM : AuxNs6188 G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem poly_lem (hM : AuxNs6188 G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := aux_lem_142 hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), aux_eq_lem_1887 hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def toAuxStruct27 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem alg_hom_aeval_eq_lem_8 : (algebraMap k⟮t⟯ K).comp (toAuxStruct27 k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toAuxStruct27]
  · simp [toAuxStruct27]

theorem eq_zero_of_poly_lem_21 (hM : AuxNs6188 G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra aux_sym_8036
  have hinj : Function.Injective (toAuxStruct27 k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, alg_hom_aeval_eq_lem_8] at this
    exact this
  have hq : r.map (toAuxStruct27 k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (toAuxStruct27 k t)) = 0 := by
    rw [aeval_def, eval₂_map, alg_hom_aeval_eq_lem_8]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [poly_lem hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem poly_alg_hom_ne_zero_lem_13 (hM : AuxNs6188 G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := aux_lem_142 hM
  let S : Subalgebra k⟮t⟯ K :=
    { carrier := {g | ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
        aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y}
      mul_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, P₁ * P₂, ?_⟩
        rw [eval₂_mul, ← h₁, ← h₂, map_mul]
        ring
      one_mem' := ⟨1, one_ne_zero, 1, by simp⟩
      add_mem' := by
        rintro a b ⟨Q₁, hQ₁, P₁, h₁⟩ ⟨Q₂, hQ₂, P₂, h₂⟩
        refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, C Q₂ * P₁ + C Q₁ * P₂, ?_⟩
        rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← h₁, ← h₂, map_mul]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        ring
      zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      algebraMap_mem' := by
        intro c
        obtain ⟨r, s, hc⟩ := (mem_adjoin_simple_iff k (c : K)).mp c.2
        show ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
          aeval t Q * (c : K) = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y
        by_cases hs : aeval t s = 0
        · exact ⟨1, one_ne_zero, 0, by simp [hc, hs]⟩
        · refine ⟨s, fun h => hs (by simp [h]), C r, ?_⟩
          rw [hc, eval₂_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          field_simp }
  have hy : y ∈ S := ⟨1, one_ne_zero, X, by simp⟩
  have htop : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ y).isAlgebraic,
      aux_eq_lem_1887 hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem poly_le_lem_132 (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
    ∃ (e : ℕ) (q : R[X]), (C G.leadingCoeff ^ e * p - q * G).natDegree < G.natDegree := by
  induction n with
  | zero => exact fun p hp => ⟨0, 0, by simpa using hp.trans_lt hG⟩
  | succ n ih =>
    intro p hp
    by_cases hlt : p.natDegree < G.natDegree
    · exact ⟨0, 0, by simpa using hlt⟩
    rw [not_lt] at hlt
    set d := p.natDegree with hd
    set p' := C G.leadingCoeff * p - C p.leadingCoeff * (G * X ^ (d - G.natDegree)) with hp'
    have hle : p'.natDegree ≤ d := by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
      refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_pow_le (R := R) (d - G.natDegree)
      omega
    have hcoeff : p'.coeff d = 0 := by
      rw [hp', coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
      split_ifs with h
      · rw [show d - (d - G.natDegree) = G.natDegree by omega, coeff_natDegree]
        exact sub_eq_zero.mpr (mul_comm _ _)
      · omega
    obtain ⟨e, q, h⟩ := ih p' ((natDegree_le_pred hle hcoeff).trans (by omega))
    refine ⟨e + 1, q + C G.leadingCoeff ^ e * C p.leadingCoeff * X ^ (d - G.natDegree), ?_⟩
    convert h using 2
    rw [hp']
    ring

end Pseudo

section Coeffs
variable {k F : Type} [Field k] [Field F]

def polyFinsetCoeffDef_24 [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem aux_lem_381 {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem coeff_mem_of_poly_subring_lem_4 [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ polyFinsetCoeffDef_24 p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact aux_lem_381 (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem aux_eq_lem_5312 (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem poly_eq_of_subring_coeff_lem_2 (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => aux_eq_lem_5312 A _ (h n))

theorem sum_eq_of_poly_finset_lem {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem aux_sym_12 (z : AuxStruct13 k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [AuxStruct13.val]

theorem eq_of_poly_lem_294 (z : AuxStruct13 k F) (p : z.A[X]) : polyCoeffSumDef_6 z (p.map z.A.subtype) = p.map z.φ := by
  unfold polyCoeffSumDef_6
  simp only [coeff_map, Subring.coe_subtype, aux_sym_12]
  apply sum_eq_of_poly_finset_lem
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem aux_lem_15903 (z : AuxStruct13 k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, eq_of_poly_lem_294]
  apply sum_eq_of_poly_finset_lem
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem of_poly_lem_291 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem aux_sym_8031 (hM : AuxNs6188 G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (h_step_6257 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have aux_sym_8921 : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have h_step_41509 : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := poly_le_lem_132 G₁ (aux_sym_8921 ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with h_step_19755
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply eq_zero_of_poly_lem_21 hM
    · rw [natDegree_map_eq_of_injective hinj, ← aux_sym_8921]
      exact hr
    · rw [eval₂_map, h_step_19755, eval₂_sub, eval₂_mul, eval₂_mul, hp, h_step_41509, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, h_step_19755, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, h_step_6257, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (aux_sym_4379 : D →+* K) (aux_sym_7362 : D →+* F) (b : D)

def localizationRingHomSubmonoidDef (hb : aux_sym_4379 b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := aux_sym_4379) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {aux_sym_4379 aux_sym_7362 b}

theorem alg_hom_eq_lem_203 (hb : aux_sym_4379 b ≠ 0) (p : D) : localizationRingHomSubmonoidDef aux_sym_4379 b hb (algebraMap D _ p) = aux_sym_4379 p :=
  IsLocalization.lift_eq _ _

theorem eq_zero_of_localization_lem (hK : aux_sym_4379 b ≠ 0) (hF : aux_sym_7362 b ≠ 0) (aux_sym_5181 : ∀ p, aux_sym_4379 p = 0 → aux_sym_7362 p = 0)
    (x : Localization.Away b) (hx : localizationRingHomSubmonoidDef aux_sym_4379 b hK x = 0) : localizationRingHomSubmonoidDef aux_sym_7362 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (localizationRingHomSubmonoidDef aux_sym_4379 b hK) hs
  have h2 := congrArg (localizationRingHomSubmonoidDef aux_sym_7362 b hF) hs
  rw [map_mul, alg_hom_eq_lem_203, alg_hom_eq_lem_203] at h1 h2
  rw [hx, zero_mul] at h1
  rw [aux_sym_5181 p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def idealRingHomDef_15 (hK : aux_sym_4379 b ≠ 0) (hF : aux_sym_7362 b ≠ 0) (aux_sym_5181 : ∀ p, aux_sym_4379 p = 0 → aux_sym_7362 p = 0) : AuxStruct13 K F where
  A := (localizationRingHomSubmonoidDef aux_sym_4379 b hK).range
  φ := (Ideal.Quotient.lift _ (localizationRingHomSubmonoidDef aux_sym_7362 b hF) fun x hx => eq_zero_of_localization_lem hK hF aux_sym_5181 x hx).comp
    (RingHom.quotientKerEquivRange (localizationRingHomSubmonoidDef aux_sym_4379 b hK)).symm.toRingHom

variable (hK : aux_sym_4379 b ≠ 0) (hF : aux_sym_7362 b ≠ 0) (aux_sym_5181 : ∀ p, aux_sym_4379 p = 0 → aux_sym_7362 p = 0)

theorem aux_eq_lem_16460 (p : D) : (idealRingHomDef_15 hK hF aux_sym_5181).val (aux_sym_4379 p) = aux_sym_7362 p := by
  have hx := alg_hom_eq_lem_203 hK p
  have hmem : aux_sym_4379 p ∈ (idealRingHomDef_15 hK hF aux_sym_5181).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (localizationRingHomSubmonoidDef aux_sym_4379 b hK)).symm ⟨aux_sym_4379 p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [AuxStruct13.val]
  split_ifs
  change Ideal.Quotient.lift _ (localizationRingHomSubmonoidDef aux_sym_7362 b hF) (fun x hx => eq_zero_of_localization_lem hK hF aux_sym_5181 x hx)
    ((RingHom.quotientKerEquivRange (localizationRingHomSubmonoidDef aux_sym_4379 b hK)).symm ⟨aux_sym_4379 p, hmem⟩) = aux_sym_7362 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact alg_hom_eq_lem_203 hF p

theorem aux_mem_lem_1429 (p : D) : aux_sym_4379 p ∈ (idealRingHomDef_15 hK hF aux_sym_5181).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem aux_mem_lem_1442 {g : K} {p : D} (h : aux_sym_4379 p = aux_sym_4379 b * g) : g ∈ (idealRingHomDef_15 hK hF aux_sym_5181).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end AuxNs6487

open AuxNs6487 in
theorem aux_lem_2627 : AuxNs6487 := by
  intro k K _ _ _ _ G t y hM Γ h_step_40567
  classical
  choose Q hQ P hP using poly_alg_hom_ne_zero_lem_13 hM
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with h_step_46911
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr h_step_41509
  set H := ℓ * ∏ g ∈ Γ, Q g with h_step_41540
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with h_step_33335
  set B := ℓ * W with h_step_18648
  have aux_sym_6184 : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [h_step_18648, h_step_33335, h_step_41540]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with h_step_50861
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [h_step_18648, h_step_33335, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [h_step_50861, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (h_step_40567 ∪ polyFinsetCoeffDef_24 G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => polyFinsetCoeffDef_24 (N g)) with h_step_34017
  refine ⟨Γ₀, B, fun c hc => by simp [h_step_34017, hc], aux_sym_6184, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [h_step_34017, hi]
    · simp [h_step_34017, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' h_step_6257 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := poly_eq_of_subring_coeff_lem_2 z₀.A G (coeff_mem_of_poly_subring_lem_4 fun c hc => hmem c (by simp [h_step_34017, hc]))
  obtain ⟨W₁, hW₁⟩ := aux_eq_lem_5312 z₀.A W (aux_lem_381 fun c hc => hmem c (by simp [h_step_34017, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    poly_eq_of_subring_coeff_lem_2 z₀.A _ (coeff_mem_of_poly_subring_lem_4 fun c hc => hmem c (by
      simp only [h_step_34017, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set aux_sym_4379 : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with h_step_21951
  set aux_sym_7362 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with h_step_43884
  have h_step_31115 : ∀ p : z₀.A[X][X], aux_sym_4379 p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have h_step_31502 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, h_step_18648, h_step_46911, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : aux_sym_4379 (C b₁) ≠ 0 := by
    rw [h_step_21951, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_step_31502]
    intro h
    exact aux_sym_6184.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : aux_sym_7362 (C b₁) ≠ 0 := by
    rw [h_step_43884, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← eq_of_poly_lem_294, h_step_31502]
    exact hBt
  have aux_sym_5181 : ∀ p, aux_sym_4379 p = 0 → aux_sym_7362 p = 0 := fun p hp =>
    aux_sym_8031 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← of_poly_lem_291, ← aux_lem_15903, hG₁]; exact h_step_6257)
      (fun h => hF (by rw [h_step_43884, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), aux_sym_4379 (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ aux_sym_7362 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [h_step_21951], ?_⟩
    rw [h_step_43884, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← aux_sym_12]
  have aux_sym_3171 : Over (idealRingHomDef_15 hK hF aux_sym_5181) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨aux_mem_lem_1429 hK hF aux_sym_5181 _, aux_eq_lem_16460 hK hF aux_sym_5181 _⟩
  refine ⟨idealRingHomDef_15 hK hF aux_sym_5181, ⟨fun g hg => ?_, fun q => ?_⟩, aux_sym_3171, ?_, ?_⟩
  · obtain ⟨N₁, h_step_17834⟩ := hN₁ g hg
    apply aux_mem_lem_1442 hK hF aux_sym_5181 (p := N₁)
    rw [h_step_31115, h_step_17834, hN g hg, h_step_21951, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_step_31502]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (aux_sym_3171 _ (hz₀.2 q)).1
  · have h := aux_eq_lem_16460 hK hF aux_sym_5181 (C X)
    rwa [show aux_sym_4379 (C X) = t by simp [h_step_21951], show aux_sym_7362 (C X) = t' by simp [h_step_43884]] at h
  · have h := aux_eq_lem_16460 hK hF aux_sym_5181 X
    rwa [show aux_sym_4379 X = y by simp [h_step_21951], show aux_sym_7362 X = y' by simp [h_step_43884]] at h

end aux_sym_5167.aux_sym_9420
