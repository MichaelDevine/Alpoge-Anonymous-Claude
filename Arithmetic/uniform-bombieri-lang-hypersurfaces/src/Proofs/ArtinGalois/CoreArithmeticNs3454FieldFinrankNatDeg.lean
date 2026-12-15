module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisField

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField Arithmetic2.V Corollaries.Curves

namespace ArtinGaloisFieldNs8

section Field
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

theorem finrank_nat_deg_abs_lt_lem (hM : IsModel G t y) : adjoin (↥k⟮t⟯) {y} = ⊤ := by
  have h := adjoin_simple_adjoin_simple k t y
  rw [hM.adjoin_eq] at h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : IntermediateField k K) := IntermediateField.mem_top
  rw [← h] at hx
  exact hx

theorem matrix_linear_eq_lem_48 (hM : IsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem nat_deg_le_of_finrank_lem (hM : IsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := matrix_linear_eq_lem_48 hM
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ y), finrank_nat_deg_abs_lt_lem hM,
    IntermediateField.finrank_top', hM.natDegree_eq]

def toGeneralPosition (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t : K) : k[X] →+* k⟮t⟯ :=
  (aeval (AdjoinSimple.gen k t)).toRingHom

theorem poly_nat_deg_eq_zero_lem : (algebraMap k⟮t⟯ K).comp (toGeneralPosition k t) = (aeval t).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [toGeneralPosition]
  · simp [toGeneralPosition]

theorem artin_galois_eq_zero_of_nat_deg_lem_6 (hM : IsModel G t y) {r : k[X][X]} (hr : r.natDegree < G.natDegree)
    (h : r.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0) : r = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have hinj : Function.Injective (toGeneralPosition k t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    apply (transcendental_iff.mp hM.transcendental) p
    have := congrArg (algebraMap k⟮t⟯ K) hp
    rw [map_zero, ← RingHom.comp_apply, poly_nat_deg_eq_zero_lem] at this
    exact this
  have hq : r.map (toGeneralPosition k t) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hy : aeval y (r.map (toGeneralPosition k t)) = 0 := by
    rw [aeval_def, eval₂_map, poly_nat_deg_eq_zero_lem]
    exact h
  have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hq hy)
  rw [nat_deg_le_of_finrank_lem hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem artin_galois_eq_lem_4636 (hM : IsModel G t y) (g : K) : ∃ Q : k[X], Q ≠ 0 ∧ ∃ P : k[X][X],
    aeval t Q * g = P.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y := by
  have := matrix_linear_eq_lem_48 hM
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
      finrank_nat_deg_abs_lt_lem hM, top_toSubalgebra]
  have hg : g ∈ Algebra.adjoin k⟮t⟯ {y} := htop ▸ Algebra.mem_top
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy) hg

end Field

section Pseudo
variable {R : Type} [CommRing R]

theorem nat_deg_exists_lem_28 (G : R[X]) (hG : 0 < G.natDegree) (n : ℕ) : ∀ p : R[X], p.natDegree ≤ n →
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

def IsSuppCoeffMemPred4 [DecidableEq k] (p : k[X][X]) : Finset k := p.support.biUnion fun i => (p.coeff i).coeffs

theorem witt_subspace_mem_of_submodule_lem {A : Subring k} {p : k[X]} (h : ∀ c ∈ p.coeffs, c ∈ A) (j : ℕ) : p.coeff j ∈ A := by
  by_cases hj : p.coeff j = 0
  · rw [hj]
    exact A.zero_mem
  · exact h _ (coeff_mem_coeffs hj)

theorem coeff_mem_lem_208 [DecidableEq k] {A : Subring k} {p : k[X][X]} (h : ∀ c ∈ IsSuppCoeffMemPred4 p, c ∈ A) (i j : ℕ) :
    (p.coeff i).coeff j ∈ A := by
  by_cases hi : p.coeff i = 0
  · rw [hi, coeff_zero]
    exact A.zero_mem
  · exact witt_subspace_mem_of_submodule_lem (fun c hc => h c (Finset.mem_biUnion.mpr ⟨i, mem_support_iff.mpr hi, hc⟩)) j

theorem witt_subspace_exists_of_supp_lem (A : Subring k) (p : k[X]) (h : ∀ j, p.coeff j ∈ A) : ∃ q : A[X], q.map A.subtype = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => ⟨⟨_, h n⟩, rfl⟩)

theorem artin_galois_eq_of_coeff_lem_12 (A : Subring k) (p : k[X][X]) (h : ∀ i j, (p.coeff i).coeff j ∈ A) :
    ∃ q : A[X][X], q.map (mapRingHom A.subtype) = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun n => witt_subspace_exists_of_supp_lem A _ (h n))

theorem sum_mem_of_coeff_lem {R : Type} [Semiring R] (s : Finset ℕ) (f : ℕ → R) (q : R[X]) (hs : ∀ i ∉ s, f i = 0)
    (hq : ∀ i, q.coeff i = f i) : ∑ i ∈ s, monomial i (f i) = q := by
  ext n
  rw [finsetSum_coeff, hq]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hs n h).symm

theorem matrix_linear_eq_lem_10 (z : CoreArithmeticNs62 k F) (a : z.A) : z.val (a : k) = z.φ a := by
  simp [CoreArithmeticNs62.val]

theorem supp_coeff_eq_zero_lem_4 (z : CoreArithmeticNs62 k F) (p : z.A[X]) : suppCoeffSumDef_12 z (p.map z.A.subtype) = p.map z.φ := by
  unfold suppCoeffSumDef_12
  simp only [coeff_map, Subring.coe_subtype, matrix_linear_eq_lem_10]
  apply sum_mem_of_coeff_lem
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, Subring.coe_subtype, ZeroMemClass.coe_eq_zero] at hi
    rw [hi, map_zero]
  · intro i
    rw [coeff_map]

theorem artin_galois_le_of_mvpoly_poly_lem_30 (z : CoreArithmeticNs62 k F) (p : z.A[X][X]) :
    spec z (p.map (mapRingHom z.A.subtype)) = p.map (mapRingHom z.φ) := by
  unfold spec
  simp only [coeff_map, coe_mapRingHom, supp_coeff_eq_zero_lem_4]
  apply sum_mem_of_coeff_lem
  · intro i hi
    rw [mem_support_iff, not_not, coeff_map, coe_mapRingHom,
      Polynomial.map_eq_zero_iff (Subring.subtype_injective _)] at hi
    rw [hi, Polynomial.map_zero]
  · intro i
    rw [coeff_map, coe_mapRingHom]

theorem poly_eq_lem_362 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : S) (p : R[X][X]) :
    (p.map (mapRingHom f)).evalEval x y = p.eval₂ (eval₂RingHom f x) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval, eval_map]

end Coeffs

section Kernel
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] {G : k[X][X]} {t y : K}

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_94 (hM : IsModel G t y) {A : Type} [CommRing A] {ι : A →+* k} (hι : Function.Injective ι)
    (φ : A →+* F) {G₁ : A[X][X]} (hG₁ : G₁.map (mapRingHom ι) = G) {t' y' : F}
    (h_le_hyp_1668 : G₁.eval₂ (eval₂RingHom φ t') y' = 0) (hℓ : G₁.leadingCoeff.eval₂ φ t' ≠ 0) (p : A[X][X])
    (hp : p.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0) :
    p.eval₂ (eval₂RingHom φ t') y' = 0 := by
  have hinj : Function.Injective (mapRingHom ι) := map_injective ι hι
  have IsPolyCoeffNatDegLePred6 : G₁.natDegree = G.natDegree := by rw [← hG₁, natDegree_map_eq_of_injective hinj]
  have h_ne_zero_hyp_1506 : G₁.eval₂ ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom ι)) y = 0 := by
    rw [← eval₂_map, hG₁]
    exact hM.root
  obtain ⟨e, q, hr⟩ := nat_deg_exists_lem_28 G₁ (IsPolyCoeffNatDegLePred6 ▸ hM.natDegree_pos) p.natDegree p le_rfl
  set r := C G₁.leadingCoeff ^ e * p - q * G₁ with h_step_hyp_22344
  have hr0 : r.map (mapRingHom ι) = 0 := by
    apply artin_galois_eq_zero_of_nat_deg_lem_6 hM
    · rw [natDegree_map_eq_of_injective hinj, ← IsPolyCoeffNatDegLePred6]
      exact hr
    · rw [eval₂_map, h_step_hyp_22344, eval₂_sub, eval₂_mul, eval₂_mul, hp, h_ne_zero_hyp_1506, mul_zero, mul_zero, sub_zero]
  rw [Polynomial.map_eq_zero_iff hinj, h_step_hyp_22344, sub_eq_zero] at hr0
  have h := congrArg (eval₂ (eval₂RingHom φ t') y') hr0
  rw [eval₂_mul, eval₂_mul, h_le_hyp_1668, mul_zero, eval₂_pow, eval₂_C, coe_eval₂RingHom] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hℓ)

end Kernel

section Loc
variable {D K F : Type} [CommRing D] [Field K] [Field F] (mvpolyPolyMvpolyDef_164 : D →+* K) (artin_galois_eventually_lem_124 : D →+* F) (b : D)

def artinGaloisDef_816 (hb : mvpolyPolyMvpolyDef_164 b ≠ 0) : Localization.Away b →+* K :=
  IsLocalization.lift (M := Submonoid.powers b) (g := mvpolyPolyMvpolyDef_164) fun s => by
    obtain ⟨n, hn⟩ := s.2
    rw [← hn, map_pow]
    exact (pow_ne_zero n hb).isUnit

variable {mvpolyPolyMvpolyDef_164 artin_galois_eventually_lem_124 b}

theorem artin_galois_ne_zero_lem_434 (hb : mvpolyPolyMvpolyDef_164 b ≠ 0) (p : D) : artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hb (algebraMap D _ p) = mvpolyPolyMvpolyDef_164 p :=
  IsLocalization.lift_eq _ _

theorem artin_galois_eq_zero_lem_34 (hK : mvpolyPolyMvpolyDef_164 b ≠ 0) (hF : artin_galois_eventually_lem_124 b ≠ 0) (det_exists_lem_30 : ∀ p, mvpolyPolyMvpolyDef_164 p = 0 → artin_galois_eventually_lem_124 p = 0)
    (x : Localization.Away b) (hx : artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK x = 0) : artinGaloisDef_816 artin_galois_eventually_lem_124 b hF x = 0 := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers b) x
  have h1 := congrArg (artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK) hs
  have h2 := congrArg (artinGaloisDef_816 artin_galois_eventually_lem_124 b hF) hs
  rw [map_mul, artin_galois_ne_zero_lem_434, artin_galois_ne_zero_lem_434] at h1 h2
  rw [hx, zero_mul] at h1
  rw [det_exists_lem_30 p h1.symm] at h2
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, map_pow] at h2
  exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hF)

def artinGaloisDef_1086 (hK : mvpolyPolyMvpolyDef_164 b ≠ 0) (hF : artin_galois_eventually_lem_124 b ≠ 0) (det_exists_lem_30 : ∀ p, mvpolyPolyMvpolyDef_164 p = 0 → artin_galois_eventually_lem_124 p = 0) : CoreArithmeticNs62 K F where
  A := (artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK).range
  φ := (Ideal.Quotient.lift _ (artinGaloisDef_816 artin_galois_eventually_lem_124 b hF) fun x hx => artin_galois_eq_zero_lem_34 hK hF det_exists_lem_30 x hx).comp
    (RingHom.quotientKerEquivRange (artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK)).symm.toRingHom

variable (hK : mvpolyPolyMvpolyDef_164 b ≠ 0) (hF : artin_galois_eventually_lem_124 b ≠ 0) (det_exists_lem_30 : ∀ p, mvpolyPolyMvpolyDef_164 p = 0 → artin_galois_eventually_lem_124 p = 0)

theorem artin_galois_eq_lem_10464 (p : D) : (artinGaloisDef_1086 hK hF det_exists_lem_30).val (mvpolyPolyMvpolyDef_164 p) = artin_galois_eventually_lem_124 p := by
  have hx := artin_galois_ne_zero_lem_434 hK p
  have hmem : mvpolyPolyMvpolyDef_164 p ∈ (artinGaloisDef_1086 hK hF det_exists_lem_30).A := ⟨_, hx⟩
  have hsymm : (RingHom.quotientKerEquivRange (artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK)).symm ⟨mvpolyPolyMvpolyDef_164 p, hmem⟩ =
      Ideal.Quotient.mk _ (algebraMap D _ p) := by
    rw [RingEquiv.symm_apply_eq]
    exact Subtype.ext hx.symm
  rw [CoreArithmeticNs62.val]
  split_ifs
  change Ideal.Quotient.lift _ (artinGaloisDef_816 artin_galois_eventually_lem_124 b hF) (fun x hx => artin_galois_eq_zero_lem_34 hK hF det_exists_lem_30 x hx)
    ((RingHom.quotientKerEquivRange (artinGaloisDef_816 mvpolyPolyMvpolyDef_164 b hK)).symm ⟨mvpolyPolyMvpolyDef_164 p, hmem⟩) = artin_galois_eventually_lem_124 p
  rw [hsymm, Ideal.Quotient.lift_mk]
  exact artin_galois_ne_zero_lem_434 hF p

theorem artin_galois_mem_lem_726 (p : D) : mvpolyPolyMvpolyDef_164 p ∈ (artinGaloisDef_1086 hK hF det_exists_lem_30).A :=
  ⟨algebraMap D _ p, IsLocalization.lift_eq _ _⟩

theorem artin_galois_mem_lem_732 {g : K} {p : D} (h : mvpolyPolyMvpolyDef_164 p = mvpolyPolyMvpolyDef_164 b * g) : g ∈ (artinGaloisDef_1086 hK hF det_exists_lem_30).A :=
  ⟨IsLocalization.mk' _ p (⟨b, Submonoid.mem_powers b⟩ : Submonoid.powers b),
    (IsLocalization.lift_mk'_spec _ _ _ _).mpr h⟩

end Loc

end ArtinGaloisFieldNs8

open ArtinGaloisFieldNs8 in
theorem artin_galois_ne_zero_lem_74 : ArtinGaloisFieldNs8 := by
  intro k K _ _ _ _ G t y hM Γ h_step_hyp_45954
  classical
  choose Q hQ P hP using artin_galois_eq_lem_4636 hM
  have h_ne_zero_hyp_1506 : G ≠ 0 := by
    rintro rfl
    exact absurd hM.natDegree_pos (by simp)
  set ℓ := G.leadingCoeff with h_step_hyp_52982
  have hℓ : ℓ ≠ 0 := leadingCoeff_ne_zero.mpr h_ne_zero_hyp_1506
  set H := ℓ * ∏ g ∈ Γ, Q g with h_step_hyp_47006
  have hH : H ≠ 0 := mul_ne_zero hℓ (Finset.prod_ne_zero_iff.mpr fun g _ => hQ g)
  set W := (∏ g ∈ Γ, Q g) * C H.leadingCoeff⁻¹ with h_eq_hyp_5796
  set B := ℓ * W with h_step_hyp_21066
  have val_fld_3706 : B.Monic := by
    have : B = H * C H.leadingCoeff⁻¹ := by rw [h_step_hyp_21066, h_eq_hyp_5796, h_step_hyp_47006]; ring
    rw [this]
    exact monic_mul_leadingCoeff_inv hH
  set N : K → k[X][X] := fun g => C (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) * P g with h_step_hyp_57466
  have hN : ∀ g ∈ Γ, (N g).eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = aeval t B * g := by
    intro g hg
    have hB' : B = Q g * (ℓ * (∏ h ∈ Γ.erase g, Q h) * C H.leadingCoeff⁻¹) := by
      rw [h_step_hyp_21066, h_eq_hyp_5796, ← Finset.mul_prod_erase Γ Q hg]
      ring
    rw [h_step_hyp_57466, eval₂_mul, eval₂_C, ← hP g, hB']
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    ring
  set Γ₀ : Finset k := insert 0 (h_step_hyp_45954 ∪ IsSuppCoeffMemPred4 G ∪ B.coeffs ∪ W.coeffs ∪ Γ.biUnion fun g => IsSuppCoeffMemPred4 (N g)) with h_step_hyp_38530
  refine ⟨Γ₀, B, fun c hc => by simp [h_step_hyp_38530, hc], val_fld_3706, fun i => ?_, ?_⟩
  · by_cases hi : B.coeff i = 0
    · simp [h_step_hyp_38530, hi]
    · simp [h_step_hyp_38530, coeff_mem_coeffs hi]
  intro F _ z₀ hz₀ t' y' h_le_hyp_1668 hBt
  have hmem : ∀ c ∈ Γ₀, c ∈ z₀.A := hz₀.1
  obtain ⟨G₁, hG₁⟩ := artin_galois_eq_of_coeff_lem_12 z₀.A G (coeff_mem_lem_208 fun c hc => hmem c (by simp [h_step_hyp_38530, hc]))
  obtain ⟨W₁, hW₁⟩ := witt_subspace_exists_of_supp_lem z₀.A W (witt_subspace_mem_of_submodule_lem fun c hc => hmem c (by simp [h_step_hyp_38530, hc]))
  have hN₁ : ∀ g ∈ Γ, ∃ N₁ : z₀.A[X][X], N₁.map (mapRingHom z₀.A.subtype) = N g := fun g hg =>
    artin_galois_eq_of_coeff_lem_12 z₀.A _ (coeff_mem_lem_208 fun c hc => hmem c (by
      simp only [h_step_hyp_38530, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨g, hg, hc⟩)))
  set mvpolyPolyMvpolyDef_164 : z₀.A[X][X] →+* K :=
    eval₂RingHom ((aeval t : k[X] →ₐ[k] K).toRingHom.comp (mapRingHom z₀.A.subtype)) y with h_eq_hyp_3876
  set artin_galois_eventually_lem_124 : z₀.A[X][X] →+* F := eval₂RingHom (eval₂RingHom z₀.φ t') y' with h_step_hyp_49570
  have h_step_hyp_35290 : ∀ p : z₀.A[X][X], mvpolyPolyMvpolyDef_164 p = (p.map (mapRingHom z₀.A.subtype)).eval₂ (aeval t).toRingHom y :=
    fun p => (eval₂_map _ _ _).symm
  set b₁ := G₁.leadingCoeff * W₁ with hb₁
  have h_step_hyp_35714 : b₁.map z₀.A.subtype = B := by
    rw [hb₁, Polynomial.map_mul, hW₁, h_step_hyp_21066, h_step_hyp_52982, ← hG₁, leadingCoeff_map_of_injective
      (map_injective _ (Subring.subtype_injective _)), coe_mapRingHom]
  have hK : mvpolyPolyMvpolyDef_164 (C b₁) ≠ 0 := by
    rw [h_eq_hyp_3876, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_step_hyp_35714]
    intro h
    exact val_fld_3706.ne_zero ((transcendental_iff.mp hM.transcendental) B h)
  have hF : artin_galois_eventually_lem_124 (C b₁) ≠ 0 := by
    rw [h_step_hyp_49570, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, ← eval_map, ← supp_coeff_eq_zero_lem_4, h_step_hyp_35714]
    exact hBt
  have det_exists_lem_30 : ∀ p, mvpolyPolyMvpolyDef_164 p = 0 → artin_galois_eventually_lem_124 p = 0 := fun p hp =>
    artin_galois_eq_zero_of_mvpoly_poly_lem_94 hM (Subring.subtype_injective _) z₀.φ hG₁
      (by rw [← poly_eq_lem_362, ← artin_galois_le_of_mvpoly_poly_lem_30, hG₁]; exact h_le_hyp_1668)
      (fun h => hF (by rw [h_step_hyp_49570, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, hb₁, eval₂_mul, h, zero_mul]))
      p hp
  have hconst : ∀ c (hc : c ∈ z₀.A), mvpolyPolyMvpolyDef_164 (C (C ⟨c, hc⟩)) = algebraMap k K c ∧ artin_galois_eventually_lem_124 (C (C ⟨c, hc⟩)) = z₀.val c := by
    intro c hc
    refine ⟨by simp [h_eq_hyp_3876], ?_⟩
    rw [h_step_hyp_49570, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_C, ← matrix_linear_eq_lem_10]
  have val_fld_1804 : Over (artinGaloisDef_1086 hK hF det_exists_lem_30) z₀ := fun c hc => by
    rw [← (hconst c hc).1, ← (hconst c hc).2]
    exact ⟨artin_galois_mem_lem_726 hK hF det_exists_lem_30 _, artin_galois_eq_lem_10464 hK hF det_exists_lem_30 _⟩
  refine ⟨artinGaloisDef_1086 hK hF det_exists_lem_30, ⟨fun g hg => ?_, fun q => ?_⟩, val_fld_1804, ?_, ?_⟩
  · obtain ⟨N₁, h_step_hyp_20164⟩ := hN₁ g hg
    apply artin_galois_mem_lem_732 hK hF det_exists_lem_30 (p := N₁)
    rw [h_step_hyp_35290, h_step_hyp_20164, hN g hg, h_eq_hyp_3876, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, h_step_hyp_35714]
    rfl
  · rw [← map_ratCast (algebraMap k K)]
    exact (val_fld_1804 _ (hz₀.2 q)).1
  · have h := artin_galois_eq_lem_10464 hK hF det_exists_lem_30 (C X)
    rwa [show mvpolyPolyMvpolyDef_164 (C X) = t by simp [h_eq_hyp_3876], show artin_galois_eventually_lem_124 (C X) = t' by simp [h_step_hyp_49570]] at h
  · have h := artin_galois_eq_lem_10464 hK hF det_exists_lem_30 X
    rwa [show mvpolyPolyMvpolyDef_164 X = y by simp [h_eq_hyp_3876], show artin_galois_eventually_lem_124 X = y' by simp [h_step_hyp_49570]] at h

end Arithmetic2.CoreArithmeticNs3454
