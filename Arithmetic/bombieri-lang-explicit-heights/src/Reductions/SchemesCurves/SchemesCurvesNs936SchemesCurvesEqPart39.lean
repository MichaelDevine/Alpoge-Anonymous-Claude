import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs294
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_closed_irred_lem_8 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem closed_prop_of_irred_lem {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem schemes_curves_eq_of_closed_irred_lem {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have h_closed_hyp_86 : IsClosed C := closed_prop_of_irred_lem hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_closed_hyp_86
  exact ⟨ξ, hξ⟩

theorem schemes_curves_eq_of_closed_irred_lem_6 {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (h_subset_hyp_218 : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ val_fld_48 : X} (hξ : closure ({ξ} : Set X) = C) (h_step_hyp_30254 : val_fld_48 ∈ S)
    (hspec : ξ ∈ closure ({val_fld_48} : Set X)) : val_fld_48 = ξ := by
  have hirr : IsIrreducible (closure ({val_fld_48} : Set X)) :=
    (isIrreducible_singleton (x := val_fld_48)).closure
  have hsub : closure ({val_fld_48} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_hyp_30254)
  have h_subset_hyp_152 : C ⊆ closure ({val_fld_48} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({val_fld_48} : Set X) = C := hmax _ hirr hsub h_subset_hyp_152
  have polynomial_rings_eq_lem_148 : closure ({val_fld_48} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr polynomial_rings_eq_lem_148).eq

def schemesCurvesDef_684 {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem schemes_curves_eq_zero_lem_108 {T : Type*} : schemesCurvesDef_684 (0 : T →₀ ℕ) = 0 := by
  simp [schemesCurvesDef_684]

theorem schemes_curves_eq_lem_4082 {T : Type*} (f g : T →₀ ℕ) : schemesCurvesDef_684 (f + g) = schemesCurvesDef_684 f + schemesCurvesDef_684 g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem schemes_curves_eq_lem_3672 {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    schemesCurvesDef_684 (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def schemesCurvesDef_784 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem schemes_curves_eq_lem_2164 {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    schemesCurvesDef_784 x (0 : T →₀ ℕ) = 1 := by
  simp [schemesCurvesDef_784]

theorem schemes_curves_eq_lem_2420 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    schemesCurvesDef_784 x (f + g) = schemesCurvesDef_784 x f * schemesCurvesDef_784 x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem schemes_curves_eq_lem_3854 {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : schemesCurvesDef_784 x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem schemes_curves_eq_lem_2938 {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (schemesCurvesDef_784 x f) = schemesCurvesDef_784 (fun t => φ (x t)) f := by
  classical
  simp [schemesCurvesDef_784, Finsupp.prod, map_prod, map_pow]

private theorem sum_prod_mem_of_ideal_lem_2 {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem schemes_curves_mem_of_ideal_lem_104 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : schemesCurvesDef_784 x f ∈ I ^ schemesCurvesDef_684 f := by
  have h1 : schemesCurvesDef_784 x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : schemesCurvesDef_684 f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact sum_prod_mem_of_ideal_lem_2 x I hx (fun t => f t) f.support

def mvpolyPolyDef_1264 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - schemesCurvesDef_684 f) * schemesCurvesDef_784 (fun t : ↥(S.erase s) => x t.1) f

private theorem schemes_curves_eq_lem_1454 {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (schemesCurvesDef_784 u f) = schemesCurvesDef_784 v f * b ^ schemesCurvesDef_684 f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [schemes_curves_eq_lem_2164, schemes_curves_eq_zero_lem_108, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [schemes_curves_eq_lem_2420, schemes_curves_eq_lem_4082, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [schemes_curves_eq_lem_3854, schemes_curves_eq_lem_3672, map_pow, h, mul_pow]

theorem schemes_curves_eq_lem_308 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (h_surj_hyp_32 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : schemesCurvesDef_684 f ≤ c) :
    φ (mvpolyPolyDef_1264 x S s c f) =
      y s ^ c * schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) f := by
  have h_eq_hyp_9734 : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨primeSpectrumIdealPrimeDef, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS primeSpectrumIdealPrimeDef
  have h_step_hyp_18768 : mvpolyPolyDef_1264 x S s c f
      = x s ^ (c - schemesCurvesDef_684 f) * schemesCurvesDef_784 (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := schemes_curves_eq_lem_1454 φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) h_eq_hyp_9734 f
  rw [h_step_hyp_18768, map_mul, map_pow, h_surj_hyp_32, key]
  have hc : y s ^ c = y s ^ (c - schemesCurvesDef_684 f) * y s ^ schemesCurvesDef_684 f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def idealDef_276 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, schemesCurvesDef_684 f ≤ c ∧ a = mvpolyPolyDef_1264 x S s c f}

private theorem ideal_abs_exists_lem_12 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    idealDef_276 x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, schemesCurvesDef_684 f ≤ c ∧
        a = mvpolyPolyDef_1264 x S s c f} := rfl

private theorem schemes_curves_mem_lem_292 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : schemesCurvesDef_684 f ≤ c) :
    mvpolyPolyDef_1264 x S s c f ∈ idealDef_276 x S s c := by
  rw [ideal_abs_exists_lem_12 x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem schemes_curves_mem_lem_32 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : schemesCurvesDef_684 f ≤ c) :
    mvpolyPolyDef_1264 x S s c f * x s ∈ idealDef_276 x S s (c + 1) := by
  have h1 : c + 1 - schemesCurvesDef_684 f = (c - schemesCurvesDef_684 f) + 1 := by omega
  have h2 : mvpolyPolyDef_1264 x S s c f * x s = mvpolyPolyDef_1264 x S s (c + 1) f := by
    simp only [mvpolyPolyDef_1264, h1, pow_succ]
    ring
  rw [h2]
  exact schemes_curves_mem_lem_292 x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem schemes_curves_mem_lem_306 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : schemesCurvesDef_684 f ≤ c)
    (t : ↥(S.erase s)) :
    mvpolyPolyDef_1264 x S s c f * x t.1 ∈ idealDef_276 x S s (c + 1) := by
  have IsPolyCoeffNatDegLePred6 : schemesCurvesDef_684 (f + Finsupp.single t 1) = schemesCurvesDef_684 f + 1 := by
    rw [schemes_curves_eq_lem_4082, schemes_curves_eq_lem_3672]
  have h3 : c + 1 - (schemesCurvesDef_684 f + 1) = c - schemesCurvesDef_684 f := by omega
  have h2 : mvpolyPolyDef_1264 x S s c f * x t.1
      = mvpolyPolyDef_1264 x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [mvpolyPolyDef_1264, IsPolyCoeffNatDegLePred6, h3, schemes_curves_eq_lem_2420, schemes_curves_eq_lem_3854, pow_one]
    ring
  rw [h2]
  refine schemes_curves_mem_lem_292 x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [IsPolyCoeffNatDegLePred6]
  omega

private theorem schemes_curves_mem_lem_220 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ idealDef_276 x S s c) :
    r * x i ∈ idealDef_276 x S s (c + 1) := by
  have key : idealDef_276 x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (idealDef_276 x S s (c + 1)) := by
    rw [ideal_abs_exists_lem_12 x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : mvpolyPolyDef_1264 x S s c f * x i = mvpolyPolyDef_1264 x S s c f * x s := by rw [his]
      rw [hx]
      exact schemes_curves_mem_lem_32 x S s c f hf
    · exact schemes_curves_mem_lem_306 x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem schemes_curves_mem_of_ideal_lem_102 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ idealDef_276 x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ idealDef_276 x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (idealDef_276 x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact schemes_curves_mem_lem_220 x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem ideal_le_lem_86 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ idealDef_276 x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = mvpolyPolyDef_1264 x S s 0 0 := by
        simp [mvpolyPolyDef_1264, schemes_curves_eq_zero_lem_108, schemes_curves_eq_lem_2164]
      rw [h0]
      exact schemes_curves_mem_lem_292 x S s 0 0 schemes_curves_eq_zero_lem_108.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact schemes_curves_mem_of_ideal_lem_102 x S s c r (ih hr) y hy

private theorem mvpoly_poly_ideal_eq_lem_34 {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem mvpoly_poly_prop_of_prime_lem {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have h_step_hyp_8474 : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [mvpoly_poly_ideal_eq_lem_34 P σ]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro hmem
    have h1 : (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) 1 = 0 := RingHom.mem_ker.mp hmem
    rw [map_one] at h1
    have h2 := congrArg (fun f : MvPolynomial σ (R ⧸ P) => MvPolynomial.constantCoeff f) h1
    simp only [map_one, map_zero] at h2
    exact one_ne_zero h2
  · intro x y hxy
    rw [RingHom.mem_ker, map_mul] at hxy
    rcases mul_eq_zero.mp hxy with h | h
    · exact Or.inl (RingHom.mem_ker.mpr h)
    · exact Or.inr (RingHom.mem_ker.mpr h)

private theorem mvpoly_poly_coeff_mem_lem_42 {R : Type*} [CommRing R] {σ : Type*}
    (MatrixLinearNs2128 : Ideal (MvPolynomial σ R)) [MatrixLinearNs2128.IsPrime]
    (artin_galois_exists_of_submodule_matrix_lem : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ MatrixLinearNs2128 → MatrixLinearNs2128 ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ MatrixLinearNs2128) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ MatrixLinearNs2128 := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) MatrixLinearNs2128).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) MatrixLinearNs2128
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) MatrixLinearNs2128) ≤ MatrixLinearNs2128 :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have IsSumExistsPred28 := artin_galois_exists_of_submodule_matrix_lem _
    (mvpoly_poly_prop_of_prime_lem (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) MatrixLinearNs2128) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (IsSumExistsPred28 hp)) d)

private theorem mvpoly_poly_eq_lem_778 {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * schemesCurvesDef_784 (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem schemes_curves_prop_of_mvpoly_poly_lem_16 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (h_surj_hyp_32 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (h_step_hyp_56252 : y s ∈ P)
    (h_step_hyp_5310 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (matrix_eq_zero_lem_168 : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (h_le_hyp_5030 : J' ≤ P)
    (mvpoly_poly_coeff_eq_lem_106 : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, h_step_hyp_29308, hΨ⟩ :
      ∃ Ψ : B →+* MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))),
        Function.Surjective Ψ ∧
          ∀ b : B, Ψ b = e (Ideal.Quotient.mk (Ideal.span {y s}) b) := by
    refine ⟨e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {y s})), ?_, ?_⟩
    · intro q
      obtain ⟨z, hz⟩ := e.surjective q
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨b, ?_⟩
      show e (Ideal.Quotient.mk (Ideal.span {y s}) b) = q
      rw [hb, hz]
    · intro b
      simp
  have h_eq_hyp_3550 : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have h_step_hyp_50958 : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have h_step_hyp_36062 : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have h_eq_hyp_9734 : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext h_step_hyp_36062
  have h_step_hyp_27826 : RingHom.ker Ψ ≤ P := by
    intro b hb
    have polynomial_rings_eq_lem_496 : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at polynomial_rings_eq_lem_496
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [polynomial_rings_eq_lem_496, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_step_hyp_56252)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have h_ideal_hyp_102 : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, h_eq_hyp_3022, h_step_hyp_32136⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ h_step_hyp_29308).mp (Ideal.mem_comap.mp hb)
    have abs_eq_lem_1206 : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, h_step_hyp_32136, sub_self]
    have h_eq_hyp_1790 : (b - p0) + p0 ∈ P := P.add_mem (h_step_hyp_27826 abs_eq_lem_1206) h_eq_hyp_3022
    simpa using h_eq_hyp_1790
  have hPprime : (Ideal.map Ψ P).IsPrime := by
    constructor
    · intro htop
      have h1 : (1 : MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
          ∈ Ideal.map Ψ P := by
        rw [htop]
        exact Submodule.mem_top
      have h2 : (1 : B) ∈ Ideal.comap Ψ (Ideal.map Ψ P) := by
        rw [Ideal.mem_comap, map_one]
        exact h1
      have h_ne_hyp_344 : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact h_ideal_hyp_102 h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› h_ne_hyp_344
    · intro p q hpq
      obtain ⟨b, rfl⟩ := h_step_hyp_29308 p
      obtain ⟨b', rfl⟩ := h_step_hyp_29308 q
      have hb : b * b' ∈ P := by
        apply h_ideal_hyp_102
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) h_ideal_hyp_102
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, h_eq_hyp_3550]
      exact K.zero_mem
    have h4 := h_step_hyp_5310 (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, h_surj_hyp_32]
      exact h_step_hyp_56252
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ h_step_hyp_56252
  have h_eq_hyp_7198 : ∀ f : ↥(S.erase s) →₀ ℕ, schemesCurvesDef_684 f ≤ c →
      mvpolyPolyDef_1264 x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - schemesCurvesDef_684 f) ∈ Ideal.comap φ P ^ (c - schemesCurvesDef_684 f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : schemesCurvesDef_784 (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ schemesCurvesDef_684 f :=
      schemes_curves_mem_of_ideal_lem_104 (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ idealDef_276 x S s c :=
    ideal_le_lem_86 x S s hs c (matrix_eq_zero_lem_168 ha)
  have h_submodule_mem_hyp_58 : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, schemesCurvesDef_684 f ≤ c ∧ b = mvpolyPolyDef_1264 x S s c f} := haM
  obtain ⟨cf, h_step_hyp_12784, h_step_hyp_48688⟩ := Submodule.mem_span_set.mp h_submodule_mem_hyp_58
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      schemesCurvesDef_684 f ≤ c ∧ g = mvpolyPolyDef_1264 x S s c f := by
    intro g hg
    exact h_step_hyp_12784 (Finset.mem_coe.mpr hg)
  choose! h_step_hyp_27744 h_step_hyp_35008 hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, h_step_hyp_27744 g = h_step_hyp_27744 g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← h_step_hyp_48688]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * mvpolyPolyDef_1264 x S s c (h_step_hyp_27744 i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) (h_step_hyp_27744 i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, schemes_curves_eq_lem_308 φ x y S s h_surj_hyp_32 hφ c (h_step_hyp_27744 i) (h_step_hyp_35008 i hi)]
    ring
  have h_ideal_mem_hyp_14 : φ a ∈ Ideal.span {y s ^ c} * J' := mvpoly_poly_coeff_eq_lem_106 (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, h_step_hyp_1222, h_sum_mem_hyp_144⟩ := Ideal.mem_span_singleton_mul.mp h_ideal_mem_hyp_14
  have h_supp_sum_mem_hyp_6 : (∑ i ∈ cf.support, φ (cf i) *
      schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) (h_step_hyp_27744 i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact h_sum_mem_hyp_144.symm
  have h_supp_sum_mem_hyp_8 : (∑ i ∈ cf.support, φ (cf i) *
      schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) (h_step_hyp_27744 i)) ∈ P := by
    rw [h_supp_sum_mem_hyp_6]
    exact h_le_hyp_5030 h_step_hyp_1222
  have h_mem_hyp_1206 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) (h_step_hyp_27744 i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (h_step_hyp_27744 i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, h_step_hyp_50958, schemes_curves_eq_lem_2938, h_eq_hyp_9734]
    exact mvpoly_poly_eq_lem_778 (h_step_hyp_27744 i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (h_step_hyp_27744 i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (h_step_hyp_27744 g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have core_arithmetic_exists_lem_630 : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (h_step_hyp_27744 g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (h_step_hyp_27744 g₀) = 0 := by
      intro g hg coeff_ne_zero_of_val_lem
      have hne' : h_step_hyp_27744 g ≠ h_step_hyp_27744 g₀ := fun hh => coeff_ne_zero_of_val_lem (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ core_arithmetic_exists_lem_630,
      MvPolynomial.coeff_monomial]
    simp
  have h_ideal_supp_mem_hyp : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        schemesCurvesDef_784 (fun t : ↥(S.erase s) => y t.1) (h_step_hyp_27744 i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ h_supp_sum_mem_hyp_8
    rw [h_mem_hyp_1206] at h1
    have h2 := mvpoly_poly_coeff_mem_lem_42 (Ideal.map Ψ P) artin_galois_exists_of_submodule_matrix_lem h1 (h_step_hyp_27744 g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [h_step_hyp_50958]
      exact h2
    exact Ideal.mem_comap.mpr (h_ideal_hyp_102 (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (h_ideal_supp_mem_hyp i hi) (h_eq_hyp_7198 (h_step_hyp_27744 i) (h_step_hyp_35008 i hi))

private theorem ideal_le_of_scheme_lem_8 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem ideal_supp_iff_of_scheme_lem {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact ideal_le_of_supp_lem I hU x.2 hx
  · intro hx
    rw [ideal_supp_iff_lem, ideal_eq_lem_140 I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (ideal_le_of_scheme_lem_8 hU x)

private theorem schemes_curves_le_of_ideal_scheme_lem {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ idealIdealDef_62 J (x : X) := by
  rw [ideal_iff_lem_20, ideal_eq_lem_140 J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (ideal_le_of_scheme_lem_8 hU x) n

private theorem ideal_eq_of_prime_scheme_lem {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem schemes_curves_prop_of_ideal_supp_lem_80 {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : SchemesCurvesBaseNs2 p Z E)
    (π : X₁ ⟶ X) (hπ : SchemesCurvesNs742 π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (h_step_hyp_30152 : ∀ x : X, x ∈ Z.support → idealIdealDef_62 J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (matrix_linear_mem_lem_1702 : idealIdealSchemeDef_24 π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (h_step_hyp_45642 : IsIrreducible C)
    (h_subset_hyp_152 : C ⊆ ((idealIdealSchemeDef_24 π Z).support : Set X₁))
    (h_step_hyp_22746 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((idealIdealSchemeDef_24 π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro h_step_hyp_6578
  have h_step_hyp_16578 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    schemes_curves_prop_of_ideal_lem_78 Z E hE
  have hclosed : IsClosed ((idealIdealSchemeDef_24 π Z).support : Set X₁) :=
    (idealIdealSchemeDef_24 π Z).support.2
  obtain ⟨ξ, hξ⟩ := schemes_curves_eq_of_closed_irred_lem h_step_hyp_45642 h_subset_hyp_152 h_step_hyp_22746 hclosed
  have h_mem_hyp_1594 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have h_mem_hyp_3544 : ξ ∈ (idealIdealSchemeDef_24 π Z).support := h_subset_hyp_152 h_mem_hyp_1594
  have h_eq_hyp_7314 : ξ ∈ J'.support := h_step_hyp_6578 h_mem_hyp_1594
  have h_eq_hyp_194 : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_404 π Z]; exact h_mem_hyp_3544
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, h_mem_hyp_1992, h_mem_hyp_2074⟩ :=
    ideal_exists_of_supp_lem p Z (π.base ξ) h_eq_hyp_194
  have hZU : idealSchemeIdealDef_4 Z U = cc.mvpolyPolyIdealDef_54 S :=
    schemes_curves_eq_of_ideal_scheme_lem_210 hU cc Z S h_mem_hyp_2074
  have h_mem_hyp_1244 : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := h_mem_hyp_1992
  obtain ⟨s, hs, h_mem_hyp_2106⟩ := schemes_curves_exists_of_ideal_scheme_lem_2 π cc S hπ hZU ξ h_mem_hyp_1244
  set B := idealSchemeDef_106 π cc S hπ hZU s hs with h_step_hyp_21066
  have hV : IsAffineOpen B.domain := schemes_curves_prop_of_ideal_lem_188 hU hπ hZU hs
  set φ := (π.appLE U B.domain B.prop_fld_1928).hom with h_step_hyp_7710
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).asIdeal with h_step_hyp_50862
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).isPrime
  have h_step_hyp_43464 : (idealIdealSchemeDef_24 π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s} :=
    ideal_eq_lem_238 hU hπ hZU hs
  have h_step_hyp_56252 : B.artin_galois_eq_lem_7100.artinGaloisDef_50 s ∈ P := by
    have h := (ideal_supp_iff_of_scheme_lem (idealIdealSchemeDef_24 π Z) hV ⟨ξ, h_mem_hyp_2106⟩).mp h_mem_hyp_3544
    rw [h_step_hyp_43464] at h
    exact h (Ideal.mem_span_singleton_self _)
  have h_le_hyp_5030 : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (ideal_supp_iff_of_scheme_lem J' hV ⟨ξ, h_mem_hyp_2106⟩).mp h_eq_hyp_7314
  have h_surj_hyp_32 : φ (cc.artinGaloisDef_50 s) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 s := B.schemes_curves_eq_lem_3006
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.artinGaloisDef_50 i) = B.artin_galois_eq_lem_7100.artinGaloisDef_50 i * B.artin_galois_eq_lem_7100.artinGaloisDef_50 s := by
    intro i hi his
    exact B.schemes_curves_eq_lem_856 i hi his
  have hy : B.artin_galois_eq_lem_7100.artinGaloisDef_50 s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    schemes_curves_mem_of_scheme_lem_6 hV B.artin_galois_eq_lem_7100 s
  set e0 := mvpolyPolyIdealDef_124 hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.artinGaloisDef_50 '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq h_mem_hyp_2074)) with h_step_hyp_48986
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.artinGaloisDef_50 '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      mvpoly_poly_ideal_eq_lem_100 hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq h_mem_hyp_2074).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.artinGaloisDef_50 '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk h_mem_hyp_2074 a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨primeSpectrumIdealPrimeDef, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨primeSpectrumIdealPrimeDef, htS⟩⟩ :=
      mvpoly_poly_ideal_eq_lem_26 hU hπ hZU hs t.1 htS primeSpectrumIdealPrimeDef
    show MvPolynomial.map (Ideal.quotEquivOfEq h_mem_hyp_2074).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s}) (B.artin_galois_eq_lem_7100.artinGaloisDef_50 t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have h_step_hyp_5310 : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.artin_galois_eq_lem_7100.artinGaloisDef_50 s ∈ Q → P ≤ Q := by
    intro Q hQ hQP h_step_hyp_55972
    have := hQ
    obtain ⟨pt, matrix_linear_exists_lem_288⟩ := ideal_eq_of_prime_scheme_lem hV ⟨Q, hQ⟩
    have h_supp_mem_hyp_50 : (pt : X₁) ∈ (idealIdealSchemeDef_24 π Z).support := by
      rw [ideal_supp_iff_of_scheme_lem (idealIdealSchemeDef_24 π Z) hV pt, matrix_linear_exists_lem_288, h_step_hyp_43464]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_step_hyp_55972)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have h_ideal_prime_le_hyp_4 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp h_ideal_prime_le_hyp_4
    have h_mem_hyp_2098 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, h_mem_hyp_2106⟩
    have h_mem_hyp_2654 : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← matrix_linear_exists_lem_288]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have h_prime_mem_hyp_8 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [h_mem_hyp_2654]
      exact subset_closure rfl
    have h_mem_hyp_668 := closure_minimal (Set.singleton_subset_iff.mpr h_prime_mem_hyp_8) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := h_mem_hyp_668
      rwa [h_mem_hyp_2098] at h3
    have hxx := schemes_curves_eq_of_closed_irred_lem_6 h_step_hyp_45642 h_subset_hyp_152 h_step_hyp_22746 hclosed
      hξ h_supp_mem_hyp_50 h2
    have h_step_hyp_61910 : pt = (⟨ξ, h_mem_hyp_2106⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [h_step_hyp_61910] at matrix_linear_exists_lem_288
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal matrix_linear_exists_lem_288)
  have h_step_hyp_15916 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ IsIdealAbsIdealIffPred2 J c := by
    intro x hx _
    rw [schemes_curves_iff_of_ideal_lem_38]
    exact le_of_eq (h_step_hyp_30152 x hx).symm
  have h_ideal_le_hyp_14 : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.artinGaloisDef_50 '' (S : Set (Fin m))) ^ c := by
    have h := schemes_curves_le_of_ideal_supp_lem_10 p hU cc Z S hZU c J h_step_hyp_15916
    rw [h_mem_hyp_2074] at h
    exact h
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.artin_galois_eq_lem_7100.artinGaloisDef_50 s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.prop_fld_1928
    have h2 : ((idealIdealSchemeDef_24 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((idealIdealSchemeDef_24 π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((idealIdealSchemeDef_24 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((idealIdealSchemeDef_24 π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← matrix_linear_mem_lem_1702, h2, h_step_hyp_43464, ← Ideal.span_singleton_pow]
  have h_card_le_hyp_212 := schemes_curves_prop_of_mvpoly_poly_lem_16 φ cc.artinGaloisDef_50 B.artin_galois_eq_lem_7100.artinGaloisDef_50 S s hs h_surj_hyp_32 hφ hy
    e heC heX P h_step_hyp_56252 h_step_hyp_5310 c (J.ideal ⟨U, hU⟩) h_ideal_le_hyp_14 (J'.ideal ⟨B.domain, hV⟩) h_le_hyp_5030 mvpoly_poly_coeff_eq_lem_106
  have h_ideal_prime_eq_hyp_4 : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨mvpoly_poly_eq_zero_lem_82, h_step_hyp_24798⟩ :=
    ideal_eq_of_prime_scheme_lem hU ⟨Ideal.comap φ P, h_ideal_prime_eq_hyp_4⟩
  have h_mem_hyp_318 : (mvpoly_poly_eq_zero_lem_82 : X) ∈ Z.support := by
    rw [ideal_supp_iff_of_scheme_lem Z hU mvpoly_poly_eq_zero_lem_82, h_step_hyp_24798, h_mem_hyp_2074]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.artinGaloisDef_50 i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [h_surj_hyp_32]
      exact h_step_hyp_56252
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ h_step_hyp_56252
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 J (mvpoly_poly_eq_zero_lem_82 : X) := by
    refine schemes_curves_le_of_ideal_scheme_lem J hU mvpoly_poly_eq_zero_lem_82 (c + 1) ?_
    rw [h_step_hyp_24798]
    exact h_card_le_hyp_212
  rw [h_step_hyp_30152 _ h_mem_hyp_318] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end SchemesCurvesNs936

end
