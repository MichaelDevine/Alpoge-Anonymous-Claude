import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpolyMem
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem eq_of_scheme_lem_265 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : closure C = C :=
  hmax (closure C) hC.closure (hS.closure_subset_iff.mpr hCS) subset_closure

theorem of_scheme_lem_119 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : IsClosed C := by
  have h1 : IsIrreducible (closure C) := hC.closure
  have h2 : closure C ⊆ S := hS.closure_subset_iff.mpr hCS
  have h3 : C ⊆ closure C := subset_closure
  have h : closure C = C := hmax (closure C) h1 h2 h3
  exact closure_eq_iff_isClosed.mp h

theorem eq_of_scheme_lem_64 {X : Scheme.{u}} {C S : Set X}
    (hC : IsIrreducible C) (hCS : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) : ∃ ξ : X, closure ({ξ} : Set X) = C := by
  have h_step_36440 : IsClosed C := of_scheme_lem_119 hC hCS hmax hS
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_step_36440
  exact ⟨ξ, hξ⟩

theorem eq_of_scheme_lem_164 {X : Scheme.{u}} {C S : Set X}
    (_hC : IsIrreducible C) (h_step_48891 : C ⊆ S)
    (hmax : ∀ T : Set X, IsIrreducible T → T ⊆ S → C ⊆ T → T = C)
    (hS : IsClosed S) {ξ aux_sym_444 : X} (hξ : closure ({ξ} : Set X) = C) (h_step_26704 : aux_sym_444 ∈ S)
    (hspec : ξ ∈ closure ({aux_sym_444} : Set X)) : aux_sym_444 = ξ := by
  have hirr : IsIrreducible (closure ({aux_sym_444} : Set X)) :=
    (isIrreducible_singleton (x := aux_sym_444)).closure
  have hsub : closure ({aux_sym_444} : Set X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_step_26704)
  have h_step_30178 : C ⊆ closure ({aux_sym_444} : Set X) := by
    rw [← hξ]
    exact closure_minimal (Set.singleton_subset_iff.mpr hspec) isClosed_closure
  have heq : closure ({aux_sym_444} : Set X) = C := hmax _ hirr hsub h_step_30178
  have aux_sym_446 : closure ({aux_sym_444} : Set X) = closure ({ξ} : Set X) := by rw [heq, hξ]
  exact (inseparable_iff_closure_eq.mpr aux_sym_446).eq

def auxDef_10967 {T : Type*} (f : T →₀ ℕ) : ℕ := f.sum fun _ n => n

theorem aux_eq_zero_lem_1287 {T : Type*} : auxDef_10967 (0 : T →₀ ℕ) = 0 := by
  simp [auxDef_10967]

theorem aux_eq_lem_16527 {T : Type*} (f g : T →₀ ℕ) : auxDef_10967 (f + g) = auxDef_10967 f + auxDef_10967 g := by
  show (f + g).sum (fun _ n => n) = f.sum (fun _ n => n) + g.sum (fun _ n => n)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem finsupp_eq_lem_165 {T : Type*} [DecidableEq T] (t : T) (n : ℕ) :
    auxDef_10967 (Finsupp.single t n) = n := by
  show (Finsupp.single t n).sum (fun _ m => m) = n
  exact Finsupp.sum_single_index rfl

def prodDef_68 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f : T →₀ ℕ) : A :=
  f.prod fun t n => x t ^ n

theorem aux_eq_lem_8683 {A : Type*} [CommRing A] {T : Type*} (x : T → A) :
    prodDef_68 x (0 : T →₀ ℕ) = 1 := by
  simp [prodDef_68]

theorem aux_eq_lem_9711 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (f g : T →₀ ℕ) :
    prodDef_68 x (f + g) = prodDef_68 x f * prodDef_68 x g := by
  show (f + g).prod (fun t n => x t ^ n)
      = f.prod (fun t n => x t ^ n) * g.prod (fun t n => x t ^ n)
  exact Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b₁ b₂ => pow_add (x a) b₁ b₂)

theorem finsupp_eq_lem_175 {A : Type*} [CommRing A] {T : Type*} [DecidableEq T] (x : T → A)
    (t : T) (n : ℕ) : prodDef_68 x (Finsupp.single t n) = x t ^ n := by
  show (Finsupp.single t n).prod (fun t m => x t ^ m) = x t ^ n
  exact Finsupp.prod_single_index (pow_zero (x t))

theorem eq_of_ring_hom_lem_322 {A B : Type*} [CommRing A] [CommRing B] {T : Type*} (φ : A →+* B)
    (x : T → A) (f : T →₀ ℕ) : φ (prodDef_68 x f) = prodDef_68 (fun t => φ (x t)) f := by
  classical
  simp [prodDef_68, Finsupp.prod, map_prod, map_pow]

private theorem sum_prod_mem_of_ideal_lem_2 {A : Type*} [CommRing A] {T : Type*}
    (x : T → A) (I : Ideal A) (hx : ∀ t : T, x t ∈ I) (g : T → ℕ) (s : Finset T) :
    (∏ t ∈ s, x t ^ g t) ∈ I ^ (∑ t ∈ s, g t) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx a) (g a)) ih

theorem mem_of_ideal_lem_66 {A : Type*} [CommRing A] {T : Type*} (x : T → A) (I : Ideal A)
    (hx : ∀ t : T, x t ∈ I) (f : T →₀ ℕ) : prodDef_68 x f ∈ I ^ auxDef_10967 f := by
  have h1 : prodDef_68 x f = ∏ t ∈ f.support, x t ^ f t := rfl
  have h2 : auxDef_10967 f = ∑ t ∈ f.support, f t := rfl
  rw [h1, h2]
  exact sum_prod_mem_of_ideal_lem_2 x I hx (fun t => f t) f.support

def finsetDef_394 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) : A :=
  x s ^ (c - auxDef_10967 f) * prodDef_68 (fun t : ↥(S.erase s) => x t.1) f

private theorem eq_of_ring_hom_lem_173 {A B : Type*} [CommRing A] [CommRing B]
    {T : Type*} (φ : A →+* B) (u : T → A) (v : T → B) (b : B)
    (h : ∀ t : T, φ (u t) = v t * b) (f : T →₀ ℕ) :
    φ (prodDef_68 u f) = prodDef_68 v f * b ^ auxDef_10967 f := by
  classical
  refine Finsupp.induction_linear f ?_ ?_ ?_
  · simp only [aux_eq_lem_8683, aux_eq_zero_lem_1287, pow_zero, mul_one, map_one]
  · intro p q hp hq
    simp only [aux_eq_lem_9711, aux_eq_lem_16527, map_mul, hp, hq, pow_add]
    ring
  · intro t n
    simp only [finsupp_eq_lem_175, finsupp_eq_lem_165, map_pow, h, mul_pow]

theorem of_ring_hom_finset_lem_2 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m)
    (h_step_22458 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : auxDef_10967 f ≤ c) :
    φ (finsetDef_394 x S s c f) =
      y s ^ c * prodDef_68 (fun t : ↥(S.erase s) => y t.1) f := by
  have h_step_55675 : ∀ t : ↥(S.erase s), φ (x t.1) = y t.1 * y s := by
    intro t
    obtain ⟨aux_sym_1270, htS⟩ := Finset.mem_erase.mp t.2
    exact hφ t.1 htS aux_sym_1270
  have h_step_16576 : finsetDef_394 x S s c f
      = x s ^ (c - auxDef_10967 f) * prodDef_68 (fun t : ↥(S.erase s) => x t.1) f := rfl
  have key := eq_of_ring_hom_lem_173 φ (fun t : ↥(S.erase s) => x t.1)
      (fun t : ↥(S.erase s) => y t.1) (y s) h_step_55675 f
  rw [h_step_16576, map_mul, map_pow, h_step_22458, key]
  have hc : y s ^ c = y s ^ (c - auxDef_10967 f) * y s ^ auxDef_10967 f := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hc]
  ring

def idealFinsetDef_7 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A) (S : Finset (Fin m))
    (s : Fin m) (c : ℕ) : Ideal A :=
  Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, auxDef_10967 f ≤ c ∧ a = finsetDef_394 x S s c f}

private theorem ideal_le_of_finset_lem {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) :
    idealFinsetDef_7 x S s c =
      Ideal.span {a : A | ∃ f : ↥(S.erase s) →₀ ℕ, auxDef_10967 f ≤ c ∧
        a = finsetDef_394 x S s c f} := rfl

private theorem mem_of_finset_lem_79 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ)
    (hf : auxDef_10967 f ≤ c) :
    finsetDef_394 x S s c f ∈ idealFinsetDef_7 x S s c := by
  rw [ideal_le_of_finset_lem x S s c]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

private theorem mem_of_finset_lem_9 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : auxDef_10967 f ≤ c) :
    finsetDef_394 x S s c f * x s ∈ idealFinsetDef_7 x S s (c + 1) := by
  have h1 : c + 1 - auxDef_10967 f = (c - auxDef_10967 f) + 1 := by omega
  have h2 : finsetDef_394 x S s c f * x s = finsetDef_394 x S s (c + 1) f := by
    simp only [finsetDef_394, h1, pow_succ]
    ring
  rw [h2]
  exact mem_of_finset_lem_79 x S s (c + 1) f (hf.trans (Nat.le_succ c))

private theorem mem_of_finset_lem_82 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (f : ↥(S.erase s) →₀ ℕ) (hf : auxDef_10967 f ≤ c)
    (t : ↥(S.erase s)) :
    finsetDef_394 x S s c f * x t.1 ∈ idealFinsetDef_7 x S s (c + 1) := by
  have aux_sym_8921 : auxDef_10967 (f + Finsupp.single t 1) = auxDef_10967 f + 1 := by
    rw [aux_eq_lem_16527, finsupp_eq_lem_165]
  have h3 : c + 1 - (auxDef_10967 f + 1) = c - auxDef_10967 f := by omega
  have h2 : finsetDef_394 x S s c f * x t.1
      = finsetDef_394 x S s (c + 1) (f + Finsupp.single t 1) := by
    simp only [finsetDef_394, aux_sym_8921, h3, aux_eq_lem_9711, finsupp_eq_lem_175, pow_one]
    ring
  rw [h2]
  refine mem_of_finset_lem_79 x S s (c + 1) (f + Finsupp.single t 1) ?_
  rw [aux_sym_8921]
  omega

private theorem mem_of_finset_lem_65 {A : Type*} [CommRing A] {m : ℕ}
    (x : Fin m → A) (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (i : Fin m) (hi : i ∈ S) (r : A)
    (hr : r ∈ idealFinsetDef_7 x S s c) :
    r * x i ∈ idealFinsetDef_7 x S s (c + 1) := by
  have key : idealFinsetDef_7 x S s c ≤
      Submodule.comap (LinearMap.mulRight A (x i)) (idealFinsetDef_7 x S s (c + 1)) := by
    rw [ideal_le_of_finset_lem x S s c]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨f, hf, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    by_cases his : i = s
    · have hx : finsetDef_394 x S s c f * x i = finsetDef_394 x S s c f * x s := by rw [his]
      rw [hx]
      exact mem_of_finset_lem_9 x S s c f hf
    · exact mem_of_finset_lem_82 x S s c f hf ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩
  have h := key hr
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  exact h

private theorem mem_of_ideal_finset_lem_7 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (c : ℕ) (r : A) (hr : r ∈ idealFinsetDef_7 x S s c)
    (y : A) (hy : y ∈ Ideal.span (x '' (S : Set (Fin m)))) :
    r * y ∈ idealFinsetDef_7 x S s (c + 1) := by
  have key : Ideal.span (x '' (S : Set (Fin m))) ≤
      Submodule.comap (LinearMap.mulRight A r) (idealFinsetDef_7 x S s (c + 1)) := by
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_comm (x i) r]
    exact mem_of_finset_lem_65 x S s c i (Finset.mem_coe.mp hi) r hr
  have h := key hy
  rw [Submodule.mem_comap, LinearMap.mulRight_apply] at h
  rw [mul_comm r y]
  exact h

theorem ideal_le_of_finset_lem_2 {A : Type*} [CommRing A] {m : ℕ} (x : Fin m → A)
    (S : Finset (Fin m)) (s : Fin m) (_hs : s ∈ S) (c : ℕ) :
    Ideal.span (x '' (S : Set (Fin m))) ^ c ≤ idealFinsetDef_7 x S s c := by
  induction c with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      have h0 : (1 : A) = finsetDef_394 x S s 0 0 := by
        simp [finsetDef_394, aux_eq_zero_lem_1287, aux_eq_lem_8683]
      rw [h0]
      exact mem_of_finset_lem_79 x S s 0 0 aux_eq_zero_lem_1287.le
  | succ c ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr ?_
      intro r hr y hy
      exact mem_of_ideal_finset_lem_7 x S s c r (ih hr) y hy

private theorem mvpoly_ideal_lem_7 {R : Type*} [CommRing R] (P : Ideal R)
    (σ : Type*) :
    Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk P) :
        MvPolynomial σ R →+* MvPolynomial σ (R ⧸ P)) := by
  rw [MvPolynomial.ker_map, Ideal.mk_ker]

theorem mvpoly_ideal_lem_18 {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (σ : Type*) :
    (Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R) P).IsPrime := by
  have hdom : IsDomain (R ⧸ P) := inferInstance
  have h_step_7465 : IsDomain (MvPolynomial σ (R ⧸ P)) := inferInstance
  rw [mvpoly_ideal_lem_7 P σ]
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

private theorem mvpoly_coeff_mem_of_ideal_lem {R : Type*} [CommRing R] {σ : Type*}
    (aux_sym_8204 : Ideal (MvPolynomial σ R)) [aux_sym_8204.IsPrime]
    (aux_sym_2099 : ∀ K : Ideal (MvPolynomial σ R), K.IsPrime → K ≤ aux_sym_8204 → aux_sym_8204 ≤ K)
    {p : MvPolynomial σ R} (hp : p ∈ aux_sym_8204) (d : σ →₀ ℕ) :
    MvPolynomial.C (p.coeff d) ∈ aux_sym_8204 := by
  have hq : (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) aux_sym_8204).IsPrime :=
    Ideal.comap_isPrime (MvPolynomial.C : R →+* MvPolynomial σ R) aux_sym_8204
  have hle : Ideal.map (MvPolynomial.C : R →+* MvPolynomial σ R)
      (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) aux_sym_8204) ≤ aux_sym_8204 :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have aux_sym_1561 := aux_sym_2099 _
    (mvpoly_ideal_lem_18 (Ideal.comap (MvPolynomial.C : R →+* MvPolynomial σ R) aux_sym_8204) σ) hle
  exact Ideal.mem_comap.mp ((MvPolynomial.mem_map_C_iff.mp (aux_sym_1561 hp)) d)

private theorem mvpoly_eq_lem_64 {R : Type*} [CommRing R] {σ : Type*}
    (f : σ →₀ ℕ) (r : R) :
    MvPolynomial.C r * prodDef_68 (fun t : σ => (MvPolynomial.X t : MvPolynomial σ R)) f
      = MvPolynomial.monomial f r :=
  MvPolynomial.monomial_eq.symm

theorem ideal_comap_le_of_mvpoly_lem {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {m : ℕ} (x : Fin m → A) (y : Fin m → B) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S)
    (h_step_22458 : φ (x s) = y s)
    (hφ : ∀ i ∈ S, i ≠ s → φ (x i) = y i * y s)
    (hy : y s ∈ nonZeroDivisors B)
    (e : (B ⧸ Ideal.span {y s}) ≃+*
      MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m)))))
    (heC : ∀ a : A, e (Ideal.Quotient.mk (Ideal.span {y s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a))
    (heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {y s}) (y t.1)) = MvPolynomial.X t)
    (P : Ideal B) [P.IsPrime] (h_step_49800 : y s ∈ P)
    (h_step_4667 : ∀ Q : Ideal B, Q.IsPrime → Q ≤ P → y s ∈ Q → P ≤ Q)
    (c : ℕ) (J : Ideal A) (aux_sym_5952 : J ≤ Ideal.span (x '' (S : Set (Fin m))) ^ c)
    (J' : Ideal B) (h_step_18083 : J' ≤ P)
    (aux_sym_5060 : Ideal.map φ J ≤ Ideal.span {y s ^ c} * J') :
    J ≤ Ideal.comap φ P ^ (c + 1) := by
  classical
  obtain ⟨Ψ, h_step_25886, hΨ⟩ :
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
  have h_step_20187 : Ψ (y s) = 0 := by
    rw [hΨ, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (y s)), map_zero]
  have h_step_45121 : ∀ a : A, Ψ (φ a)
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) a) := by
    intro a
    rw [hΨ]
    exact heC a
  have h_step_31809 : ∀ t : ↥(S.erase s), Ψ (y t.1) = MvPolynomial.X t := by
    intro t
    rw [hΨ]
    exact heX t
  have h_step_55675 : (fun t : ↥(S.erase s) => Ψ (y t.1))
      = fun t : ↥(S.erase s) => (MvPolynomial.X t :
        MvPolynomial ↥(S.erase s) (A ⧸ Ideal.span (x '' (S : Set (Fin m))))) := funext h_step_31809
  have h_step_24596 : RingHom.ker Ψ ≤ P := by
    intro b hb
    have aux_sym_989 : Ψ b = 0 := RingHom.mem_ker.mp hb
    rw [hΨ] at aux_sym_989
    have hb1 : (Ideal.Quotient.mk (Ideal.span {y s})) b = 0 := by
      apply e.injective
      rw [aux_sym_989, map_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_step_49800)
      (Ideal.Quotient.eq_zero_iff_mem.mp hb1)
  have h_step_37518 : Ideal.comap Ψ (Ideal.map Ψ P) ≤ P := by
    intro b hb
    obtain ⟨p0, h_step_17305, h_step_28339⟩ :=
      (Ideal.mem_map_iff_of_surjective Ψ h_step_25886).mp (Ideal.mem_comap.mp hb)
    have aux_sym_8713 : b - p0 ∈ RingHom.ker Ψ := by
      rw [RingHom.mem_ker, map_sub, h_step_28339, sub_self]
    have h_step_10244 : (b - p0) + p0 ∈ P := P.add_mem (h_step_24596 aux_sym_8713) h_step_17305
    simpa using h_step_10244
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
      have h_step_41164 : P = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact h_step_37518 h2
      exact Ideal.IsPrime.ne_top ‹P.IsPrime› h_step_41164
    · intro p q hpq
      obtain ⟨b, rfl⟩ := h_step_25886 p
      obtain ⟨b', rfl⟩ := h_step_25886 q
      have hb : b * b' ∈ P := by
        apply h_step_37518
        rw [Ideal.mem_comap, map_mul]
        exact hpq
      rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hb with h | h
      · exact Or.inl (Ideal.mem_map_of_mem Ψ h)
      · exact Or.inr (Ideal.mem_map_of_mem Ψ h)
  have aux_sym_2099 : ∀ K : Ideal (MvPolynomial ↥(S.erase s)
      (A ⧸ Ideal.span (x '' (S : Set (Fin m))))),
      K.IsPrime → K ≤ Ideal.map Ψ P → Ideal.map Ψ P ≤ K := by
    intro K hK hle
    have := hK
    have h2 : Ideal.comap Ψ K ≤ P := le_trans (Ideal.comap_mono hle) h_step_37518
    have h3 : y s ∈ Ideal.comap Ψ K := by
      rw [Ideal.mem_comap, h_step_20187]
      exact K.zero_mem
    have h4 := h_step_4667 (Ideal.comap Ψ K) (Ideal.comap_isPrime Ψ K) h2 h3
    exact le_trans (Ideal.map_mono h4) (Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hxQ : ∀ i ∈ S, x i ∈ Ideal.comap φ P := by
    intro i hi
    rw [Ideal.mem_comap]
    by_cases h : i = s
    · rw [h, h_step_22458]
      exact h_step_49800
    · rw [hφ i hi h]
      exact Ideal.mul_mem_left _ _ h_step_49800
  have h_step_41381 : ∀ f : ↥(S.erase s) →₀ ℕ, auxDef_10967 f ≤ c →
      finsetDef_394 x S s c f ∈ Ideal.comap φ P ^ c := by
    intro f hf
    have h1 : x s ^ (c - auxDef_10967 f) ∈ Ideal.comap φ P ^ (c - auxDef_10967 f) :=
      Ideal.pow_mem_pow (hxQ s hs) _
    have h2 : prodDef_68 (fun t : ↥(S.erase s) => x t.1) f ∈ Ideal.comap φ P ^ auxDef_10967 f :=
      mem_of_ideal_lem_66 (fun t : ↥(S.erase s) => x t.1) (Ideal.comap φ P)
        (fun t => hxQ t.1 (Finset.mem_of_mem_erase t.2)) f
    have h3 := Ideal.mul_mem_mul h1 h2
    rw [← pow_add, Nat.sub_add_cancel hf] at h3
    exact h3
  intro a ha
  have haM : a ∈ idealFinsetDef_7 x S s c :=
    ideal_le_of_finset_lem_2 x S s hs c (aux_sym_5952 ha)
  have h_step_39102 : a ∈ Submodule.span A
      {b : A | ∃ f : ↥(S.erase s) →₀ ℕ, auxDef_10967 f ≤ c ∧ b = finsetDef_394 x S s c f} := haM
  obtain ⟨cf, h_step_11298, h_step_43091⟩ := Submodule.mem_span_set.mp h_step_39102
  have hex : ∀ g ∈ cf.support, ∃ f : ↥(S.erase s) →₀ ℕ,
      auxDef_10967 f ≤ c ∧ g = finsetDef_394 x S s c f := by
    intro g hg
    exact h_step_11298 (Finset.mem_coe.mpr hg)
  choose! h_step_24524 h_step_30869 hfeq using hex
  have hinj : ∀ g ∈ cf.support, ∀ g' ∈ cf.support, h_step_24524 g = h_step_24524 g' → g = g' := by
    intro g hg g' hg' hgg
    have e1 := hfeq g hg
    rw [hgg] at e1
    exact e1.trans (hfeq g' hg').symm
  have hsum : a = ∑ i ∈ cf.support, cf i * i := by
    rw [← h_step_43091]
    simp [Finsupp.sum, smul_eq_mul]
  have ha' : a = ∑ i ∈ cf.support, cf i * finsetDef_394 x S s c (h_step_24524 i) := by
    rw [hsum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← hfeq i hi]
  have hφa : φ a = y s ^ c *
      ∑ i ∈ cf.support, φ (cf i) * prodDef_68 (fun t : ↥(S.erase s) => y t.1) (h_step_24524 i) := by
    rw [ha', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [map_mul, of_ring_hom_finset_lem_2 φ x y S s h_step_22458 hφ c (h_step_24524 i) (h_step_30869 i hi)]
    ring
  have h_step_10025 : φ a ∈ Ideal.span {y s ^ c} * J' := aux_sym_5060 (Ideal.mem_map_of_mem φ ha)
  obtain ⟨j, h_step_1047, h_step_48016⟩ := Ideal.mem_span_singleton_mul.mp h_step_10025
  have h_step_36747 : (∑ i ∈ cf.support, φ (cf i) *
      prodDef_68 (fun t : ↥(S.erase s) => y t.1) (h_step_24524 i)) = j := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem hy c)).mp ?_
    rw [← hφa]
    exact h_step_48016.symm
  have h_step_41377 : (∑ i ∈ cf.support, φ (cf i) *
      prodDef_68 (fun t : ↥(S.erase s) => y t.1) (h_step_24524 i)) ∈ P := by
    rw [h_step_36747]
    exact h_step_18083 h_step_1047
  have h_step_14927 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        prodDef_68 (fun t : ↥(S.erase s) => y t.1) (h_step_24524 i))
      = ∑ i ∈ cf.support, MvPolynomial.monomial (h_step_24524 i)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [map_mul, h_step_45121, eq_of_ring_hom_lem_322, h_step_55675]
    exact mvpoly_eq_lem_64 (h_step_24524 i) _
  have hcoeff : ∀ g₀ ∈ cf.support,
      (∑ i ∈ cf.support, MvPolynomial.monomial (h_step_24524 i)
            (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf i))).coeff (h_step_24524 g₀)
        = Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g₀) := by
    intro g₀ hg₀
    have aux_sym_5024 : ∀ g ∈ cf.support, g ≠ g₀ →
        (MvPolynomial.monomial (h_step_24524 g)
          (Ideal.Quotient.mk (Ideal.span (x '' (S : Set (Fin m)))) (cf g))).coeff (h_step_24524 g₀) = 0 := by
      intro g hg aux_sym_8036
      have hne' : h_step_24524 g ≠ h_step_24524 g₀ := fun hh => aux_sym_8036 (hinj g hg g₀ hg₀ hh)
      rw [MvPolynomial.coeff_monomial, if_neg hne']
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem g₀ hg₀ aux_sym_5024,
      MvPolynomial.coeff_monomial]
    simp
  have h_step_41503 : ∀ g ∈ cf.support, cf g ∈ Ideal.comap φ P := by
    intro g hg
    have h1 : Ψ (∑ i ∈ cf.support, φ (cf i) *
        prodDef_68 (fun t : ↥(S.erase s) => y t.1) (h_step_24524 i)) ∈ Ideal.map Ψ P :=
      Ideal.mem_map_of_mem Ψ h_step_41377
    rw [h_step_14927] at h1
    have h2 := mvpoly_coeff_mem_of_ideal_lem (Ideal.map Ψ P) aux_sym_2099 h1 (h_step_24524 g)
    rw [hcoeff g hg] at h2
    have h3 : Ψ (φ (cf g)) ∈ Ideal.map Ψ P := by
      rw [h_step_45121]
      exact h2
    exact Ideal.mem_comap.mpr (h_step_37518 (Ideal.mem_comap.mpr h3))
  rw [ha']
  refine Ideal.sum_mem _ ?_
  intro i hi
  have h3 : (Ideal.comap φ P) ^ (c + 1)
      = (Ideal.comap φ P) * (Ideal.comap φ P) ^ c := by
    rw [pow_succ, mul_comm]
  rw [h3]
  exact Ideal.mul_mem_mul (h_step_41503 i hi) (h_step_41381 (h_step_24524 i) (h_step_30869 i hi))

private theorem ideal_local_ring_le_of_scheme_lem {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha

private theorem iff_of_scheme_sheaf_lem_11 {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact le_of_scheme_sheaf_lem_61 I hU x.2 hx
  · intro hx
    rw [local_ring_iff_of_sheaf_lem, ideal_eq_of_sheaf_lem_2 I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (ideal_local_ring_le_of_scheme_lem hU x)

private theorem le_of_scheme_sheaf_lem_4 {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ aux_sym_9990 J (x : X) := by
  rw [local_ring_iff_of_sheaf_lem_2, ideal_eq_of_sheaf_lem_2 J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (ideal_local_ring_le_of_scheme_lem hU x) n

private theorem eq_of_scheme_lem_485 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0

theorem subset_of_scheme_sheaf_lem_32 {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : AuxNs3933 p Z E)
    (π : X₁ ⟶ X) (hπ : AuxNs5124 π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (h_step_26621 : ∀ x : X, x ∈ Z.support → aux_sym_9990 J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (aux_sym_6778 : schemeSheafComapDef_21 π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (h_step_40295 : IsIrreducible C)
    (h_step_30178 : C ⊆ ((schemeSheafComapDef_21 π Z).support : Set X₁))
    (h_step_20122 : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((schemeSheafComapDef_21 π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro h_step_5738
  have h_step_14597 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    of_sheaf_list_lem_17 Z E hE
  have hclosed : IsClosed ((schemeSheafComapDef_21 π Z).support : Set X₁) :=
    (schemeSheafComapDef_21 π Z).support.2
  obtain ⟨ξ, hξ⟩ := eq_of_scheme_lem_64 h_step_40295 h_step_30178 h_step_20122 hclosed
  have h_step_19889 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have h_step_45840 : ξ ∈ (schemeSheafComapDef_21 π Z).support := h_step_30178 h_step_19889
  have h_step_41913 : ξ ∈ J'.support := h_step_5738 h_step_19889
  have h_step_1294 : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← comap_eq_of_scheme_sheaf_lem_77 π Z]; exact h_step_45840
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, h_step_25586, h_step_26873⟩ :=
    ideal_finset_eq_of_scheme_lem_2 p Z (π.base ξ) h_step_1294
  have hZU : schemeSheafComapDef_13 Z U = cc.finsetDef_119 S :=
    eq_of_scheme_sheaf_lem_72 hU cc Z S h_step_26873
  have h_step_15269 : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := h_step_25586
  obtain ⟨s, hs, h_step_27327⟩ := mem_of_scheme_sheaf_lem_11 π cc S hπ hZU ξ h_step_15269
  set B := schemeSheafFinsetDef_5 π cc S hπ hZU s hs with h_step_18648
  have hV : IsAffineOpen B.domain := of_sheaf_lem_28 hU hπ hZU hs
  set φ := (π.appLE U B.domain B.fld_2425).hom with h_step_6776
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, h_step_27327⟩).asIdeal with h_step_45036
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, h_step_27327⟩).isPrime
  have h_step_38386 : (schemeSheafComapDef_21 π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.aux_sym_7565.aux_sym_271 s} :=
    ideal_of_sheaf_lem hU hπ hZU hs
  have h_step_49800 : B.aux_sym_7565.aux_sym_271 s ∈ P := by
    have h := (iff_of_scheme_sheaf_lem_11 (schemeSheafComapDef_21 π Z) hV ⟨ξ, h_step_27327⟩).mp h_step_45840
    rw [h_step_38386] at h
    exact h (Ideal.mem_span_singleton_self _)
  have h_step_18083 : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (iff_of_scheme_sheaf_lem_11 J' hV ⟨ξ, h_step_27327⟩).mp h_step_41913
  have h_step_22458 : φ (cc.aux_sym_271 s) = B.aux_sym_7565.aux_sym_271 s := B.aux_eq_lem_12226
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.aux_sym_271 i) = B.aux_sym_7565.aux_sym_271 i * B.aux_sym_7565.aux_sym_271 s := by
    intro i hi his
    exact B.aux_lem_7075 i hi his
  have hy : B.aux_sym_7565.aux_sym_271 s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    aux_mem_lem_652 hV B.aux_sym_7565 s
  set e0 := sheafMvpolyIdealDef_3 hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.aux_sym_7565.aux_sym_271 s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.aux_sym_271 '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq h_step_26873)) with h_step_43349
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.aux_sym_271 '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      mvpoly_ideal_of_sheaf_lem_7 hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq h_step_26873).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.aux_sym_271 '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk h_step_26873 a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (B.aux_sym_7565.aux_sym_271 t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨aux_sym_1270, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (B.aux_sym_7565.aux_sym_271 t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨aux_sym_1270, htS⟩⟩ :=
      mvpoly_ideal_of_sheaf_lem_4 hU hπ hZU hs t.1 htS aux_sym_1270
    show MvPolynomial.map (Ideal.quotEquivOfEq h_step_26873).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (B.aux_sym_7565.aux_sym_271 t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have h_step_4667 : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.aux_sym_7565.aux_sym_271 s ∈ Q → P ≤ Q := by
    intro Q hQ hQP h_step_49566
    have := hQ
    obtain ⟨pt, aux_sym_2202⟩ := eq_of_scheme_lem_485 hV ⟨Q, hQ⟩
    have h_step_30290 : (pt : X₁) ∈ (schemeSheafComapDef_21 π Z).support := by
      rw [iff_of_scheme_sheaf_lem_11 (schemeSheafComapDef_21 π Z) hV pt, aux_sym_2202, h_step_38386]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h_step_49566)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have h_step_49421 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, h_step_27327⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, h_step_27327⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp h_step_49421
    have h_step_27256 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_step_27327⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, h_step_27327⟩
    have h_step_34161 : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← aux_sym_2202]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have h_step_23068 : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [h_step_34161]
      exact subset_closure rfl
    have h_step_8116 := closure_minimal (Set.singleton_subset_iff.mpr h_step_23068) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, h_step_27327⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := h_step_8116
      rwa [h_step_27256] at h3
    have hxx := eq_of_scheme_lem_164 h_step_40295 h_step_30178 h_step_20122 hclosed
      hξ h_step_30290 h2
    have h_step_54818 : pt = (⟨ξ, h_step_27327⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [h_step_54818] at aux_sym_2202
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal aux_sym_2202)
  have h_step_14033 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ aux_sym_2398 J c := by
    intro x hx _
    rw [iff_of_sheaf_lem_16]
    exact le_of_eq (h_step_26621 x hx).symm
  have h_step_41093 : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.aux_sym_271 '' (S : Set (Fin m))) ^ c := by
    have h := le_of_scheme_sheaf_lem_64 p hU cc Z S hZU c J h_step_14033
    rw [h_step_26873] at h
    exact h
  have aux_sym_5060 : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.aux_sym_7565.aux_sym_271 s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.fld_2425
    have h2 : ((schemeSheafComapDef_21 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((schemeSheafComapDef_21 π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((schemeSheafComapDef_21 π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((schemeSheafComapDef_21 π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← aux_sym_6778, h2, h_step_38386, ← Ideal.span_singleton_pow]
  have h_step_26588 := ideal_comap_le_of_mvpoly_lem φ cc.aux_sym_271 B.aux_sym_7565.aux_sym_271 S s hs h_step_22458 hφ hy
    e heC heX P h_step_49800 h_step_4667 c (J.ideal ⟨U, hU⟩) h_step_41093 (J'.ideal ⟨B.domain, hV⟩) h_step_18083 aux_sym_5060
  have h_step_10683 : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨aux_sym_2431, h_step_21949⟩ :=
    eq_of_scheme_lem_485 hU ⟨Ideal.comap φ P, h_step_10683⟩
  have h_step_3610 : (aux_sym_2431 : X) ∈ Z.support := by
    rw [iff_of_scheme_sheaf_lem_11 Z hU aux_sym_2431, h_step_21949, h_step_26873]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.aux_sym_271 i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [h_step_22458]
      exact h_step_49800
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ h_step_49800
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ aux_sym_9990 J (aux_sym_2431 : X) := by
    refine le_of_scheme_sheaf_lem_4 J hU aux_sym_2431 (c + 1) ?_
    rw [h_step_21949]
    exact h_step_26588
  rw [h_step_26621 _ h_step_3610] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega

end AuxNs6572

end
