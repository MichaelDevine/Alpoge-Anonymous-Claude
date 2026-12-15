import Proofs.PolynomialRings.CoreArithmeticNs1128MvpolyPolyExistsPart2
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial NumberField _root_.AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.WittSubspaceNs138
open Fintype (card)

namespace AbelianHeightsPointNs

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem matrix_linear_eq_lem_10 (y : z.A) : z.val y = z.φ y := by
  simp [Arithmetic2.V.CoreArithmeticNs62.val]

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  simpa using matrix_linear_eq_lem_10 z 0

theorem artin_galois_mem_lem_24 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := matrix_linear_eq_lem_10 z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← matrix_linear_eq_lem_10, ← matrix_linear_eq_lem_10] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def IsMvpolyPolyMemPred6 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def IsMvpolyPolyMemPred16 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem abelian_heights_eq_lem_1580 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (IsMvpolyPolyMemPred6 z hF c u hu) = mvpolyPolyDef_56 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [IsMvpolyPolyMemPred6, mvpolyPolyDef_56]
  · rintro (k | i) <;> simp [IsMvpolyPolyMemPred6, mvpolyPolyDef_56]

theorem abelian_heights_eq_lem_424 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (IsMvpolyPolyMemPred6 z hF c u hu) = mvpolyPolyDef_56 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [IsMvpolyPolyMemPred6, mvpolyPolyDef_56]
  · rintro (k | i)
    · simp only [IsMvpolyPolyMemPred6, RingHom.comp_apply, mvpolyPolyDef_56, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← matrix_linear_eq_lem_10]
      exact (hF _).2
    · simp only [IsMvpolyPolyMemPred6, RingHom.comp_apply, mvpolyPolyDef_56, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← matrix_linear_eq_lem_10]

theorem abelian_heights_eq_lem_1944 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (IsMvpolyPolyMemPred16 z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [IsMvpolyPolyMemPred16]
  · intro i; simp [IsMvpolyPolyMemPred16]

theorem abelian_heights_eq_lem_1706 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (IsMvpolyPolyMemPred16 z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [IsMvpolyPolyMemPred16, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← matrix_linear_eq_lem_10]
    exact (hF f).2
  · intro i
    simp only [IsMvpolyPolyMemPred16, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← matrix_linear_eq_lem_10]

theorem abelian_heights_mem_of_mvpoly_poly_lem_14 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    mvpolyPolyDef_56 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (mvpolyPolyDef_56 (algebraMap F K ∘ c) u
        P) =
        mvpolyPolyDef_56 c (z.val ∘ u) P := by
  have e1 : mvpolyPolyDef_56 (algebraMap F K ∘ c) u P = (IsMvpolyPolyMemPred6 z hF c u hu P : K) :=
    (RingHom.congr_fun (abelian_heights_eq_lem_1580 z hF c u hu) P).symm
  refine ⟨e1 ▸ (IsMvpolyPolyMemPred6 z hF c u hu P).2, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, ← RingHom.comp_apply, abelian_heights_eq_lem_424 z hF c u hu]

theorem abelian_heights_mem_of_mvpoly_poly_lem_12 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    mvpolyPolyDef_1012 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (mvpolyPolyDef_1012 (algebraMap F K ∘ c) u Θ q) = mvpolyPolyDef_1012 c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (IsMvpolyPolyMemPred6 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (mvpolyPolyDef_56 (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← abelian_heights_eq_lem_1580 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (mvpolyPolyDef_56 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← abelian_heights_eq_lem_424 z hF c u hu]
    · simp [ψ, matrix_linear_eq_lem_10 z ⟨Θ, hΘ⟩]
  have e1 : mvpolyPolyDef_1012 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, ← RingHom.comp_apply, h2]
  rfl

theorem abelian_heights_mem_of_mvpoly_poly_lem_8 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
  let ψ := Polynomial.eval₂RingHom (IsMvpolyPolyMemPred16 z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (abelian_heights_eq_lem_1944 z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (abelian_heights_eq_lem_1706 z hF u hu) p
    · simp [ψ, matrix_linear_eq_lem_10 z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, ← RingHom.comp_apply, h2]
  rfl

end Point

section h_step_hyp_26134
variable {γ σ F : Type} [Field F]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_400 {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    mvpolyPolyDef_56 c x P = aeval (Sum.elim c x) P := by
  rw [mvpolyPolyDef_56, aeval_def, algebraMap_int_eq]
  rfl

theorem abelian_heights_eq_of_mvpoly_poly_lem_44 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : mvpolyPolyDef_56 c x (rename (Sum.map j id) P) = mvpolyPolyDef_56 (c
        ∘ j) x P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename, Sum.elim_comp_map]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = mvpolyPolyDef_56 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst, mvpolyPolyDef_56]
  | add p q hp hq => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [mvpolyPolyDef_56]

theorem abelian_heights_eq_of_mvpoly_poly_lem_72 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = mvpolyPolyDef_56 c u P :=
  polynomial_rings_eq_of_mvpoly_poly_lem_232 c u P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1064 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem abelian_heights_eq_of_mvpoly_poly_lem_18 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : IsMvpolyPolyPropPred238 T (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) (ρ i)) x) :
        IsMvpolyPolyPropPred238 T (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x := by
  simpa only [IsMvpolyPolyPropPred238, polynomial_rings_eq_of_mvpoly_poly_lem_1064, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end h_step_hyp_26134

section h_step_hyp_3386
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem abelian_heights_eq_lem_846 (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def IsMvpolyPolyEqPred34 : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def mvpolyPolyDef_306 {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def matrix_linear_eq_lem_7442 (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (IsMvpolyPolyEqPred34 e) P)).map (mvpolyPolyDef_306 c)

theorem abelian_heights_eq_of_mvpoly_poly_lem_88 {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) =
        (matrix_linear_eq_lem_7442 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, matrix_linear_eq_lem_7442, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        matrix_linear_eq_lem_7442] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        matrix_linear_eq_lem_7442] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_some]
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_none]
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_some]

end h_step_hyp_3386

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem abelian_heights_prop_lem_492 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : IsMvpolyPolyInfPlaceExistsPred10 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : IsMvpolyPolyInfPlaceExistsPred10 d' r' t :=
  let ⟨H, h0, IsPolyCoeffNatDegLePred6, hc, core_arithmetic_eq_lem_15176⟩ := h
  ⟨H, h0, IsPolyCoeffNatDegLePred6.trans hd, fun α => (hc α).trans hr, core_arithmetic_eq_lem_15176⟩

theorem abelian_heights_prop_of_mvpoly_poly_lem_68 (relation : IsMvpolyPolySumNeZeroPred4) (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded2 g P) (hP0 :
        MatrixLinearNs1236.PolynomialRingsNs14.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (MatrixLinearNs1236.PolynomialRingsNs14.subst c P) = 0) :
    IsMvpolyPolyInfPlaceExistsPred10 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set CombinatoricsGraphNs812 := matrix_linear_eq_lem_7442 e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [abelian_heights_eq_lem_846]
  have hgen : CombinatoricsGraphNs812.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← abelian_heights_eq_of_mvpoly_poly_lem_88, hw]
    exact hrel
  have coeff_ne_zero_of_val_lem : CombinatoricsGraphNs812 ≠ 0 := by
    intro h0
    apply hP0
    have h1 := abelian_heights_eq_of_mvpoly_poly_lem_88 e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (abelian_heights_eq_lem_846 e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := CombinatoricsGraphNs812.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ CombinatoricsGraphNs812 :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have core_arithmetic_exists_lem_758 : CombinatoricsGraphNs812.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr coeff_ne_zero_of_val_lem
  have h_step_hyp_14068 : R.coeff 0 = CombinatoricsGraphNs812.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have h_step_hyp_47922 : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, zmodDef_48⟩ := abelian_heights_mem_of_mvpoly_poly_lem_8 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [h_step_hyp_47922, artin_galois_eq_zero_lem_6, hxe, hyv, Polynomial.eval₂_at_zero, h_step_hyp_14068] at zmodDef_48
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (IsMvpolyPolyEqPred34 e) P)).coeff k
  have hq : CombinatoricsGraphNs812.coeff k = MatrixLinearNs1236.PolynomialRingsNs14.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact core_arithmetic_exists_lem_758
  · rw [← hq]
    simpa using zmodDef_48.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem abelian_heights_le_lem_360 (hG : WittSubspaceNs1180 a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold coreArithmeticDef_1626
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem abelian_heights_le_lem_8 (hG : WittSubspaceNs1180 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (abelian_heights_le_lem_360 hG b)

theorem core_arithmetic_le_lem_262 (hG : WittSubspaceNs1180 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((abelian_heights_le_lem_8 hG _).trans' (by omega))

theorem combinatorics_graph_le_lem_1586 (hG : WittSubspaceNs1180 a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (core_arithmetic_le_lem_262 hG d b')

theorem abelian_heights_le_lem_634 (hG : WittSubspaceNs1180 a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (abelian_heights_le_lem_360 hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem abelian_heights_le_lem_952 {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_312 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (core_arithmetic_eq_lem_15176 : CoreArithmeticModelNs g 𝓜 I) : CoreArithmeticModelNs g' 𝓜 I :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, core_arithmetic_eq_lem_15176.2.2.1.trans h, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h core_arithmetic_eq_lem_15176.2.2.2.1,
      witt_subspace_prop_of_mvpoly_poly_lem_18 h core_arithmetic_eq_lem_15176.2.2.2.2.1,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 h (core_arithmetic_eq_lem_15176.2.2.2.2.2.1 f), fun β =>
        MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h (core_arithmetic_eq_lem_15176.2.2.2.2.2.2 β)⟩

theorem log_height_le_lem_74 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem abelian_heights_prop_of_mvpoly_poly_lem_30 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded2 N θ) (h_le_hyp_4608 : PolynomialRingsNs1488 N el) (hdl : Bounded2 N dl) {v : F}
    (hD : mvpolyPolyDef_56 c (x ∘ e) dl ≠ 0)
    (core_arithmetic_eq_lem_15176 : mvpolyPolyDef_56 c (x ∘ e) dl * v = mvpolyPolyDef_1012 c (x ∘ e) (mvpolyPolyDef_56 c x θ) el)
             :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_eq_hyp_9790 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = mvpolyPolyDef_56 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      mvpolyPolyDef_56 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_eq_hyp_9790 P
  have IsPolyCoeffNatDegLePred6 := h_le_hyp_4608.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10
        _ _ fun i hi =>
      MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (?_ : N + i * N ≤ N + N * N)
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020
              (h_le_hyp_4608.2 i) _) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
      (by nlinarith) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hdl _)
  · rw [h_eq_hyp_9790]
    exact hD
  · rw [h_eq_hyp_9790, core_arithmetic_eq_lem_15176]
    unfold mvpolyPolyDef_1012
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]

end Model

end AbelianHeightsPointNs

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
