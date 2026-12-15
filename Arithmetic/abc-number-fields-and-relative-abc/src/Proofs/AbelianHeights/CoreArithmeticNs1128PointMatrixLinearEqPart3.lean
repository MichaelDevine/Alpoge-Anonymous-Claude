import Proofs.PolynomialRings.CoreArithmeticNs1128NatDegLePart3
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart7

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs48 Arithmetic2.V.ArtinGaloisNs3096
  Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Arithmetic2.V.MatrixLinearNs768 (MatrixLinearNs82)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

namespace AbelianHeightsPointNs

section Point
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem matrix_linear_eq_lem_10 (y : z.A) : z.val y = z.φ y := by
  simp [CoreArithmeticNs62.val]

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
    z.A.subtype.comp (IsMvpolyPolyMemPred6 z hF c u hu) = abelianHeightsDef_36 (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [IsMvpolyPolyMemPred6, abelianHeightsDef_36]
  · rintro (k | i) <;> simp [IsMvpolyPolyMemPred6, abelianHeightsDef_36]

theorem abelian_heights_eq_lem_424 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (IsMvpolyPolyMemPred6 z hF c u hu) = abelianHeightsDef_36 c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [IsMvpolyPolyMemPred6, abelianHeightsDef_36]
  · rintro (k | i)
    · simp only [IsMvpolyPolyMemPred6, RingHom.comp_apply, abelianHeightsDef_36, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← matrix_linear_eq_lem_10]
      exact (hF _).2
    · simp only [IsMvpolyPolyMemPred6, RingHom.comp_apply, abelianHeightsDef_36, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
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
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← matrix_linear_eq_lem_10]
    exact (hF f).2
  · intro i
    simp only [IsMvpolyPolyMemPred16, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← matrix_linear_eq_lem_10]

theorem abelian_heights_mem_of_mvpoly_poly_lem_14 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    abelianHeightsDef_36 (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (abelianHeightsDef_36 (algebraMap F K ∘ c) u P) =
        abelianHeightsDef_36 c (z.val ∘ u) P := by
  have e1 : abelianHeightsDef_36 (algebraMap F K ∘ c) u P = (IsMvpolyPolyMemPred6 z hF c u hu P : K) :=
    (RingHom.congr_fun (abelian_heights_eq_lem_1580 z hF c u hu) P).symm
  refine ⟨e1 ▸ (IsMvpolyPolyMemPred6 z hF c u hu P).2, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, ← RingHom.comp_apply, abelian_heights_eq_lem_424 z hF c u hu]

theorem abelian_heights_mem_of_mvpoly_poly_lem_12 {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    mvpolyPolyDef_1352 (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (mvpolyPolyDef_1352 (algebraMap F K ∘ c) u Θ q) = mvpolyPolyDef_1352 c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (IsMvpolyPolyMemPred6 z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (abelianHeightsDef_36 (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← abelian_heights_eq_lem_1580 z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (abelianHeightsDef_36 c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← abelian_heights_eq_lem_424 z hF c u hu]
    · simp [ψ, matrix_linear_eq_lem_10 z ⟨Θ, hΘ⟩]
  have e1 : mvpolyPolyDef_1352 (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, matrix_linear_eq_lem_10, ← RingHom.comp_apply, h2]
  rfl

theorem abelian_heights_mem_of_mvpoly_poly_lem_8 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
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
    abelianHeightsDef_36 c x P = aeval (Sum.elim c x) P := by
  rw [abelianHeightsDef_36, aeval_def, algebraMap_int_eq]
  rfl

theorem abelian_heights_eq_of_mvpoly_poly_lem_44 {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : abelianHeightsDef_36 c x (rename (Sum.map j id) P) = abelianHeightsDef_36 (c ∘ j) x P := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_400, polynomial_rings_eq_of_mvpoly_poly_lem_400, aeval_rename, Sum.elim_comp_map]
  rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = abelianHeightsDef_36 (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, abelianHeightsDef_36]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [abelianHeightsDef_36]

theorem abelian_heights_eq_of_mvpoly_poly_lem_72 (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = abelianHeightsDef_36 c u P :=
  polynomial_rings_eq_of_mvpoly_poly_lem_232 c u P

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1064 {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem abelian_heights_eq_of_mvpoly_poly_lem_18 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : IsMvpolyPolyPropPred238 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        IsMvpolyPolyPropPred238 T (fun i => subst c (ρ i)) x := by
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
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (matrix_linear_eq_lem_7442 e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, matrix_linear_eq_lem_7442, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, matrix_linear_eq_lem_7442] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, matrix_linear_eq_lem_7442] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_some]
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_none]
    · simp [IsMvpolyPolyEqPred34, mvpolyPolyDef_306, optionEquivLeft_X_some]

end h_step_hyp_3386

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem abelian_heights_prop_lem_492 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : IsMvpolyPolyExistsPred246 d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : IsMvpolyPolyExistsPred246 d' r' t :=
  let ⟨H, h0, IsPolyCoeffNatDegLePred6, hc, core_arithmetic_eq_lem_15176⟩ := h
  ⟨H, h0, IsPolyCoeffNatDegLePred6.trans hd, fun α => (hc α).trans hr, core_arithmetic_eq_lem_15176⟩

theorem abelian_heights_prop_of_mvpoly_poly_lem_68 (relation : IsMvpolyPolySumNeZeroPred4) (z : CoreArithmeticNs62 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded2 g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    IsMvpolyPolyExistsPred246 g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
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
  have hq : CombinatoricsGraphNs812.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((combinatorics_graph_prop_of_mvpoly_poly_lem_118 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hP _)).2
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
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_312 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : ArtinGaloisNs80 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (core_arithmetic_eq_lem_15176 : CoreArithmeticModelNs g 𝓜 I) : CoreArithmeticModelNs g' 𝓜 I :=
  ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, core_arithmetic_eq_lem_15176.2.2.1.trans h, witt_subspace_prop_of_mvpoly_poly_lem_190 h core_arithmetic_eq_lem_15176.2.2.2.1, witt_subspace_prop_of_mvpoly_poly_lem_18 h core_arithmetic_eq_lem_15176.2.2.2.2.1,
    fun f => witt_subspace_prop_of_mvpoly_poly_lem_18 h (core_arithmetic_eq_lem_15176.2.2.2.2.2.1 f), fun β => witt_subspace_prop_of_mvpoly_poly_lem_190 h (core_arithmetic_eq_lem_15176.2.2.2.2.2.2 β)⟩

theorem log_height_le_lem_74 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem abelian_heights_prop_of_mvpoly_poly_lem_30 {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded2 N θ) (h_le_hyp_4608 : PolynomialRingsNs1488 N el) (hdl : Bounded2 N dl) {v : F}
    (hD : abelianHeightsDef_36 c (x ∘ e) dl ≠ 0)
    (core_arithmetic_eq_lem_15176 : abelianHeightsDef_36 c (x ∘ e) dl * v = mvpolyPolyDef_1352 c (x ∘ e) (abelianHeightsDef_36 c x θ) el) :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have h_eq_hyp_9790 : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = abelianHeightsDef_36 c (x ∘ e) P := by
    intro P
    rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_400, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      abelianHeightsDef_36 c (x ∘ e) :=
    RingHom.ext fun P => by simpa using h_eq_hyp_9790 P
  have IsPolyCoeffNatDegLePred6 := h_le_hyp_4608.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun i hi =>
      witt_subspace_prop_of_mvpoly_poly_lem_190 (?_ : N + i * N ≤ N + N * N)
          (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (h_le_hyp_4608.2 i) _) (polynomial_rings_prop_of_mvpoly_poly_lem_318 hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by nlinarith) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 hdl _)
  · rw [h_eq_hyp_9790]
    exact hD
  · rw [h_eq_hyp_9790, core_arithmetic_eq_lem_15176]
    unfold mvpolyPolyDef_1352
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← polynomial_rings_eq_of_mvpoly_poly_lem_400]

end Model

end AbelianHeightsPointNs

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs48 Arithmetic2.V.ArtinGaloisNs3096
  Arithmetic2.V.EffectiveForm.CombinatoricsGraphNs518 Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128 Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128.AbelianHeightsPointNs
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Fintype (card)

theorem abelian_heights_prop_lem_214 (generic : IsMvpolyPolyExistsPred240) (relation : IsMvpolyPolySumNeZeroPred4)
    (model : IsPolynomialRingsEqPred378) :
    IsPolynomialRingsEqPred744 := by
  intro hlift h_supp_mem_hyp_54 hcover a G G' core_arithmetic_exists_lem_630 hquot h_step_hyp_29918 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι h_step_hyp_44942 hρ
    het hx0 hnd
  obtain ⟨h_le_hyp_5482, h_eq_hyp_32⟩ := core_arithmetic_exists_lem_630
  obtain ⟨K, _, _, x', z, hloc, hF, hx, h_step_hyp_53846, hind⟩ := generic hlift F γ ι s c e ρ x het
  have h_eq_hyp_7332 := abelian_heights_eq_of_mvpoly_poly_lem_18 _ c ρ x' h_step_hyp_53846
  obtain ⟨γ', _, c', j, θ, W, B, A, h_le_hyp_810, hθ, hW, hB, hA, h_step_hyp_18768, h_prod_mem_hyp_4⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ h_eq_hyp_7332 hind
  dsimp only at h_prod_mem_hyp_4
  obtain ⟨h_step_hyp_4764, artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_16014, hBA⟩ := h_prod_mem_hyp_4
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h_step_hyp_57218 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, abelianHeightsDef_36 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (abelianHeightsDef_36 (algebraMap F K ∘ c) x' P) = abelianHeightsDef_36 c x P := by
    intro P
    have h := abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c x' hxA P
    rwa [hvx] at h
  have h_eq_hyp_9790 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      abelianHeightsDef_36 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          abelianHeightsDef_36 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [abelian_heights_eq_of_mvpoly_poly_lem_44, Function.comp_assoc, h_le_hyp_810.1]
  have coeff_ne_zero_of_val_lem : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, abelianHeightsDef_36 c x P ≠ 0 →
      abelianHeightsDef_36 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h_eq_hyp_9790] at h0
    apply hP
    rw [← (hspec P).2, h0, artin_galois_eq_zero_lem_6]
  have h_log_height_le_hyp_4 : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, artin_galois_eq_zero_lem_6])
  set g₁ := G g + a + g with hg₁
  have h_le_hyp_724 := abelian_heights_le_lem_8 h_le_hyp_5482 g
  have h_le_hyp_8934 : g₁ ≤ G^[2] g := by
    have h := abelian_heights_le_lem_360 h_le_hyp_5482 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h_le_hyp_810.2.1
    omega
  obtain ⟨Φ, _, 𝓜, polynomial_rings_eq_of_inj_prod_lem, co, sym, h_step_hyp_52616, -, matrix_linear_exists_lem_288, h_step_hyp_31436, huniv⟩ :=
      model h_supp_mem_hyp_54 hcover a G h_le_hyp_5482 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hθ) (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) hW) (witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) hB)
    (fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (by omega) (hA l)) h_step_hyp_18768 hind h_log_height_le_hyp_4
    (fun f => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hnd f).1 _),
      witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hnd f).2.1 _), coeff_ne_zero_of_val_lem _ (hnd f).2.2.1,
          coeff_ne_zero_of_val_lem _ (hnd f).2.2.2⟩)
    h_step_hyp_4764 artin_galois_exists_of_submodule_matrix_lem h_step_hyp_16014 hBA
  set N := G^[4] g₁ with hN
  have h_le_hyp_9180 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact combinatorics_graph_le_lem_1586 h_le_hyp_5482 le_rfl h_le_hyp_8934
  have core_arithmetic_le_of_exp_norm_lem : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (combinatorics_graph_le_lem_1586 h_le_hyp_5482 hi le_rfl).trans (h_eq_hyp_32 g)
  have h_log_le_hyp_542 : G g ≤ N := by
    have h := combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have val_fld_4214 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact core_arithmetic_le_of_exp_norm_lem 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => log_height_le_lem_74 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h_le_hyp_810.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_810.2.1) (by positivity)
  by_cases h_discr_eq_hyp_4 : abelianHeightsDef_36 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply matrix_linear_exists_lem_288.1.ne_zero
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_232, h0, map_zero]
    have h_mem_hyp_1406 : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [abelian_heights_eq_of_mvpoly_poly_lem_72]
      exact h_discr_eq_hyp_4
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h_step_hyp_52616.2.2.2.1 hsub h_mem_hyp_1406
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (abelian_heights_le_lem_634 h_le_hyp_5482 (by omega) (h_log_le_hyp_542.trans h_le_hyp_9180)).trans val_fld_4214
    refine abelian_heights_prop_lem_492 hrel (h_le_hyp_9180.trans (core_arithmetic_le_of_exp_norm_lem 6 (by omega))) ?_
    have := abelian_heights_le_lem_952 (Y := 0) hS le_rfl hC hM
    simpa using this
  have h_le_hyp_2648 : G g ≤ G' g := by
    have h := core_arithmetic_le_of_exp_norm_lem 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h_exists_hyp_62 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g h ∧ abelianHeightsDef_36 c x h = 0 ∧
      abelianHeightsDef_36 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, infPlaceFinPlaceDiscrDef, hh'⟩ := h_exists_hyp_62
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h_step_hyp_39192⟩ := h_step_hyp_29918 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh h_eq_hyp_7332
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_232 c x' h] at h_step_hyp_39192
    have hrel := abelian_heights_prop_of_mvpoly_poly_lem_68 relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, infPlaceFinPlaceDiscrDef]) h_step_hyp_39192
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := abelian_heights_le_lem_8 h_le_hyp_5482 (G g); omega)
      (core_arithmetic_le_of_exp_norm_lem 2 (by omega))
    refine abelian_heights_prop_lem_492 hrel h_le_hyp_2648 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h_exists_hyp_62
    obtain ⟨h_submodule_mem_hyp_80, h_step_hyp_46538⟩ := abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [h_step_hyp_57218] at h_step_hyp_46538
    obtain ⟨h_step_hyp_16134, h_step_hyp_12032⟩ := abelian_heights_mem_of_mvpoly_poly_lem_14 z hF c' x' hxA θ
    rw [hvx] at h_step_hyp_12032
    have h_step_hyp_11082 : ∀ f, polynomial_rings_eq_of_inj_prod_lem f ∈ z.A ∧
        abelianHeightsDef_36 c' (x ∘ e) 𝓜.dl * z.val (polynomial_rings_eq_of_inj_prod_lem f) = mvpolyPolyDef_1352 c' (x ∘ e) (abelianHeightsDef_36 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h_mem_hyp_2436, h_step_hyp_38680⟩ := abelian_heights_mem_of_mvpoly_poly_lem_12 z hF c' (x' ∘ e) (fun i => hxA _) h_step_hyp_16134 (𝓜.el f)
      rw [h_step_hyp_57218, h_step_hyp_12032] at h_step_hyp_38680
      have hinv : (abelianHeightsDef_36 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ h_submodule_mem_hyp_80 (by rw [h_step_hyp_46538]; exact h_discr_eq_hyp_4)
      have hmem : polynomial_rings_eq_of_inj_prod_lem f ∈ z.A := by
        have h := matrix_linear_exists_lem_288.2.2 f
        have hq : polynomial_rings_eq_of_inj_prod_lem f = (abelianHeightsDef_36 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            mvpolyPolyDef_1352 (algebraMap F K ∘ c') (x' ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ matrix_linear_exists_lem_288.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h_mem_hyp_2436
      refine ⟨hmem, ?_⟩
      rw [← h_step_hyp_46538, ← artin_galois_mem_lem_24 z h_submodule_mem_hyp_80 hmem, matrix_linear_exists_lem_288.2.2 f, h_step_hyp_38680]
    have hWx : mvpolyPolyDef_1352 c' (x ∘ e) (abelianHeightsDef_36 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h_step_hyp_33888⟩ := abelian_heights_mem_of_mvpoly_poly_lem_12 z hF c' (x' ∘ e) (fun i => hxA _) h_step_hyp_16134 𝓜.W
      rw [h_step_hyp_57218, h_step_hyp_12032, matrix_linear_exists_lem_288.2.1, artin_galois_eq_zero_lem_6] at h_step_hyp_33888
      exact h_step_hyp_33888.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, abelianHeightsDef_36 c' x θ, fun f => z.val (polynomial_rings_eq_of_inj_prod_lem f),
        co, sym,
      ⟨h_le_hyp_810.1, h_le_hyp_810.2.1.trans h_le_hyp_2648, fun k => (h_le_hyp_810.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_2648) (by positivity))⟩,
      artin_galois_prop_of_mvpoly_poly_lem_312 (h_le_hyp_9180.trans (core_arithmetic_le_of_exp_norm_lem 6 (by omega))) h_step_hyp_52616,
          ⟨isUnit_iff_ne_zero.mpr h_discr_eq_hyp_4, hWx, fun f => (h_step_hyp_11082 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show polynomial_rings_eq_of_inj_prod_lem (co l) = x' l from congrFun h_step_hyp_31436 l, (hx l).2]
    · intro f
      have hq := abelian_heights_prop_of_mvpoly_poly_lem_30 c' x e θ (𝓜.el f) 𝓜.dl (witt_subspace_prop_of_mvpoly_poly_lem_190 h_log_le_hyp_542 hθ)
          (h_step_hyp_52616.2.2.2.2.2.1 f)
        h_step_hyp_52616.2.2.2.1 h_discr_eq_hyp_4 (h_step_hyp_11082 f).2
      have h_eq_hyp_7622 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h_eq_hyp_7622
      simp only [Sum.elim_inl, Sum.elim_inr] at h_eq_hyp_7622
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (abelian_heights_le_lem_360 h_le_hyp_5482 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 2) (j := 2) le_rfl h_le_hyp_9180
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h_le_hyp_5482.1 hsq) h
      have val_fld_650 : G g ≤ G^[8] g := by
        have h := combinatorics_graph_le_lem_1586 h_le_hyp_5482 (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have val_fld_5206 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h_eq_hyp_32 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (abelian_heights_le_lem_634 h_le_hyp_5482 (by omega) val_fld_650).trans val_fld_5206
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => log_height_le_lem_74 _
      rw [← add_assoc] at h_eq_hyp_7622
      exact h_eq_hyp_7622.trans (abelian_heights_le_lem_952 hS hX hC hM)
    · intro S _ c'' T Θ v' h_exists_hyp_278 h_step_hyp_36812
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' h_exists_hyp_278 h_step_hyp_36812
      refine ⟨h1, fun f => ?_, fun h hh infPlaceFinPlaceDiscrDef => ?_⟩
      · simpa only [abelian_heights_eq_of_mvpoly_poly_lem_44] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h_eq_hyp_9790]; exact h_exists_hyp_62 h hh infPlaceFinPlaceDiscrDef)
        rwa [abelian_heights_eq_of_mvpoly_poly_lem_44] at h4

end Arithmetic2.V.WittSubspaceNs66
