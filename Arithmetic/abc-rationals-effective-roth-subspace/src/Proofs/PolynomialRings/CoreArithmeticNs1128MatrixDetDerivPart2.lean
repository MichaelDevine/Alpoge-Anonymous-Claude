import Proofs.PolynomialRings.CoreArithmeticNs1128MvpolyPolyExistsPart2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
open Arithmetic2 MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace ArtinGaloisNs2880

def matrixDetDerivDef {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem abelian_heights_prop_of_sum_lem_8 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (core_arithmetic_eq_lem_15176 : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [core_arithmetic_eq_lem_15176 l l.2, zero_mul]),
    zero_add]

theorem det_iff_of_mvpoly_poly_lem {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    IsMvpolyPolyPropPred238 T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (matrixDetDerivDef T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (matrixDetDerivDef T ρ x *ᵥ fun l => v l) i := by
    intro v core_arithmetic_eq_lem_15176 i
    rw [abelian_heights_prop_of_sum_lem_8 T v _ core_arithmetic_eq_lem_15176]
    simp only [matrixDetDerivDef, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h diff_det_eq_of_matrix_lem_6 => ?_, fun diff_det_eq_of_matrix_lem_6 v core_arithmetic_eq_lem_15176 hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have core_arithmetic_eq_lem_15176 : v = 0 := h v h_step_hyp_43026 fun i hi => by rw [key v h_step_hyp_43026 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun core_arithmetic_eq_lem_15176 j)
  · have hw : (matrixDetDerivDef T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v core_arithmetic_eq_lem_15176 i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      exact diff_det_eq_of_matrix_lem_6 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, coeff_ne_zero_of_val_lem, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact core_arithmetic_eq_lem_15176 l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_232 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (MatrixLinearNs1236.PolynomialRingsNs14.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add f g hf hg => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1064 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (MatrixLinearNs1236.PolynomialRingsNs14.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MatrixLinearNs1236.PolynomialRingsNs14.subst]
  | add f g hf hg => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [MatrixLinearNs1236.PolynomialRingsNs14.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have zmodDef_48 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [Arithmetic2.V.CoreArithmeticNs62.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← zmodDef_48]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← zmodDef_48]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, zmodDef_48, e2]
  exact ⟨(ev P).2, rfl⟩

def polynomialRingsDef_8 (F : Type) [Field F] : Arithmetic2.V.CoreArithmeticNs62 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem polynomial_rings_eq_lem_974 {F : Type} [Field F] (f : F) : (polynomialRingsDef_8 F).val f = f := by
  unfold Arithmetic2.V.CoreArithmeticNs62.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem mvpoly_poly_eq_zero_lem_304 (F : Type) [Field F] : Subfield.closure ((polynomialRingsDef_8 F).A : Set F) = ⊤ := by
  simp [polynomialRingsDef_8]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_794 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : Arithmetic2.V.CoreArithmeticNs62 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (witt_subspace_eq_zero_lem_174 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : IsMvpolyPolyPropPred238 T (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x) :
    IsMvpolyPolyPropPred238 T (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [det_iff_of_mvpoly_poly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]; exact witt_subspace_eq_zero_lem_174 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i))
  have hJ' : matrixDetDerivDef T (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDetDerivDef, Q, polynomial_rings_eq_of_mvpoly_poly_lem_1064, pderiv_map, aeval_map_algebraMap]
  have matrix_eq_zero_lem_168 : matrixDetDerivDef T
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDetDerivDef, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [matrix_eq_zero_lem_168, ← AlgHom.map_det, ← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x x' hc hx' Q.det).2, h]
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, zero_mem, dite_true]
  exact z.φ.map_zero

end ArtinGaloisNs2880

theorem polynomial_rings_eq_lem_3588 : IsMvpolyPolyExistsPred240 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (ArtinGaloisNs2880.polynomialRingsDef_8 F).val ∘ c = c :=
      funext fun k => ArtinGaloisNs2880.polynomial_rings_eq_lem_974 (c k)
  obtain ⟨K, kappa3, h_step_hyp_1818, x', z, hloc, hconst, h_step_hyp_46074, witt_subspace_eq_zero_lem_174, hind, -⟩ :=
    hlift F F γ ι (ArtinGaloisNs2880.polynomialRingsDef_8 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (ArtinGaloisNs2880.mvpoly_poly_eq_zero_lem_304 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [ArtinGaloisNs2880.polynomial_rings_eq_lem_974] using hconst f (Subring.mem_top _)
  have h_step_hyp_29918 := ArtinGaloisNs2880.polynomial_rings_eq_of_mvpoly_poly_lem_794 z c ρ x x' hconst' h_step_hyp_46074 witt_subspace_eq_zero_lem_174 hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have h_inj_hyp_40 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have h_eq_hyp_9734 : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [h_eq_hyp_9734] at h_inj_hyp_40
  exact ⟨K, kappa3, h_step_hyp_1818, x', z, hloc, hconst', h_step_hyp_46074, h_step_hyp_29918, h_inj_hyp_40⟩

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs1128
