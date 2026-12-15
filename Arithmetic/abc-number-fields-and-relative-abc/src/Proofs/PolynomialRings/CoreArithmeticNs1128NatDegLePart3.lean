import Proofs.PolynomialRings.CoreArithmeticNs1128MvpolyPolyEqPart3
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506Part2

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial

namespace PolynomialRingsNs1652

theorem nat_deg_le_of_poly_irred_lem {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (h_step_hyp_57232 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (h_step_hyp_40860 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have artin_galois_exists_of_submodule_matrix_lem := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact h_step_hyp_57232)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact h_step_hyp_40860)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← artin_galois_exists_of_submodule_matrix_lem, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem irred_exists_lem_10 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end PolynomialRingsNs1652

open PolynomialRingsNs1652 in
theorem polynomial_rings_eq_lem_5380 : PolynomialRingsNs1652 := by
  intro s F K _ _ _ W ϑ t hW ht h_step_hyp_4764
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, h_step_hyp_43100, h_dvd_hyp_66, h_step_hyp_53970⟩ := irred_exists_lem_10 φ.toRingHom hW h_step_hyp_4764
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h_step_hyp_43100.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with h_step_hyp_56340
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 h_step_hyp_43100
  have h_step_hyp_63070 : φ V = 0 := by
    rw [h_step_hyp_56340, map_mul]
    exact mul_eq_zero_of_right _ h_step_hyp_53970
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have h_step_hyp_57232 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, polynomial_rings_eq_of_mvpoly_poly_lem_666]; exact h_step_hyp_63070
  have h_irred_hyp_26 : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at h_step_hyp_57232
    have hc : p.coeff 0 = 0 := hinj (by simpa using h_step_hyp_57232)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact h_irred_hyp_26.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, h_step_hyp_63070, hpos, fun b h_nat_deg_le_hyp_40 h_step_hyp_40860 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ h_dvd_hyp_66
    rw [h_step_hyp_56340, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [h_step_hyp_56340, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := nat_deg_le_of_poly_irred_lem (aeval t).toRingHom hinj h_irred_hyp_26 (hpdeg ▸ hpos) h_step_hyp_57232 hb h_step_hyp_40860
    omega

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs48 Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Arithmetic2.V.MatrixLinearNs768 (MatrixLinearNs82)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

def IsMvpolyPolyExistsPred240 : Prop := IsMvpolyPolyExistsPred24 →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : CoreArithmeticNs62 K F), MatrixLinearNs82 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def IsMvpolyPolySumNeZeroPred4 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    IsMvpolyPolyExistsPred246 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def PolynomialRingsMultivariateNs (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ →
      PolynomialRingsNs1488 g W →
  PolynomialRingsNs1488 g B → (∀ l, PolynomialRingsNs1488 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ abelianHeightsDef_36 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    abelianHeightsDef_36 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) W = 0 →
  IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) W →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) B * x l =
    mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ArtinGaloisNs80 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      CoreArithmeticModelNs (G^[4] g) 𝓜 (primePrimeDef c) ∧ 𝓜.W = W ∧
      IsWittSubspacePropPred52 𝓜 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          MatrixLinearNs402 (primePrimeDef c) c'' →
        IsWittSubspacePropPred52 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (abelianHeightsDef_36 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * abelianHeightsDef_36 c'' (v' ∘ co) (den f) = abelianHeightsDef_36 c'' (v' ∘ co) (num f)) ∧
          ∀ h, abelianHeightsDef_36 (algebraMap F K ∘ c) x h = 0 → abelianHeightsDef_36 c'' (v' ∘ co) h = 0

def IsPolynomialRingsEqPred378 : Prop := ArtinGaloisStruct378 → IsMvpolyPolyEqZeroPred8 → ∀ a G, WittSubspaceNs1180 a G →
    PolynomialRingsNs1234 G → PolynomialRingsMultivariateNs G

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end

section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Arithmetic2.V.MatrixLinearNs768 (MatrixLinearNs82)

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
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1064 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : CoreArithmeticNs62 K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have zmodDef_48 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [CoreArithmeticNs62.val]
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

def polynomialRingsDef_8 (F : Type) [Field F] : CoreArithmeticNs62 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem polynomial_rings_eq_lem_974 {F : Type} [Field F] (f : F) : (polynomialRingsDef_8 F).val f = f := by
  unfold CoreArithmeticNs62.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem mvpoly_poly_eq_zero_lem_304 (F : Type) [Field F] : Subfield.closure ((polynomialRingsDef_8 F).A : Set F) = ⊤ := by
  simp [polynomialRingsDef_8]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_794 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : CoreArithmeticNs62 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (witt_subspace_eq_zero_lem_174 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : IsMvpolyPolyPropPred238 T (fun i => subst c (ρ i)) x) :
    IsMvpolyPolyPropPred238 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [det_iff_of_mvpoly_poly_lem] at hx ⊢
  refine ⟨fun i hi => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_232]; exact witt_subspace_eq_zero_lem_174 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : matrixDetDerivDef T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDetDerivDef, Q, polynomial_rings_eq_of_mvpoly_poly_lem_1064, pderiv_map, aeval_map_algebraMap]
  have matrix_eq_zero_lem_168 : matrixDetDerivDef T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDetDerivDef, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [matrix_eq_zero_lem_168, ← AlgHom.map_det, ← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z x x' hc hx' Q.det).2, h]
  simp only [CoreArithmeticNs62.val, zero_mem, dite_true]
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

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128

end

end
