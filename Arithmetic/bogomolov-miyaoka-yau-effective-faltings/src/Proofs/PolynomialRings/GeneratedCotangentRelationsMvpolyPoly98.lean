module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsNs1086
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNe

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveForm
open Arithmetic2.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def mvpolyPolyDef_98 {k : Type} [Field k] (θ : k) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) :
    PolynomialRingsNs1086 r B → F :=
  wittSubspaceDef_616 (algebraMap k F θ) (fun l => z l / z o) e
    (aeval (fun l => z l / z o) (specialise θ qs))

structure PolynomialRingsRelationsNs (G : ℕ → ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {ι : Type}
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (μ : MvPolynomial Unit ℤ)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (B : Finset (Fin (r + 1))) (m₀ : ℕ) : Type 1 where
  Z : PolynomialRingsNs116 k r
  core_arithmetic_eq_lem_3826 : Z.o = o
  T : Finset (PolynomialRingsNs1086 r B)
  mvpoly_poly_fld_6 : PolynomialRingsNs1086 r B → MvPolynomial (PolynomialRingsNs1086 r B) ℤ
  m : ℕ
  combinatorics_graph_le_lem_680 : m ≤ (coreArithmeticDef_2284 (polynomialRingsDef_576 G))^[Fintype.card (PolynomialRingsNs1086 r B)] m₀
  artin_galois_le_lem_1488 : m₀ ≤ m
  val_fld_696 : T ⊆ absDef_38 o
  keep : ∀ i ∉ absDef_38 o, mvpoly_poly_fld_6 i = mvpolyPolyMvpolyDef_160 μ qs e o i
  etale : IsMvpolyPolyPropPred238 T mvpoly_poly_fld_6 (mvpolyPolyDef_98 θ qs e z o)
  bounded : ∀ i ∉ T, Bounded2 m (mvpoly_poly_fld_6 i)
  val_fld_6508 : ¬ Exceptional (polynomialRingsDef_576 G m) fun t : T => mvpolyPolyDef_98 (B := B) θ qs e z o t.1
  w : PolynomialRingsNs1086 r B → Z.K
  prop_fld_802 : ∀ l, w (PolynomialRingsNs1086.artinGaloisDef_50 l) = Z.ξ l
  val_fld_3228 : w PolynomialRingsNs1086.matrixLinearDef_20 = algebraMap k Z.K θ
  spec : Specialises w (mvpolyPolyDef_98 θ qs e z o)
  rel : ∀ i ∉ T, aeval w (mvpoly_poly_fld_6 i) = 0
  indep : AlgebraicIndependent ℚ fun t : T => w t
  free : Fin Z.n ≃ T
  dual : ∀ s t, Z.D s (w (free t)) = if s = t then 1 else 0
  size : ∀ i, AlgOfSize (G m) (fun t : T => w t) (w i)
  eqns : ∀ i, aeval Z.ξ (ρ i) = 0
  points : ∀ 𝒢 : Finset Z.K, Field.FewOptimal (G^[12] m) (fun t : T => w t) 𝒢 →
    ∃ φ : Arithmetic2.V.CoreArithmeticNs62 Z.K F,
      Z.ArtinGaloisNs2558 𝒢 z φ ∧ ∀ i, w i ∈ φ.A ∧ φ.val (w i) = mvpolyPolyDef_98 θ qs e z o i

section Relations
variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (CoreArithmeticNs2082 : PolynomialRingsRelationsNs G θ ρ μ qs e z o B m₀)

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_zero_lem_302 {i : PolynomialRingsNs1086 r B} (hi : i ∉ absDef_38 o) :
    aeval CoreArithmeticNs2082.w (mvpolyPolyMvpolyDef_160 μ qs e o i) = 0 := by
  rw [← CoreArithmeticNs2082.keep i hi]
  exact CoreArithmeticNs2082.rel i fun h => hi (CoreArithmeticNs2082.val_fld_696 h)

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_lem_1494 (l : Fin (r + 1)) (b : B) :
    CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b) * CoreArithmeticNs2082.Z.ξ b = CoreArithmeticNs2082.Z.ξ l := by
  have h := CoreArithmeticNs2082.polynomial_rings_eq_zero_lem_302 (i := PolynomialRingsNs1086.coreArithmeticDef_68 l b)
    (by simp [absDef_38, PolynomialRingsNs1086.coreArithmeticDef_68, PolynomialRingsNs1086.artinGaloisDef_50])
  simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.coreArithmeticDef_68, map_sub, map_mul, aeval_X] at h
  rw [← CoreArithmeticNs2082.prop_fld_802, ← CoreArithmeticNs2082.prop_fld_802]
  exact sub_eq_zero.mp h

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_lem_6834 (l : Fin (r + 1)) (b : B) :
    CoreArithmeticNs2082.w (PolynomialRingsNs1086.shift l b) = 1 + CoreArithmeticNs2082.w (PolynomialRingsNs1086.coreArithmeticDef_68 l b) := by
  have h := CoreArithmeticNs2082.polynomial_rings_eq_zero_lem_302 (i := PolynomialRingsNs1086.shift l b)
    (by simp [absDef_38, PolynomialRingsNs1086.shift, PolynomialRingsNs1086.artinGaloisDef_50])
  simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.shift, map_sub, map_one, aeval_X] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

theorem PolynomialRingsRelationsNs.polynomial_rings_eq_lem_2260 (b : B) :
    CoreArithmeticNs2082.w (PolynomialRingsNs1086.mvpolyPolyDef_38 b) * CoreArithmeticNs2082.Z.ξ b ^ e = aeval CoreArithmeticNs2082.Z.ξ (specialise θ qs) := by
  have h := CoreArithmeticNs2082.polynomial_rings_eq_zero_lem_302 (i := PolynomialRingsNs1086.mvpolyPolyDef_38 b)
    (by simp [absDef_38, PolynomialRingsNs1086.mvpolyPolyDef_38, PolynomialRingsNs1086.artinGaloisDef_50])
  simp only [mvpolyPolyMvpolyDef_160, PolynomialRingsNs1086.mvpolyPolyDef_38, map_sub, map_mul, map_pow, aeval_X] at h
  rw [sub_eq_zero, polynomial_rings_eq_of_mvpoly_poly_lem_1102, CoreArithmeticNs2082.val_fld_3228] at h
  simp only [CoreArithmeticNs2082.prop_fld_802] at h
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1264]
  exact h

theorem PolynomialRingsRelationsNs.polynomial_rings_ne_zero_lem_508 : CoreArithmeticNs2082.Z.ξ o = 1 :=
  (congrArg CoreArithmeticNs2082.Z.ξ CoreArithmeticNs2082.core_arithmetic_eq_lem_3826).symm.trans CoreArithmeticNs2082.Z.one

theorem PolynomialRingsRelationsNs.polynomial_rings_ne_zero_lem_480 (b : B) : CoreArithmeticNs2082.Z.ξ b ≠ 0 := by
  have h := CoreArithmeticNs2082.polynomial_rings_eq_lem_1494 o b
  rw [CoreArithmeticNs2082.polynomial_rings_ne_zero_lem_508] at h
  exact right_ne_zero_of_mul_eq_one h

theorem PolynomialRingsRelationsNs.card_le_lem_374 : Fintype.card CoreArithmeticNs2082.T ≤ r := by
  rw [Fintype.card_coe]
  refine (Finset.card_le_card CoreArithmeticNs2082.val_fld_696).trans (Finset.card_image_le.trans ?_)
  simp

theorem PolynomialRingsRelationsNs.inj_le_lem_42 : CoreArithmeticNs2082.Z.n ≤ r := by
  have h := Fintype.card_congr CoreArithmeticNs2082.free
  rw [Fintype.card_fin] at h
  exact h ▸ CoreArithmeticNs2082.card_le_lem_374

end Relations

end EffectiveForm

end Corollaries.GeneratedCotangent
