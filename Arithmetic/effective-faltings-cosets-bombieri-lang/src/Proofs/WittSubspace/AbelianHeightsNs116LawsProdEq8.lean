module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly402

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AbelianHeightsNs116
open MvPolynomial NumberField Module

section h_step_hyp_26134
variable {k : Type} [Field k] {r : ℕ}

def prod_eq_lem_8 (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : MvPolynomial (Fin (r + 1)) k :=
  aeval (Sum.elim X X) p

def mvpolyPolyMvpolyDef_120 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i m : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  prod_eq_lem_8 (pderiv (Sum.inl m) (lam i)) * prod_eq_lem_8 (lam o) - prod_eq_lem_8 (lam i) * prod_eq_lem_8 (pderiv (Sum.inl m) (lam o))

def mvpolyPolyDef_214 (lam : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (o i : Fin (r + 1)) {L : Type}
    [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ m, aeval x (mvpolyPolyMvpolyDef_120 lam o i m) * D (x m)

def IsMvpolyPolyTotDegLePred8 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 1) fun _ => 0

def mvpolyPolyDef_546 : Fin (r + 1) ⊕ Fin (r + 1) → ℕ := Sum.elim (fun _ => 0) fun _ => 1

def WittSubspaceLawsNs (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (d e : ℕ) : Prop :=
  p.IsWeightedHomogeneous IsMvpolyPolyTotDegLePred8 d ∧ p.IsWeightedHomogeneous mvpolyPolyDef_546 e

def abelian_heights_prop_of_mvpoly_poly_lem_38 (d e : ℕ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k :=
  weightedHomogeneousComponent mvpolyPolyDef_546 e (weightedHomogeneousComponent IsMvpolyPolyTotDegLePred8 d p)

variable {ι₁ : Type} {m : ℕ}

def mvpolyPolyTotDegDef_6 (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (σ : Fin m → MvPolynomial (Fin (r + 1)) k) :
    (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k
  | .inl (j, b) => prod_eq_lem_8 (law j o) ^ 2 * X b ^ (2 * g - 2 * (prod_eq_lem_8 (law j o)).totalDegree)
  | .inr (i, l) => σ i * X l ^ (2 * g - (σ i).totalDegree)

def mvpolyPolyIdealDef (g : ℕ) (o : Fin (r + 1)) (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (j : ι₁) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ b, a (.inl (j, b)) * X b ^ (2 * g - 2 * (prod_eq_lem_8 (law j o)).totalDegree)

def mvpolyPolyMvpolyDef_400 [Fintype ι₁] (g : ℕ) (o : Fin (r + 1))
    (law : ι₁ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (a : (ι₁ × Fin (r + 1)) ⊕ (Fin m × Fin (r + 1)) → MvPolynomial (Fin (r + 1)) k) (i l : Fin (r + 1)) :
    MvPolynomial (Fin (r + 1)) k :=
  ∑ j, mvpolyPolyIdealDef g o law a j * mvpolyPolyMvpolyDef_120 (law j) o i l


theorem witt_subspace_eq_of_mvpoly_poly_lem_202 {k : Type} [Field k] {r : ℕ} {L : Type} [CommRing L] [Algebra k L] (x : Fin (r + 1) → L)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) : aeval x (prod_eq_lem_8 p) = aeval (Sum.elim x x) p := by
  unfold prod_eq_lem_8
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun i => aeval x (Sum.elim (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) X i)) = Sum.elim x x := by
    funext s
    cases s <;> simp
  rw [h]

theorem tot_deg_le_of_mvpoly_poly_lem_194 {k : Type} [Field k] {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    (prod_eq_lem_8 p).totalDegree ≤ p.totalDegree := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  unfold prod_eq_lem_8
  rw [hh]
  exact totalDegree_rename_le _ _

theorem WittSubspaceLawsNs.polynomial_rings_prop_lem_20 {k : Type} [Field k] {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {d e : ℕ} (hp : WittSubspaceLawsNs p d e) : p.IsHomogeneous (d + e) := by
  intro α hα
  rw [← hp.1 hα, ← hp.2 hα]
  simp only [Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  cases i <;> simp [IsMvpolyPolyTotDegLePred8, mvpolyPolyDef_546]

theorem WittSubspaceLawsNs.witt_subspace_prop_of_mvpoly_poly_lem_202 {k : Type} [Field k] {r : ℕ}
    {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} {d e : ℕ} (hp : WittSubspaceLawsNs p d e) :
    (prod_eq_lem_8 p).IsHomogeneous (d + e) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  have : prod_eq_lem_8 p = rename (Sum.elim id id) p := by
    unfold prod_eq_lem_8
    rw [hh]
  rw [this]
  exact hp.polynomial_rings_prop_lem_20.rename_isHomogeneous

end h_step_hyp_26134

def AbelianHeightsNs232 {F τ : Type} [Field F] [NumberField F] (C : ℕ) (s : ℝ) (p : MvPolynomial τ F) : Prop :=
  p.totalDegree ≤ C ∧ p.support.card ≤ C ∧ coeffHeight p ≤ C * s

section Laws
variable (S : MatrixLinearNs708) {m n : ℕ}

def IsMvpolyPolyMvpolyExistsPred6 (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.CoreArithmeticNs62 S.E, P.ConvexMeasureNs74 y

def IsMvpolyPolyPropPred110 {ι₁ : Type} (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : ι₁ → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) : Prop :=
  ∀ (P Q : S.G.CoreArithmeticNs62 S.E) x y, P.ArtinGaloisNs2186 σ → Q.ArtinGaloisNs2186 σ → P.ConvexMeasureNs74 x → Q.ConvexMeasureNs74 y →
    (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).ConvexMeasureNs74 fun l => aeval (Sum.elim x y) (law j l)

end Laws
end Corollaries.LogCotangent.AbelianHeightsNs116
