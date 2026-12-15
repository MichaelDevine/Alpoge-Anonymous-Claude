module
public import Proofs.WittSubspace.AbelianHeightsMatrixCoeff8
public import Proofs.AbelianHeights.LogHeightFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section PolynomialRingsNs2322

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev wittSubspaceDef_858 := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev wittSubspaceDef_770 := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev SharpForm := (Bool × wittSubspaceDef_858 𝒞 d₀ d') ⊕ wittSubspaceDef_770 d₀ d' ⊕ Fin 6

end PolynomialRingsNs2322

namespace SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : SharpForm 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def coeffFinrankDef (c : Bool) (k : Fin d₀) : SharpForm 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def wittSubspaceDef_634 (c : Bool) (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def wittSubspaceDef_216 (c : Bool) (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def wittSubspaceDef_644 (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def wittSubspaceDef_802 (c : Bool) (j : 𝒞.η) (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def wittSubspaceDef_796 (c : Bool) (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def wittSubspaceDef_792 (c : Bool) (f : 𝒞.Φ) (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def wittSubspaceDef_268 : SharpForm 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def wittSubspaceDef_54 (k : Fin d') : SharpForm 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def wittSubspaceDef_724 (k : Fin d') : SharpForm 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def wittSubspaceDef_814 (k : Fin d₀) : SharpForm 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def norm_iff_lem (i : Fin 6) : SharpForm 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def absDef_458 (c : Bool) : SharpForm 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def absDef_4 (c : Bool) : SharpForm 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def absDef_244 : SharpForm 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (absDef_458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [absDef_458] <;> infer_instance
instance (c : Bool) : DecidablePred (absDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [absDef_4] <;> infer_instance
instance : DecidablePred (absDef_244 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [absDef_244] <;> infer_instance

end SharpForm

section h_step_hyp_4684

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def mvpolyPolyDef_1424 (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def combinatorics_graph_prop_of_mvpoly_poly_lem_94 (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (mvpolyPolyDef_1424 T) -
    mvpolyPolyDef_1424 T m)) (E.coeff m)

def combinatorics_graph_prop_of_mvpoly_poly_lem_138 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - mvpolyPolyDef_1424 T m)) (E.coeff m)

end h_step_hyp_4684

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open SharpForm

abbrev mvpolyPolyDef_678 := MvPolynomial (SharpForm 𝒞 d₀ d') ℤ

def Cone.mvpolyPolyDef_816 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def polySumDef_8 (c : Bool) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (coeffFinrankDef c k)) * Polynomial.X ^ (k : ℕ)

def polySumDef (c : Bool) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (wittSubspaceDef_634 c k)) * Polynomial.X ^ (k : ℕ)

def polySumDef_16 (v : Fin d' → mvpolyPolyDef_678 𝒞 d₀ d') : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def polyDef_12 (c : Bool) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  polySumDef_16 fun k => X (wittSubspaceDef_216 c k)

def polySumDef_4 (c : Bool) (v : Fin d₀ → mvpolyPolyDef_678 𝒞 d₀ d') : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * polyDef_12 c ^ (k : ℕ)

def mvpolyPolyDef_974 (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  Sum.elim (fun a => polySumDef_4 c fun k => X (wittSubspaceDef_644 c a k))
    fun j => polySumDef_16 fun k => X (wittSubspaceDef_802 c j k)

def polyDef_16 (c : Bool) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  polySumDef_16 fun k => X (wittSubspaceDef_796 c k)

def polyDef_36 (c : Bool) (f : 𝒞.Φ) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  polySumDef_16 fun k => X (wittSubspaceDef_792 c f k)

def polyDef_6 : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') := polySumDef_16 fun k => X (wittSubspaceDef_54 k)

def polyDef_124 : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') := polySumDef_16 fun k => X (wittSubspaceDef_724 k)

def polyDef_56 : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') := polySumDef_4 true fun k => X (wittSubspaceDef_814 k)

def polyDef_26 (c : Bool) (h : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d')) : Fin d' → mvpolyPolyDef_678 𝒞 d₀ d' :=
  matrixCoeffDef_8 (polySumDef c) d' h

def wittSubspaceDef_208 (E : mvpolyPolyDef_678 𝒞 d₀ d') : mvpolyPolyDef_678 𝒞 d₀ d' :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_94 (absDef_458 true) (den true)
    (combinatorics_graph_prop_of_mvpoly_poly_lem_94 (absDef_458 false) (den false) (combinatorics_graph_prop_of_mvpoly_poly_lem_94 absDef_244 wittSubspaceDef_268 E))

variable (𝒞 d₀ d')

abbrev wittSubspaceDef_6 := Fin d' ⊕ ({G // G ∈ 𝒞.mvpolyPolyDef_816} × Fin d') ⊕ Fin d'

abbrev wittSubspaceDef_218 := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev absSumDef_4 := (Bool × wittSubspaceDef_6 𝒞 d') ⊕ wittSubspaceDef_218 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def absAbsSumDef (g : ℕ) (c : Bool) : wittSubspaceDef_6 𝒞 d' → mvpolyPolyDef_678 𝒞 d₀ d'
  | Sum.inl k => polyDef_26 c ((polySumDef_8 c).comp (polyDef_12 c)) k
  | Sum.inr (Sum.inl (G, k)) => polyDef_26 c (aeval (mvpolyPolyDef_974 c) G.1) k
  | Sum.inr (Sum.inr k) => polyDef_26 c
      (∑ f, polyDef_36 c f * aeval (mvpolyPolyDef_974 c) (𝒞.W f) ^ g - polyDef_16 c ^ g) k

def polyAbsDef_2 : wittSubspaceDef_218 𝒞 d' → mvpolyPolyDef_678 𝒞 d₀ d'
  | Sum.inl k => polyDef_26 true ((polySumDef false).comp polyDef_6) k
  | Sum.inr (Sum.inl k) => polyDef_26 true (polyDef_124.comp polyDef_6 - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => polyDef_26 true
      ((mvpolyPolyDef_974 false v).comp polyDef_6 - polyDef_56 ^ 𝒞.mvpolyPolyIdealDef v * mvpolyPolyDef_974 true v) k

def polyDerivDef_6 (g a : ℕ) (c : Bool) : mvpolyPolyDef_678 𝒞 d₀ d' :=
  detDef_34 (polySumDef c) d'
    (((Polynomial.derivative (polySumDef_8 c)).comp (polyDef_12 c) * polyDef_16 c) ^ (g * a))

def wittSubspaceDef_412 : mvpolyPolyDef_678 𝒞 d₀ d' := detDef_34 (polySumDef true) d' polyDef_56

def mvpolyPolyDef_838 (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def suppMvpolyPolyDef_2 {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (mvpolyPolyDef_1424 T)

def wittSubspaceDef_590 (E E' : mvpolyPolyDef_678 𝒞 d₀ d') : mvpolyPolyDef_678 𝒞 d₀ d' :=
  combinatorics_graph_prop_of_mvpoly_poly_lem_138 absDef_244 wittSubspaceDef_268
    (max (suppMvpolyPolyDef_2 absDef_244 E) (suppMvpolyPolyDef_2 absDef_244 E'))
    (combinatorics_graph_prop_of_mvpoly_poly_lem_138 (absDef_458 false) (den false)
      (max (suppMvpolyPolyDef_2 (absDef_458 false) E) (suppMvpolyPolyDef_2 (absDef_458 false) E'))
      (combinatorics_graph_prop_of_mvpoly_poly_lem_138 (absDef_458 true) (den true)
        (max (suppMvpolyPolyDef_2 (absDef_458 true) E) (suppMvpolyPolyDef_2 (absDef_458 true) E'))
        E))

def wittSubspaceDef_272 (g e a a' : ℕ) : mvpolyPolyDef_678 𝒞 d₀ d' :=
  X (den true) ^ a' * polyDerivDef_6 g a true * wittSubspaceDef_412 ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat

def wittSubspaceDef_70 (g e a a' : ℕ) : mvpolyPolyDef_678 𝒞 d₀ d' :=
  X (den false) ^ a' * polyDerivDef_6 g a false * wittSubspaceDef_412 ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat

def absAbsDef_4 (g e a a' : ℕ) : Fin 3 → mvpolyPolyDef_678 𝒞 d₀ d'
  | 0 => X (norm_iff_lem 0) * wittSubspaceDef_590 (wittSubspaceDef_70 g e a a') (wittSubspaceDef_272 g e a a') -
      X (norm_iff_lem 1) * wittSubspaceDef_590 (wittSubspaceDef_272 g e a a') (wittSubspaceDef_70 g e a a')
  | 1 => X (norm_iff_lem 0) - X (norm_iff_lem 2) * X (norm_iff_lem 3)
  | 2 => X (norm_iff_lem 4) * X (norm_iff_lem 1) + X (norm_iff_lem 5) * X (norm_iff_lem 2) - 1

def absDef_142 (g e a a' : ℕ) : absSumDef_4 𝒞 d' → mvpolyPolyDef_678 𝒞 d₀ d'
  | Sum.inl (c, i) => wittSubspaceDef_208 (absAbsSumDef g c i)
  | Sum.inr (Sum.inl i) => wittSubspaceDef_208 (polyAbsDef_2 i)
  | Sum.inr (Sum.inr i) => absAbsDef_4 g e a a' i

def polyDerivProdDef (a₀ : 𝒞.θ) (α : 𝒞.A) : mvpolyPolyDef_678 𝒞 d₀ d' :=
  X (den true) * X (den false) * X wittSubspaceDef_268 *
    (∏ c : Bool, wittSubspaceDef_208 (detDef_34 (polySumDef c) d' (Polynomial.derivative (polySumDef c))) *
      wittSubspaceDef_208 (detDef_34 (polySumDef c) d' ((Polynomial.derivative (polySumDef_8 c)).comp
        (polyDef_12 c))) *
      wittSubspaceDef_208 (detDef_34 (polySumDef c) d' (polyDef_16 c))) *
    wittSubspaceDef_208 (detDef_34 (polySumDef true) d' (mvpolyPolyDef_974 true (Sum.inl a₀))) *
    wittSubspaceDef_208 (detDef_34 (polySumDef true) d' (aeval (mvpolyPolyDef_974 true) (𝒞.Δ α))) *
    wittSubspaceDef_208 wittSubspaceDef_412

end System

section h_step_hyp_47308

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open SharpForm

def wittDef_106 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (t : SharpForm 𝒞 d₀ d') : WittVector p S :=
  if absDef_458 true t then x t * Ring.inverse (x (den true))
  else if absDef_458 false t then x t * Ring.inverse (x (den false))
  else if absDef_244 t then x t * Ring.inverse (x wittSubspaceDef_268) else x t

def wittDef_36 (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) : mvpolyPolyDef_678 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (wittDef_106 x)

def wittDef_32 (c : Bool) (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) :
    ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((mvpolyPolyDef_974 c v).map (wittDef_36 x)).eval ρ

variable [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S]

def coreArithmeticDef_1616 (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (polySumDef_8 c)).map (wittDef_36 x)).eval
      (((polyDef_12 c).map (wittDef_36 x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((polyDef_36 c f).map (wittDef_36 x)).eval ρ).coeff 0) ^ p *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth (wittDef_32 c x ρ) (P f)) ^ a *
    ((wittDef_32 c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end h_step_hyp_47308

section WittSubspaceNs1034

variable {𝒞 : Cone} {d₀ d' : ℕ}

open SharpForm

abbrev primeDef_182 (𝒞 : Cone) (d₀ d' : ℕ) : SharpForm 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.IsPrimePropPred4 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.mvpolyPolyIdealDef v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (y : ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.IsWittSubspacePropPred52 y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => t ^ 𝒞.mvpolyPolyIdealDef l * y l) (P f) = ev (MatrixLinearNs370.AlgClosureLoc6 p) _ y (P f)

def IsPrimePropPred34 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth) (R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d')) :
    Prop :=
  R ∈ IsSubmoduleAbsLePred p _ _ 1 a' ∧ (∀ v ∈ R.vars, absDef_4 c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polySumDef c).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, coreArithmeticDef_1616 g a b a₀ c P x (ρ σ)

def IsPrimeExistsPred116 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P →
      ∀ c : Bool, ∃ R, IsPrimePropPred34 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def IsPrimeExistsPred84 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
    ∀ R R' : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'),
      IsPrimePropPred34 p g a b a' a₀ true P R → IsPrimePropPred34 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
        (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 1)) * R) =
          ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x (IsPolynomialRingsExistsPred102 p _ _ (X (norm_iff_lem 0)) * R')

def IsWittPrimeExistsPred2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
    ∀ R : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 𝒞 d₀ d'), IsPrimePropPred34 p g a b a' a₀ true P R →
    ∀ (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ : Fin d' → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)),
      (∀ i, aeval x (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polySumDef true).map (wittDef_36 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (wittDef_32 true x (ρ σ)) (P f) ≠ 0) →
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x R ≠ 0

end WittSubspaceNs1034

section Splitting

open SharpForm

def IsPrimeEqPred2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S),
    IsUnit ((aeval x (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        detDef_34 ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)) d' h =
          ∏ σ, h.eval (ρ σ)

def IsWittSubspaceEqPred108 : Prop := IsWittPrimeNatDegEqPred → IsPrimeEqPred2

end Splitting

section h_step_hyp_16780

open SharpForm NumberField Height Module

def WittSubspaceNs512 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def IsWittPrimeEqPred2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (wittSubspaceDef_208 (detDef_34 (polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (mvpolyPolyDef_974 true) (𝒞.Δ α))))).coeff 0) →
    ((polySumDef true).map (wittDef_36 x)).eval ρ = 0 → 𝒞.IsWittSubspacePropPred52 (wittDef_32 true x ρ)

def IsFinrankExistsPred50 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.abelianHeightsDef_86 t y) G = 0) → aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.abelianHeightsDef_86 t y) (𝒞.W f)) / d') →
      ∃ ζ : SharpForm 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (absDef_142 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (polyDerivProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (norm_iff_lem 2) ∧
        (∀ l, Arithmetic2.artinGaloisDef (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, absDef_4 true l → Arithmetic2.artinGaloisDef (ζ l) ≤ Arithmetic2.artinGaloisDef (ζ (den true)) + C) ∧
        a' * Arithmetic2.artinGaloisDef (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (norm_iff_lem 2) : ℤ) : ℝ)

def IsWittSubspaceEqPred1414 : Prop :=
  PrimeStruct66 → MvpolyPolyIdealStruct120 → IsPrimeEqPred2 → IsPrimeExistsPred116 → IsPrimeExistsPred84 →
    IsWittPrimeExistsPred2 → IsWittPrimeEqPred2 → IsFinrankExistsPred50 → IsAbelianHeightsEqPred94 →
    IsLogHeightFinrankExistsPred12 → IsAbelianHeightsExistsPred288

end h_step_hyp_16780

section h_step_hyp_41996

open SharpForm

def IsWittPrimeEqPred : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth), 𝒞.IsPrimePropPred4 p g e b P →
    ∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (wittSubspaceDef_208 (absAbsSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ = 0 →
      ((polySumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittDef_36 x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      coreArithmeticDef_1616 g a b a₀ c P x ρ = coreArithmeticDef_1616 g a b a₀ c P x ρ'

def IsWittSubspaceEqPred532 : Prop := IsWittPrimeEqPred → IsPrimeEqPred2 → IsPrimeExistsPred84

def IsWittSubspaceEqPred1340 : Prop := IsWittPrimeEqPred → IsPrimeExistsPred116

end h_step_hyp_41996

end Arithmetic2.AbelianHeights
