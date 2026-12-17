module
public import Proofs.WittVector.WittMvpolyPoly2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly8

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

section AuxNs6835

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev auxDef_11577 := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev auxDef_10097 := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev AuxNs1303 := (Bool × auxDef_11577 𝒞 d₀ d') ⊕ auxDef_10097 d₀ d' ⊕ Fin 6

end AuxNs6835

namespace AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : AuxNs1303 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def auxDef_10853 (c : Bool) (k : Fin d₀) : AuxNs1303 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def auxDef_8348 (c : Bool) (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def auxDef_2507 (c : Bool) (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def auxDef_8474 (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def auxDef_10725 (c : Bool) (j : 𝒞.η) (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def auxDef_10509 (c : Bool) (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def auxDef_10446 (c : Bool) (f : 𝒞.Φ) (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def auxDef_3142 : AuxNs1303 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def auxDef_627 (k : Fin d') : AuxNs1303 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def auxDef_9399 (k : Fin d') : AuxNs1303 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def auxDef_10837 (k : Fin d₀) : AuxNs1303 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def aux_sym_195 (i : Fin 6) : AuxNs1303 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def aux_sym_8554 (c : Bool) : AuxNs1303 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def aux_sym_107 (c : Bool) : AuxNs1303 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def aux_sym_4458 : AuxNs1303 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (aux_sym_8554 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [aux_sym_8554] <;> infer_instance
instance (c : Bool) : DecidablePred (aux_sym_107 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [aux_sym_107] <;> infer_instance
instance : DecidablePred (aux_sym_4458 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [aux_sym_4458] <;> infer_instance

end AuxNs1303

section h_step_4113

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def sumDef_235 (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def mvpoly_aux_3 (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (sumDef_235 T) -
    sumDef_235 T m)) (E.coeff m)

def mvpoly_aux_4 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - sumDef_235 T m)) (E.coeff m)

end h_step_4113

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open AuxNs1303

abbrev mvpolyDef_152 := MvPolynomial (AuxNs1303 𝒞 d₀ d') ℤ

def Cone.mvpolyFinsetDef_9 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def polySumDef_16 (c : Bool) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (auxDef_10853 c k)) * Polynomial.X ^ (k : ℕ)

def polySumDef_4 (c : Bool) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (auxDef_8348 c k)) * Polynomial.X ^ (k : ℕ)

def polySumDef_26 (v : Fin d' → mvpolyDef_152 𝒞 d₀ d') : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def polyDef_29 (c : Bool) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  polySumDef_26 fun k => X (auxDef_2507 c k)

def polySumDef_10 (c : Bool) (v : Fin d₀ → mvpolyDef_152 𝒞 d₀ d') : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * polyDef_29 c ^ (k : ℕ)

def auxDef_9411 (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  Sum.elim (fun a => polySumDef_10 c fun k => X (auxDef_8474 c a k))
    fun j => polySumDef_26 fun k => X (auxDef_10725 c j k)

def polyDef_33 (c : Bool) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  polySumDef_26 fun k => X (auxDef_10509 c k)

def polyDef_56 (c : Bool) (f : 𝒞.Φ) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  polySumDef_26 fun k => X (auxDef_10446 c f k)

def polyDef_11 : Polynomial (mvpolyDef_152 𝒞 d₀ d') := polySumDef_26 fun k => X (auxDef_627 k)

def polyDef_184 : Polynomial (mvpolyDef_152 𝒞 d₀ d') := polySumDef_26 fun k => X (auxDef_9399 k)

def polyDef_82 : Polynomial (mvpolyDef_152 𝒞 d₀ d') := polySumDef_10 true fun k => X (auxDef_10837 k)

def polyDef_49 (c : Bool) (h : Polynomial (mvpolyDef_152 𝒞 d₀ d')) : Fin d' → mvpolyDef_152 𝒞 d₀ d' :=
  polyCoeffDef_13 (polySumDef_4 c) d' h

def auxDef_2382 (E : mvpolyDef_152 𝒞 d₀ d') : mvpolyDef_152 𝒞 d₀ d' :=
  mvpoly_aux_3 (aux_sym_8554 true) (den true)
    (mvpoly_aux_3 (aux_sym_8554 false) (den false) (mvpoly_aux_3 aux_sym_4458 auxDef_3142 E))

variable (𝒞 d₀ d')

abbrev auxDef_29 := Fin d' ⊕ ({G // G ∈ 𝒞.mvpolyFinsetDef_9} × Fin d') ⊕ Fin d'

abbrev auxDef_2512 := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev auxDef_3009 := (Bool × auxDef_29 𝒞 d') ⊕ auxDef_2512 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def aevalSumDef (g : ℕ) (c : Bool) : auxDef_29 𝒞 d' → mvpolyDef_152 𝒞 d₀ d'
  | Sum.inl k => polyDef_49 c ((polySumDef_16 c).comp (polyDef_29 c)) k
  | Sum.inr (Sum.inl (G, k)) => polyDef_49 c (aeval (auxDef_9411 c) G.1) k
  | Sum.inr (Sum.inr k) => polyDef_49 c
      (∑ f, polyDef_56 c f * aeval (auxDef_9411 c) (𝒞.W f) ^ g - polyDef_33 c ^ g) k

def polyDef_206 : auxDef_2512 𝒞 d' → mvpolyDef_152 𝒞 d₀ d'
  | Sum.inl k => polyDef_49 true ((polySumDef_4 false).comp polyDef_11) k
  | Sum.inr (Sum.inl k) => polyDef_49 true (polyDef_184.comp polyDef_11 - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => polyDef_49 true
      ((auxDef_9411 false v).comp polyDef_11 - polyDef_82 ^ 𝒞.aux_sym_257 v * auxDef_9411 true v) k

def polyDef_207 (g a : ℕ) (c : Bool) : mvpolyDef_152 𝒞 d₀ d' :=
  aux_sym_9797 (polySumDef_4 c) d'
    (((Polynomial.derivative (polySumDef_16 c)).comp (polyDef_29 c) * polyDef_33 c) ^ (g * a))

def auxDef_4775 : mvpolyDef_152 𝒞 d₀ d' := aux_sym_9797 (polySumDef_4 true) d' polyDef_82

def auxDef_7992 (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def mvpolyDef_199 {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (sumDef_235 T)

def auxDef_7822 (E E' : mvpolyDef_152 𝒞 d₀ d') : mvpolyDef_152 𝒞 d₀ d' :=
  mvpoly_aux_4 aux_sym_4458 auxDef_3142
    (max (mvpolyDef_199 aux_sym_4458 E) (mvpolyDef_199 aux_sym_4458 E'))
    (mvpoly_aux_4 (aux_sym_8554 false) (den false)
      (max (mvpolyDef_199 (aux_sym_8554 false) E) (mvpolyDef_199 (aux_sym_8554 false) E'))
      (mvpoly_aux_4 (aux_sym_8554 true) (den true)
        (max (mvpolyDef_199 (aux_sym_8554 true) E) (mvpolyDef_199 (aux_sym_8554 true) E'))
        E))

def auxDef_3161 (g e a a' : ℕ) : mvpolyDef_152 𝒞 d₀ d' :=
  X (den true) ^ a' * polyDef_207 g a true * auxDef_4775 ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat

def auxDef_788 (g e a a' : ℕ) : mvpolyDef_152 𝒞 d₀ d' :=
  X (den false) ^ a' * polyDef_207 g a false * auxDef_4775 ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat

def auxDef_5003 (g e a a' : ℕ) : Fin 3 → mvpolyDef_152 𝒞 d₀ d'
  | 0 => X (aux_sym_195 0) * auxDef_7822 (auxDef_788 g e a a') (auxDef_3161 g e a a') -
      X (aux_sym_195 1) * auxDef_7822 (auxDef_3161 g e a a') (auxDef_788 g e a a')
  | 1 => X (aux_sym_195 0) - X (aux_sym_195 2) * X (aux_sym_195 3)
  | 2 => X (aux_sym_195 4) * X (aux_sym_195 1) + X (aux_sym_195 5) * X (aux_sym_195 2) - 1

def auxDef_3151 (g e a a' : ℕ) : auxDef_3009 𝒞 d' → mvpolyDef_152 𝒞 d₀ d'
  | Sum.inl (c, i) => auxDef_2382 (aevalSumDef g c i)
  | Sum.inr (Sum.inl i) => auxDef_2382 (polyDef_206 i)
  | Sum.inr (Sum.inr i) => auxDef_5003 g e a a' i

def polyAevalProdDef (a₀ : 𝒞.θ) (α : 𝒞.A) : mvpolyDef_152 𝒞 d₀ d' :=
  X (den true) * X (den false) * X auxDef_3142 *
    (∏ c : Bool, auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d' (Polynomial.derivative (polySumDef_4 c))) *
      auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d' ((Polynomial.derivative (polySumDef_16 c)).comp
        (polyDef_29 c))) *
      auxDef_2382 (aux_sym_9797 (polySumDef_4 c) d' (polyDef_33 c))) *
    auxDef_2382 (aux_sym_9797 (polySumDef_4 true) d' (auxDef_9411 true (Sum.inl a₀))) *
    auxDef_2382 (aux_sym_9797 (polySumDef_4 true) d' (aeval (auxDef_9411 true) (𝒞.Δ α))) *
    auxDef_2382 auxDef_4775

end System

section h_step_41821

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open AuxNs1303

def wittDef_32 (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (t : AuxNs1303 𝒞 d₀ d') : WittVector p S :=
  if aux_sym_8554 true t then x t * Ring.inverse (x (den true))
  else if aux_sym_8554 false t then x t * Ring.inverse (x (den false))
  else if aux_sym_4458 t then x t * Ring.inverse (x auxDef_3142) else x t

def wittRingHomEvalDef (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) : mvpolyDef_152 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (wittDef_32 x)

def wittEvalDef (c : Bool) (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) :
    aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((auxDef_9411 c v).map (wittRingHomEvalDef x)).eval ρ

variable [Algebra (aux_sym_1256.aux_sym_7932 p) S]

def auxDef_7641 (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (polySumDef_16 c)).map (wittRingHomEvalDef x)).eval
      (((polyDef_29 c).map (wittRingHomEvalDef x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((polyDef_56 c f).map (wittRingHomEvalDef x)).eval ρ).coeff 0) ^ p *
      ev (aux_sym_1256.aux_sym_7932 p) 𝒞.depth (wittEvalDef c x ρ) (P f)) ^ a *
    ((wittEvalDef c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end h_step_41821

section AuxNs5867

variable {𝒞 : Cone} {d₀ d' : ℕ}

open AuxNs1303

abbrev aux_sym_7386 (𝒞 : Cone) (d₀ d' : ℕ) : AuxNs1303 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.wittMvpolyPrimeDef_6 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (y : aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.aux_decl_954 y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (aux_sym_1256.aux_sym_7932 p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => t ^ 𝒞.aux_sym_257 l * y l) (P f) = ev (aux_sym_1256.aux_sym_7932 p) _ y (P f)

def wittPolyPrimeDef_19 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth) (R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d')) :
    Prop :=
  R ∈ submoduleDef_45 p _ _ 1 a' ∧ (∀ v ∈ R.vars, aux_sym_107 c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polySumDef_4 c).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (aux_sym_1256.aux_sym_7932 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, auxDef_7641 g a b a₀ c P x (ρ σ)

def primeDef_92 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P →
      ∀ c : Bool, ∃ R, wittPolyPrimeDef_19 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def primeCoeffAevalDef : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
    ∀ R R' : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'),
      wittPolyPrimeDef_19 p g a b a' a₀ true P R → wittPolyPrimeDef_19 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
        (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 1)) * R) =
          ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X (aux_sym_195 0)) * R')

def wittPolyPrimeDef_3 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
    ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_7386 𝒞 d₀ d'), wittPolyPrimeDef_19 p g a b a' a₀ true P R →
    ∀ (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') (aux_sym_1256.aux_sym_7932 p)) (ρ : Fin d' → WittVector p (aux_sym_1256.aux_sym_7932 p)),
      (∀ i, aeval x (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polySumDef_4 true).map (wittRingHomEvalDef x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (wittEvalDef true x (ρ σ)) (P f) ≠ 0) →
      ev (aux_sym_1256.aux_sym_7932 p) _ x R ≠ 0

end AuxNs5867

section Splitting

open AuxNs1303

def wittPolyPrimeDef : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S),
    IsUnit ((aeval x (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        aux_sym_9797 ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)) d' h =
          ∏ σ, h.eval (ρ σ)

def auxDef_1215 : Prop := wittPolyPrimeDef_18 → wittPolyPrimeDef

end Splitting

section h_step_14785

open AuxNs1303 NumberField Height Module

def AuxNs3106 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def wittPrimeCoeffDef_24 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (auxDef_2382 (aux_sym_9797 (polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (auxDef_9411 true) (𝒞.Δ α))))).coeff 0) →
    ((polySumDef_4 true).map (wittRingHomEvalDef x)).eval ρ = 0 → 𝒞.aux_decl_954 (wittEvalDef true x ρ)

def intermediateFieldNumberFieldFinrankDef_13 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) → aeval (𝒞.aux_sym_1161 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / d') →
      ∃ ζ : AuxNs1303 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (auxDef_3151 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (polyAevalProdDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (aux_sym_195 2) ∧
        (∀ l, aux_sym_5167.aux_sym_17 (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, aux_sym_107 true l → aux_sym_5167.aux_sym_17 (ζ l) ≤ aux_sym_5167.aux_sym_17 (ζ (den true)) + C) ∧
        a' * aux_sym_5167.aux_sym_17 (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (aux_sym_195 2) : ℤ) : ℝ)

def auxDef_12744 : Prop :=
  primeEvalDef_4 → mvpolyIdealAevalDef_11 → wittPolyPrimeDef → primeDef_92 → primeCoeffAevalDef →
    wittPolyPrimeDef_3 → wittPrimeCoeffDef_24 → intermediateFieldNumberFieldFinrankDef_13 → auxDef_1255 →
    numberFieldFinrankAevalDef_2 → auxDef_14090

end h_step_14785

section h_step_37042

open AuxNs1303

def wittPrimeCoeffDef_23 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth), 𝒞.wittMvpolyPrimeDef_6 p g e b P →
    ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (auxDef_2382 (aevalSumDef (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ = 0 →
      ((polySumDef_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (wittRingHomEvalDef x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      auxDef_7641 g a b a₀ c P x ρ = auxDef_7641 g a b a₀ c P x ρ'

def auxDef_4453 : Prop := wittPrimeCoeffDef_23 → wittPolyPrimeDef → primeCoeffAevalDef

def auxDef_11895 : Prop := wittPrimeCoeffDef_23 → primeDef_92

end h_step_37042

end aux_sym_5167.aux_sym_6953
