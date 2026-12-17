import Proofs.IntermediateField.IntermediateFieldMvpolyComplexDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial AuxNs6291 Module IntermediateField
open scoped Classical

def aux_sym_9420 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K], p k K

structure FinrankAlgHomFinsetStruct (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : aux_sym_7568 k (algebraMap k K c) = 0
  add (f g : K) : aux_sym_7568 k (f + g) ≤ aux_sym_7568 k f + aux_sym_7568 k g
  mul (f g : K) : aux_sym_7568 k (f * g) ≤ aux_sym_7568 k f + aux_sym_7568 k g
  inv (f : K) : aux_sym_7568 k f⁻¹ = aux_sym_7568 k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → aux_sym_7568 k f = finrank k⟮f⟯ K ∧ 0 < aux_sym_7568 k f
  zeros (f : K) : f ≠ 0 → {P : aux_sym_9762 k K | P.aux_decl_218 1 f}.Finite ∧ {P : aux_sym_9762 k K | P.aux_decl_218 1 f}.ncard ≤ aux_sym_7568 k f ∧
    {P : aux_sym_9762 k K | ¬P.aux_decl_218 0 f}.Finite ∧ {P : aux_sym_9762 k K | ¬P.aux_decl_218 0 f}.ncard ≤ aux_sym_7568 k f
  ord (f : K) (P : aux_sym_9762 k K) : (P.aux_sym_61 f).natAbs ≤ aux_sym_7568 k f
  le (f : K) (e : ℕ) : aux_sym_7568 k f ≤ e ↔ ∃ E : AuxNs84 k K, 0 ≤ E ∧ E.aux_sym_377 ≤ e ∧ f ∈ aux_sym_2217 k E
  list (f : K) (e : ℕ) : aux_sym_7568 k f ≤ e ↔ ∃ Q : Fin e → aux_sym_9762 k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.aux_decl_218 (-A.card) f

def auxDef_4562 : Prop := aux_sym_9420 FinrankAlgHomFinsetStruct

structure FinrankStruct (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  aux_sym_5212 (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * aux_sym_2928 k K + 4 * aux_sym_7568 k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, aux_sym_7568 k φ ≤ w * (2 * aux_sym_2928 k K + 2 * aux_sym_7568 k X.x)
  aux_sym_1508 (X : Frame k K) (f : K) : aux_sym_7568 k (X.D f) ≤ 2 * aux_sym_7568 k f + 2 * aux_sym_2928 k K + 2 * aux_sym_7568 k X.x
  single (P : aux_sym_9762 k K) : ∃ f : K, aux_sym_7568 k f ≤ aux_sym_2928 k K + 1 ∧ ∀ Q : aux_sym_9762 k K, Q.aux_decl_218 1 f ↔ Q = P
  param (P : aux_sym_9762 k K) : ∃ u : K, aux_sym_7568 k u ≤ 2 * aux_sym_2928 k K + 1 ∧ P.aux_sym_61 u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : aux_sym_9762 k K, ∃ u : K, P.aux_sym_61 u = 1 ∧ P.aux_decl_218 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = aux_sym_2928 k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def auxDef_1008 : Prop := aux_sym_9420 FinrankStruct

def mvpolyAlgHomAevalDef_30 : Prop := aux_sym_9420 fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, aux_sym_7568 k (z j) ≤ n) ∧ aux_sym_2928 k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure MvpolyComplexCoeffStruct : Prop where
  aux_sym_1139 (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → aux_sym_5331 D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (aux_sym_5331 D y).totalDegree ≤ 2 * D
  null (C : AuxNs3853) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.aux_sym_7508 a → eval a p = 0
  aux_sym_4779 (C : AuxNs3853) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : AuxNs3853) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.aux_sym_7508 a ↔ eval a G = 0
  aux_sym_5632 (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : AuxNs3853, aeval C.z G = 0
  aux_sym_8752 {Γ : AuxStruct121} {D : Γ.P → ℕ} {y a} : AuxNs5212 D → AuxNs3301 Γ (fun _ => ℕ × ℕ) y → AuxNs3301 Γ (fun _ => Fin 2) a →
    AuxNs3931 Γ fun π x => eval (a π x) (aux_sym_5331 (D π) (y π x))
  fld_808 {Γ : AuxStruct121} {D : Γ.P → ℕ} {y} : AuxNs5212 D → AuxNs3301 Γ (fun _ => ℕ × ℕ) y →
    AuxNs111 Γ fun π x => Irreducible (aux_sym_5331 (D π) (y π x)) ∧ (aux_sym_5331 (D π) (y π x)).totalDegree ≤ D π

def aux_sym_96 : Prop := ∀ (C : AuxNs3853) (n : ℕ), C.AuxNs6552 n → (∀ D y, aux_sym_7568 ℂ (C.aux_sym_241 D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), aux_sym_7568 ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.aux_sym_241 D y

def AuxNs185 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] (u v : K) (D : ℕ), aux_sym_7568 ℂ u < D →
  aux_sym_7568 ℂ v < D → ((∃ P : aux_sym_9762 ℂ K, P.aux_decl_218 1 u ∧ P.aux_decl_218 1 v) ↔ ∀ y, aeval ![u, v] (aux_sym_5331 D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (aux_sym_5331 D y) = 0 →
      aeval ![u, v] (aux_sym_5331 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (aux_sym_5331 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure AlgHomComplexStruct : Prop where
  el {Γ : AuxStruct121} {C} {D : Γ.P → ℕ} {y} : AuxNs4528 Γ C → AuxNs5212 D → AuxNs3301 Γ (fun _ => Bool × ℕ × ℕ) y →
    AuxNs3672 Γ C fun π x => (C π x).aux_sym_241 (D π) (y π x)
  eq {Γ C φ ψ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs111 Γ fun π x => φ π x = ψ π x
  const {Γ C a} : AuxNs4528 Γ C → AuxNs3931 Γ a → AuxNs3672 Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : AuxStruct121} {C} (j : Γ.P → Fin 2) : AuxNs4528 Γ C → AuxNs3672 Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs3672 Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs3672 Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C fun π x => (φ π x)⁻¹
  graph {Γ : AuxStruct121} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs5212 e → (∀ π x, aux_sym_7568 ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) ψ, AuxNs3672 Γ' (ρ.aux_decl_235 C) ψ → AuxNs111 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      AuxNs3672 Γ C φ
  ex {Γ : AuxStruct121} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : AuxNs4528 Γ C → AuxNs5212 e →
    (∀ π x f, R π x f → ∃ f', (∀ w, aux_sym_7568 ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f,
      AuxNs5427 Γ' (ρ.aux_decl_235 C) (fun π => W (ρ.par π)) f → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        AuxNs111 Γ fun π x => ∃ f, R π x f

structure SubmoduleLinIndepComplexStruct : Prop extends AlgHomComplexStruct where
  fld_779 {Γ C} : AuxNs4528 Γ C → ∃ g : Γ.P → ℕ, AuxNs5212 g ∧ ∀ π x, aux_sym_2928 ℂ (C π x).K ≤ g π
  zero {Γ C} : AuxNs4528 Γ C → AuxNs3672 Γ C fun _ _ => 0
  one {Γ C} : AuxNs4528 Γ C → AuxNs3672 Γ C fun _ _ => 1
  nat {Γ : AuxStruct121} {C} {n : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs5212 n → AuxNs3672 Γ C fun π _ => n π
  sub {Γ C φ ψ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs3672 Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs3672 Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : AuxNs4528 Γ C → AuxNs3931 Γ a → AuxNs3672 Γ C φ → AuxNs3672 Γ C fun π x => a π x • φ π x
  pow {Γ : AuxStruct121} {C φ} {n : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs5212 n → AuxNs3672 Γ C fun π x => φ π x ^ n π
  zpow {Γ : AuxStruct121} {C φ} {n : Γ.P → ℤ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → AuxNs5212 n → AuxNs3672 Γ C fun π x => φ π x ^ n π
  sum {Γ : AuxStruct121} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : AuxNs4528 Γ C → AuxNs1384 J → AuxNs5427 Γ C J φ →
    AuxNs3672 Γ C fun π x => ∑ j, φ π x j
  prod {Γ : AuxStruct121} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : AuxNs4528 Γ C → AuxNs1384 J → AuxNs5427 Γ C J φ →
    AuxNs3672 Γ C fun π x => ∏ j, φ π x j
  aux_sym_5331 {Γ : AuxStruct121} {C φ ψ y} {D : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs5212 D → AuxNs3672 Γ C φ → AuxNs3672 Γ C ψ → AuxNs3301 Γ (fun _ => ℕ × ℕ) y →
    AuxNs3672 Γ C fun π x => aeval ![φ π x, ψ π x] (aux_sym_5331 (D π) (y π x))
  fld_628 {Γ : AuxStruct121} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : AuxNs4528 Γ C → AuxNs5212 e →
    (∀ π x f, R π x f → ∃ f', aux_sym_7568 ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f,
      AuxNs3672 Γ' (ρ.aux_decl_235 C) f → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → AuxNs111 Γ fun π x => ∃ f, R π x f
  fld_2540 {Γ : AuxStruct121} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : AuxNs4528 Γ C → AuxNs5212 e →
    (∀ π x, (∀ f, aux_sym_7568 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) f,
      AuxNs3672 Γ' (ρ.aux_decl_235 C) f → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → AuxNs111 Γ fun π x => ∀ f, R π x f
  aux_sym_1508 {Γ : AuxStruct121} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : AuxNs4528 Γ C → (AuxNs3672 Γ C fun π x => (X π x).x) → AuxNs3672 Γ C φ →
    AuxNs3672 Γ C fun π x => (X π x).D (φ π x)
  complex_fld_15 {Γ : AuxStruct121} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : AuxNs4528 Γ C → AuxNs5212 e →
    (∀ π x X, R π x X → ∃ X', aux_sym_7568 ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.aux_decl_235 C π x).K), (AuxNs3672 Γ' (ρ.aux_decl_235 C) fun π x => (X π x).x) →
        AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → AuxNs111 Γ fun π x => ∃ X, R π x X
  indep {Γ : AuxStruct121} {C} {J : Γ.P → Type} {φ} : AuxNs4528 Γ C → AuxNs1384 J → AuxNs5427 Γ C J φ →
    AuxNs111 Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : AuxStruct121} {C} {J : Γ.P → Type} {φ ψ} : AuxNs4528 Γ C → AuxNs1384 J → AuxNs5427 Γ C J φ → AuxNs3672 Γ C ψ →
    AuxNs111 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure ComplexStruct3 : Prop where
  zero {Γ C Q φ} : AuxNs4528 Γ C → AuxNs3765 Γ C Q → AuxNs3672 Γ C φ → AuxNs111 Γ fun π x => (Q π x).aux_decl_218 1 (φ π x)
  ex {Γ : AuxStruct121} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → aux_sym_9762 ℂ (C π x).K) → Prop} : AuxNs4528 Γ C → AuxNs1384 W →
    (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs6653 Γ' (ρ.aux_decl_235 C) (fun π => W (ρ.par π)) Q →
      AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → AuxNs111 Γ fun π x => ∃ Q, R π x Q

structure SubmoduleComplexSumStruct : Prop extends ComplexStruct3 where
  fld_628 {Γ : AuxStruct121} {C} {R : ∀ π x, aux_sym_9762 ℂ (C π x).K → Prop} : AuxNs4528 Γ C → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q,
    AuxNs3765 Γ' (ρ.aux_decl_235 C) Q → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → AuxNs111 Γ fun π x => ∃ Q, R π x Q
  fld_2540 {Γ : AuxStruct121} {C} {R : ∀ π x, aux_sym_9762 ℂ (C π x).K → Prop} : AuxNs4528 Γ C → (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q,
    AuxNs3765 Γ' (ρ.aux_decl_235 C) Q → AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → AuxNs111 Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : AuxNs4528 Γ C → AuxNs3765 Γ C Q → AuxNs3765 Γ C Q' → AuxNs111 Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : AuxNs4528 Γ C → AuxNs3765 Γ C Q → AuxNs3672 Γ C φ → AuxNs3931 Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : AuxNs4528 Γ C → AuxNs3765 Γ C Q → AuxNs3672 Γ C φ → AuxNs111 Γ fun π x => (Q π x).aux_sym_61 (φ π x) = 1
  ge {Γ : AuxStruct121} {C Q φ} {n : Γ.P → ℤ} : AuxNs4528 Γ C → AuxNs5212 n → AuxNs3765 Γ C Q → AuxNs3672 Γ C φ →
    AuxNs111 Γ fun π x => (Q π x).aux_decl_218 (n π) (φ π x)
  complex_fld_7 {Γ : AuxStruct121} {C φ} {e : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs5212 e → AuxNs3672 Γ C φ → AuxNs111 Γ fun π x => aux_sym_7568 ℂ (φ π x) ≤ e π
  aux_sym_4975 {Γ : AuxStruct121} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : AuxNs4528 Γ C → (AuxNs3672 Γ C fun π x => (X π x).x) → AuxNs3765 Γ C Q →
    AuxNs111 Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : AuxStruct121} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : AuxNs4528 Γ C → (AuxNs3672 Γ C fun π x => (X π x).x) →
    AuxNs5212 w → AuxNs3672 Γ C φ → AuxNs111 Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  aux_sym_4531 {Γ : AuxStruct121} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : AuxNs4528 Γ C →
    (AuxNs3672 Γ C fun π x => (X π x).x) → AuxNs5212 w → AuxNs1384 J → AuxNs5427 Γ C J φ →
      AuxNs111 Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  aux_sym_2928 {Γ : AuxStruct121} {C} {g : Γ.P → ℕ} : AuxNs4528 Γ C → AuxNs5212 g → AuxNs111 Γ fun π x => aux_sym_2928 ℂ (C π x).K = g π
  aux_sym_5526 {Γ : AuxStruct121} {C φ} {ψ : ∀ π x, aux_sym_9762 ℂ (C π x).K → ℂ} : AuxNs4528 Γ C → AuxNs3672 Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) Q, AuxNs3765 Γ' (ρ.aux_decl_235 C) Q → AuxNs3931 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      AuxNs3931 Γ fun π x => ∑ᶠ (y : aux_sym_9762 ℂ (C π x).K) (_ : y.aux_decl_218 1 (φ π x)), ψ π x y

def auxDef_1431 (Γ : AuxStruct121) (R : ∀ π, Γ.X π → AuxNs3853 → Prop) : Prop := ∀ (Γ' : AuxStruct121) (ρ : Hom Γ' Γ) C, AuxNs4528 Γ' C →
  AuxNs111 Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure MvpolyComplexAevalStruct2 : Prop where
  ex {Γ : AuxStruct121} {R} {n : Γ.P → ℕ} : AuxNs5212 n → auxDef_1431 Γ R → AuxNs111 Γ fun π x => ∃ C : AuxNs3853, C.AuxNs6552 (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → AuxNs3853), ∀ C : AuxNs3853, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, auxDef_1431 Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [AuxNs32 P] {n : P → ℕ} : AuxNs5212 n → ∃ (Γ : AuxStruct121) (ρ : Hom Γ (.aux_sym_363 P)) (C : _), AuxNs4528 Γ C ∧
    ∃ s : P → Γ.P, AuxNs5212 s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : AuxNs3853), C₀.AuxNs6552 (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def auxDef_13556 : Prop := AuxNs2638 → auxDef_4562
def auxDef_10573 : Prop := AuxNs2638 → auxDef_4562 → auxDef_1008
def auxDef_1625 : Prop := AuxNs2638 → auxDef_4562 → mvpolyAlgHomAevalDef_30
def auxDef_11948 : Prop := AuxNs2638 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → MvpolyComplexCoeffStruct
def auxDef_1778 : Prop := AuxNs2638 → auxDef_4562 → mvpolyAlgHomAevalDef_30 → MvpolyComplexCoeffStruct → aux_sym_96
def auxDef_11641 : Prop := AuxNs2638 → auxDef_4562 → MvpolyComplexCoeffStruct → AuxNs185
def auxDef_12496 : Prop := MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → auxDef_4562 → mvpolyAlgHomAevalDef_30 → MvpolyComplexCoeffStruct → aux_sym_96 → AlgHomComplexStruct
def auxDef_7688 : Prop := AuxNs2638 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → auxDef_4562 → auxDef_1008 → mvpolyAlgHomAevalDef_30 → AuxNs185 → AlgHomComplexStruct → SubmoduleLinIndepComplexStruct
def auxDef_5829 : Prop := AuxNs2638 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → auxDef_4562 → auxDef_1008 → aux_sym_96 → AuxNs185 → SubmoduleLinIndepComplexStruct → ComplexStruct3
def auxDef_7400 : Prop := AuxNs2638 → MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → auxDef_4562 → auxDef_1008 → mvpolyAlgHomAevalDef_30 → SubmoduleLinIndepComplexStruct → ComplexStruct3 → SubmoduleComplexSumStruct
def auxDef_11795 : Prop := MvpolyComplexAevalStruct → MvpolyMatrixDetStruct2 → MvpolyComplexCoeffStruct → MvpolyComplexAevalStruct2

end aux_sym_5167.aux_sym_7037
