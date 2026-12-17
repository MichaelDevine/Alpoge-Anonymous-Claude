import Proofs.MvPolynomial.MvpolyComplexDerivNeZero
import Proofs.NumberField.NumberFieldDerivationKaehler
import Reductions.Scheme.SchemeSheafIdeal8

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956 Filter CategoryTheory AlgebraicGeometry

namespace aux_sym_5167.AuxNs5459

def HyperbolicFiniteInternal : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def complexDef_145 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVarietyInternal k) (n : ℕ), 0 < n →
  HasTrdeg2 k V.auxDef_212 n → NoEntireCurve2 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} →
    algHomDef_167 k V.auxDef_212 n

def mvpolyComplexAevalDef_3 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVarietyInternal k) (n e : ℕ)
  (G : MvPolynomial (Fin (V.M + 1)) k), 0 < n → HasTrdeg2 k V.auxDef_212 n → G.IsHomogeneous e → G ∉ V.ideal →
    HyperbolicModuloInternal {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} {y | aeval y G = 0} →
      algHomDef_167 k V.auxDef_212 n

def auxDef_128 : Prop := ∀ (F : Type) [Field F] (M : ℕ) (P : Set (Projectivization F (Fin (M + 1) → F))), P.Infinite →
  ∃ (V : ProjVarietyInternal F) (h : V.M = M) (n : ℕ) (Q : Set (Projectivization F (Fin (M + 1) → F))), 0 < n ∧
    HasTrdeg2 F V.auxDef_212 n ∧ Q ⊆ P ∧ ∀ (g : MvPolynomial (Fin (M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ rename (Fin.cast (congrArg (· + 1) h.symm)) g ∈ V.ideal) ∧
        ({x ∈ Q | aeval x.rep g = 0}.Infinite → ∀ x ∈ Q, aeval x.rep g = 0) ∧ Q.Infinite

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def AuxNs1843 (Y : AuxNs400 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) (η : Spec (CommRingCat.of K) ⟶ X),
    (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.aux_sym_7565 b))) ∧
      Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η) ∧
    (∀ x : X, ∃ b q, (ι b).base q = x) ∧
    ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal

def schemeDef_126 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K),
  ∃ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)), AuxNs1843 Y f

def idealDef_52 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K)
  (J : ∀ b, Ideal (Y.aux_sym_7565 b)), (∀ b c (a : Y.aux_sym_7565 b), a ∈ J b → ∃ (e : ℕ) (a' : Y.aux_sym_7565 c), a' ∈ J c ∧
    (a' : K) = a * (Y.x b / Y.x c) ^ e) → ∃ (R e : ℕ) (g : Fin R → K) (a : ∀ b, Fin R → Y.aux_sym_7565 b),
      ∀ b, (∀ l, (a b l : K) = g l / Y.x b ^ e) ∧ J b = Ideal.span (Set.range (a b))

def schemeSheafDef_20 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : AuxNs400 k K) (X X' : Scheme.{0})
  (f : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) (J : X.IdealSheafData), AuxNs1843 Y f → AuxNs6572.AuxNs5124 π J →
    Nonempty X' → ∃ Y' : AuxNs400 k K, AuxNs1843 Y' (π ≫ f)

def AuxNs4412 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], Nonempty (AuxNs400 k K) →
  ∃ Y : AuxNs400 k K, ∀ b, Algebra.Smooth k (Y.aux_sym_7565 b)

def mvpolyComplexAevalDef_18 [Algebra k ℂ] {N : ℕ} (x : Fin N → K) (S : Set (AuxStruct22 N)) : Prop := ∀ y, y ∈ S ↔ y ≠ 0 ∧
  ∀ (G : MvPolynomial (Fin N) k) (e : ℕ), G.IsHomogeneous e → aeval x G = 0 → aeval y G = 0

def complexDef_77 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K),
  HasTrdeg2 k K n → (∀ b, Algebra.Smooth k (Y.aux_sym_7565 b)) → ∃ C : Cone (Y.M + 1) n, mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060

def AuxNs164 : Prop := ∀ (k : Type) [Field k] [Algebra k ℂ] (V : ProjVarietyInternal k) (Y : AuxNs400 k V.auxDef_212)
  (S : Set (AuxStruct22 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ), mvpolyComplexAevalDef_18 (k := k) Y.x S →
  G.IsHomogeneous g → G ∉ V.ideal → complexDef_118 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ∧
  ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k) (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
      aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
      (fun i => aeval y (a i)) ∈ insert 0 {y : AuxStruct22 (V.M + 1) | V.aux_decl_954 y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l

variable (k) in
def AuxNs4911 {κ : Type} (g : κ → K) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ j, O.valuation f ≤ O.valuation (g j)

variable (k) in
def AuxNs6166 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (E j : ℕ) (s : K) : Prop :=
  ∀ b, AuxNs4911 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) (s * x b ^ E)

def derivationDef_80 {N : ℕ} (x : Fin N → K) (D : Fin n → Derivation k K K) : Fin (n + 1) → Fin N → K :=
  Fin.cons x fun j i => D j (x i)

def derivationAlgHomDef_32 {N : ℕ} (x : Fin N → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (l : Fin (n + 1) → Fin N → (Fin (n + 1) → Fin N) → k) (ζ : K) : Prop :=
  IsTranscendenceBasis k ξ ∧ (∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧ ζ ≠ 0 ∧
    (∀ i, aux_sym_71 (fun a α => algebraMap k K (l i a α)) x (derivationDef_80 x D) = (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) ∧
      ∀ a α, AuxNs4911 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i * ζ) (x a * aux_sym_14 (derivationDef_80 x D) α)

def AuxNs2882 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ι] (n : ℕ)
  (z : ι → K) (a : ι), HasTrdeg2 k K n → z a ≠ 0 → IntermediateField.adjoin k (Set.range fun i => z i / z a) = ⊤ →
  ∃ ζ : Fin (n + 1) → K, (∀ i, ζ i ∈ Submodule.span k (Set.range z)) ∧ ζ 0 ≠ 0 ∧
    IsTranscendenceBasis k (fun i : Fin n => ζ i.succ / ζ 0) ∧ ∀ i, AuxNs4911 k ζ (z i)

def derivationDef_92 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K),
  HasTrdeg2 k K n → ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), derivationAlgHomDef_32 Y.x ξ D l ζ

def derivationDef_21 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ)
  (Y : AuxNs400 k K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K), derivationAlgHomDef_32 Y.x ξ D l ζ →
    ∀ (m j : ℕ) (s : K), j < m → s ≠ 0 → AuxNs6166 k Y.x ξ ((n + 2) * m) j s → algHomDef_167 k K n

def linIndepDef_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (ξ : Fin n → K), 0 < n → IsTranscendenceBasis k ξ → (∀ E, ∃ j s, s ≠ 0 ∧ AuxNs6166 k Y.x ξ E j s) ∧
    ∃ C : ℕ, ∀ (E j i r : ℕ) (s : Fin r → K), (∀ t, AuxNs6166 k Y.x ξ E j t → t = 0) → LinearIndependent k s →
      (∀ a, AuxNs6166 k Y.x ξ E (j + i) (s a)) → r ≤ C * i * (j + i + 1) ^ (n - 1)

def auxDef_7241 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) : K :=
  S.eval₂ (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

def mvpolyPolyCoeffDef_24 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n j : ℕ) (ξ : Fin n → K) (w : K),
  AlgebraicIndependent k ξ → (AuxNs4911 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ j) w ↔
    ∃ Q : Polynomial (MvPolynomial (Fin n) k), Q.Monic ∧ Irreducible Q ∧ auxDef_7241 ξ w Q = 0 ∧
      ∀ r, (Q.coeff r).totalDegree ≤ j * (Q.natDegree - r))

def aux_sym_4501 [Algebra k ℂ] (S : Polynomial (MvPolynomial (Fin n) k)) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  S.map (MvPolynomial.map (algebraMap k ℂ))

def AuxNs5296 [Algebra k ℂ] (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) : Prop :=
  Z.aux_sym_8326 = map (algebraMap k ℂ) Δ ∧ (∃ P : Polynomial (MvPolynomial (Fin n) k), Z.eqn = aux_sym_4501 P ∧
    (∃ a b, a * P + b * P.derivative = Polynomial.C Δ) ∧ ∀ S, auxDef_7241 ξ t S = 0 ↔ P ∣ S) ∧
      ∀ s : K, ∃ (S : Polynomial (MvPolynomial (Fin n) k)) (h : MvPolynomial (Fin n) k), h ≠ 0 ∧
        s * aeval ξ h = auxDef_7241 ξ t S

def auxDef_868 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (u : ι → K), Nonempty (AuxNs400 k K) → IsTranscendenceBasis k ξ →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n), AuxNs5296 ξ t Δ Z ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), auxDef_7241 ξ t S = aeval ξ Δ * u i

def derivationMvpolyPolyDef_3 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K)
  (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (D : Derivation k K K) (j : Fin n) (s : K)
  (S S' : Polynomial (MvPolynomial (Fin n) k)), AuxNs5296 ξ t Δ Z → (∀ i, D (ξ i) = if i = j then 1 else 0) →
    auxDef_7241 ξ t S = aeval ξ Δ * s → auxDef_7241 ξ t S' = aeval ξ Δ * D s → ∀ U τ, Z.auxDef_2664 U τ → ∀ y ∈ U,
      fderiv ℂ (fun z => aux_sym_636 (aux_sym_4501 S) (z, τ z) / eval z Z.aux_sym_8326) y (aux_decl_1015 j) =
        aux_sym_636 (aux_sym_4501 S') (y, τ y) / eval y Z.aux_sym_8326

def mvpolyPolyComplexDef_46 : Prop := ∀ (k K κ : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ] (n : ℕ)
  (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (F : Polynomial (MvPolynomial (Fin n) k))
  (G : κ → Polynomial (MvPolynomial (Fin n) k)), AuxNs5296 ξ t Δ Z →
    AuxNs4911 k (fun j => auxDef_7241 ξ t (G j)) (auxDef_7241 ξ t F) →
      ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060, ‖aux_sym_636 (aux_sym_4501 F) p‖ ^ 2 ≤ B * aux_sym_1914 fun j => aux_sym_636 (aux_sym_4501 (G j)) p

def algHomComplexNormDef : Prop := ∀ (k A ι : Type) [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι] (h : A) (a : ι → A) (z : A →ₐ[k] ℂ), h ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ z' : A →ₐ[k] ℂ, z' h ≠ 0 ∧ ∀ i, ‖z' (a i) - z (a i)‖ < ε

def mvpolyPolyLinIndepDef_3 : Prop := ∀ (k K κ ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Fintype κ]
  [Nonempty κ] [Fintype ι] (n : ℕ) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (c : ι → ℂ)
  (F : ι → Polynomial (MvPolynomial (Fin n) k)) (G : κ → Polynomial (MvPolynomial (Fin n) k)) (B : ℝ),
  AuxNs5296 ξ t Δ Z → LinearIndependent k c → (∀ p ∈ Z.aux_sym_8060, ‖∑ a, c a * aux_sym_636 (aux_sym_4501 (F a)) p‖ ^ 2 ≤
    B * aux_sym_1914 fun j => aux_sym_636 (aux_sym_4501 (G j)) p) → ∀ a, AuxNs4911 k (fun j => auxDef_7241 ξ t (G j)) (auxDef_7241 ξ t (F a))

def mvpolyPolyComplexDef_17 [Algebra k ℂ] {M : ℕ} (x : Fin (M + 1) → K) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k)
    {C : Cone (M + 1) n} {Z : aux_sym_280 n} (u : AuxNs804 C Z) : Prop := AuxNs5296 ξ t Δ Z ∧ u.e = 1 ∧
  ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), u.num 0 i = aux_sym_4501 S ∧ auxDef_7241 ξ t S = aeval ξ Δ * x i

def derivationMvpolyComplexDef : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K)
  (h : MvPolynomial (Fin (Y.M + 1)) k), mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060 → derivationAlgHomDef_32 Y.x ξ D l ζ → aeval Y.x h ≠ 0 →
    ∃ (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z), mvpolyPolyComplexDef_17 Y.x ξ t Δ u ∧
      ∀ p ∈ Z.aux_sym_8060, aeval (u.aux_sym_296 p) h ≠ 0

def mvpolyComplexEvalDef_2 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Cone (Y.M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (m j : ℕ) (s : K) (δ : ℝ), mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060 → mvpolyPolyComplexDef_17 Y.x ξ t Δ u → 0 < m → (j : ℝ) ≤ (1 + δ) * m →
    s ≠ 0 → AuxNs6166 k Y.x ξ ((n + 2) * m) j s →
      ∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.aux_sym_8060, eval p.1 h ≠ 0 → C.AuxNs337 δ (u.aux_sym_296 p)

def AuxNs279 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n M : ℕ) (x : Fin (M + 1) → K)
  (C : Cone (M + 1) n) (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Z : aux_sym_280 n) (u : AuxNs804 C Z)
  (E j r : ℕ) (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ)), mvpolyPolyComplexDef_17 x ξ t Δ u → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.aux_sym_8060,
    ‖aux_sym_636 (S i) p‖ ^ 2 * aux_sym_1914 (u.aux_sym_296 p) ^ E ≤ B * (1 + aux_sym_1914 p.1) ^ j) →
  ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, AuxNs6166 k x ξ E j (s a)

def mvpolyComplexEventuallyDef_10 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (Y : AuxNs400 k K)
  (C : Cone (Y.M + 1) n) (h : MvPolynomial (Fin (Y.M + 1)) k), 0 < n → HasTrdeg2 k K n → mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060 →
    aeval Y.x h ≠ 0 → (∀ y ∈ C.aux_sym_8060, aeval y h ≠ 0 → ∃ D, ∀ᶠ x in nhds y, C.derivDef x D) →
      algHomDef_167 k K n

end aux_sym_5167.AuxNs5459
