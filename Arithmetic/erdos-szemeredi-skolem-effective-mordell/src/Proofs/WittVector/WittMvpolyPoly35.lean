module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

def mvpolyPolyAlgHomDef_9 {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def AuxNs4833 (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), AuxNs4315 g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ mvpolyPolyAlgHomDef_9 w x ν = 0

def mvpolyDef_104 (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, aux_sym_388 g q

def mvpolyAevalDef_105 {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def wittMvpolyPrimeDef_5 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := mvpolyAevalDef_105 S x ∧ (aeval x D).coeff 0 ≠ 0

structure AuxNs385 (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace AuxNs385
variable {ι : Type} (𝒟 : AuxNs385 ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def aux_sym_211 : MvPolynomial ι ℤ := ∏ l, mvpolyPolyAlgHomDef_9 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure AuxNs302 (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, AuxNs4315 g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  fld_2385 : aux_sym_388 g 𝒟.E
  fld_1629 : 𝒟.aux_sym_211 ∣ 𝒟.E
  fld_1977 : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure aux_sym_5497 {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : mvpolyAevalDef_105 (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), mvpolyAevalDef_105 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    mvpolyAevalDef_105 S x
end AuxNs385

def mvpolyPolyCoeffDef_26 : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), AuxNs4315 g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, aux_sym_388 (e * (g + 1)) (q.coeff k) ∧ aux_sym_388 (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def finsetDef_8 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  aux_sym_6190 g (fun l : T => t l) → ∃ i ∈ T, AuxNs4833 g (fun l : T.erase i => t l) (t i)

def wittPolyPrimeDef_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def mvpolyPolyDef_23 : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), AuxNs4315 g ν →
  AuxNs4315 g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ AuxNs4315 (G g) r

def mvpolyProdDef : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, AuxNs4315 g (ν b) ∧ 0 < (ν b).natDegree) →
  AuxNs4315 g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), AuxNs4315 (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, mvpolyPolyAlgHomDef_9 w (x b) (ν b) = 0) → mvpolyPolyAlgHomDef_9 (Sum.elim x w) z h = 0 → mvpolyPolyAlgHomDef_9 w z χ = 0

def auxDef_5648 : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), AuxNs4833 g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), AuxNs4315 (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    mvpolyPolyAlgHomDef_9 w x ν = 0 ∧ mvpolyPolyAlgHomDef_9 w x (Polynomial.derivative ν) ≠ 0

def AuxNs228 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → AuxNs4833 g (fun l : T.erase i => t l) (t i) → AuxNs4833 g (fun l : T => t l) x →
    AuxNs4833 (G g) (fun l : T.erase i => t l) x

def mvpolyFinsetCardDef_4 : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, aux_sym_388 g q → q ∈ s

def mvpolyFinsetDef_5 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → mvpolyDef_104 g S →
  aux_sym_388 g D → mvpolyAevalDef_105 S t → aeval t D ≠ 0 → (∀ l ∉ T, AuxNs4833 g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : AuxNs385 ι, 𝒟.AuxNs302 (G g) ∧ 𝒟.aux_sym_5497 t S D) ∨ aux_sym_6190 (G g) fun i : T => t i

def auxDef_11713 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → mvpolyDef_104 g S → aux_sym_388 g D →
  mvpolyAevalDef_105 S t → aeval t D ≠ 0 → ∃ 𝒟 : AuxNs385 ι, 𝒟.AuxNs302 (G g) ∧ 𝒟.aux_sym_5497 t S D

def wittMvpolyPrimeDef_47 {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → mvpolyDef_104 g S → aux_sym_388 g D → mvpolyAevalDef_105 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), mvpolyDef_104 (G g) S' ∧ aux_sym_388 (G g) D' ∧
      mvpolyAevalDef_105 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), wittMvpolyPrimeDef_5 S' D' y → ∃ x, wittMvpolyPrimeDef_5 S D x ∧ x ∘ e = y

def auxDef_7446 : Prop := ∀ (μ : Type) [Fintype μ], wittMvpolyPrimeDef_47 G (some : μ → Option μ)

def AuxNs318 : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), wittMvpolyPrimeDef_47 G e

def auxDef_8273 : Prop := mvpolyPolyCoeffDef_26 → ∀ G G', Lift G G' → mvpolyPolyDef_23 G'
def auxDef_3495 : Prop := mvpolyPolyCoeffDef_26 → ∀ G G', Lift G G' → mvpolyProdDef G'
def auxDef_7399 : Prop := ∀ G G', Lift G G' → auxDef_5648 G'
def auxDef_4231 : Prop := ∀ G G', Lift G G' → mvpolyProdDef G → auxDef_5648 G → AuxNs228 G'
def auxDef_2676 : Prop := ∀ G G', Lift G G' → mvpolyFinsetCardDef_4 G'
def AuxNs5897 : Prop := ∀ G G', Lift G G' → mvpolyProdDef G → auxDef_5648 G → mvpolyFinsetCardDef_4 G → mvpolyFinsetDef_5 G'
def auxDef_13138 : Prop := finsetDef_8 → ∀ G G', AuxNs156 1 G G' → AuxNs228 G → mvpolyFinsetDef_5 G → auxDef_11713 G'
def AuxNs6156 : Prop := wittPolyPrimeDef_17 → ∀ G G', Lift G G' → mvpolyPolyDef_23 G → mvpolyProdDef G → auxDef_5648 G →
  mvpolyFinsetCardDef_4 G → auxDef_7446 G'
def auxDef_801 : Prop := ∀ G G', AuxNs156 1 G G' → auxDef_7446 G → AuxNs318 G'

end aux_sym_5167.aux_sym_3096.aux_sym_7037
