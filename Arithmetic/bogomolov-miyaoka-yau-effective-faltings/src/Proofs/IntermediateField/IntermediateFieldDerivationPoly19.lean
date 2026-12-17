import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq23
import Proofs.IntermediateField.IntermediateFieldValuationFinrank7
import Proofs.IntermediateField.IntermediateFieldValuationPolyLe10
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHomIff

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def gen (R : Subring K) (s : Set L) : Subring L := Subring.closure (algebraMap K L '' R ∪ s)

instance (R : Subring K) (s : Set L) : Algebra R (gen R s) := (((algebraMap K L).comp R.subtype).codRestrict (gen R s)
  fun a => Subring.subset_closure (.inl ⟨a, a.2, rfl⟩)).toAlgebra

def auxDef_11972 {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) : gen R s →ₐ[R] gen R t :=
  { Subring.inclusion h with commutes' := fun _ => rfl }

def aux_sym_2147 (R : Subring K) (φ : L) : Subring L := (integralClosure (gen R {φ}) L).toSubring

def subringDef_37 (C : Subring L) (x : L) : Prop := x ≠ 0 ∧ x ∈ C ∧ x⁻¹ ∈ C

def AuxNs4698 (W : ValuationSubring K) (U : ValuationSubring L) : Prop := ∀ a, algebraMap K L a ∈ U ↔ a ∈ W

variable (K) in
def AuxNs3684 (U : ValuationSubring L) (x : L) : Prop := x ∈ U ∧ ∀ a : K, 1 ≤ U.valuation (x - algebraMap K L a)

def aux_decl_443 (S : Set L) : ValuationSubring L := if h : ∃ U : ValuationSubring L, (U : Set L) = S then h.choose else ⊤

variable (W : ValuationSubring K)

variable (L) in
@[ext] structure AuxNs5 : Type where
  V : ValuationSubring L
  above : AuxNs4698 W V
  aux_sym_7269 : ∃ x, AuxNs3684 K V x

namespace AuxNs5
variable {W} (V : AuxNs5 L W)

abbrev auxDef_206 : Type := ResidueField V.V

def aux_sym_362 : W →+* V.V := ((algebraMap K L).comp W.subtype).codRestrict V.V fun a => (V.above a).2 a.2

instance : IsLocalHom V.aux_sym_362 := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
  have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
  have : algebraMap K L (a : K)⁻¹ ∈ V.V := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
  exact .of_mul_eq_one ⟨_, (V.above _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩

instance : Algebra (ResidueField W) V.auxDef_206 := (ResidueField.map V.aux_sym_362).toAlgebra

def aux_sym_27 (x : L) : V.auxDef_206 := if h : x ∈ V.V then residue V.V ⟨x, h⟩ else 0

def g : ℤ := aux_sym_2928 (ResidueField W) V.auxDef_206

end AuxNs5

variable (L) in
abbrev AuxNs364 : Type := Σ V : AuxNs5 L W, aux_sym_360 (ResidueField W) V.auxDef_206

def aux_decl_481 (f : L) : Set (AuxNs5 L W) := {V | AuxNs3684 K V.V f}

def aux_sym_4787 (Q : aux_sym_360 K L) : ValuationSubring L := aux_decl_443 {x | Q.1 x ≤ 1 ∧ Q.ev x ∈ W}

def aux_decl_367 (f : L) (U : ValuationSubring L) : Subring L := Subring.closure {x | ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U ∧
  ∃ s ∈ aux_sym_2147 W.toSubring φ, U.valuation s = 1 ∧ s * x ∈ aux_sym_2147 W.toSubring φ}

variable {W}

def AuxNs364.ring (b : AuxNs364 L W) : ValuationSubring L := aux_decl_443 {x | x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1}

def AuxNs364.aux_decl_367 (b : AuxNs364 L W) (f : L) : Subring L := AuxNs99.aux_decl_367 W f b.ring

variable (W) in
structure AuxNs6813 (f : L) {m : ℕ} (Q : Fin m → aux_sym_360 K L) : Type where
  N : Finset (AuxNs364 L W)
  aux_sym_6215 : Fin m → AuxNs364 L W
  tr : Transcendental K f
  on : ∀ b ∈ N, b.1 ∈ aux_decl_481 W f
  fld_797 : ∀ j, (aux_sym_6215 j).1 ∈ aux_decl_481 W f
  pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ b'.aux_decl_367 f = b.aux_decl_367 f
  off : ∀ j, aux_sym_6215 j ∉ N
  inj : Function.Injective aux_sym_6215
  centre : ∀ j, (aux_sym_6215 j).aux_decl_367 f = aux_decl_367 W f (aux_sym_4787 W (Q j))
  count : 2 * (aux_sym_2928 K L : ℤ) - 2 ≤ ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) + N.card

namespace AuxNs6813
variable {f : L} {m : ℕ} {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

def aux_decl_114 (V : AuxNs5 L W) : ℤ := (ν.N.filter fun b => b.1 = V).card

def aux_sym_2069 (V : AuxNs5 L W) : ℤ := ν.aux_decl_114 V + (Finset.univ.filter fun j => (ν.aux_sym_6215 j).1 = V).card

def aux_decl_355 : Prop := ∀ V ∈ aux_decl_481 W f, 0 < 2 * V.g - 2 + ν.aux_sym_2069 V

def AuxNs627 : Prop := (∀ b, b ∈ ν.N ∨ b ∈ Set.range ν.aux_sym_6215 → ∃ a : K, W.valuation a = 1 ∧
  b.2.aux_sym_61 (b.1.aux_sym_27 (f - algebraMap K L a)) = 1) ∧ ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → |b.2.aux_sym_61 (b.1.aux_sym_27 f)| ≤ 1

end AuxNs6813

variable (W) in
structure AuxNs4263 (f : L) : Type where
  t : Subring L → L
  D : aux_sym_4569 K L
  E : ∀ V : AuxNs5 L W, aux_sym_4569 (ResidueField W) V.auxDef_206
  unit : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.1.V.valuation (t (b.aux_decl_367 f)) = 1
  aux_sym_7162 : ∀ Q, D Q = -Q.aux_sym_61 (t (aux_decl_367 W f (aux_sym_4787 W Q)))
  closed : ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → E b.1 b.2 = -b.2.aux_sym_61 (b.1.aux_sym_27 (t (b.aux_decl_367 f)))

def AuxNs4263.auxDef_9412 {f : L} (c : AuxNs4263 W f) (y : ∀ V : AuxNs5 L W, V.auxDef_206) : Prop := (∀ V ∈ aux_decl_481 W f, y V ∈ aux_sym_2217 (c.E V)) ∧
  ∀ b b' : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b'.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b'.aux_decl_367 f →
    b.2.ev (y b.1 / b.1.aux_sym_27 (c.t (b.aux_decl_367 f))) = b'.2.ev (y b'.1 / b'.1.aux_sym_27 (c.t (b'.aux_decl_367 f)))

def aux_decl_278 (G : K[X][Y]) : K[X][Y] := G.sum fun n a => monomial n (derivative a)

def aux_sym_5764 (G : K[X][Y]) : K[X][Y] := aux_decl_278 (aux_decl_278 G) * derivative (derivative G) - aux_decl_278 (derivative G) ^ 2

variable (K L) in
structure AuxStruct121 (m : ℕ) : Type where
  φ : L
  z : L
  G : K[X][Y]
  h : K[X][Y]
  aux_sym_6215 : Option (Fin m)

namespace AuxStruct121
variable {m : ℕ} (c : AuxStruct121 K L m) (R : Subring K) (Q : Fin m → aux_sym_360 K L)

def val (p : K[X][Y]) : L := aevalAeval c.φ c.z p

abbrev ring : Subring L := gen R {c.φ, c.z, (c.val c.h)⁻¹}

def aux_decl_124 : L := c.aux_sym_6215.elim 1 fun j => c.φ - algebraMap K L ((Q j).ev c.φ)

def aux_decl_95 (d : Derivation K L L) : L := d c.φ / (c.val (derivative c.G) * c.aux_decl_124 Q)

structure aux_sym_8606 : Prop where
  tr : Transcendental K c.φ
  monic : c.G.Monic
  degree : c.G.natDegree = finrank K⟮c.φ⟯ L
  root : c.val c.G = 0
  top : K⟮c.φ, c.z⟯ = ⊤
  coeff : ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R
  ne : c.val c.h ≠ 0
  nodal : ∃ p ∈ ({aux_decl_278 c.G, derivative c.G, aux_sym_5764 c.G} : Set K[X][Y]), subringDef_37 (c.ring R) (c.val p)
  off : ∀ j, c.aux_sym_6215 ≠ some j → 1 < (Q j).1 c.φ ∨ (Q j).1 (c.val c.h) < 1
  point : ∀ j, c.aux_sym_6215 = some j → subringDef_37 (c.ring R) (c.val (derivative c.G)) ∧
    (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
    (c.z - algebraMap K L ((Q j).ev c.z)) / c.aux_decl_124 Q ∈ c.ring R

def aux_decl_873 : Prop := ∃ α ∈ c.ring R, ∃ β ∈ c.ring R, α * c.val (aux_decl_278 c.G) + β * c.val (derivative c.G) = 1

end AuxStruct121

def AuxNs1362 (R : Subring K) {n : ℕ} (e : Fin n → L) (y : L) : Prop := ∃ a : Fin n → K, (∀ i, a i ∈ R) ∧ y = ∑ i, a i • e i

def polyTraceAevalDef (φ y : L) (p : K[X]) : Prop := (Algebra.trace K⟮φ⟯ L y : L) = aeval φ p

variable (K L) in
structure aux_sym_2482 (m : ℕ) : Type where
  n : ℕ
  e : Fin n → L
  f : L
  η : L
  aux_sym_10633 : Bool → Finset (AuxStruct121 K L m)

namespace aux_sym_2482
variable {m : ℕ} (Δ : aux_sym_2482 K L m) (R : Subring K) (Q : Fin m → aux_sym_360 K L)

def φ (b : Bool) : L := if b then Δ.f⁻¹ else Δ.f

def u (b : Bool) : L := if b then Δ.η * Δ.f ^ 2 else Δ.η

abbrev ring (b : Bool) : Subring L := gen R (Set.range fun i => Δ.e i / Δ.u b)

structure aux_sym_8606 (d : Derivation K L L) (k : ℕ) : Prop where
  tr : Transcendental K Δ.f
  indep : LinearIndependent K Δ.e
  span : ∀ C, AuxNs5102 d C → Submodule.span K (Set.range Δ.e) = aux_sym_2217 (k • (C + ∑ j, aux_sym_283 (Q j)))
  mem : ∀ b, AuxNs1362 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b
  integral : ∀ b i, Δ.e i / Δ.u b ∈ aux_sym_2147 R (Δ.φ b)
  normal : ∀ b, aux_sym_2147 (⊤ : Subring K) (Δ.φ b) ≤ Δ.ring ⊤ b
  aux_sym_7565 : ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.φ = Δ.φ b ∧ c.aux_sym_8606 R Q ∧ c.z ∈ Δ.ring R b ∧ (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧
    subringDef_37 (c.ring R) (Δ.u b / c.aux_decl_95 Q d ^ k)
  cover : ∀ b, ∃ β : AuxStruct121 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧ ∑ c ∈ Δ.aux_sym_10633 b, β c * c.val c.h = 1
  discr : ∀ b, ∃ (β : Fin (finrank K⟮Δ.φ b⟯ L) → L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ Δ.ring R b) ∧
    (∀ a a', polyTraceAevalDef (Δ.φ b) (β a * β a') (p a a')) ∧ subringDef_37 R (p.det.coeff i)
  dual : ∃ (γ : Fin Δ.n → L) (p : Fin Δ.n → Fin Δ.n → K[X]) (i : Fin Δ.n → ℕ), (∀ a, γ a ∈ Δ.ring R false) ∧
    (∀ a a', polyTraceAevalDef Δ.f (Δ.e a / Δ.η * γ a') (p a a')) ∧ subringDef_37 R (Matrix.of fun a a' => (p a a').coeff (i a')).det

end aux_sym_2482

def aux_sym_172 {F ι : Type} [Field F] (ρ : ι → F) (j : ι) : Subring F :=
  Subring.closure (Set.range (Rat.cast : ℚ → F) ∪ Set.range fun i => ρ i / ρ j)

structure AuxStruct20 {m : ℕ} (Q : Fin m → aux_sym_360 K L) (d : Derivation K L L) (k : ℕ) : Type where
  n : ℕ
  ρ : Fin n → K
  J : Finset (Fin n)
  Δ : Fin n → aux_sym_2482 K L m
  r : Fin n → K
  ne : ∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0
  cover : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, aux_sym_172 ρ j ≤ W.toSubring
  good : ∀ j ∈ J, (Δ j).aux_sym_8606 (aux_sym_172 ρ j) Q d k
  glue : ∀ j ∈ J, ∀ j' ∈ J, r j' / r j ∈ aux_sym_172 ρ j ∧
    (∀ i, AuxNs1362 (aux_sym_172 ρ j) (Δ j).e ((r j' / r j) • (Δ j').e i)) ∧
      ∀ b, AuxNs1362 (aux_sym_172 ρ j) (Δ j).e ((r j' / r j) • (Δ j').u b)

end aux_sym_5167.AuxNs99
