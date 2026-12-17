module
public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs409.AuxNs3220

open MvPolynomial

def mvpolyIdealAevalDef_15 (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin q) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def mvpolyIdealCoeffDef (q m N : ℕ) : Prop :=
  ∀ (ι K : Type) [Fintype ι] [Field K] [Infinite K] (f : ι → MvPolynomial (Fin (q + 1)) K),
    (∀ a, (f a).IsHomogeneous m) → (∀ t : Fin (q + 1) → AlgebraicClosure K, (∀ a, aeval t (f a) = 0) → t = 0) →
    (∃ a, (f a).coeff (Finsupp.single 0 m) = 1) →
    ∀ g : MvPolynomial (Fin (q + 1)) K, g.IsHomogeneous N → g ∈ Ideal.span (Set.range f)

def mvpolyDef_183 {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => ∑ j, C (A i j) * X j

def mvpolyPolyDef_32 {K : Type} [Field K] {q : ℕ} (m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K) : MvPolynomial (Fin q) K :=
  (finSuccEquiv K q f).resultant (finSuccEquiv K q g) m m

def auxDef_4304 : Prop := ∀ m, mvpolyIdealAevalDef_15 0 m 1

def AuxNs2767 : Prop := ∀ q N, mvpolyIdealAevalDef_15 (q + 1) 0 N

def AuxNs2123 : Prop :=
  ∀ (K : Type) [Field K] (q N N' : ℕ) (J : Ideal (MvPolynomial (Fin q) K)), N ≤ N' →
    (∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N → g ∈ J) →
    ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous N' → g ∈ J

def AuxNs815 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K) (f : MvPolynomial (Fin n) K),
    mvpolyDef_183 B (mvpolyDef_183 A f) = mvpolyDef_183 (A * B) f ∧ mvpolyDef_183 1 f = f ∧
    (∀ m, f.IsHomogeneous m → (mvpolyDef_183 A f).IsHomogeneous m) ∧
    (∀ (L : Type) [Field L] [Algebra K L] (t : Fin n → L),
      aeval t (mvpolyDef_183 A f) = aeval (fun i => ∑ j, algebraMap K L (A i j) * t j) f) ∧
    (∀ (m : ℕ) (h : 0 < n), f.IsHomogeneous m →
      (mvpolyDef_183 A f).coeff (Finsupp.single ⟨0, h⟩ m) = eval (fun i => A i ⟨0, h⟩) f)

def auxDef_5079 : Prop := AuxNs815 → ∀ q m N, mvpolyIdealCoeffDef q m N → mvpolyIdealAevalDef_15 (q + 1) m N

def AuxNs799 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → f.IsHomogeneous m →
    g.IsHomogeneous m → rename Fin.succ (mvpolyPolyDef_32 m f g) ∈ Ideal.span {f, g}

def AuxNs6716 : Prop :=
  ∀ (K : Type) [Field K] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), f.IsHomogeneous m →
    g.IsHomogeneous m → (mvpolyPolyDef_32 m f g).IsHomogeneous (m * m)

def AuxNs487 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [IsAlgClosed L] [Algebra K L] (q m : ℕ) (f g : MvPolynomial (Fin (q + 1)) K),
    0 < m → f.IsHomogeneous m → f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous m → ∀ t : Fin q → L,
    aeval t (mvpolyPolyDef_32 m f g) = 0 → ∃ T : L, aeval (Fin.cons T t) f = 0 ∧ aeval (Fin.cons T t) g = 0

def AuxNs2983 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (ι : Type) [Fintype ι] (m : ℕ) (s : Fin (m + 1) ↪ K)
    (c : Finset (ι → L)), c.card ≤ m → 0 ∉ c → ∃ u : ι → Fin (m + 1), ∀ w ∈ c, ∑ a, algebraMap K L (s (u a)) * w a ≠ 0

def AuxNs2040 : Prop :=
  ∀ (K : Type) [Field K] (q m D : ℕ) (f g : MvPolynomial (Fin (q + 1)) K), 0 < m → m ≤ D → f.IsHomogeneous m →
    f.coeff (Finsupp.single 0 m) = 1 → g.IsHomogeneous D →
    ∃ (h : MvPolynomial (Fin (q + 1)) K) (r : Fin m → MvPolynomial (Fin q) K), (∀ j, (r j).IsHomogeneous (D - j)) ∧
      g = h * f + ∑ j : Fin m, X 0 ^ (j : ℕ) * rename Fin.succ (r j)

def auxDef_6978 : Prop :=
  AuxNs2123 → AuxNs799 → AuxNs6716 → AuxNs487 → AuxNs2983 → AuxNs2040 →
    ∀ q m N, 0 < m → 0 < N → mvpolyIdealAevalDef_15 q (m ^ 2) N → mvpolyIdealCoeffDef q m (N + m - 1)

end aux_sym_5167.AuxNs409.AuxNs3220
