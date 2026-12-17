module

public import Proofs.Measure.MeasureMatrixFilter4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

def aux_sym_9945 (m : ℕ) : ℝ := m * Real.log (2 * m)
def matrixProdDef_7 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : ℕ := ∏ p : κ × ι, (t p.1 p.2).den
def aux_sym_4669 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : Matrix κ ι ℤ :=
  fun k i => ((matrixProdDef_7 t : ℚ) * t k i).num
def matrixDef_16 {ι κ : Type} (t : Matrix κ ι ℚ) (N : ℝ) : Prop := ∀ k i, |(t k i : ℝ)| ≤ N
def AuxNs3783 {L : Type} [aux_sym_7861 L] (y : aux_sym_6440 L) (δ R : ℝ) : Prop :=
  (∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) ∧ y.step (-R) = ⊤ ∧ ∀ a > R, y.step a = ⊥
def ht (p : ℤ × ℤ) : ℝ := Real.log (max p.1.natAbs p.2.natAbs : ℕ)
def aux_sym_154 (p : ℤ × ℤ) : ℚ × ℚ := (p.1, p.2)

namespace aux_sym_279
variable (A : aux_sym_279)
def aux_sym_139 (ℓ : Nat.Primes) (y z : A.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ ((y ⊞₂ z).step c))
    (s.sup fun a => A.aux_sym_2528 ℓ (y.step a ⊓ z.step (c - a)))).toReal
def aux_sym_7820 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] (S : A.M.Sub ι) (n : A.X ℓ) : ℝ :=
  (A.pl ℓ).T.aux_sym_6907 (A.aux_sym_2528 ℓ S) n.pt.1
def matrixDef_271 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (n : A.X ℓ) : ℝ :=
  A.aux_sym_9836 ℓ t S - A.aux_sym_7820 ℓ S n + A.aux_sym_7820 ℓ (aux_decl_255 t S) n + A.aux_sym_7820 ℓ (aux_sym_4418 t S) n
structure AuxNs3 (A : aux_sym_279) where
  supp : Finset Nat.Primes
  n : ∀ ℓ, A.X ℓ
  aux_sym_10069 : ∀ ℓ, (A.pl ℓ).aux_sym_10069 (n ℓ) = 0
def logNnrealDef (ℓ : Nat.Primes) (u : ℤ) (y z : A.M.F) : ℝ :=
  Real.log ℓ * (A.pl ℓ).b y ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z))
def aux_sym_5421 (u : ℤ) (y z : A.M.F) : ℝ := ∑ᶠ ℓ : Nat.Primes, A.logNnrealDef ℓ u y z
structure AuxNs3693 (A : aux_sym_279) (k : ℕ) extends aux_sym_10033.AuxStruct29 A.M k where
  aux_sym_9587 : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = aux_sym_9362 ℚ (aux_sym_9587 v)
  one : ∀ v, (aux_sym_9587 v).det = 1
  fin : ∀ v, A.AuxNs1526 (z v)
  H : ℕ
  bound : ∀ v, aux_sym_109 (aux_sym_9587 v) ≤ H
variable {A}
def AuxNs3693.u {k} (E : AuxNs3693 A k) (v : Fin k) (p : ℤ × ℤ) : ℤ := E.aux_sym_9587 v 0 0 * p.1 + E.aux_sym_9587 v 0 1 * p.2
def AuxNs3693.AuxNs3959 {k} (E : AuxNs3693 A k) (P : Nat.Primes) (E' : aux_sym_10033.AuxStruct29 (A.res P).M k) : Prop :=
  (∀ v, E'.g v = aux_sym_9362 _ (E.aux_sym_9587 v)) ∧ (∀ v, E'.z v = A.auxDef_6224 P (E.z v)) ∧ E'.R = E.R
def AuxNs3.triv (A : aux_sym_279) : AuxNs3 A := ⟨∅, fun ℓ => (A.pl ℓ).aux_sym_344 0, fun ℓ => ((A.pl ℓ).dist_nnreal_eq_zero_lem 0 0).2.1⟩
end aux_sym_279

namespace AuxNs273
open aux_sym_279
variable {A : aux_sym_279} (d : AuxNs273 A) {ι κ : Type} [Fintype ι] [Fintype κ]
def D (y : A.M.F) : ℝ := -∫ a, d.deg (y.step a)
def aux_sym_10069 (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  d.deg S - d.deg (aux_decl_255 t S) - d.deg (aux_sym_279.aux_sym_4418 t S) + A.aux_sym_358 t S
def matrixLogDef_4 (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.aux_sym_10069 S (aux_sym_4669 t) - aux_sym_3844.aux_sym_6360 (M := A.M) (S.map t) * Real.log (matrixProdDef_7 t)
def aux_decl_785 (S₀ : A.M.Sub ι) (t : Matrix Unit ι ℚ) (S : A.M.Sub Unit) : ℝ := d.matrixLogDef_4 (S₀ ⊓ S.aux_sym_254 t) t
def _root_.aux_sym_4249.aux_sym_279.auxDef_3996 (z : A.M.F) (R : ℕ) : A.M.Sub (Fin (2 * R + 1)) :=
  aux_sym_10033.aux_sym_3244 fun i => z.step (((i : ℕ) : ℝ) - R)
def _root_.aux_sym_4249.matrixDef_321 (x : ℚ) (R : ℕ) : Matrix Unit (Fin (2 * R + 1)) ℚ := fun _ i => x ^ (((i : ℕ) : ℤ) - R)
def aux_sym_8246 (y z : A.M.F) (R' R : ℕ) (x : ℚ) : ℝ :=
  ∑ i ∈ Finset.Ioc (-(R' : ℤ)) R', (d.aux_decl_785 (auxDef_3996 z R) (matrixDef_321 x R) (y.step i) -
    aux_sym_3844.aux_sym_6360 (y.step i) * (z.aux_sym_181 * Real.log |(x : ℝ)|))
def logSumDef_23 (ν : AuxNs3 A) (S : A.M.Sub ι) : ℝ := d.deg S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.aux_sym_7820 ℓ S (ν.n ℓ)
def aux_sym_7532 (ν : AuxNs3 A) (y : A.M.F) : ℝ := d.D y - ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)
def logSumDef_11 (y z : A.M.F) : ℝ :=
  d.D y + d.D z - d.D (y ⊞₂ z) - ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_139 ℓ y z

variable (C : ℝ)

def nnrealDef_99 : Prop := ∀ (x : aux_sym_1917 aux_sym_247) δ θ (h : 0 < δ) (a : ℝ≥0), x.AuxNs392 →
  A.AuxNs1526 (((A.F x).aux_decl_82 δ θ h).aux_decl_133 a) ∧ d.D (((A.F x).aux_decl_82 δ θ h).aux_decl_133 a) ≤ C * (aux_sym_2804 (A.F x) + δ)

def logDef_47 : Prop := ∀ y z δ R, 0 < δ → δ ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → AuxNs3783 y δ R → AuxNs3783 z δ R →
  -(C * R * Real.log (2 * R / δ)) ≤ d.logSumDef_11 y z

def distLogFinsetDef_2 : Prop :=
  ∀ (B : ℕ) (I : Fin B → Finset aux_sym_247) (g : aux_sym_4202 aux_sym_247) (ν : AuxNs3 A) (c : Nat.Primes → Fin B) (a : ℝ),
    Pairwise (fun i j => Disjoint (I i) (I j)) →
    (∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), (g * h * g⁻¹) • ν.n ℓ = ν.n ℓ) →
    (∀ i, ∑ ℓ ∈ ν.supp with c ℓ = i, dist (ν.n ℓ) AuxNs423.o * Real.log ℓ ≤ a) →
    ∀ y (R : ℕ), A.AuxNs1526 y → aux_sym_10033.AuxNs2652 y R → -d.aux_sym_7532 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * aux_sym_2804 y.aux_sym_2728 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)

def logSumDef_9 : Prop := ∀ {k} (E : AuxNs3693 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 → E.aux_sym_10349 (aux_sym_154 p) →
  d.D (E.aux_sym_347 (aux_sym_154 p)) ≤ ∑ v, d.D (E.z v) + E.aux_sym_5734 ^ 2 * ht p + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)

def _root_.aux_sym_4249.logDef_7 (C : ℝ) (k R H : ℕ) : ℝ :=
  C * k ^ 3 * R ^ 2 * Real.log (2 * H) + C * (k * R) ^ 2 * Real.log (2 * k * R)

def logSumDef_27 : Prop :=
  ∀ {k} (E : AuxNs3693 A k) (R : ℕ) (p : ℤ × ℤ) (ν : AuxNs3 A), (∀ v, E.R v = R) → IsCoprime p.1 p.2 →
    E.aux_sym_10349 (aux_sym_154 p) → (∀ ℓ ∈ ν.supp, ∀ v, ¬ ((ℓ : ℕ) : ℤ) ∣ E.u v p) →
    (ht p * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ^ 2 - ∑ v, d.aux_sym_7532 ν (E.z v) - logDef_7 C k R E.H -
        4 * k * R ^ 2 * ∑ v, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) - d.aux_sym_7532 ν (E.aux_sym_347 (aux_sym_154 p))) ∧
    (∀ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      ht p * aux_sym_2804 (E.z v).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 + logDef_7 C k R E.H) ∧
    ∀ v₀, E.aux_sym_9587 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      ht p * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 ^ 2 - ∑ v, d.aux_sym_7532 ν (E.z v) - logDef_7 C k R E.H -
        4 * k * R ^ 2 * ∑ v with v ≠ v₀, max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤
      ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) +
        d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 p)) (E.z v₀) (k * R) R (p.2 / p.1) - d.aux_sym_7532 ν (E.aux_sym_347 (aux_sym_154 p))

def distLogFinsetDef_6 : Prop := ∀ {k} (E : AuxNs3693 A k), ∃ aux_sym_3986 : Nat.Primes → ℝ, (∀ P, 0 ≤ aux_sym_3986 P) ∧
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, aux_sym_3986 P * Real.log P ≤
    2 * E.aux_sym_5734 * (∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734))) ∧
  ∀ P (E' : aux_sym_10033.AuxStruct29 (A.res P).M k), E.AuxNs3959 P E' →
    (∀ (p : ℚ × ℚ) (p' : aux_sym_7243 P × aux_sym_7243 P), p ≠ 0 → p' ≠ 0 →
      aux_sym_2804 ((E'.h (A.res P).mass).aux_sym_347 p') ^ 2 = aux_sym_2804 ((E.h A.mass).aux_sym_347 p) ^ 2 + 2 * aux_sym_3986 P) ∧
    ∀ p : ℤ × ℤ, E'.aux_sym_10349 (p.1, p.2) →
      dist (A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 p))) (E'.aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * aux_sym_3986 P

def aux_sym_4591 {k} (E : AuxNs3693 A k) (p : ℤ × ℤ) : ℝ :=
  C * (E.aux_sym_5734 + 1) ^ 2 * (∑ v, d.D (E.z v) + (E.aux_sym_5734 + 1) ^ 2 * (Real.log (2 * E.H * (E.aux_sym_5734 + 1)) + ht p))

def distLogFinsetDef_4 : Prop := ∀ {k} (E : AuxNs3693 A k) (p : ℤ × ℤ), IsCoprime p.1 p.2 →
  A.AuxNs1526 ((E.h A.mass).aux_sym_347 (aux_sym_154 p)) ∧ d.D ((E.h A.mass).aux_sym_347 (aux_sym_154 p)) ≤ d.aux_sym_4591 C E p ∧
  ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.aux_sym_4591 C E p) ∧
    ∀ P (E' : aux_sym_10033.AuxStruct29 (A.res P).M k), E.AuxNs3959 P E' →
      dist (A.auxDef_6224 P ((E.h A.mass).aux_sym_347 (aux_sym_154 p))) ((E'.h (A.res P).mass).aux_sym_347 (p.1, p.2)) ^ 2 ≤ 4 * E.aux_sym_5734 * err P

def logNnrealFinsetDef : Prop := ∀ {k} (E : AuxNs3693 A k), E.aux_sym_10349 (0, 1) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
  (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
    ∑ v, d.D (E.z v) + C * E.aux_sym_5734 ^ 2 * Real.log (2 * E.H * E.aux_sym_5734)) ∧
  ∀ (u : ℤ) (ℓ : Nat.Primes) (z' : A.M.F) (R' : ℕ), u ≠ 0 → E.aux_sym_10349 (u, 1) → A.AuxNs1526 z' → aux_sym_10033.AuxNs2652 z' R' →
    padicValInt ℓ u * ((E.h A.mass).matrixDef_241 1 z' R' - z'.aux_sym_181 * ∑ v, (E.z v).aux_sym_181) - 2 * R' * τ₀ ℓ ≤
      (A.pl ℓ).b (E.aux_sym_347 (u, 1)) ((A.pl ℓ).aux_sym_344 ((padicValInt ℓ u : ℝ≥0) • z'))

def coprimeLogDef_2 : Prop :=
  ∀ (a b c : ℕ) (E : aux_sym_10033.AuxStruct29 A.M 4) (R₀ R₁ : ℕ) (ν : AuxNs3 A), 1 ≤ a → a ≤ b → a + b = c →
    Nat.Coprime a b → 1 ≤ R₀ → 1 ≤ R₁ → (∀ v, A.AuxNs1526 (E.z v)) → E.R = ![R₀, R₀, R₀, R₁] →
    (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] →
    (∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
    -d.aux_sym_7532 ν (E.z 3) + A.aux_sym_5421 a (E.z 3) (E.z 0) + A.aux_sym_5421 b (E.z 3) (E.z 1) + A.aux_sym_5421 c (E.z 3) (E.z 2) +
        d.aux_sym_8246 (E.z 3) (E.z 0) R₁ R₀ (c / a) ≤
      Real.log c * aux_sym_2804 (E.z 3).aux_sym_2728 * aux_sym_2804 (E.aux_sym_347 (1, -1)).aux_sym_2728 + 9 * R₁ ^ 2 * Real.log c +
        (d.aux_sym_7532 ν (E.z 0) + d.aux_sym_7532 ν (E.z 1) + d.aux_sym_7532 ν (E.z 2)) - d.aux_sym_7532 ν (E.aux_sym_347 (1, -1)) +
        C * E.aux_sym_5734 ^ 3 * Real.log (2 * E.aux_sym_5734)

structure aux_decl_646 : Prop where
  nonneg : 0 ≤ C
  aux_sym_8746 : d.nnrealDef_99 C
  box : d.logDef_47 C
  fld_2910 : d.distLogFinsetDef_2 C
  fld_2069 : d.logSumDef_9 C
  fld_2180 : d.logSumDef_27 C
  goodReduction : d.distLogFinsetDef_6 C
  node : d.distLogFinsetDef_4 C
  aux_sym_2126 : d.logNnrealFinsetDef C
  fld_1872 : d.coprimeLogDef_2 C

def _root_.aux_sym_4249.aux_sym_279.AuxNs3690 (A : aux_sym_279) (lam : ℕ → ℕ) (c : ℕ) (y : ℕ → A.M.F) : Prop :=
  ∀ J, A.AuxNs1526 (y J) ∧ aux_sym_10033.AuxNs2652 (y J) (c * lam J)

structure AuxNs1547 (𝒰 : Ultrafilter ℕ) (u lam : ℕ → ℕ) where
  𝔏 : Type
  [rk : aux_sym_7861 𝔏]
  v : aux_sym_9762 𝔏
  cls : (ℕ → A.M.F) → aux_sym_6440 𝔏
  mv : (ℕ → aux_sym_4202 aux_sym_247) →* (v.T.toAuxStruct262.X ≃ᵢ v.T.toAuxStruct262.X)
  aux_sym_5080 : ∀ g, ∀ n ∈ v.B, mv g n ∈ v.B
  fld_51 : ∀ g n, v.aux_sym_10069 (mv g n) = v.aux_sym_10069 n
  aux_sym_4827 : ∀ g, mv g AuxNs423.o = AuxNs423.o
  aux_sym_9132 : ∀ c y z, A.AuxNs3690 lam c y → A.AuxNs3690 lam c z →
    Tendsto (fun J => aux_sym_6129 (y J) (z J) / (lam J : ℝ) ^ 2) 𝒰 (𝓝 (aux_sym_6129 (cls y) (cls z)))
  aux_sym_6837 : ∀ c y, A.AuxNs3690 lam c y → Tendsto (fun J => (y J).aux_sym_181 / lam J) 𝒰 (𝓝 (cls y).aux_sym_181)
  aux_sym_9150 : ∀ c y z, A.AuxNs3690 lam c y → A.AuxNs3690 lam c z → cls (fun J => y J ⊞₂ z J) = cls y ⊞₂ cls z
  aux_sym_8151 : ∀ c y z (ξ : ℝ≥0), A.AuxNs3690 lam c y → A.AuxNs3690 lam c z →
    Tendsto (fun J => dist (ξ • y J) (z J) / lam J) 𝒰 (𝓝 (dist (ξ • cls y) (cls z)))
  aux_sym_3378 : ∀ c y (g : ℕ → aux_sym_4202 aux_sym_247), A.AuxNs3690 lam c y →
    v.aux_sym_344 (cls fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) = mv g (v.aux_sym_344 (cls y))
  aux_sym_1591 : ∀ c y (g : ℕ → aux_sym_4202 aux_sym_247) n, A.AuxNs3690 lam c y →
    v.b (cls fun J => A.toAuxStruct53.aux_sym_192 (g J) (y J)) (mv g n) = v.b (cls y) n
  nnreal_fld_4 : ∀ (c : ℕ) (y z : ℕ → A.M.F) (R' R : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ≥0),
    (∀ J, A.AuxNs1526 (y J) ∧ A.AuxNs1526 (z J) ∧ aux_sym_10033.AuxNs2652 (y J) (R' J) ∧ aux_sym_10033.AuxNs2652 (z J) (R J) ∧
      R' J ≤ c * lam J ∧ R J ≤ c * lam J ∧ 1 ≤ |x J|) →
    Tendsto (fun J => Real.log |(x J : ℝ)| / Real.log (u J)) 𝒰 (𝓝 ξ) →
    Tendsto (fun J => d.aux_sym_8246 (y J) (z J) (R' J) (R J) (x J) / ((lam J : ℝ) ^ 2 * Real.log (u J))) 𝒰
      (𝓝 (v.b (cls y) (v.aux_sym_344 (ξ • cls z))))
  fld_2037 : ∀ c y z (κ : ℝ), A.AuxNs3690 lam c y → A.AuxNs3690 lam c z →
    (∀ᶠ J in (𝒰 : Filter ℕ), d.logSumDef_11 (y J) (z J) ≤ κ * ((lam J : ℝ) ^ 2 * Real.log (u J))) →
    ∀ n ∈ v.B, v.aux_sym_10069 n = 0 → v.b (cls y) n + v.b (cls z) n - κ ≤ v.b (cls y ⊞₂ cls z) n

attribute [instance] AuxNs1547.rk

end AuxNs273
end aux_sym_4249
