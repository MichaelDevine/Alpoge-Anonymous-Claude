import Proofs.WittVector.WittMvpolyRingHom5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
  aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

def primeDef_183 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : aux_sym_3628 p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (aux_sym_111 p dep c l i x) = wittFinsetCoeffDef_4 c (dep l) (wittDef_14 p i (z l)) x

def AuxNs1664 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), auxDef_253 dep c K (wittDef_21 p K z) = prodDef_70 p dep c K z

def primeDef_24 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : aux_sym_3628 p ι K), c 0 = 1 → constantCoeff (auxDef_253 dep c K y) = 1

def algHomPrimeFinsetDef : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : aux_sym_3628 p ι K,
      gen dep K ν (auxDef_253 dep c K y) =
        ev A dep (aux_sym_3628.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, aux_sym_111 p dep c l i (ν l i))

def submoduleLinearMapPrimeDef : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittStruct2 p c → ∀ N : ℝ, N ≤ p →
    ∃ π : AuxStruct4 K dep →ₗ[K] aux_sym_5392 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : aux_sym_87 dep | S (aux_decl_893 p a)}).map π =
        aux_decl_558 p dep K N (restrictSupport K {a : aux_sym_87 dep | ¬ S (aux_sym_8248 p a)})) ∧
      ∀ (y : aux_sym_3628 p ι K) (B M : Submodule K (AuxStruct4 K dep)), B.map π = aux_decl_558 p dep K N M →
        (B.map (LinearMap.mulLeft K (auxDef_253 dep c K y))).map π =
          aux_decl_558 p dep K N (M.comap (aux_sym_79 dep K y).toLinearMap)

def AuxNs4639 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : aux_sym_87 (auxDef_1572 dep) →₀ E) (ht : AuxNs5071 p K t) (f : A →ₐ[K] E) (T : AuxStruct4 A (auxDef_1572 dep)),
    WittStruct2 p c → (∀ I (β : aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) → Function.Injective f →
    AuxNs1793 p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : aux_sym_3628 p (aux_sym_384 dep) K, f (ev A (auxDef_1572 dep) (aux_sym_3628.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : aux_sym_384 dep → ℕ → A) (M : ℕ), aux_sym_788 p (aux_sym_425 ht f) D n ∧ (∀ β : aux_sym_384 dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : aux_sym_3628 p (aux_sym_384 dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p i (x β))) (n β i))

def wittPrimeDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ)
  (n : aux_sym_384 dep → ℕ → A), aux_sym_788 p F D n → WittStruct2 p c → ∀ (β : aux_sym_384 dep) (ξ : WittVector p K),
    wittAlgHomFinsetDef c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def wittAlgHomPrimeDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ)
  (n : aux_sym_384 dep → ℕ → A), aux_sym_788 p F D n → WittStruct2 p c → ∀ (β : aux_sym_384 dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p i ξ)) (n β i)) *
        wittAlgHomFinsetDef c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p (D + k) ξ)) (n β (D + k))

def AuxNs1193 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ) (n : aux_sym_384 dep → ℕ → A), aux_sym_788 p F D n → WittStruct2 p c →
    ∀ (y : aux_sym_3628 p ι K) (x : aux_sym_3628 p (aux_sym_384 dep) K),
      (∀ β : aux_sym_384 dep, wittDef_14 p (D + β.1.2) (x β) = wittDef_14 p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (aux_sym_3628.map (algebraMap K A) y) (aux_sym_6144 p c D n) =
        ∏ β : aux_sym_384 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p (D + k) (x β))) (n β (D + k))

def AuxNs5610 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : AuxStruct302 K A (aux_sym_384 dep → ℕ)) (D : ℕ) (n : aux_sym_384 dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    AuxNs4472 p c F D n M ν → aux_sym_788 p F D n → WittStruct2 p c → ∀ y : aux_sym_3628 p ι K,
      ∏ β : aux_sym_384 dep, wittFinsetCoeffDef_4 c (dep β.1.1) (WittVector.map (algebraMap K A) (wittDef_14 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (aux_sym_3628.map (algebraMap K A) y) (aux_sym_6144 p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def AuxNs6877 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittStruct2 p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : aux_sym_87 (auxDef_1572 dep) →₀ E), AuxNs5071 p K t →
    (∀ I (β : aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_8248 p I β → t I = 0) →
    ∃ (ϱ : AuxStruct4 K dep →ₐ[K] E) (ν : aux_sym_384 dep → E), Lift p K D t (prodDef_70 p dep c K) ϱ ν ∧
      ∀ (x : aux_sym_3628 p (aux_sym_384 dep) K) (y : aux_sym_3628 p ι K),
        (∀ β : aux_sym_384 dep, wittDef_14 p (D + β.1.2) (x β) = wittDef_14 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ aux_sym_2433 p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (auxDef_253 dep c K y) - val t x * J ∈ aux_sym_2433 p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
