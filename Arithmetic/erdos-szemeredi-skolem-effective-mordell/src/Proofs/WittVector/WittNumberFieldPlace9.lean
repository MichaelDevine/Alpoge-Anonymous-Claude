module
public import Proofs.WittVector.WittPolySubmodule

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial NumberField

def primeDef_184 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R] (a b : R),
    (p : R) * aux_decl_454 p a b = a ^ p + b ^ p - (a + b) ^ p

def auxDef_1842 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (R : Type) [CommRing R],
    (∀ (S : Type) [CommRing S] (f : R →+* S) (a b : R), f (aux_decl_454 p a b) = aux_decl_454 p (f a) (f b)) ∧
    (∀ a b : R, aux_decl_454 p a b = aux_decl_454 p b a) ∧
    (∀ c a b : R, aux_decl_454 p (c * a) (c * b) = c ^ p * aux_decl_454 p a b) ∧
    (∀ r b s : R, aux_decl_454 p r b + aux_decl_454 p s (r + b) = aux_decl_454 p s r + aux_decl_454 p (s + r) b) ∧
    ∀ b d : R, (aux_decl_454 p (X - C b) (C d)).natDegree ≤ p

def auxDef_2531 : Prop := primeDef_184 → auxDef_1842

def wittPrimeCoeffDef_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (x y : WittVector p R),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aux_decl_454 p (x.coeff 0) (y.coeff 0) ∧
      (x * y).coeff 1 =
        x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * x.coeff 1 * y.coeff 1

def auxDef_8485 : Prop := primeDef_184 → wittPrimeCoeffDef_22

def wittPolyPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (b ρ : WittVector p k), ρ.coeff 0 ≠ 0 →
    wittPolyCoeffDef p (b + ρ) - wittPolyCoeffDef p b = C (ρ.coeff 0 ^ p) *
      (C (coeffDef_21 p ρ) + (aux_decl_454 p (X - 1 : k[X]) 1).comp (C (ρ.coeff 0)⁻¹ * (X - C (b.coeff 0))))

def auxDef_530 : Prop := auxDef_1842 → wittPrimeCoeffDef_22 → wittPolyPrimeDef_6

def wittPrimeCoeffDef_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (u y y' ρ : WittVector p k)
    (m n : ℕ), u.coeff 0 ≠ 0 → ρ * u ^ m = u ^ n * y → y * y' = u →
      u.coeff 0 ^ p * coeffDef_21 p ρ = ((n : k) - m) * u.coeff 1 + y'.coeff 0 ^ p * y.coeff 1

def auxDef_8441 : Prop := wittPrimeCoeffDef_22 → wittPrimeCoeffDef_18

def finsetSumProdDef_3 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A),
    (∀ (n : ℕ) (z : ℤ), (z : A) ∈ F.level n) ∧
    (∀ (m j : ℕ) (a : A), a ∈ F.level m → a ^ j ∈ F.level (j * m)) ∧
    ∀ (α : Type) (s : Finset α) (f : α → A) (e : α → ℕ), (∀ i ∈ s, f i ∈ F.level (e i)) →
      ∏ i ∈ s, f i ∈ F.level (∑ i ∈ s, e i)

def polyDef_125 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A),
    Monotone (polySubmoduleCoeffDef F) ∧ (1 : A[X]) ∈ polySubmoduleCoeffDef F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ polySubmoduleCoeffDef F m → H ∈ polySubmoduleCoeffDef F n →
        G * H ∈ polySubmoduleCoeffDef F (m + n)

def polyEvalDef_18 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A),
    (X : A[X]) ∈ polySubmoduleCoeffDef F 1 ∧
    (∀ (n : ℕ) (a : A), a ∈ F.level n → C a ∈ polySubmoduleCoeffDef F n) ∧
    (∀ (n : ℕ) (G : ℤ[X]), G.natDegree ≤ n → G.map (Int.castRingHom A) ∈ polySubmoduleCoeffDef F n) ∧
    (∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ polySubmoduleCoeffDef F n → G.eval b ∈ F.level n) ∧
    ∀ (n : ℕ) (b : A) (G : A[X]), b ∈ F.level 1 → G ∈ polySubmoduleCoeffDef F n →
      G /ₘ (X - C b) ∈ polySubmoduleCoeffDef F n

def auxDef_7432 : Prop := finsetSumProdDef_3 → polyEvalDef_18

def polyFinsetCardDef_9 : Prop :=
  ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A) (α : Type)
    (s : Finset α) (b ν : α → A) (Q : A[X]) (r e e' : ℕ), s.card ≤ r → Q ∈ polySubmoduleCoeffDef F e →
    (∀ i ∈ s, ν i ∈ F.level e') → (∀ i ∈ s, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ polySubmoduleCoeffDef F (r * (e + e')), (∏ i ∈ s, (X - C (b i))) ∣ 1 - V * Q

def auxDef_1662 : Prop := polyDef_125 → polyEvalDef_18 → polyFinsetCardDef_9

def polyPrimeDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [CharP k p] [CommRing A] [Algebra k A]
    (F : AuxNs2057 k A) (P Q V : A[X]) (c e : ℕ), V ∈ polySubmoduleCoeffDef F c →
    Q ∈ polySubmoduleCoeffDef F e → P ∣ 1 - V * Q →
      ∃ V' ∈ polySubmoduleCoeffDef F (4 * p * (c + e)), P ^ (p + 1) ∣ 1 - V' * Q ^ (p + 1)

def auxDef_11065 : Prop := finsetSumProdDef_3 → polyDef_125 → polyEvalDef_18 → polyPrimeDef_4

def finsetSumDef_13 : Prop :=
  ∀ (k B : Type) [CommRing k] [CommRing B] [Algebra k B] (G : AuxNs2057 k B) (σ : Type)
    [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (χ : σ → ℕ → B) (τ : (σ → ℕ) → B) (c₀ c₁ : ℕ),
    (∀ c i, i < n c → χ c i ∈ G.level c₀) →
    (∀ (β : σ → ℕ) (c : σ), τ (β + Pi.single c (n c)) =
      -∑ i ∈ Finset.range (n c), χ c i * τ (β + Pi.single c i)) →
    (∀ β : σ → ℕ, (∀ c, β c < n c) → τ β ∈ G.level c₁) →
      ∀ β : σ → ℕ, τ β ∈ G.level (c₁ + c₀ * ∑ c, β c)

def polyRingHomListDef : Prop :=
  (∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A) (L : List A)
    (G : A[X]) (n : ℕ), (∀ b ∈ L, b ∈ F.level 1) → G ∈ polySubmoduleCoeffDef F n →
      polyListEvalDef L G ∈ F.level n) ∧
  ∀ (A A' : Type) [CommRing A] [CommRing A'] (f : A →+* A') (L : List A) (G : A[X]),
    f (polyListEvalDef L G) = polyListEvalDef (L.map f) (G.map f)

def auxDef_4868 : Prop := polyEvalDef_18 → polyRingHomListDef

def linearMapAlgHomListDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    PolyLinearMapAlgHomStruct k R x B → ∀ L : List k, L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0

def polyLinearMapListDef_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    PolyLinearMapAlgHomStruct k R x B → ∀ (L : List k) (G : k[X]), (∀ b ∈ L, b ∈ B) →
      R (aeval x G / aeval x (polyListProdDef L)) = polyListEvalDef L G

def auxDef_11721 : Prop := linearMapAlgHomListDef → polyLinearMapListDef_2

def polyLinearMapListDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (R : K →ₗ[k] k) (x : K) (B : Set k),
    PolyLinearMapAlgHomStruct k R x B → ∀ (L : List k) (G V Q : k[X]), (∀ b ∈ L, b ∈ B) →
      (∀ b ∈ B, Q.eval b ≠ 0) → polyListProdDef L ∣ 1 - V * Q →
        R (aeval x G / (aeval x (polyListProdDef L) * aeval x Q)) = polyListEvalDef L (G * V)

def auxDef_6016 : Prop := polyLinearMapListDef_2 → polyLinearMapListDef

def linearMapAlgHomFinsetDef : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ι : Type) (res : k → K →ₗ[k] k) (t : K),
    (∀ c, PolyLinearMapAlgHomStruct k (res c) t {c}) → ∀ (a : ι → k) (s : Finset ι) (b ρ : k),
      Set.InjOn a s → ρ ≠ 0 →
        PolyLinearMapAlgHomStruct k (ρ⁻¹ • ∑ i ∈ s, res (a i)) ((t - algebraMap k K b) / algebraMap k K ρ)
          ((fun i => (a i - b) / ρ) '' s)

def cardDef_5 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      finsetCardDef_27 v a (Fintype.card ι) ∧ (IsNonarchimedean v → finsetCardDef_27 v a 1)

def finsetDef_105 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L) (aux_sym_6518 κ : ℝ), Function.Injective a → aux_sym_6518 ≤ κ → finsetCardDef_27 v a aux_sym_6518 →
    (∀ x y : L, v y ≤ aux_sym_6518 * v x → v (x + y) ≤ κ * v x) →
      ∀ i, AuxNs5212 (auxDef_4990 v a κ) Finset.univ i

def finsetDef_310 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a → IsNonarchimedean v →
      ∀ i, AuxNs5212 (auxDef_4990 v a 1) Finset.univ i

def finsetCardDef_54 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : Type) [Field L] (v : AbsoluteValue L ℝ)
    (a : ι → L), Function.Injective a →
      ∀ i, AuxNs5212 (auxDef_4990 v a (Fintype.card ι + 1)) Finset.univ i

def ringHomAlgHomFinsetDef : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    (∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r : ι × ι × ι × ι → R)
      (T : Finset ι) (i j l : ι), (polyFinsetDef_3 r T i j l).map f = polyFinsetDef_3 (f ∘ r) T i j l) ∧
    (∀ (k : Type) [Field k] (a : ι → k) (T : Finset ι) (i j l l' : ι), Function.Injective a →
      i ≠ j → i ∈ T → l ≠ l' →
        (polyFinsetDef_3 (auxDef_3910 a) T i j l').eval (auxDef_3910 a (l, i, j, i)) *
          (if l' ∈ T then auxDef_3910 a (j, i, l, l') else auxDef_3910 a (l', i, l', l)) = 1) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (a : ι → k) (T : Finset ι) (i j l : ι)
      (t : K), Function.Injective a → i ≠ j → i ∈ T →
        aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
            (polyFinsetDef_3 (auxDef_3910 a) T i j l) =
          if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
          else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i)) ∧
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (F : AuxNs2057 k A)
      (r : ι × ι × ι × ι → A) (T : Finset ι) (i j l : ι),
      (l ∈ T → r (l, i, j, i) ∈ F.level 1) → (l ∉ T → r (j, i, l, i) ∈ F.level 1) →
        polyFinsetDef_3 r T i j l ∈ polySubmoduleCoeffDef F 2

def wittLinearMapAlgHomDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (ι : Type) [Fintype ι]
    [DecidableEq ι] (Ω : Type) (F : AuxNs2057 k (Ω → k)) (a : ι → Ω → WittVector p k)
    (K : Ω → Type) [∀ ω, Field (K ω)] [∀ ω, Algebra k (K ω)] (t H : ∀ ω, K ω)
    (res : ∀ ω, k → K ω →ₗ[k] k) (ub : Ω → k) (Q : Set (ι × ι × ι × ι)) (n : ℕ),
    (∀ ω, Function.Injective fun l => (a l ω).coeff 0) →
    (∀ ω c, PolyLinearMapAlgHomStruct k (res ω c) (t ω) {c}) →
    (∀ q ∈ Q, (fun ω => auxDef_3910 (fun l => (a l ω).coeff 0) q) ∈ F.level 1) →
    ub ∈ F.level p →
    (∀ i j, i ≠ j → (fun ω => ub ω * coeffDef_21 p (a j ω - a i ω)) ∈ F.level (2 * p)) →
    (∀ T i j, AuxStruct121 Q T i j → ∃ G ∈ polySubmoduleCoeffDef F n, ∀ ω,
      H ω * algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0) ^ (p + 1) *
          aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
              algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
            (auxDef_8968 (auxDef_3910 fun l => (a l ω).coeff 0) T i j) ^ (p + 1) =
        aeval ((t ω - algebraMap k (K ω) ((a i ω).coeff 0)) /
            algebraMap k (K ω) ((a j ω).coeff 0 - (a i ω).coeff 0))
          (G.map (Pi.evalRingHom (fun _ => k) ω))) →
    ∀ T i, AuxNs5212 Q T i →
      (fun ω => ub ω * ∑ l ∈ T, res ω ((a l ω).coeff 0)
          (H ω * aeval (t ω) (wittPolyCoeffDef p (a l ω) - wittPolyCoeffDef p (a i ω)))) ∈
        F.level (n + (20 * Fintype.card ι ^ 2 + 3) * p)

def auxDef_2193 : Prop :=
  auxDef_1842 → wittPrimeCoeffDef_22 → wittPolyPrimeDef_6 → finsetSumProdDef_3 → polyDef_125 →
    polyEvalDef_18 → polyFinsetCardDef_9 → polyPrimeDef_4 → polyRingHomListDef → polyLinearMapListDef →
      linearMapAlgHomFinsetDef → ringHomAlgHomFinsetDef → wittLinearMapAlgHomDef

def numberFieldPlaceFinrankDef_29 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (U q : ℕ), 0 < U → 0 < q →
    -(∑ v : InfinitePlace F, v.mult * Real.log (v ((U : F) / q)) +
        ∑ᶠ w : FinitePlace F, Real.log (w (1 / (U : F)))) =
      Module.finrank ℚ F * (Real.log q - 2 * Real.log U)

def logDef_56 : Prop :=
  ∀ (s x : ℝ) (R : ℕ), 0 < s → s < 1 → 0 < x → |Real.log x| ≤ R * |Real.log s| →
    ∃ e : ℤ, |e| ≤ R ∧ s ≤ x * s ^ (-e) ∧ x * s ^ (-e) ≤ 1

def numberFieldPlaceIdealDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (μ : Type) [Fintype μ] (x : μ → F)
    (S : Finset (FinitePlace F)) (C₁ J : ℝ) (R n : ℕ), 0 < R → 0 < n → (∀ m, x m ≠ 0) →
    (∀ m, Height.logHeight₁ (x m) ≤ C₁ * J) →
    ∃ U : ℕ, 0 < U ∧ n ∣ U ∧
      (∀ w ∈ S, w (U : F) < 1 ∧ ∀ m, |Real.log (w (x m))| ≤ R * |Real.log (w (U : F))|) ∧
      (∀ v : InfinitePlace F, 1 < v (U : F) ∧
        ∀ m, |Real.log (v (x m))| ≤ R * Real.log (v (U : F))) ∧
      Real.log U ≤ 2 * Fintype.card μ * C₁ * J / R +
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + Real.log n + Real.log 3

def expLogDef_12 : Prop :=
  ∀ (k : ℕ) (lam δ J : ℝ), 0 < k → 0 < δ → 0 ≤ J → Real.exp (δ * J) ≤ lam →
    ∃ q : ℕ, 1 ≤ q ∧ lam ≤ (q : ℝ) ^ (2 * k) ∧ (q : ℝ) ^ (2 * k) ≤ 4 ^ k * lam ∧
      δ * J / (2 * k) ≤ Real.log q ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → Real.exp (C₀ * J) ≤ (q : ℝ) ^ ⌈2 * k * C₀ / δ⌉₊

def expLogDef_9 : Prop :=
  ∀ (k : ℕ) (δ J : ℝ), 0 < k → 4 * k * Real.log 2 ≤ δ * J →
    ∃ q : ℕ, 2 ≤ q ∧ Real.exp (δ * J / (4 * k)) ≤ q ∧ (q : ℝ) ^ (2 * k) ≤ Real.exp (δ * J) ∧
      Real.exp (δ * J) ≤ (q : ℝ) ^ (4 * k)

def auxDef_3725 : Prop := expLogDef_12 ∧ expLogDef_9

end aux_sym_5167.aux_sym_3096.AuxNs150
