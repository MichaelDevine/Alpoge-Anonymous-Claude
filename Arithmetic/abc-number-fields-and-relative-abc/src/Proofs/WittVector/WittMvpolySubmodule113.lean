import Proofs.NumberField.NumberFieldPlaceMvpoly136
import Proofs.WittVector.WittMvpolySubmodule107

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_2376 aux_sym_6459 auxDef_260 algHomDef_25 submoduleDef_14 AuxNs5244 mvpolyPrimeDef_26)

def wittPrimeDef_14 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)), F ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ N →
  ∀ (x : auxDef_1121 ι Unit s → AuxNs265 p) (c : aux_sym_1256.aux_sym_7932 p),
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l) F =
        c ^ N * ev (aux_sym_1256.aux_sym_7932 p) _ x F

def primeCoeffDef : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)) (x : auxDef_1121 ι Unit s → AuxNs265 p),
      (x aux_sym_6521).coeff 0 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ x (auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ E F) = ev (aux_sym_1256.aux_sym_7932 p) _ x F

def primeCoeffDef_10 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)) (x : auxDef_1121 ι Unit s → AuxNs265 p) (v : AuxNs265 p), 0 < n →
    (x aux_sym_6521).coeff 0 = 1 → v * x aux_sym_6521 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ x (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => v ^ aux_sym_10288 n k τ l * x (Sum.inl l)) P

def primeDef_26 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
  algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) E →
  ∀ (m : AuxNs265 p) (z' : auxDef_1121 ι Unit s → AuxNs265 p), m * z' aux_sym_6521 = 1 →
    ev (aux_sym_1256.aux_sym_7932 p) _ z' (auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ E
        (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 →
    ev (aux_sym_1256.aux_sym_7932 p) _ (fun l => m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) P = 0

def AuxNs5878 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → wittPrimeDef_14 → primeCoeffDef → primeCoeffDef_10 → primeDef_26

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_2376 auxDef_260 algHomDef_25 submoduleDef_14 AuxNs5244 mvpolyPrimeDef_26 primeCoeffDef_2
  wittPrimeFinsetDef_5 aux_sym_7535
  auxDef_6463 aux_sym_9925 auxDef_11057 aux_sym_8476 auxDef_12315)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def wittMvpolyEvalDef_5 (ρ : κ → MvPolynomial ι (AuxNs265 p)) : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)) (ρ i)
def auxDef_2733 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n :=
  fun j _ => aux_sym_2528 p _ _ (X (u j)) ^ g j
end

def mvpolyFinsuppDef_2 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def mvpolyPrimeDef_15 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (AuxNs265 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    mvpolyFinsuppDef_2 n k τ ρ E →
  ∀ i < s, ∀ P ∈ aux_sym_10514.submodulePrimeIInfDef_2 p n k (wittMvpolyEvalDef_5 p n ρ) τ γ (auxDef_2733 p n u g) i,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ)
        (aux_sym_7535 n k γ i) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (aux_sym_7535 n k γ i)
        (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) ∈
      null p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) (auxDef_10361 n k τ u) (auxDef_6641 k γ)
        (auxDef_2733 p n (auxDef_11943 s) g) (i + 1)

def AuxNs6774 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ).toRingHom
      (wittMvpolyEvalDef_5 p n ρ i)).coeff j =
    (aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n (E i) *
      eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n)
          (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i))).coeff j ∧
  aux_sym_8476 (aux_sym_1256.aux_sym_7932 p) n hn ((wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (auxDef_11057 p (aux_sym_1256.aux_sym_7932 p) n)
        (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (E i) (ρ i))).coeff j

def AuxNs6797 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ
      (E i * p ^ j)

def mvpolyPrimeDef_13 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → mvpolyFinsuppDef_2 n k τ ρ E →
  ∀ c ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (wittMvpolyEvalDef_5 p n ρ), ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A) ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k)
        (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (c * A)) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) * submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1
          (2 * (auxDef_6463 n k : ℝ))

def auxDef_8648 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → primeCoeffDef_2 → wittPrimeFinsetDef_5 → AuxNs6774 → AuxNs6797 →
    mvpolyPrimeDef_13

def AuxNs3791 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 k,
    algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (auxDef_2733 p n u g j () * A) ∈
      submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (aux_sym_2376 n k τ) (auxDef_6463 n k) ∧
    auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (auxDef_6463 n k)
        (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ (auxDef_2733 p n u g j () * A)) ∈
      (Submodule.span _ {auxDef_2733 p n (auxDef_11943 (ι := ι) s) g j ()} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u))) * submoduleDef_45 p _
            (aux_sym_1256.aux_sym_7932 p) 1 (2 * (auxDef_6463 n k : ℝ))

def mvpolyPrimeCoeffDef_17 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (AuxNs265 p)) (E : κ → ℕ)
      (j : Fin s),
  ((wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n),
    α ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ β ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧ γ ∈ submoduleDef_45 p _ _ 1 (2 * (a + G)) ∧
    1 = auxDef_12315 p _ n hn ^ a * α + aux_sym_2528 p _ _ (X (aux_sym_1981 j () 0)) ^ G * β +
      ((wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def auxDef_10443 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (aux_sym_10288 n k τ l : ℝ) ≤ aux_sym_6686 n k * τ l + 1 ∧ aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (aux_sym_6686 n k : ℝ) * γ i + n * k ≤ aux_sym_7535 n k γ i ∧ n * k + aux_sym_7535 n k γ i ≤ auxDef_6463 n k ∧
      auxDef_709 n k * aux_sym_7535 n k γ i ≤ auxDef_6641 k γ i) ∧
  4 * auxDef_6463 n k + 2 * k ≤ aux_sym_1369 k

def auxDef_3183 : Prop := AuxNs5244 → mvpolyPrimeDef_26 → mvpolyPrimeDef_13 → AuxNs3791 → mvpolyPrimeCoeffDef_17 → auxDef_10443 → mvpolyPrimeDef_15

def AuxNs5804 : Prop := mvpolyPrimeDef_15 → primeDef_26 → mvpolyPrimeCardDef_4

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_5167.E.AuxNs5223 (AuxNs5244 mvpolyPrimeDef_26 primeCoeffDef_2 wittPrimeFinsetDef_5)

theorem aux_lem_3006 (hH : AuxNs5244) (hΦ : mvpolyPrimeDef_26) (hB : primeCoeffDef_2) (hW : wittPrimeFinsetDef_5) (h_step_33053 : AuxNs6774)
    (h_step_2868 : AuxNs6797)
    (hRT : auxDef_8648) (h_step_44540 : AuxNs3791) (h_step_34075 : mvpolyPrimeCoeffDef_17) (hN : auxDef_10443) (hC : auxDef_3183)
    (hSc : wittPrimeDef_14)
    (h_step_17529 : primeCoeffDef) (h_step_17488 : primeCoeffDef_10) (hE : AuxNs5878) (h_step_25852 : AuxNs5804) : mvpolyPrimeCardDef_4 :=
  h_step_25852 (hC hH hΦ (hRT hH hΦ hB hW h_step_33053 h_step_2868) h_step_44540 h_step_34075 hN) (hE hH hΦ hSc h_step_17529 h_step_17488)

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249

theorem aux_lem_23086 : primeCoprimeDef_4 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end aux_sym_5167.aux_sym_10058.AuxNs5223

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6459 aux_sym_6278 submoduleDef_14)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem witt_coeff_lem_12 (k : ℕ) (τ : ι → ℝ) (x : auxDef_1121 ι Unit s → AuxNs265 p)
    (c : aux_sym_1256.aux_sym_7932 p) (l : auxDef_1121 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l).coeff j =
        c ^ (aux_sym_6459 n k τ l * p ^ j) * (x l).coeff j := by
  rw [aux_sym_6310.witt_coeff_eq_lem_31, ← pow_mul]

private theorem witt_lem_3 (k : ℕ) (τ : ι → ℝ) (x : auxDef_1121 ι Unit s → AuxNs265 p)
    (c : aux_sym_1256.aux_sym_7932 p)
    (a : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n)) (r : aux_sym_1256.aux_sym_7932 p) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ aux_sym_6459 n k τ l) * x l) (monomial a r) =
      c ^ aux_sym_6278 p n k τ a * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, witt_coeff_lem_12, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (aux_sym_6459 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ aux_sym_6278 p n k τ a := by
    simp only [aux_sym_5167.E.AuxNs5223.aux_sym_6278, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem aux_lem_18621 : wittPrimeDef_14 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, aux_sym_6278 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [witt_lem_3, hsupp a ha]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_decl_148)

private theorem coeff_finsupp_of_prime_lem {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : auxDef_1121 ι Unit s → AuxNs265 p) (hx : (x aux_sym_6521).coeff 0 = 1) (b : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (aux_decl_148 n hn) e).prod fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := aux_decl_148 n hn) (b := e) (pow_zero ((x aux_sym_6521).coeff 0))
    (h := fun (i : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem aux_lem_1811 : primeCoeffDef := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (aux_decl_148 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact coeff_finsupp_of_prime_lem hn x hx a _

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_9925 algHomDef_25 aux_lem_29088 eq_of_witt_lem_16 witt_eq_of_coeff_lem_8)

theorem aux_lem_3992 : primeCoeffDef_10 := by
  intro ι s n k τ p _ P x v _ hx aux_sym_6589
  rw [show algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)
          (fun l => aux_sym_3790 p (fun _ : auxDef_1121 ι Unit s => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl l) *
        aux_sym_9925 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_10288 n k τ l)) P from rfl, aux_lem_29088]
  refine eq_of_witt_lem_16 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := witt_eq_of_coeff_lem_8 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ aux_sym_10288 n k τ l * WittVector.truncate n
      (x aux_sym_6521) ^ aux_sym_10288 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, aux_sym_6589, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ aux_sym_10288 n k τ l := by
    calc b = (WittVector.truncate n v ^ aux_sym_10288 n k τ l * WittVector.truncate n
          (x aux_sym_6521) ^ aux_sym_10288 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ aux_sym_10288 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_10288 aux_sym_2376 aux_sym_6459 auxDef_260 aux_sym_10033 algHomDef_25 submoduleDef_14 aux_decl_148)

namespace AuxNs5878

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_9888 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : aux_sym_87 (fun _ : auxDef_1121 ι Unit s => n))
    (h : aux_sym_377 p (aux_sym_2376 n k τ) a ≤ E) : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : auxDef_1121 ι Unit s, aux_sym_2376 n k τ t = (aux_sym_6459 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [aux_sym_2376, aux_sym_6459]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * aux_sym_377 p (aux_sym_2376 (m + 1) k τ) a := by
    simp only [aux_sym_5167.E.AuxNs5223.aux_sym_6278, aux_sym_377, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, aux_sym_3308]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p (m + 1) k τ a ≤ p ^ m * E)

theorem aux_mem_lem_2761 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_1121 ι Unit s => n))
    (hF : ∀ a ∈ F.support, aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a ≤ N) :
    aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ N F ∈ submoduleDef_14 p (aux_sym_1256.aux_sym_7932 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ _ = N
  have h1 : aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ (Finsupp.single (aux_decl_148 (ι := ι) (φ := Unit) (s := s) n hn)
      (N - aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a)) =
      N - aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a := by
    show Finsupp.weight (fun v : aux_sym_384 (fun _ : auxDef_1121 ι Unit s => n) => aux_sym_6459 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ (a + _) =
      aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ a + aux_sym_5167.E.AuxNs5223.aux_sym_6278 p n k τ _ from map_add _ _ _, h1]
  omega

end AuxNs5878

open AuxNs5878 in
theorem aux_decl_665 : AuxNs5878 := by
  intro _ _ h_step_18817 h_step_34158 h_step_17488 ι s n k hn τ p _ E P hP m z' h_step_51707 aux_sym_6647
  set c : aux_sym_1256.aux_sym_7932 p := (z' aux_sym_6521).coeff 0 with h_step_47321
  have aux_sym_2239 : m.coeff 0 * c = 1 := by
    rw [h_step_47321, ← WittVector.mul_coeff_zero, h_step_51707, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at aux_sym_2239
    exact zero_ne_one aux_sym_2239
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : auxDef_1121 ι Unit s → AuxNs265 p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ aux_sym_6459 n k τ l) * z' l with hx
  have hxt : (x aux_sym_6521).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show aux_sym_6459 n k τ (aux_sym_6521 : auxDef_1121 ι Unit s) = 1 from rfl, pow_one, ← h_step_47321, inv_mul_cancel₀ hc]
  have hW := aux_mem_lem_2761 (k := k) hn τ (p ^ (n - 1) * E)
    (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)
    fun a ha => aux_le_lem_9888 hn τ E a (((Finsupp.mem_supported (aux_sym_1256.aux_sym_7932 p) _).mp hP) ha)
  have h1 := h_step_18817 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (aux_sym_1256.aux_sym_7932 p) _ z' (aux_sym_10033 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (p ^ (n - 1) * E)
      (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P)) = 0 := aux_sym_6647
  rw [h0, mul_zero] at h1
  have h2 : ev (aux_sym_1256.aux_sym_7932 p) _ x (algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ P) = 0 := by
    rw [← h_step_34158 ι s n k hn τ p E _ x hxt]
    exact h1
  have aux_sym_6589 : (WittVector.teichmuller p c * m) * x aux_sym_6521 = 1 := by
    simp only [hx]
    rw [show aux_sym_6459 n k τ (aux_sym_6521 : auxDef_1121 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aux_sym_6521) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aux_sym_6521) by
          ring, hcc, h_step_51707, one_mul]
  rw [h_step_17488 ι s n k τ p P x _ hn hxt aux_sym_6589] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (aux_sym_1256.aux_sym_7932 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show aux_sym_6459 n k τ (Sum.inl l : auxDef_1121 ι Unit s) = aux_sym_10288 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ aux_sym_10288 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ aux_sym_10288 n k τ l *
        (m ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end
