import Proofs.WittVector.WittMvpolyMatrix91
import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def wittMvpolyEvalDef {S σ ν : Type} [CommRing S] (x : aux_sym_3628 p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def idealFinsetDef (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (AuxStruct4 S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def wittMvpolyPrimeDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : AuxNs536 K (m + 1) ν), 2 * m + 2 ≤ Γ →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
    ev K _ (fun i => wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (wittMvpolyRingHomDef p K x (ρ i)) +
          aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealFinsetDef p m Γ T (σ ⊕ ν) S

def wittPrimeCoeffDef_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : AuxNs536 K (m + 1) ν) (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1),
  M ∈ submoduleDef_52 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDef_45 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, aux_sym_8248 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submoduleDef_112 p K (m + 1) k r

def wittMvpolyPrimeDef_44 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : AuxNs536 K (m + 1) (σ ⊕ ν)) (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g → B ∈ submoduleDef_45 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittMvpolyEvalDef p m x g) B).coeff I ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def wittMvpolyPrimeDef_37 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
    ∃ V : AuxStruct4 S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ submoduleDef_114 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (wittMvpolyRingHomDef p K (wittMvpolyEvalDef p m x g) (aux_sym_343 ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealFinsetDef p m Γ T (σ ⊕ ν) S

def AuxNs3341 : Prop := AuxNs312 → wittMvpolyPrimeDef_7
def AuxNs6489 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_44
def AuxNs3952 : Prop :=
  aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_37

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V
open Fintype (card)

def primeFinsuppSumDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : aux_sym_87 fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, aux_sym_8248 p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, aux_sym_8248 p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, aux_sym_8248 p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def wittPrimeCoeffDef_15 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      aux_sym_280.submoduleDef_114 p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def wittPrimeCoeffDef_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : aux_sym_87 fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ aux_sym_280.submoduleDef_114 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def auxDef_2151 : Prop := wittPrimeCoeffDef_15 → wittPrimeCoeffDef_16
def auxDef_6437 : Prop := primeFinsuppSumDef → wittPrimeCoeffDef_16 → wittSubmodulePrimeDef_2

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

def submoduleIUnionDef_2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → AuxNs232 𝒪 𝓡 𝓕 len

def AuxNs3842 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : AuxNs536 K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → wittMvpolyCoeffDef_2 p m ρ θ k Q → wittMvpolyCoeffDef_2 p m ρ θ' k' Q

def primeDef_171 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι), aux_sym_6637 p m x 1 Q = shift p m x Q

def AuxNs1417 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, AuxNs1362 p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, aux_sym_8248 p I i < d →
    (aux_sym_6637 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, aux_sym_8248 p I i < d →
    (aux_sym_6637 p m x (ν * a) Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (c * θ : ℕ)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

def submoduleIUnionDef : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → AuxNs232 𝒪 𝓡 𝓕 len

def AuxNs4319 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : AuxNs536 K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, aux_sym_8248 p b l ≤ d * p ^ m) → P ∈ submoduleDef_45 p _ K 1 d

def AuxNs2076 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : aux_sym_87 fun _ : ι => m + 1), aux_sym_377 p 1 I = (∑ l, aux_sym_8248 p I l : ℕ) / (p : ℝ) ^ m

def primeDef_176 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : AuxNs536 K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → wittCoeffOptionDef_2 p m K Q D k e ε N →
    wittCoeffOptionDef_2 p m K Q D k' e ε N

def AuxNs6299 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : aux_sym_3628 p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : AuxNs536 K (m + 1) ι) (I : aux_sym_87 fun _ : κ => m + 1), Q ∈ submoduleDef_45 p _ K 1 d →
      (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  (∀ l k, AuxNs1362 p K (m + 1) w c (ν l k)) →
      (aux_sym_6637 p m x ν Q).coeff I ∈ submoduleDef_114 p K (m + 1) w (c * d : ℕ)

def AuxNs5440 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : aux_sym_3628 p κ S) (e : κ' → κ), k ≤ k' → submoduleDef_112 p K n k (r ∘ e) ≤ submoduleDef_112 p K n k' r

structure aux_sym_3711.WittMvpolyPrimeStruct {s r : ℕ} {φ : Type} (P : aux_sym_3711 s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
    (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  aux_sym_9480 : P.AuxNs4519 W T θ g
  degree_lt : D + 1 ≤ T
  aux_sym_7090 : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  fld_477 : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  aux_sym_1567 : wittMvpolySumDef p m K ρ D W θ Q
  aux_sym_3760 : wittMvpolyCoeffDef_2 p m ρ θ g Q
  aux_sym_3509 : wittMatrixDef p m B (T - 1) Q
  aux_sym_1605 : P.AuxNs1035 z D W T e t
  units : P.AuxNs220 z (wittDef_17 p m K w g)
  fld_996 : wittDef_17 p m K w g (wittMvpolyRingHomDef p K z.x (aux_sym_343 ρ))
  elements : P.auxDef_273 z (AuxNs1362 p K (m + 1) w g)

namespace aux_sym_3711
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ R)
def aux_sym_900 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.aux_sym_288 z j l k
def aux_sym_7565 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
def AuxNs3129 (p m T j : ℕ) (I : aux_sym_87 fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ aux_sym_8248 p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, aux_sym_8248 p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * aux_sym_8248 p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end aux_sym_3711

def aux_sym_2280 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : aux_sym_3711 s r φ) (z : AuxNs117 s r φ (WittVector p S))
        (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.AuxNs3129 p m T j I ∧
      (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I = c}

def wittMvpolySubmoduleDef_19 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : AuxNs117 s r φ (WittVector p S)) :
    Submodule K S :=
  submoduleDef_112 p K (m + 1) k (aux_decl_31 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def auxDef_6542 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def auxDef_1690 (m D n : ℕ) : ℕ := auxDef_6542 m D n * ((n - 1) * (D + 1) + 1)

def wittMvpolySubmoduleDef_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AuxNs1402 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, aux_sym_8248 p I i + P.y s * p ^ m < r * T * p ^ m →
  (aux_sym_6637 p m z.x (P.aux_sym_900 z s) Q).coeff I ∈
    (𝔅 ⊔ wittMvpolySubmoduleDef_19 p m k ρ z) * submoduleDef_114 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def wittMvpolySubmoduleDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : aux_sym_87 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AuxNs1402 p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).aux_sym_308 D W * p ^ m) *
      (aux_sym_6637 p m z.x (P.aux_sym_7565 z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleDef_114 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def wittMvpolySubmoduleDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AuxNs1402 p m Γ θ' z.x Q 𝔅 → (∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, aux_sym_8248 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, aux_sym_8248 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (aux_sym_6637 p m z.x (P.aux_sym_7565 z j f) Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def mvpolyFinsetDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : aux_sym_87 fun _ : Fin (s + r) => m + 1),
  P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  AuxNs1402 p m Γ θ' z.x Q 𝔅 → (∀ I' : aux_sym_87 fun _ : Fin (s + r) => m + 1,
          index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, aux_sym_8248 p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, aux_sym_8248 p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * aux_sym_8248 p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submoduleDef_114 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)

def wittMvpolyMatrixDef_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.aux_sym_900 z j = 1 ∧
      P.aux_sym_900 z j * M = 1 ∧
    ∀ i l, AuxNs1362 p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def wittMvpolySubmoduleDef_22 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  aux_sym_2280 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : aux_sym_87 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, aux_sym_8248 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (aux_sym_6637 p m z.x (P.aux_sym_900 z j) Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def wittMvpolySubmoduleDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w →
  Γ = auxDef_6542 m D (s + r) → θ' ≤ auxDef_1690 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  aux_sym_2280 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  AuxNs1402 p m Γ (θ' + 1) z.x Q (𝔅 * submoduleDef_114 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def AuxNs4037 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      AuxNs1402 p m Γ θ' z.x Q (𝔄 * submoduleDef_114 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → aux_sym_2280 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  aux_sym_2280 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submoduleDef_114 p K (m + 1) (P.aux_sym_201 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ wittMvpolySubmoduleDef_19 p m k ρ z) * submoduleDef_114 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)

def wittMvpolySubmoduleDef_20 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : aux_sym_3711 s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : AuxNs536 K (m + 1) (Fin s ⊕ Fin r))
  (z : AuxNs117 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.WittMvpolyPrimeStruct p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → AuxNs1402 p m (auxDef_6542 m D (s + r))
      (auxDef_1690 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      submoduleDef_114 p K (m + 1) (P.aux_sym_201 z none f) k ⊔ 𝔅 * submoduleDef_114 p K (m + 1) w k) ∧
    ∃ y ∈ submoduleDef_114 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def AuxNs2006 : Prop := aux_sym_280.wittPrimeDef_11 → wittMvpolyMatrixDef_12 → AuxNs3842 → AuxNs4319 →
    AuxNs5440 → wittMvpolySubmoduleDef_14
def AuxNs5563 : Prop := aux_sym_280.wittPrimeDef_11 → wittMatrixSubmoduleDef_4 → primeDef_176 → AuxNs4319 →
    wittMvpolySubmoduleDef_3
def AuxNs650 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → AuxNs1417 → wittMvpolySubmoduleDef_4
def AuxNs5897 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → auxDef_175 → wittSubmodulePrimeDef_2 →
    AuxNs4319 →
  wittMvpolySubmoduleDef_3 → wittMvpolySubmoduleDef_4 → mvpolyFinsetDef_5
def auxDef_4769 : Prop := aux_sym_280.wittPrimeDef_11 → wittMvpolyMatrixDef_16
def AuxNs6526 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → AuxNs1417 → wittMvpolyMatrixDef_16 →
    wittMvpolySubmoduleDef_22
def AuxNs1468 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → primeDef_171 → AuxNs4319 → wittMvpolyMatrixDef_16 →
    wittMvpolySubmoduleDef_2
def AuxNs4852 : Prop := aux_sym_280.wittPrimeDef_11 → auxDef_175 → AuxNs4319 → wittMvpolySubmoduleDef_14 → mvpolyFinsetDef_5 →
    wittMvpolySubmoduleDef_22 →
  AuxNs4037
def AuxNs2814 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs2076 → ∀ G, AuxNs3990 G → wittMvpolySubmoduleDef_20 G
def AuxNs3188 : Prop := submoduleIUnionDef → aux_sym_280.wittPrimeDef_11 → AuxNs4319 → AuxNs6299 →
    AuxNs5440 →
  AuxNs2076 → AuxNs4037 → wittMvpolySubmoduleDef_2 → ∀ G, wittMvpolySubmoduleDef_20 G → wittMvpolySubmoduleDef_28 G

end aux_sym_5167.AuxNs1036

end
