import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def mvpolySubmoduleCoeffDef_3 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) where
  carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
  zero_mem' b := by simp
  smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b)

def wittMatrixDef_2 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (AuxStruct4 S fun _ : ι × κ => m + 1)) :=
  fun l k => aux_sym_3790 p (fun _ : ι × κ => m + 1) S (l, k)

def wittMatrixDef_3 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (AuxStruct4 R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + aux_sym_3790 p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')

end Defs

def wittMatrixSubmoduleDef : Prop := AuxNs6284 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ submoduleDef_45 p _ K 1 d → AuxNs1402 p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (aux_sym_6637 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (AuxStruct4 S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            aux_sym_3790 p _ _ l) G =
        (aux_sym_6637 p m (aux_sym_3628.map C (aux_sym_3628.map C x)) (wittMatrixDef_3 p m a k (wittMatrixDef_2 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ mvpolySubmoduleCoeffDef_3 𝔅 →
        2 * Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → aux_sym_377 p 1 γ + aux_sym_377 p 1 b ≤ d

def AuxNs1246 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : aux_sym_87 fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → wittMatrixDef p m B T Q →
  (T + 1) * p ^ m ≤ aux_sym_8248 p I k →
    ∀ c ∈ ((aux_sym_6637 p m (aux_sym_3628.map C x) (wittMatrixDef_3 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) c

def AuxNs2174 : Prop := auxDef_9689 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : AuxStruct4 K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (AuxStruct4 K fun _ : ι => m + 1)) + aux_sym_3790 p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0

def wittSubmodulePrimeDef : Prop := AuxNs2174 → auxDef_9689 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : AuxStruct4 A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (AuxStruct4 A fun _ : ι => m + 1)) + aux_sym_3790 p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : aux_sym_384 fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z

def wittMatrixSubmoduleDef_2 : Prop := aux_sym_280.wittPrimeDef_11 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : AuxStruct4 (AuxStruct4 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, AuxNs1362 p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ mvpolySubmoduleCoeffDef_3 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → aux_sym_377 p 1 γ + aux_sym_377 p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * submoduleDef_114 p K (m + 1) w (c * d : ℕ)

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def wittMvpolyAlgHomDef (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (wittMvpolyRingHomDef p K x (ρ i))

def AuxNs1480 (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, AuxNs1362 p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree

def wittMvpolyEvalDef_7 (x : aux_sym_3628 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) : AuxStruct4 S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aux_sym_3790 p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def wittMvpolyPrimeDef_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
    ∃ g, AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g

def wittMvpolySubmoduleDef_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → AuxNs1480 p m K w ((c + k + 2) ^ 4) T
      (wittMvpolyAlgHomDef p ρ x) g →
  AuxNs1402 p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyPrimeDef_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : aux_sym_87 fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ submoduleDef_45 p _ K 1 k → wittMvpolyCoeffDef_2 p m ρ t k Q →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) → wittDef_17 p m K w c (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g → index p m Γ I ≤ T →
  ∑ i, aux_sym_8248 p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I ∈
      submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) * submoduleDef_114 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyMatrixDef_10 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (wittMvpolyAlgHomDef p ρ x) g →
  (∀ I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, aux_sym_8248 p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈
      submoduleDef_112 p K (m + 1) k (fun i : ν => wittMvpolyRingHomDef p K x (ρ i)) * submoduleDef_114 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, aux_sym_8248 p I a + 3 * p ^ m ≤ t * p ^ m →
      (aux_sym_6637 p m x v Q).coeff I ∈
    (𝔅 ⊔ submoduleDef_112 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (wittMvpolyRingHomDef p K x (ρ i.1)) fun a => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l a) *
      submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def wittMvpolyPrimeDef_55 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S),
  k < t → wittMvpolyCoeffDef_2 p m ρ t k Q → IsUnit (wittMvpolyRingHomDef p K x (aux_sym_343 ρ)) → Q = 0

def AuxNs3601 : Prop := aux_sym_280.wittPrimeDef_11 → mvpolyMatrixCoeffDef_3 → wittMvpolyPrimeDef_31
def AuxNs4683 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolySubmoduleDef_26
def AuxNs2299 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_45
def auxDef_1529 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 → wittMvpolyMatrixDef_10

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def wittMatrixSumDef (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * aux_sym_3790 p (fun _ : κ => m + 1) S a

def wittMvpolyMatrixDef_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : aux_sym_3628 p (σ ⊕ ν) (AuxStruct4 S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittMatrixSumDef p m v) (wittMvpolyAlgHomDef p ρ x l)

def aux_sym_10816 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : aux_sym_3628 p (ν × A) S :=
  fun i => ∑ l, wittMvpolyRingHomDef p K x (pderiv l (ρ i.1)) * v l i.2

def wittMvpolyMatrixDef_9 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (aux_sym_10816 p ρ x v A)).toLinearMap
    (submoduleDef_52 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      submoduleDef_45 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def wittMvpolyPrimeDef_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : AuxNs536 K (m + 1) (σ ⊕ ν))
  (x : aux_sym_3628 p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ submoduleDef_45 p _ K 1 k →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l)) →
  AuxNs1480 p m K w ((c + k + 2) ^ 4) T (wittMvpolyAlgHomDef p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittMvpolyEvalDef_7 p m x g Q).coeff I' ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def wittMvpolyMatrixDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : AuxNs536 K (m + 1) (σ ⊕ ν)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ submoduleDef_45 p _ K 1 k → AuxNs1480 p m K w d ((θ + k + 1) * p ^ m) (wittMvpolyAlgHomDef p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (aux_sym_6637 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v)
        (wittMvpolyEvalDef_7 p m x g Q)).coeff I

def wittMvpolyMatrixDef_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : aux_sym_3628 p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : aux_sym_87 fun _ : σ ⊕ ν => m + 1) (I : aux_sym_87 fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, AuxNs1362 p K (m + 1) w c (x l) ∧ ∀ a, AuxNs1362 p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (wittMvpolyMatrixDef_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, aux_sym_8248 p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, aux_sym_8248 p I a + U ∧ U ≤ ∑ a ∈ A, aux_sym_8248 p I a),
        wittMvpolyMatrixDef_9 p m ρ x v A U * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def auxDef_1226 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyPrimeDef_18
def AuxNs4584 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyMatrixDef_7
def auxDef_3727 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMvpolyMatrixDef_2
def auxDef_3372 : Prop :=
  aux_sym_280.wittPrimeDef_11 → wittMvpolyPrimeDef_18 → wittMvpolyMatrixDef_7 → wittMvpolyMatrixDef_2 →
    wittMvpolyMatrixDef_10

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittFinsetSumDef_2 {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def wittOptionDef_3 (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    aux_sym_3628 p ι (AuxStruct4 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    wittFinsetSumDef_2 p ((δ : WittVector p _) * WittVector.map C u₁ *
      aux_sym_3790 p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + aux_sym_3790 p (fun _ : Option ι => m + 1) S (some l))

def wittOptionDef_2 {K : Type} [Field K] [Algebra K S] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : AuxStruct4 S fun _ : Option ι => m + 1 :=
  ev K _ (wittOptionDef_3 p m x u₁ e δ n) Q

def wittMatrixCardDef {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x u' t : aux_sym_3628 p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ submoduleDef_45 p _ K 1 k ∧
    wittCoeffOptionDef_2 p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ wittDef_17 p m K w c u ∧
    (∀ l, wittDef_17 p m K w c (x l)) ∧ ∀ i, AuxNs1362 p K (m + 1) w c (y i)
end Defs

def wittMatrixPrimeDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (aux_sym_87 fun _ : Option ι => m + 1) → (aux_sym_87 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (aux_sym_6637 p m x v Q).coeff I =
      ∑ J ∈ (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ submoduleDef_114 p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      submoduleDef_114 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)

def wittMatrixSubmoduleDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → AuxNs1402 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (wittOptionDef_2 p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def wittMatrixSubmoduleDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ)
      (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (wittOptionDef_2 p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * submoduleDef_114 p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def auxDef_2355 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 →
    wittMatrixPrimeDef_8
def auxDef_12823 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMatrixSubmoduleDef_3
def auxDef_8696 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMatrixSubmoduleDef_5

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittMatrixOptionDef [DecidableEq ι] (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0

def aux_sym_2457 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    aux_sym_3628 p (Option ι) (AuxStruct4 S fun _ : Option ι => m + 1) :=
  let Y := aux_sym_3790 p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittFinsetSumDef_2 p
      h (-e l) n - 1
end Defs

def wittPrimeCoeffDef_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x : aux_sym_3628 p ι S)
      (u₁ : WittVector p S)
  (I : aux_sym_87 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (aux_sym_6637 p m x (wittMatrixOptionDef p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (wittOptionDef_2 p m Q x u₁ e δ n).support,
      (wittOptionDef_2 p m Q x u₁ e δ n).coeff J *
          (ev K _ (aux_sym_2457 p m u₁ e δ n) (monomial J 1)).coeff I

def wittPrimeCoeffDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    submoduleDef_114 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def wittPrimeCoeffDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : aux_sym_87 fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (aux_sym_2457 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ submoduleDef_114 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def auxDef_13250 : Prop := AuxNs312 → wittPrimeCoeffDef_19
def auxDef_5855 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittPrimeCoeffDef_8
def auxDef_352 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittPrimeCoeffDef_8 → wittPrimeCoeffDef_5
def auxDef_9833 : Prop :=
  aux_sym_280.wittPrimeDef_11 → AuxNs6284 → wittPrimeCoeffDef_19 → wittPrimeCoeffDef_5 → wittMatrixPrimeDef_8

end aux_sym_5167.AuxNs1036

end
