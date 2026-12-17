import Proofs.WittVector.WittMvpolyMatrix22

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
