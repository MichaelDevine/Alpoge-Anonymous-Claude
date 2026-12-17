import Proofs.WittVector.WittMvpolyMatrix22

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

def wittMatrixPrimeDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (aux_sym_87 fun _ : Option ι => m + 1) → (aux_sym_87 fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (aux_sym_6637 p m x v Q).coeff I =
      ∑ J ∈ (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      submoduleDef_114 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def wittMatrixSubmoduleDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → AuxNs1402 p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def wittMatrixSubmoduleDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x u' t : aux_sym_3628 p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  wittMatrixCardDef p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (wittOptionDef_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * submoduleDef_114 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * submoduleDef_114 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def auxDef_2355 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → AuxNs6284 → wittMatrixPrimeDef_8
def auxDef_12823 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMatrixSubmoduleDef_3
def auxDef_8696 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittMatrixSubmoduleDef_5

end aux_sym_5167.AuxNs1036
