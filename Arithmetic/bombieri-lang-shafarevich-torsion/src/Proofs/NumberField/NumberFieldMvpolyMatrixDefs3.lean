import Mathlib
set_option autoImplicit false

namespace AuxNs5267.Y
open MvPolynomial
noncomputable section
structure AuxNs462 (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  aux_sym_9818 : ∀ i, (G i).IsHomogeneous β
  aux_sym_2222 : ∀ j, (F j).IsHomogeneous δ
namespace AuxNs462
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : AuxNs462 K M δ β r)
def aux_sym_7508 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def aux_sym_47 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def AuxNs6466 (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.aux_sym_7508 x → eval x P = 0
structure aux_sym_7951 : Prop where
  aux_sym_4779 : ∀ P Q, f.AuxNs6466 (P * Q) → f.AuxNs6466 P ∨ f.AuxNs6466 Q
  lin : ∀ P, f.AuxNs6466 P → P.IsHomogeneous 1 → P = 0
  aux_sym_9307 : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.AuxNs6466 Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.AuxNs6466 (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.AuxNs6466 (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.aux_sym_7508 x → f.aux_sym_7508 (f.aux_sym_47 x) ∧ (f.aux_sym_47 x = 0 → x = 0)
def AuxNs39 (u : GL (Fin (M + 1)) K) (g : AuxNs462 K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.aux_sym_7508 ((u.1.map (algebraMap K _)).mulVec x) ↔ f.aux_sym_7508 x) ∧
    (f.aux_sym_7508 x → g.aux_sym_47 ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.aux_sym_47 x))
variable [NumberField K]
def aux_decl_273 (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.aux_sym_47^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end AuxNs462
def auxDef_11444 : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : AuxNs462 K M δ β r),
  f.aux_sym_7951 → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : AuxNs462 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.AuxNs39 u g ∧
    H.IsHomogeneous e ∧ ¬ f.AuxNs6466 (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.aux_sym_7508 x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.aux_decl_273 x

end
end AuxNs5267.Y
