import Proofs.MvPolynomial.MvpolySubgroupComplex7
import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.Scheme.SchemeNumberFieldMvpoly9
import Proofs.Matrix.MatrixComplexFilterDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_604
open aux_sym_9078 Matrix MvPolynomial AuxNs893
open aux_sym_3620 (aux_sym_6058 E AuxNs6792 AuxNs781)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def aux_sym_3452 : (j : ℕ) → (Fin j → aux_sym_3628 (g + r)) → aux_sym_3628 (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => aux_sym_2836 (aux_sym_3452 j (Fin.init p)) (p (Fin.last j))
def sd (T : aux_sym_3628 (g + r)) : ℕ := aux_sym_5355 (aux_decl_364 T) T
def AuxNs576 (M : ℕ) (S : Set (aux_sym_3628 (g + r))) : Prop := ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ aux_decl_215 g ⊥ ≤ 𝔥 ∧ S = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)
abbrev aux_sym_8288 (M : ℕ) (W : Set (aux_sym_3628 (g + r))) : Prop := F.auxDef_14139 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W
abbrev aux_sym_3558 (M : ℕ) (W : Set (aux_sym_3628 (g + r))) : ℕ := F.dim (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) W
abbrev aux_sym_3724 (M : ℕ) (W : Set (aux_sym_3628 (g + r))) : ℤ := F.aux_sym_3781 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (AuxNs576 M) W
abbrev aux_sym_4123 (M : ℕ) (V W : Set (aux_sym_3628 (g + r))) : Prop := F.auxDef_1201 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (AuxNs576 M) V W
abbrev aux_decl_322 (M : ℕ) (K : Subfield ℂ) (p : aux_sym_3628 (g + r)) : Set (aux_sym_3628 (g + r)) := F.aux_decl_367 (aux_sym_10858 g r) (co M) K p
structure aux_sym_8736 (g M : ℕ) : Prop where
  good : aux_sym_8606 g M (1 / N.aux_sym_27 g) (aux_sym_1465 g M)
  aux_sym_6591 : ∀ r (𝔥 : Lie (g + r)) T, aux_sym_7570 𝔥 T → aux_sym_8288 M (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) ∧ aux_sym_3558 M (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) = aux_sym_5355 𝔥 T ∧
    F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) F.aux_sym_4014) (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ aux_sym_10858 g r, aux_sym_8288 M (aux_decl_322 M K p) ∧ aux_sym_3558 M (aux_decl_322 M K p) = aux_sym_332 K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ aux_decl_322 M K p → aux_sym_3724 M W = sd p - aux_sym_3558 M W
def aux_sym_5425 (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, aux_sym_5787 𝔨 T → F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔨 T))
def aux_sym_3872 : Prop := auxDef_9242 → schemeFinrankDef_2 6 → mvpolyComplexFinsetDef_23 7 → ∀ g M, AuxNs34 7 g M → aux_sym_8736 g M ∧ aux_sym_5425 g M
def aux_sym_4553 : Prop := ∀ g r j M, (∃ π : Fin j → aux_sym_3063 (g * j) (r * j) M → aux_sym_3063 g r M, ∀ p : Fin j → aux_sym_3628 (g + r), (∀ i, p i ∈ aux_sym_10858 g r) →
    aux_sym_3452 j p ∈ aux_sym_10858 (g * j) (r * j) ∧ ∀ k, co M (aux_sym_3452 j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : aux_sym_3063 g r M → aux_sym_3063 g r M', ∀ T k, co M T k = co M' T (ι k)
def auxDef_9064 : Prop := ∀ g₁ r₁ g r, ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r, ∃ 𝔨, aux_sym_5787 𝔨 T ∧
  aux_sym_179 𝔨 T = {T' | aux_sym_7570 (aux_decl_364 (aux_sym_2836 s T)) (aux_sym_2836 s T')} ∧ sd (aux_sym_2836 s T) = sd s + aux_sym_5355 𝔨 T
def AuxStruct134 : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → aux_sym_3628 (g + r)), aux_sym_5787 𝔩 τ₀ → (∀ i, p i ∈ aux_sym_179 𝔩 τ₀) →
  sd (aux_sym_3452 j p) ≤ (g + r) ^ 2 + ∑ i, aux_sym_5355 (𝔩 ⊓ aux_decl_364 (p i)) (p i)
def subfieldComplexDef_7 : Prop := (∀ g r M M', aux_sym_8736 g M → aux_sym_8736 g M' → M ∣ M' → ∀ T ∈ aux_sym_10858 g r, subfieldComplexDef_11 F.aux_sym_4014 (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), aux_sym_8736 g₁ M → aux_sym_8736 g M → ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ T ∈ aux_sym_10858 g r,
    aux_sym_332 K (co M s) + aux_sym_332 (aux_sym_4696 K (co M s)) (co M T) ≤ aux_sym_332 K (co M (aux_sym_2836 s T))
def auxDef_9967 : Prop := ∀ g r j M M' (V : Set (aux_sym_3628 (g + r))) (K : Subfield ℂ) (c₀ : aux_sym_3063 g r M) (I : Fin (aux_sym_3558 M V) → aux_sym_3063 g r M) k
  (p : Fin j → aux_sym_3628 (g + r)), aux_sym_8736 g M → aux_sym_5425 g M → aux_sym_8736 g M' → (∀ i ≤ j, aux_sym_8736 (g * i) M') → M ∣ M' → aux_sym_8288 M V → Countable K →
  IsAlgClosed K → F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) K) V →
  (∀ 𝔩 τ, aux_sym_5787 𝔩 τ → V ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔩 τ) → k ≤ aux_sym_5355 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (aux_sym_3558 M V) => F.aux_sym_138 (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (aux_sym_3452 j p)

def aux_sym_8115 {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def aux_sym_7681 (g r M w Z : ℕ) : Set (aux_sym_3628 (g + r)) := {T ∈ aux_sym_10858 g r | ∀ c : Fin (w + 2) → aux_sym_3063 g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ aux_sym_8115 Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def auxDef_13222 (M ω : ℕ) (V : Set (aux_sym_3628 (g + r))) : Prop :=
  {W | aux_sym_4123 M V W}.Finite ∧ {W | aux_sym_4123 M V W}.ncard ≤ ω ∧ ∀ W, aux_sym_4123 M V W → AuxNs6861 (co M) (aux_sym_3558 M W) ω W
def aux_sym_9505 : Prop := auxDef_2178 → ∀ g M, AuxNs34 9 g M → aux_sym_8736 g M → ∀ r w R, aux_sym_9622 g r M R → w ≤ R →
  F.aux_sym_223 (aux_sym_10858 g r) (F.mvpolyComplexCoeffDef_14 (co M) F.aux_sym_4014) (aux_sym_7681 g r M w R) ∧ auxDef_13222 M (E (700 * ((g + r) ^ 2 + 3)) R) (aux_sym_7681 g r M w R)
def AuxNs5032 (g r M R : ℕ) : Prop := ∀ c₀ : aux_sym_3063 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (aux_sym_3063 g r M)) ℤ),
  (∀ f ∈ 𝓔, aux_sym_3096.aux_sym_4958 f R (2 ^ R) ∧ ∀ T ∈ aux_sym_10858 g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) (F.aux_sym_138 (co M) c₀ T)) f = 0) ∧
  ∀ x : aux_sym_3063 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) x) f = 0) → aux_sym_10349 (aux_sym_1465 g M) x →
    ∃ T ∈ aux_sym_10858 g r, co M T c₀ ≠ 0 ∧ F.aux_sym_138 (co M) c₀ T = x
def AuxNs4005 (M D : ℕ) (V : Set (aux_sym_3628 (g + r))) : Prop := ∃ Θ : MvPolynomial (aux_sym_3063 g r M) ℂ, AuxNs781 Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, aux_sym_8288 M W → W ⊆ V → aux_sym_3724 M W < aux_sym_3724 M V → ∀ T ∈ W, eval (co M T) Θ = 0
def aux_sym_255 (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def aux_sym_4376 : Prop := ∀ g r j M M' e R ω (V : Set (aux_sym_3628 (g + r))), aux_sym_8736 g M → aux_sym_5425 g M → aux_sym_8736 g M' → (∀ i ≤ j, aux_sym_8736 (g * i) M') → M ∣ M' →
  aux_sym_6058 R → aux_sym_255 (Fintype.card (aux_sym_3063 g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (aux_sym_3063 g r M) ≤ R →
  Fintype.card (aux_sym_3063 g r M') ≤ R → Fintype.card (aux_sym_3063 (g * j) (r * j) M') ≤ R → AuxNs5032 g r M' R → R ≤ ω → aux_sym_8288 M V →
  AuxNs6861 (co M) (aux_sym_3558 M V) e V → (∀ w ≤ E 1 R, F.aux_sym_223 (aux_sym_10858 (g * j) (r * j)) (F.mvpolyComplexCoeffDef_14 (co M') F.aux_sym_4014)
    (aux_sym_7681 (g * j) (r * j) M' w (E 3 R)) ∧ auxDef_13222 M' ω (aux_sym_7681 (g * j) (r * j) M' w (E 3 R))) → AuxNs4005 M (E 6 ω) V
def AuxNs6788 : Prop := ∀ g r M b (f : ℕ → ℕ), aux_sym_8736 g M → aux_sym_6058 b → Fintype.card (aux_sym_3063 g r M) ≤ b →
  AuxNs6861 (co M) (aux_sym_3558 M (aux_sym_10858 g r)) b (aux_sym_10858 g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (aux_sym_3628 (g + r))), aux_sym_8288 M V → AuxNs6861 (co M) (aux_sym_3558 M V) e V → AuxNs4005 M (f e) V) →
  ∀ δ V, AuxNs6792 (aux_sym_10858 g r) (co M) Set.univ δ V → auxDef_13222 M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def auxDef_3406 : Prop := ∀ g M, AuxNs34 9 g M → ∀ r δ V, AuxNs6792 (aux_sym_10858 g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ auxDef_13222 M ω V
def auxDef_8154 : Prop := (∀ g M, AuxNs34 7 g M → aux_sym_8736 g M ∧ aux_sym_5425 g M) → mvpolyComplexFinsetDef_9 → auxDef_13382 → auxDef_2178 → aux_sym_9505 → aux_sym_4376 → AuxNs6788 → auxDef_3406
def auxDef_9234 : Prop := complexDef_390 → auxDef_9242 → schemeFinrankDef_2 6 → auxDef_9830 6 → auxDef_3406 → mvpolySubgroupComplexDef_5 ∧ mvpolySubgroupComplexDef_17
end aux_sym_2832.aux_sym_604
