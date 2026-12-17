import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix
open Lie (aux_sym_1028 Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def auxDef_4276 (P : ∀ (F : Type) [Field F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤], Prop) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (𝔤 : Type) [LieRing 𝔤] [LieAlgebra F 𝔤] [FiniteDimensional F 𝔤], P F 𝔤
def auxDef_375 : Prop := auxDef_4276 fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ (V : Type) [AddCommGroup V] [Module F V]
  [LieRingModule 𝔤 V] [LieModule F 𝔤 V] [FiniteDimensional F V], ComplementedLattice (LieSubmodule F 𝔤 V)
def traceSubmoduleLinearMapDef_3 : Prop := auxDef_4276 fun F _ 𝔤 _ _ => ∀ m (ρ : 𝔤 →ₗ⁅F⁆ aux_sym_5046 m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
def complexDef_83 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤]
  (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (x : 𝔤), (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple → ∃ w : List 𝔤,
    (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map fun e => ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤),
      (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j).prod x ∈ H
def auxDef_12005 : Prop := auxDef_4276 fun F _ 𝔤 _ _ => LieAlgebra.IsKilling F 𝔤 → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ aux_sym_5046 m F), Function.Injective ρ →
  ∃ (s : Module.End F 𝔤) (q : ℚ), 0 < q ∧ LinearMap.det s = q ∧ ∀ x y, (ρ x * ρ y).trace = killingForm F 𝔤 (s x) y
section
variable {𝔲 : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] (𝔥 : LieSubalgebra ℂ 𝔲) (𝓜 : Set 𝔲)
def AuxNs4126 {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ aux_sym_5046 m ℂ) : Prop := ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0
structure AuxNs534 : Prop where
  mem : 𝓜 ⊆ 𝔥
  gen : LieSubmodule.lieSpan ℂ 𝔲 𝓜 = ⊤
  aux_sym_1303 : ∃ (m : ℕ) (ρ : 𝔲 →ₗ⁅ℂ⁆ aux_sym_5046 m ℂ), AuxNs4126 𝓜 ρ ∧ Function.Injective ρ
  alg : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ aux_sym_5046 m ℂ), AuxNs4126 𝓜 ρ → ∀ x, ρ x ∈ Algebra.adjoin ℂ (ρ '' 𝔥)
end
def auxDef_10044 : Prop := ∀ (𝔤 𝔲 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsKilling ℂ 𝔤] [LieRing 𝔲]
  [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲] (f : 𝔲 →ₗ⁅ℂ⁆ 𝔤) 𝔥 𝓜, AuxNs534 𝔥 𝓜 →
  (∀ μ ∈ 𝓜, LieAlgebra.ad ℂ 𝔤 (f μ) ^ 3 = LieAlgebra.ad ℂ 𝔤 (f μ)) → ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → ∀ x, ⁅f x, a⁆ = 0
def aux_sym_9732 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (c : ℕ) (A : Matrix ι ι F) : Prop :=
  Polynomial.aeval A (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def matrixSubmoduleSubgroupDef : Prop := ∀ (F ι : Type) [Field F] [CharZero F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]
  (𝔱 𝔥 𝔫 𝔲 : LieSubalgebra F (Matrix ι ι F)) (Γ : Subgroup (GL ι F)), LieAlgebra.IsKilling F 𝔲 → 𝔱 ≤ 𝔥 → 𝔥 ≤ 𝔫 → 𝔫 ≤ 𝔲 →
  𝔱.toSubmodule ≤ Submodule.span F {x ∈ 𝔱 | ∃ c, aux_sym_9732 c x} → (∀ x ∈ 𝔫, x ∈ 𝔱 ↔ ∀ t ∈ 𝔱, ⁅t, x⁆ = 0) →
  (∀ t ∈ 𝔱, (∀ x ∈ 𝔫, ⁅t, x⁆ = 0) → t = 0) →
  (∀ γ ∈ Γ, (∀ x ∈ 𝔥, γ.1 * x * γ⁻¹.1 ∈ 𝔥) ∧ ∀ x ∈ 𝔫, γ.1 * x * γ⁻¹.1 ∈ 𝔫) →
  (∀ W : Submodule F (ι → F), ((fun γ : GL ι F => W.map γ.1.mulVecLin) '' Γ).encard ≤ Fintype.card ι →
    ∀ x ∈ 𝔲, W.map x.mulVecLin ≤ W) → 𝔥 = 𝔫 ∧ LieAlgebra.IsKilling F 𝔫

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (O : ValuationSubring K)
abbrev aux_sym_10453 (n : ℕ) (K : Type) [Field K] := Submodule K (aux_sym_3583 n K)
def AuxStruct101 (a : aux_sym_3583 n K) : Prop := ∀ i, a i ∈ O
def matrixDef_318 {ι : Type} (A : Matrix ι ι K) : Prop := ∀ i j, A i j ∈ O
def AuxNs4985 (a : aux_sym_3583 n K) (V : aux_sym_10453 n K) : Prop := ∀ b ∈ V, aux_sym_1028 L K a b = 0
def AuxNs2617 (V : aux_sym_10453 n K) : Prop := Sub L V ∧ ∀ I ≤ V, (∀ a ∈ V, ∀ b ∈ I, aux_sym_1028 L K a b ∈ I) → (∀ a ∈ I, AuxNs4985 L a I) → I = ⊥
def AuxNs882 (β : K) (V : aux_sym_10453 n K) : Prop := ∀ x ∈ V, (∀ a ∈ V, AuxStruct101 O a → x ⬝ᵥ aux_sym_9261 L K *ᵥ a ∈ O) → AuxStruct101 O (β • x)
def AuxNs104 (β : K) (Z 𝔰 : aux_sym_10453 n K) (e : Fin n → aux_sym_5046 n K) : Prop := CompleteOrthogonalIdempotents e ∧ (∀ χ, matrixDef_318 O (β • e χ)) ∧
  ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, AuxNs4985 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ad L K s ∈ Submodule.span K (Set.range e)
structure SubmoduleStruct5 (c : ℕ) (Z 𝔢 U 𝔰 : aux_sym_10453 n K) : Prop where
  aux_sym_9323 : AuxNs2617 L 𝔢 ∧ AuxNs2617 L U ∧ AuxNs2617 L 𝔰 ∧ 𝔰 ≤ 𝔢 ⊔ U
  aux_sym_1126 : (∀ a ∈ Z, AuxNs4985 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, AuxNs4985 L a U
  int : Z ≤ Submodule.span K {z ∈ Z | aux_sym_9732 c (ad L K z)}
  fx : ∀ a, AuxNs4985 L a (Z ⊔ 𝔢 ⊔ 𝔰) → AuxNs4985 L a U
end
def auxDef_2221 (P : ∀ (K : Type) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (O : ValuationSubring K), P K O
def auxDef_1748 : Prop := ∀ n (L : MatrixSumStruct n), (aux_sym_8060 L).Nonempty → auxDef_2221 fun K _ O => (∀ q : ℚ, (q : K) ∈ O) → ∀ Z U 𝔰 : aux_sym_10453 n K,
  AuxNs2617 L 𝔰 → AuxNs882 L O 1 𝔰 → AuxNs2617 L U → 𝔰 ≤ U → (∀ a ∈ Z, AuxNs4985 L a (Z ⊔ U)) →
  Z ≤ Submodule.span K {z ∈ Z | AuxStruct101 O z ∧ ∃ c, aux_sym_9732 c (ad L K z)} → (∀ a, AuxNs4985 L a (Z ⊔ 𝔰) → AuxNs4985 L a U) → AuxNs882 L O 1 U
def aux_sym_672 : Prop := ∀ n (L : MatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (aux_sym_8060 L).Nonempty → ∃ c : ℕ,
  auxDef_2221 fun K _ O => ∀ β ∈ O, ∀ (Z 𝔢 U 𝔰 : aux_sym_10453 n K) e (ρ : aux_sym_3583 n K →ₗ[K] Matrix ι ι K) (Γ : Subgroup (GL (Fin n) K × GL ι K)),
  SubmoduleStruct5 L c₀ Z 𝔢 U 𝔰 → AuxNs104 L O β Z 𝔰 e → AuxNs882 L O β 𝔢 → Set.InjOn ρ U →
  (∀ x ∈ U, (∀ x' ∈ U, ρ (aux_sym_1028 L K x x') = ⁅ρ x, ρ x'⁆) ∧ (AuxStruct101 O x → matrixDef_318 O (β • ρ x)) ∧
    ((∀ a ∈ U, matrixDef_318 O (ρ a) → (ρ x * ρ a).trace ∈ O) → matrixDef_318 O (β • ρ x))) →
  (∀ γ ∈ Γ, matrixDef_318 O γ.1.1 ∧ matrixDef_318 O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1) →
  (∀ Γ' ≤ Γ, Γ'.relIndex Γ ≠ 0 → Γ'.relIndex Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ Γ, matrixDef_318 O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, matrixDef_318 O (ρ x) → β • ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))) →
  AuxNs882 L O ((c.factorial * β) ^ c) U

section
variable {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_5128 (g A : Matrix ι ι ℚ_[l]) : Prop := (∀ i j, ‖(g - 1) i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) ∧
  HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) A
def aux_sym_82 (A : Matrix ι ι ℂ) : ℕ := (spectrum ℂ A).ncard
end
def auxDef_13449 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℚ_[l] →+* ℂ),
  (∀ g : Matrix ι ι ℚ_[l], (∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) → ∃ A, aux_sym_5128 g A) ∧
  (∀ g A : Matrix ι ι ℚ_[l], aux_sym_5128 g A → Algebra.adjoin ℚ_[l] {g} = Algebra.adjoin ℚ_[l] {A} ∧ (∀ m : ℕ, aux_sym_5128 (g ^ m) (m • A)) ∧
    Filter.Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) Filter.atTop (nhds A)) ∧
  ∀ (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, aux_sym_82 (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, aux_sym_5128 g A ∧ B = A.map j}, aux_sym_82 A ≤ m

end aux_sym_6671.aux_sym_3199
