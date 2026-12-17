import Proofs.Measure.MeasurableMeasureIntegral16

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open AuxNs5946
def aux_sym_5642 {g : ℕ} (q : (Fin g → ℂ) → ℝ) : Prop := ∃ (B : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (l : (Fin g → ℂ) →ᵃ[ℝ] ℝ), ∀ z, q z = B z z + l z
def aux_sym_3547 {g : ℕ} (q : (Fin g → ℂ) → ℝ) (v : Fin g → ℂ) : ℝ := q v + q (-v) + q (Complex.I • v) + q (-(Complex.I • v)) - 4 * q 0
section hom
variable {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B)
def aux_sym_5846 : Submodule ℤ (Fin H.g → ℂ) := .span ℤ (Set.range H.basis)
def complexSumDef_2 (q : (Fin H.g → ℂ) → ℝ) (κ : (Fin H.g → ℂ) → Fin H.t → ℝ) : Prop := aux_sym_5642 q ∧ (∀ j, aux_sym_5642 (κ · j)) ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧
  (∀ z u, IsGreatest {x | ∃ i, H.ϑ i z ≠ 0 ∧ x = ∑ j, H.χ i j * ((u j).re - κ z j)} (aux_sym_8744 θ.F D (H.Φ (z, u)) - q z)) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ aux_sym_3547 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧ (∀ v, aux_sym_3547 q (H.φ v) = D * aux_sym_3547 q v) ∧
  (∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < aux_sym_3547 (fun z => q z - ∑ j, H.χ i j * κ z j) v) ∧
  ∀ z (w : Fin H.t → ℝ), w ≠ 0 → ∀ i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j ∧ ∃ i'', H.ϑ i'' z ≠ 0 ∧ ∑ j, H.χ i'' j * w j < ∑ j, H.χ i' j * w j
def aux_sym_1303 (z : Fin H.g → ℂ) : Fin (M + 1) → ℂ := fun i => if H.χ i = 0 then H.ϑ i z else 0
def aux_sym_3635 (o : Fin H.g → ℂ) : Set (Fin 3 → Fin (M + 1) → ℂ) := {x | ∃ (z z' : _) (c : Fin 3 → ℂ), x = ![c 0 • aux_sym_1303 H z, c 1 • aux_sym_1303 H z', c 2 • aux_sym_1303 H (z - z' + o)]}
def Std : Prop := (∀ i j, 0 ≤ H.χ i j) ∧ (∀ z, aux_sym_1303 H z ≠ 0 ∧ (∀ z' (c : ℂ), aux_sym_1303 H z' = c • aux_sym_1303 H z → z' - z ∈ aux_sym_5846 H) ∧ ∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ H.ϑ i z ≠ 0) ∧
  (∀ q κ, complexSumDef_2 H q κ → ∀ z, κ (Complex.I • z) = κ z) ∧ (∀ z v, v ≠ 0 → LinearIndependent ℂ ![aux_sym_1303 H z, fderiv ℂ (aux_sym_1303 H) z v]) 
def aux_sym_6157 : Prop := ∀ τ : AuxNs120, ∃ (θ' : AuxNs1847 ℂ M D) (H' : AuxNs70 θ' ((τ ∘ ·) '' B)), θ'.F = aux_sym_8248 τ θ.F ∧ Std H' ∧ ∀ i, H'.χ i = 0 ↔ H.χ i = 0
def aux_sym_1100 (T : Set (Fin (M + 1) → ℂ)) : Set (Fin (M + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ P, (∀ y ∈ T, ∀ c : ℂ, eval (c • y) P = 0) → eval x P = 0}
end hom
def auxDef_4582 (P : ∀ {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)}, AuxNs70 θ B → Prop) : Prop :=
  ∀ M D (θ : AuxNs1847 ℂ M D) B (H : AuxNs70 θ B), 2 ≤ D → P H
def aux_sym_4578 {g : ℕ} (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (β : Fin (2 * g) → (Fin g → ℂ) →ᵃ[ℂ] ℂ) : Set ((Fin g → ℂ) → ℂ) :=
  {η | Differentiable ℂ η ∧ ∀ l z, η (z + b l) = Complex.exp (β l z) * η z}
def complexExpDef_26 : Prop := ∀ g b β, ∀ η ∈ aux_sym_4578 (g := g) b β, η ≠ 0 → ∃ q, aux_sym_5642 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ aux_sym_3547 q v) ∧
  ∀ v, aux_sym_3547 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), ∀ η' ∈ aux_sym_4578 b β, ∀ z (s : ℂ), η' (z + s • v) = Complex.exp (s * a z + c * s ^ 2) * η' z
def auxDef_6686 : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)), ∃ c : ℝ, ∀ β, ∀ η ∈ aux_sym_4578 b β, ∀ (q : (Fin g → ℂ) → ℝ) (K : ℝ) (m : ℕ), Continuous q →
  (∀ l z, q (z + b l) = q z + (β l z).re) → (∀ z, |q z| ≤ K * (1 + ‖z‖ ^ 2)) → c * K < m → η =O[𝓝 0] (‖·‖ ^ m) → η = 0
def auxDef_607 : Prop := auxDef_4582 fun H => ∃ q κ, complexSumDef_2 H q κ
def aux_sym_8642 : Prop := auxDef_4582 fun H => ∀ p₀ (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), AuxNs4790 (aux_sym_1100 ((H.Φ <| p₀ + ·) '' L)) ∧ Module.finrank ℂ L + 1 ≤ dim (aux_sym_1100 ((H.Φ <| p₀ + ·) '' L))
def auxDef_5738 : Prop := auxDef_4582 fun {_ _ θ _} H => ∃ α : (Fin H.g → ℂ) → Fin H.t → ℂ, (∀ j, aux_sym_5642 (fun z => (α z j).re) ∧ aux_sym_5642 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ aux_sym_5846 H, ∃ a : (Fin H.g → ℂ) →ₗ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (Complex.exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ aux_sym_5846 H, ∀ j, IsOfFinOrder (Complex.exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ z u, H.Φ (z, u) ∈ θ.aux_decl_996 ↔ (∃ n : ℕ, 0 < n ∧ n • z ∈ aux_sym_5846 H) ∧ ∀ j, IsOfFinOrder (Complex.exp (u j - α z j))
def auxDef_4220 : Prop := ∀ g (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (L : Submodule ℝ (Fin g → ℂ)), let Λ := Submodule.span ℤ (Set.range b)
  L ≤ .span ℝ ((L : Set _) ∩ Λ) ∨ ∃ L', L < L' ∧ (L' : Set (Fin g → ℂ)) ⊆ closure {x | ∃ v ∈ L, x - v ∈ Λ}
def aux_sym_9258 : Prop := auxDef_4582 fun {_ _ θ _} H => ∀ S, H.AuxNs219 S → auxDef_7163 θ.aux_decl_996 S
def finrankSubmoduleComplexDef_2 : Prop := ∀ (A : aux_sym_6599) (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a b : κ → aux_sym_360 ι),
  (∀ k, aeval y (a k) ≠ 0 ∧ aeval y (b k) ≠ 0) → (∀ ε > 0, ∃ᶠ x in gen (aux_sym_10583.aux_sym_407 ℂ y), ∀ k, A.h ![eval x (a k), eval x (b k)] < ε) →
    ∃ Λ : Submodule ℤ (κ → ℤ), aux_sym_10583.aux_sym_79 ℂ (Set.range fun k => aeval y (a k) / aeval y (b k)) + Module.finrank ℤ Λ = Fintype.card κ ∧
      ∀ n ∈ Λ, IsOfFinOrder (∏ k, (aeval y (a k) / aeval y (b k)) ^ n k)
def auxDef_11976 : Prop := ∀ g n m (b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)) (ϑ : Fin n → (Fin g → ℂ) → Fin m → ℂ), (∀ i, Differentiable ℂ (ϑ i) ∧ (∀ z, ϑ i z ≠ 0) ∧
  ∀ l, ∃ β : (Fin g → ℂ) →ᵃ[ℂ] ℂ, ∀ z, ϑ i (z + b l) = Complex.exp (β z) • ϑ i z) → let E := {x : Fin n × Fin m → ℂ | ∃ (z : _) (c : Fin n → ℂ), ∀ i j, x (i, j) = c i * ϑ i z j}
  dim E ≤ g + n ∧ (dim E = g + n → aux_sym_223 Set.univ E)
def complexDef_643 : Prop := auxDef_4582 fun {M D θ B} H => Std H → ∀ (τ : AuxNs120) (θ' : AuxNs1847 ℂ M D) (H' : AuxNs70 θ' ((τ ∘ ·) '' B)), θ'.F = aux_sym_8248 τ θ.F → Std H' → (∀ i, H'.χ i = 0 ↔ H.χ i = 0) →
  ∃ o, aux_sym_3635 H' o = (fun x i => τ ∘ x i) '' aux_sym_3635 H 0
def auxDef_2037 : Prop := auxDef_4582 fun {_ _ _ B} H => Std H → ∀ x ∈ B, (∃ i, H.χ i = 0 ∧ x i ≠ 0) → (∀ j, ∃ i, H.χ i = Pi.single j 1 ∧ x i ≠ 0) → ∃ p, ∃ c : ℂ, x = c • H.Φ p
def idealComplexDef_9 : Prop := ∀ (A : aux_sym_6599) (κ κ' : Type) [Fintype κ] [Fintype κ'] (J : Ideal (aux_sym_360 (κ ⊕ κ'))) (J' : Ideal (aux_sym_360 κ)),
  (∀ x y (c c' : ℂ), Sum.elim x y ∈ aux_sym_1908 J → Sum.elim (c • x) (c' • y) ∈ aux_sym_1908 J) → (∀ x ∉ aux_sym_1908 J', ∀ k, {y | Sum.elim x y ∈ aux_sym_1908 J ∧ y k = 1}.Finite) →
    ∃ c : ℝ, ∀ x ∉ aux_sym_1908 J', ∀ y, x ≠ 0 → y ≠ 0 → Sum.elim x y ∈ aux_sym_1908 J → A.h y ≤ c * A.h x + c
def AuxNs383 : Prop := auxDef_4582 fun {_ _ θ _} H => Std H → aux_sym_6157 H → ∀ A V, AuxNs4790 V → V ⊆ aux_sym_1100 (Set.range (aux_sym_1303 H)) → complexDef_386 A θ V → ∃ (z₀ : _) (n : ℕ) (L : Submodule ℂ _), 0 < n ∧ n • z₀ ∈ aux_sym_5846 H ∧
  L.restrictScalars ℝ ≤ .span ℝ ((L : Set _) ∩ aux_sym_5846 H) ∧ V = {x | ∃ v ∈ L, ∃ c : ℂ, c ≠ 0 ∧ x = c • aux_sym_1303 H (z₀ + v)}
def complexDef_177 : Prop := auxDef_4582 fun {M _ θ _} H => Std H → aux_sym_6157 H → ∀ (A : aux_sym_6599) (Ω : Type) [Field Ω] [Algebra ℂ Ω] (a : Fin (M + 1) → Ω) (c : Ω), a ≠ 0 → c ≠ 0 →
  (∀ P, (∀ x ∈ aux_sym_1100 (Set.range (aux_sym_1303 H)), eval x P = 0) → aeval a P = 0) → aux_sym_9507 (aux_sym_10583.aux_sym_138 a) {c} →
  (∀ ε > 0, ∃ᶠ x in gen (aux_sym_10583.aux_sym_407 ℂ fun o : Option (Fin (M + 1)) => o.elim c a), aux_sym_260 A (aux_decl_458 θ) (x ∘ some) < ε ∧ A.h ![1, x none] < ε) → IsOfFinOrder c
def aux_sym_10006 : Prop := auxDef_4582 fun {_ _ θ B} H => Std H → aux_sym_6157 H → ∀ A S, AuxNs4790 S → S ⊆ B → (∃ p, H.Φ p ∈ S) → complexDef_386 A θ S → H.AuxNs219 S ∧
  ∃ (p₀ : _) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))), dim S = Module.finrank ℂ L + 1 ∧ ∀ p, H.Φ p ∈ S ↔ ∃ v ∈ L, ∃ l ∈ aux_sym_5846 H,
    ∃ a : (Fin H.g → ℂ) →ᵃ[ℂ] Fin H.t → ℂ, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)) ∧ p = p₀ + v + (l, a (p₀ + v).1)

end aux_sym_10601.A
