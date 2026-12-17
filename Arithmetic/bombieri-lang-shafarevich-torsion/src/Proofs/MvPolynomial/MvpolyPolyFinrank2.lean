import Proofs.Measure.MeasureMvpolyFinrank3
import Proofs.Measure.MeasurableMeasureIntegralDefs3
import Proofs.MvPolynomial.MvpolyPolyFinrank5

set_option autoImplicit false
noncomputable section
namespace aux_sym_10601.V
open MvPolynomial Filter Topology Classical AuxNs5946 aux_sym_10601.A
open Function (Bijective)
open Complex (exp)
open Module (finrank)

def aux_sym_4436 : Prop := ∀ g (q : (Fin g → ℂ) → ℝ), aux_sym_5642 q → (∀ q' (c c' : ℝ), aux_sym_5642 q' → aux_sym_5642 fun z => q z + c * q' z + c') ∧ Continuous q ∧
  (∀ φ : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, aux_sym_5642 (q ∘ φ)) ∧ (∀ (s : ℝ) v, aux_sym_3547 q (s • v) = s ^ 2 * aux_sym_3547 q v) ∧ (∀ b : AuxStruct50 g, (∀ l z, q (z + b l) = q z) → ∀ z, q z = q 0) ∧
  ∀ z v, ∃ a c : ℝ, ∀ s : ℝ, q (z + s • v) = q z + s * a + s ^ 2 * c
def complexExpDef_23 : Prop := ∀ g b β, ∀ η ∈ aux_sym_4578 (g := g) b β, η ≠ 0 → ∃ q, aux_sym_5642 q ∧ (∀ l z, q (z + b l) = q z + (β l z).re) ∧ (∀ v, 0 ≤ aux_sym_3547 q v) ∧
  ∀ v, aux_sym_3547 q v = 0 → ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] ℂ) (c : ℂ), (∀ η' ∈ aux_sym_4578 b β, ∀ z (s : ℂ), η' (z + s • v) = exp (s * a z + c * s ^ 2) * η' z) ∧
    ∀ z (s : ℂ), (s * a z + c * s ^ 2).re = q (z + s • v) - q z
theorem aux_lem_9507 (h : complexExpDef_23) : complexExpDef_26 := fun g b β η m n => (h g b β η m n).imp fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, fun v e => (d v e).imp fun _ => .imp fun _ => And.left⟩
def normLogDef_4 : Prop := ∀ g b β, ∀ η ∈ aux_sym_4578 (g := g) b β, (∀ z, η z ≠ 0) → aux_sym_5642 (fun z => Real.log ‖η z‖) ∧ ∀ v, aux_sym_3547 (fun z => Real.log ‖η z‖) v = 0
def auxDef_692 : Prop := auxDef_9058 fun E _ _ _ => ∀ (ι : Type) [Fintype ι] (h : E → ι → ℂ) (Q : Polynomial (aux_sym_360 ι)) (W : ℕ → E → ℂ), Differentiable ℂ h → (∀ i, Differentiable ℂ (W i)) →
  (∃ x, Q.map (eval (h x)) ≠ 0) → (∀ i x, Q.eval₂ (eval (h x)) (W i x) = 0) → ∃ i i', i < i' ∧ W i = W i'
def aux_sym_7292 {t : ℕ} (n : ℕ) (s : Fin t → ℂ) : Prop := ∀ j, exp (n * s j) = 1

section hom
variable {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B)
abbrev V := Fin H.g → ℂ
abbrev U := Fin H.t → ℂ
def aux_sym_1315 (l : V H) (a : V H → U H) : Prop := ∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z) = c • H.Φ (z, u)
def AuxNs30 (l : V H) (a : V H → U H) (b : V H → ℂ) : Prop := ∀ z u, H.Φ (z + l, u + a z) = exp (b z) • H.Φ (z, u)
def AuxNs199 (p : V H × U H) : Prop := ∀ᶠ p' in 𝓝 p, (∃ c : ℂ, H.Φ p' = c • H.Φ p) → p' = p
def aux_sym_1633 (p : V H × U H) : V H × U H := (H.φ p.1, (D : ℂ) • p.2)
def AuxNs5395 (p : V H × (Option (Fin H.t) → ℂ)) : Fin (M + 1) → ℂ := exp (p.2 none) • H.Φ (p.1, p.2 ∘ some)
def aux_sym_4076 (i : Fin (M + 1)) (o : Option (Fin H.t)) : ℤ := o.elim 1 (H.χ i)
def aux_sym_9152 (z : V H) : Prop := ∃ n : ℕ, 0 < n ∧ n • z ∈ aux_sym_5846 H
variable (q : V H → ℝ) (κ : V H → Fin H.t → ℝ)
def aux_sym_2212 (i : Fin (M + 1)) (z : V H) : ℝ := q z - ∑ j, H.χ i j * κ z j
def aux_sym_5737 : Prop := aux_sym_5642 q ∧ (∀ j, aux_sym_5642 (κ · j)) ∧ (∀ l ∈ aux_sym_5846 H, ∀ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), AuxNs30 H l a b → ∀ z, q (z + l) = q z + (b z).re ∧ ∀ j, κ (z + l) j = κ z j + (a z j).re) ∧
  (∀ i, H.ϑ i ≠ 0 → ∀ v, 0 ≤ aux_sym_3547 (aux_sym_2212 H q κ i) v) ∧ ∀ v ≠ 0, ∃ i, H.ϑ i ≠ 0 ∧ 0 < aux_sym_3547 (aux_sym_2212 H q κ i) v
def aux_sym_4170 : Prop := aux_sym_5737 H q κ ∧ (∀ z, κ (H.φ z) = (D : ℝ) • κ z) ∧ (∀ v, aux_sym_3547 q (H.φ v) = D * aux_sym_3547 q v) ∧
  ∀ z u, ∃ c : ℂ, θ.aux_sym_387 (H.Φ (z, u)) = c • H.Φ (aux_sym_1633 H (z, u)) ∧ ‖c‖ = Real.exp (D * q z - q (H.φ z))
variable (S : Set (Fin (M + 1) → ℂ)) (p₀ : V H × U H) (L : Submodule ℂ (V H × U H))
def AuxNs104 : Prop := H.Φ p₀ ∈ θ.aux_decl_996 ∧ AuxNs4790 S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧ auxDef_7163 {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = finrank ℂ L + 1
def aux_sym_7438 (L' : Submodule ℂ (V H)) (σ : V H →ₗ[ℂ] U H) {r : ℕ} (N : ℕ) (n m : Fin r → Fin H.t → ℤ) : Prop := 0 < N ∧ (∀ k k', ∑ j, n k j * m k' j = if k = k' then (N : ℤ) else 0) ∧
  (∀ z u, (z, u) ∈ L ↔ z ∈ L' ∧ ∀ k, ∑ j, n k j * (u - σ z) j = 0) ∧ finrank ℂ L + r = finrank ℂ L' + H.t
end hom

def auxDef_10673 : Prop := ∀ M (T : Set (Fin (M + 1) → ℂ)), aux_sym_1100 T = aux_sym_5085 {x | ∃ y ∈ T, ∃ c : ℂ, x = exp c • y} \ {0} ∧ ∀ S, AuxNs4790 S → T ⊆ S → aux_sym_1100 T ⊆ S
def auxDef_10560 : Prop := auxDef_4582 fun {_ _ θ B} H => aux_sym_9788 H.basis (aux_sym_4076 H) (AuxNs5395 H) ∧ Set.range (AuxNs5395 H) = {x | ∃ p, ∃ c : ℂ, c ≠ 0 ∧ x = c • H.Φ p} ∧ aux_sym_5085 (Set.range (AuxNs5395 H)) = insert 0 B ∧
  dim (Set.range (AuxNs5395 H)) = H.g + H.t + 1 ∧ Differentiable ℂ H.Φ ∧ (∀ p, H.Φ p ≠ 0) ∧ (∀ l ∈ aux_sym_5846 H, H.φ l ∈ aux_sym_5846 H ∧ ∃ (a : V H →ᵃ[ℂ] U H) (b : V H →ᵃ[ℂ] ℂ), AuxNs30 H l a b) ∧
  (∀ s, aux_sym_7292 1 s → AuxNs30 H 0 (fun _ => s) 0) ∧ (∀ k p, ∃ c : ℂ, c ≠ 0 ∧ θ.aux_sym_387^[k] (H.Φ p) = c • H.Φ ((aux_sym_1633 H)^[k] p)) ∧ ∀ x ∈ θ.aux_decl_996, ∀ c : ℂ, c • x ∈ θ.aux_decl_996
def complexDerivDef_9 : Prop := auxDef_4582 fun H => (∃ p₀, (∀ᶠ p in 𝓝 p₀, AuxNs199 H p) ∧ ∀ v (c : ℂ), fderiv ℂ H.Φ p₀ v = c • H.Φ p₀ → v = 0) ∧
  (∀ (w : U H) (c : ℂ), (∀ i, H.ϑ i ≠ 0 → ∑ j, H.χ i j * w j = c) → w = 0) ∧ Bijective H.φ ∧ Dense {z | ∀ i, H.ϑ i ≠ 0 → H.ϑ i z ≠ 0}
def auxDef_4166 : Prop := auxDef_4442 → auxDef_13838 → algHomComplexEventuallyDef_3 → auxDef_10560 → complexDerivDef_9
def auxDef_14198 : Prop := auxDef_4582 fun {_ D _ _} H => ∃ N > 0, ∀ l ∈ aux_sym_5846 H, ∀ a : V H →ᵃ[ℂ] U H, aux_sym_1315 H l a → (∃ b : V H →ᵃ[ℂ] ℂ, AuxNs30 H l a b) ∧
  (∀ a' : V H →ᵃ[ℂ] U H, aux_sym_1315 H l a' → ∃ s, aux_sym_7292 N s ∧ ∀ z, a' z = a z + s) ∧ ∃ a' : V H →ᵃ[ℂ] U H, aux_sym_1315 H (H.φ l) a' ∧ ∀ z, a' (H.φ z) = (D : ℂ) • a z
def auxDef_10089 : Prop := auxDef_10560 → complexDerivDef_9 → auxDef_14198
def auxDef_4113 : Prop := auxDef_4582 fun H => ∃ q κ, aux_sym_5737 H q κ
def auxDef_8065 : Prop := aux_sym_4436 → complexExpDef_23 → auxDef_10560 → complexDerivDef_9 → auxDef_4113
def aux_sym_3883 : Prop := auxDef_4582 fun {_ _ θ _} H => ∃ c : V H → ℂ, Differentiable ℂ c ∧ ∀ z, c z ≠ 0 ∧ ∀ u, θ.aux_sym_387 (H.Φ (z, u)) = c z • H.Φ (aux_sym_1633 H (z, u))
def auxDef_4619 : Prop := auxDef_10560 → complexDerivDef_9 → aux_sym_3883
def auxDef_13716 : Prop := auxDef_4582 fun H => ∃ q κ, aux_sym_4170 H q κ
def auxDef_9486 : Prop := aux_sym_4436 → normLogDef_4 → auxDef_10560 → auxDef_14198 → auxDef_4113 → aux_sym_3883 → auxDef_13716
def complexDef_452 : Prop := auxDef_4582 fun {_ D _ _} H => (∀ X : Set (V H), X.Nonempty → (∀ z ∈ X, ∀ l ∈ aux_sym_5846 H, z + l ∈ X) → (∀ z, H.φ z ∈ X → z ∈ X) → Dense X) ∧
  (∀ m > 0, ∀ z, H.φ^[m] z = z → z = 0) ∧ ∀ z, H.φ z = (D : ℂ) • z → z = 0
def auxDef_9031 : Prop := aux_sym_4436 → complexDerivDef_9 → auxDef_13716 → complexDef_452
def aux_sym_7303 : Prop := auxDef_4582 fun H => (∀ z (w : Fin H.t → ℝ) i, H.ϑ i ≠ 0 → ∃ i', H.ϑ i' z ≠ 0 ∧ ∑ j, H.χ i j * w j ≤ ∑ j, H.χ i' j * w j) ∧ ∀ p, aux_sym_5701 (aux_sym_4076 H) (AuxNs5395 H) (H.Φ p)
def auxDef_12887 : Prop := auxDef_11946 → auxDef_10560 → complexDerivDef_9 → aux_sym_3883 → complexDef_452 → aux_sym_7303
def auxDef_8523 : Prop := auxDef_11946 → aux_sym_4436 → auxDef_10560 → complexDerivDef_9 → auxDef_13716 → aux_sym_7303 → auxDef_607
def auxDef_11107 : Prop := auxDef_4582 fun H => ∀ p, AuxNs199 H p
def auxDef_10523 : Prop := algHomComplexEventuallyDef_3 → auxDef_10560 → complexDerivDef_9 → complexDef_452 → auxDef_11107
def auxDef_8240 : Prop := auxDef_10673 → auxDef_10271 → auxDef_3104 → auxDef_10196 → idealComplexDerivDef → auxDef_10560 → auxDef_11107 → aux_sym_8642
def auxDef_9064 : Prop := auxDef_4582 fun H => ∀ p₀, ∃ F : Set (V H × U H), F.Finite ∧ ∀ z u (c : ℂ), H.Φ (z, u) = c • H.Φ p₀ →
  ∃ l ∈ aux_sym_5846 H, ∃ a : V H →ᵃ[ℂ] U H, aux_sym_1315 H l a ∧ (z + l, u + a z) ∈ F
def auxDef_7045 : Prop := compactDef_4 → auxDef_10560 → aux_sym_7303 → auxDef_11107 → auxDef_9064
def linearMapComplexDef_28 : Prop := auxDef_4582 fun H => ∃ (β : V H →ₗ[ℝ] V H →ₗ[ℝ] U H) (ℓ : V H →ₗ[ℝ] U H) (A : V H →ₗ[ℝ] V H →ₗ[ℂ] U H), ∀ l ∈ aux_sym_5846 H,
  aux_sym_1315 H l (fun z => A l z + (β l l + ℓ l)) ∧ ∀ l' ∈ aux_sym_5846 H, aux_sym_1315 H 0 fun _ => β l l' + β l' l - A l l'
def auxDef_4340 : Prop := auxDef_10560 → linearMapComplexDef_28
def linearMapDef_16 : Prop := auxDef_4582 fun {_ D _ _} H => ∃ α : V H → U H, (∀ j, aux_sym_5642 (fun z => (α z j).re) ∧ aux_sym_5642 fun z => (α z j).im) ∧ α 0 = 0 ∧
  (∀ l ∈ aux_sym_5846 H, ∃ a : V H →ₗ[ℂ] U H, (∀ z u, ∃ c : ℂ, H.Φ (z + l, u + a z + α l) = c • H.Φ (z, u)) ∧
    (∀ j, IsOfFinOrder (exp ((α l - α (-l)) j))) ∧ ∀ l' ∈ aux_sym_5846 H, ∀ j, IsOfFinOrder (exp ((α (l + l') - α l - α l' - a l') j))) ∧
  ∀ n > 0, ∃ N > 0, ∀ z, n • z ∈ aux_sym_5846 H → aux_sym_7292 N (α (H.φ z) - (D : ℂ) • α z) ∧ ∀ l ∈ aux_sym_5846 H, ∀ a : V H →ᵃ[ℂ] U H, aux_sym_1315 H l a → aux_sym_7292 N (α (z + l) - α z - a z)
def auxDef_4066 : Prop := linearMapComplexDef_29 → auxDef_10560 → auxDef_14198 → complexDef_452 → linearMapComplexDef_28 → linearMapDef_16
def auxDef_7462 : Prop := linearMapComplexDef_29 → auxDef_10560 → complexDerivDef_9 → complexDef_452 → auxDef_9064 → linearMapDef_16 → auxDef_5738
def aux_sym_9327 : Prop := auxDef_4582 fun H => ∀ S p₀ L, AuxNs104 H S p₀ L → ∃ L' σ r N, ∃ n m : Fin r → _, aux_sym_7438 H L L' σ N n m
def auxDef_8428 : Prop := auxDef_10673 → auxDef_10271 → submoduleComplexSumDef → auxDef_7057 → auxDef_10560 → aux_sym_8642 → aux_sym_9327
def auxDef_3007 (P : ∀ {M D : ℕ} {θ : AuxNs1847 ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : AuxNs70 θ B), V H × U H → Submodule ℂ (V H × U H) → Submodule ℂ (V H) →
    (V H →ₗ[ℂ] U H) → ∀ {r : ℕ}, (Fin r → Fin H.t → ℤ) → Prop) : Prop :=
  auxDef_4582 fun H => ∀ S p₀ L L' σ r N (n m : Fin r → _), AuxNs104 H S p₀ L → aux_sym_7438 H L L' σ N n m → P H p₀ L L' σ n
def AuxNs4326 : Prop := auxDef_3007 fun H p₀ _ L' σ _ n => dim (aux_sym_1100 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 ∧
  ∀ k, aux_sym_1701 (fun x : L' × U H × ℂ => exp x.2.2 • H.Φ (p₀ + (x.1.1, x.2.1))) fun x => exp (∑ j, n k j * (x.2.1 - σ x.1) j)
def auxDef_12783 : Prop := auxDef_10673 → auxDef_10271 → idealComplexDerivDef → auxDef_10560 → aux_sym_8642 → AuxNs4326
def AuxNs6287 : Prop := auxDef_4582 fun H => ∀ p₀ (L' : Submodule ℂ (V H)), dim (aux_sym_1100 ((H.Φ <| p₀ + ·) '' {v | v.1 ∈ L'})) ≤ finrank ℂ L' + H.t + 1 →
  L'.restrictScalars ℝ ≤ .span ℝ ((L' : Set _) ∩ aux_sym_5846 H)
def auxDef_381 : Prop := auxDef_10673 → auxDef_10271 → auxDef_4442 → auxDef_4220 → auxDef_10560 → aux_sym_8642 → AuxNs6287
def AuxNs5688 : Prop := auxDef_3007 fun {_ _ θ _} H p₀ L L' _ _ _ => ∀ z ∈ L', aux_sym_9152 H z → ∃ u, (z, u) ∈ L ∧ ∀ s, ∀ N > 0, aux_sym_7292 N s → H.Φ (p₀ + (z, u + s)) ∈ θ.aux_decl_996
def auxDef_9609 : Prop := aux_sym_4436 → auxDef_692 → auxDef_10560 → auxDef_5738 → AuxNs4326 → AuxNs5688
def auxDef_11821 : Prop := auxDef_4442 → auxDef_10560 → aux_sym_9327 → AuxNs4326 → AuxNs6287 → AuxNs5688 → aux_sym_9258
def auxDef_11145 : Prop := auxDef_10271 → auxDef_12405 → auxDef_13838 → cardDef_56 → auxDef_11976
def auxDef_2230 : Prop := compactDef_4 → cardDef_56 → auxDef_10560 → auxDef_2037
def auxDef_4334 : Prop := aux_sym_3208 → algHomComplexEventuallyDef_3 → idealComplexEvalDef → auxDef_3277 → idealAlgHomComplexDef → idealComplexComapDef → aux_sym_9258 → complexDef_333

theorem all (aux_sym_9338 : aux_sym_3208) (dom : AuxNs3028) (aux_sym_3681 : auxDef_11946) (rat : auxDef_4220) (conn : Z.auxDef_13077) (dim : auxDef_10271) (aux_sym_10829 : auxDef_4442) (fact : auxDef_4442 → auxDef_3104) (aux_sym_7869 : auxDef_4442 → auxDef_10271 → auxDef_10196) (h_step_39508 : auxDef_4442 → auxDef_10271 → idealComplexDerivDef)
    (aux_sym_4369 : Z.aux_sym_3121) (aux_sym_10587 : Z.aux_sym_3121 → auxDef_13882) (aux_sym_4680 : auxDef_12405)
    (aux_sym_3228 : mvpolyDistNormDef_2) (thm : auxDef_11383) (h_step_910 : auxDef_4442 → complexDerivDef_26) (aux_sym_8427 : compactDef_4) (aux_sym_4807 : auxDef_2136) (aux_sym_640 : linearMapComplexDef_29) (h_step_50519 : submoduleComplexSumDef) (char : auxDef_7057) (h_step_29261 : algHomComplexEventuallyDef_3) (core : auxDef_11668) (aux_sym_2804 : AuxNs6120) (aux_sym_1573 : AuxNs4987)
    (h_step_52299 : auxDef_7804) (aux_sym_593 : aux_sym_3208 → idealComplexFrequentlyDef_3) (aux_sym_1099 : auxDef_6717) (aux_sym_7991 : aux_sym_3208 → auxDef_11668 → idealComplexEvalDef) (aux_sym_3151 : aux_sym_3208 → AuxNs3028 → auxDef_3277) (aux_sym_3997 : auxDef_11504) (aux_sym_8038 : auxDef_288) (aux_sym_8633 : aux_sym_4436) 
    (aux_sym_1492 : aux_sym_4436 → auxDef_4442 → complexExpDef_23) (triv : aux_sym_4436 → complexExpDef_23 → normLogDef_4) (root : auxDef_4442 → auxDef_692)
    (zc : auxDef_10673) (cone : auxDef_12405 → auxDef_10271 → auxDef_10560) (aux_sym_8220 : auxDef_4166) (grp : auxDef_10089) (aux_sym_4381 : auxDef_8065) (aux_sym_7755 : auxDef_4619) (aux_sym_8164 : auxDef_9486) (aux_sym_2579 : auxDef_9031) (hz : auxDef_12887) (h_step_9475 : auxDef_8523) (aux_sym_8326 : auxDef_10523) (rk : auxDef_8240)
    (aux_sym_9769 : auxDef_7045) (aux_sym_9029 : auxDef_4340) (aux_sym_2050 : auxDef_4066) (pre : auxDef_7462) (aux_sym_5097 : auxDef_8428) (aux_sym_10390 : auxDef_12783) (aux_sym_6121 : auxDef_381) (h_step_2745 : auxDef_9609) (aux_sym_1771 : auxDef_11821) (aux_sym_6753 : auxDef_11145)
    (h_step_43874 : auxDef_2230) (conv : auxDef_4334) : complexExpDef_26 ∧ auxDef_607 ∧ aux_sym_8642 ∧ auxDef_5738 ∧ aux_sym_9258 ∧ complexDef_333 ∧ auxDef_11976 ∧ auxDef_2037 ∧ complexEventuallyFilterDef_9 := by
  have fact := fact aux_sym_10829
  have h_step_39508 := h_step_39508 aux_sym_10829 dim
  have aux_sym_1492 := aux_sym_1492 aux_sym_8633 aux_sym_10829
  have cone := cone aux_sym_4680 dim
  have thm := thm dim aux_sym_10829 fact aux_sym_3228
  have aux_sym_4807 := aux_sym_4807 dim aux_sym_10829 h_step_39508 (aux_sym_10587 aux_sym_4369) thm (h_step_910 aux_sym_10829) aux_sym_8427 conn
  have aux_sym_8220 := aux_sym_8220 aux_sym_10829 thm h_step_29261 cone
  have grp := grp cone aux_sym_8220
  have aux_sym_7755 := aux_sym_7755 cone aux_sym_8220
  have aux_sym_8164 := aux_sym_8164 aux_sym_8633 (triv aux_sym_8633 aux_sym_1492) cone grp (aux_sym_4381 aux_sym_8633 aux_sym_1492 cone aux_sym_8220) aux_sym_7755
  have aux_sym_2579 := aux_sym_2579 aux_sym_8633 aux_sym_8220 aux_sym_8164
  have hz := hz aux_sym_3681 cone aux_sym_8220 aux_sym_7755 aux_sym_2579
  have aux_sym_8326 := aux_sym_8326 h_step_29261 cone aux_sym_8220 aux_sym_2579
  have rk := rk zc dim fact (aux_sym_7869 aux_sym_10829 dim) h_step_39508 cone aux_sym_8326
  have pre := pre aux_sym_640 cone aux_sym_8220 aux_sym_2579 (aux_sym_9769 aux_sym_8427 cone hz aux_sym_8326) (aux_sym_2050 aux_sym_640 cone grp aux_sym_2579 (aux_sym_9029 cone))
  have aux_sym_10390 := aux_sym_10390 zc dim h_step_39508 cone rk
  have aux_sym_1771 := aux_sym_1771 aux_sym_10829 cone (aux_sym_5097 zc dim h_step_50519 char cone rk) aux_sym_10390 (aux_sym_6121 zc dim aux_sym_10829 rat cone rk) (h_step_2745 aux_sym_8633 (root aux_sym_10829) cone pre aux_sym_10390)
  exact ⟨aux_lem_9507 aux_sym_1492, h_step_9475 aux_sym_3681 aux_sym_8633 cone aux_sym_8220 aux_sym_8164 hz, rk, pre, aux_sym_1771, 
    conv aux_sym_9338 h_step_29261 (aux_sym_7991 aux_sym_9338 core) (aux_sym_3151 aux_sym_9338 dom) (h_step_52299 aux_sym_9338 dom aux_sym_2804 aux_sym_1573) (aux_sym_1099 aux_sym_9338 dom core (aux_sym_593 aux_sym_9338)) aux_sym_1771, aux_sym_6753 dim aux_sym_4680 thm aux_sym_4807,
    h_step_43874 aux_sym_8427 aux_sym_4807 cone, aux_sym_8038 aux_sym_3997⟩
end aux_sym_10601.V
