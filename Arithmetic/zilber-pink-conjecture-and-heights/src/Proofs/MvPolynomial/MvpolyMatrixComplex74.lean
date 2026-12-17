import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.Convex.ConvexMvpolyMatrix

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C
open aux_sym_9078 Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 aux_sym_6959 sym aux_sym_1184 aux_sym_7103)
open aux_sym_3620 (E aux_sym_8248 aux_sym_6058 aux_sym_6687 aux_sym_360 aux_sym_6304 aux_sym_5576 aux_sym_10302 Ext auxDef_11768 aux_sym_6666)
open aux_sym_3620.P (aux_sym_2711 AuxNs790 aux_sym_10448 aux_sym_3296 aux_sym_4578 aux_sym_8380 aux_sym_5487 aux_sym_260 aux_sym_4184 aux_sym_3759 aux_sym_3994 aux_sym_5128)
open aux_sym_2832 (aux_sym_10858 aux_sym_358 aux_sym_5578 aux_sym_3063)
open AuxNs6402 (aux_sym_6047 aux_sym_10453 listDef_44)
variable {g r : ℕ}

def matrixDef_209 (τ : aux_sym_3628 g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def aux_sym_6281 (i : Option (Fin g)) (u : aux_sym_2711 g) : ℂ := i.elim 1 u
abbrev aux_sym_5412 (g M : ℕ) := aux_sym_6119 g M × Option (Fin g) × Option (Fin g)
def aux_sym_1403 (M : ℕ) (a : aux_sym_5412 g M) (p : complexDef_360 g × aux_sym_2711 g) : ℂ :=
  aux_sym_3296 M a.1 (fun u => aux_sym_6281 a.2.1 u * aux_sym_6281 a.2.2 u * aux_sym_3994 p.2 u) p.1 / aux_sym_8380 M p.1
def aux_sym_10248 (M : ℕ) : aux_sym_3759 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → complexDef_360 g → ℂ :=
  Sum.elim (aux_sym_4184 M) (Sum.elim (fun p v => aux_sym_5487 M v p.1 p.2) fun p v => aux_sym_260 M v p.1 p.2)
def aux_sym_5860 (g M : ℕ) : Set (complexDef_360 g × aux_sym_2711 g) := {p | p.1 ∈ aux_sym_6687 g ∧ aux_sym_4578 M 0 0 (aux_sym_3994 p.2) p.1 ≠ 0}
def aux_sym_1158 (M : ℕ) {ν : Type} (φ : ν → complexDef_360 g × aux_sym_2711 g → ℂ) (b : ℕ) (f : complexDef_360 g × aux_sym_2711 g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ aux_sym_5860 g M, f p = MvPolynomial.eval (fun a => φ a p) P
def aux_sym_1112 (M : ℕ) : aux_sym_5412 g M ⊕ aux_sym_5412 g M → complexDef_360 g × aux_sym_2711 g → ℂ := Sum.elim (fun a p => aux_sym_1403 M a (p.1, 0)) (aux_sym_1403 M)
def aux_sym_4565 (τ : complexDef_360 g) (z : aux_sym_2711 g) (w : ℂ) : complexDef_360 (g + 1) := aux_sym_1184 (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def finsetListDef (I : Type) [Fintype I] : List (aux_sym_6047 I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def aux_sym_192 (o : Option (aux_sym_6959 r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def aux_sym_9191 (T : aux_sym_3628 (g + r)) : aux_sym_3628 r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def aux_sym_8115 (T : aux_sym_3628 (g + r)) : Prop := T.IsSymm ∧ matrixDef_209 (aux_sym_358 T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (aux_sym_5578 T).map im = (aux_sym_358 T).map im * α

def AuxNs5340 : Prop := ∀ g M, aux_sym_5128 g M → ∀ (c : aux_sym_6119 g M) i j k l,
  aux_sym_360 (aux_sym_10248 M) 100 fun v => aux_sym_3296 M c (fun u => aux_sym_6281 i u * aux_sym_6281 j u * aux_sym_6281 k u * aux_sym_6281 l u) v / aux_sym_8380 M v
def derivCardListDef : Prop := (∀ g (v : complexDef_360 g), matrixDef_209 (sym v) → v ∈ aux_sym_6687 g) ∧ ∀ g M b, aux_sym_3620.aux_sym_8606 g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (aux_sym_6047 Λ)) (T : (Λ → ℝ) → complexDef_360 g),
    Fintype.card Λ = 2 * Fintype.card (aux_sym_6959 g) ∧ aux_sym_6304 L 10 (E 3 b) ∧ (∀ f ∈ L, aux_sym_10453 f) ∧
    (∀ t, T t ∈ aux_sym_6687 g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, matrixDef_209 (sym v) → v ∈ Set.range T) ∧
    (∀ p, aux_sym_5576 L (E 3 b) fun t => T t p) ∧ ∀ a, aux_sym_5576 L (E 4 b) fun t => aux_sym_1403 M a (T t, 0)
def aux_sym_8136 : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → aux_sym_3628 (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ listDef_44 4 (finsetListDef I) ∧ Function.Injective Y ∧
  (∀ i j, aux_sym_5576 (finsetListDef I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, aux_sym_8115 (Y x)) ∧
  ∀ b, aux_sym_8248 3 (g + 8) ≤ b → ∀ T, aux_sym_7087 b T → T ∈ Set.range Y
def AuxNs3713 : Prop := ∀ g (τ : complexDef_360 g) (z : aux_sym_2711 g) (w : ℂ) (α : Fin g → ℝ),
  (sym (aux_sym_4565 τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (aux_sym_4565 τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (aux_sym_4565 τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (aux_sym_4565 τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (matrixDef_209 (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |aux_sym_6666 τ i j| + 1 ≤ w.im → matrixDef_209 (sym (aux_sym_4565 τ z w)))
def AuxNs1463 : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : complexDef_360 g × aux_sym_2711 g), 0 < Λ → AuxNs790 F → p.1 ∈ aux_sym_7103 g →
  AnalyticAt ℂ (fun p : complexDef_360 g × aux_sym_2711 g => aux_sym_10448 Λ a b (fun u => F u * aux_sym_3994 p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : complexDef_360 g × aux_sym_2711 g => aux_sym_10448 Λ a b (fun u => F u * aux_sym_3994 p.2 u) p.1) p ξ =
    aux_sym_10448 Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * aux_sym_3994 p.2 u) p.1
def aux_sym_1148 : Prop := ∀ g M, aux_sym_5128 g M → ∀ v ∈ aux_sym_6687 g, ∀ (z : aux_sym_2711 g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → aux_sym_4578 M 0 0 (aux_sym_3994 ((2 * Real.pi * I) • z)) v ≠ 0
def AuxNs2224 : Prop := ∀ g r M (T : aux_sym_3628 (g + r)) (k : aux_sym_3063 g r M), T.IsSymm → aux_sym_2832.co M T k =
  ex (aux_sym_192 k.1 ⬝ᵥ aux_sym_9191 T *ᵥ aux_sym_192 k.1 / 2) * aux_sym_3296 M k.2 (aux_sym_3994 ((2 * Real.pi * I) • aux_sym_5578 T *ᵥ aux_sym_192 k.1)) (aux_sym_1184 (aux_sym_358 T))
def AuxNs6113 : Prop := ∀ g M, aux_sym_5128 g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → complexDef_360 g × aux_sym_2711 g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, aux_sym_1158 M (aux_sym_1112 M) (g + 1) (den a) ∧ ∀ p ∈ aux_sym_5860 g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a) (aux_sym_5860 g M) ∧ ∀ ξ,
    aux_sym_1158 M (Sum.elim (aux_sym_1112 M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (aux_sym_1112 M) (fun a p => (den a p)⁻¹) a) p ξ
def aux_sym_5635 : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def AuxNs3054 : Prop := ∀ g M (K : ℕ), aux_sym_5128 (g + 1) M → 2 * K < M → ∀ a : aux_sym_5412 g M,
  ∃ (Φ : complexDef_360 (g + 1) × ℝ → ℂ) (c : aux_sym_5412 (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ aux_sym_6687 g → (∃ l : ℝ, aux_sym_4565 τ z (w + l * I) ∈ aux_sym_7103 (g + 1)) → ContDiffAt ℝ 1 Φ (aux_sym_4565 τ z w, 0) ∧
      Φ (aux_sym_4565 τ z w, 0) = ex (K ^ 2 * w / 2) * aux_sym_1403 M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, aux_sym_4565 τ z (w + l * I) ∈ aux_sym_7103 (g + 1) → Φ (aux_sym_4565 τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * aux_sym_1403 M d (aux_sym_4565 τ z (w + l * I), 0)
def AuxNs5132 : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (aux_sym_6047 Λ)) (L' : List (aux_sym_6047 I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → aux_sym_10302 I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → aux_sym_6304 L c b → (∀ u ∈ L, aux_sym_10453 u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, aux_sym_5576 L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, aux_sym_5576 (finsetListDef I) b fun x => Y q k x j) →
  (∀ q a, (aux_sym_5576 L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, auxDef_11768 (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (finsetListDef I) φ L' → aux_sym_6304 L' (c + 3) b
def continuousCardListDef_2 (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (aux_sym_6047 I)) (K : AuxNs6402.AuxNs2220 14)
  (Y : (I → ℝ) → aux_sym_3628 (g + r)) (s : aux_sym_10302 I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (AuxNs6402.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ aux_sym_10858 g r ∧ s t ≠ 0) ∧
  (∀ p, aux_sym_7087 b p → p ∈ Set.range Y) ∧ (∀ i j, aux_sym_5576 L b' fun t => Y t i j) ∧ ∀ k, aux_sym_5576 L b' fun t => s t * aux_sym_2832.co M (Y t) k
def AuxNs1939 : Prop := ∀ g r M b R, aux_sym_3620.aux_sym_8606 (g + 1) M b → b ≤ R → g + r ≤ R → continuousCardListDef_2 g r M R (E 8 R)
def auxDef_1422 : Prop := derivCardListDef → aux_sym_8136 → AuxNs3713 → aux_sym_1148 → AuxNs2224 → AuxNs6113 → AuxNs3054 → AuxNs5132 → AuxNs1939
def aux_decl_950 : Prop := (∀ g M, AuxNs34 5 g M → aux_sym_3620.aux_sym_8606 g M (E 20 M)) → AuxNs2224 → AuxNs1463 → AuxNs1939 → mvpolyComplexDistDef_10

end AuxNs893.C
