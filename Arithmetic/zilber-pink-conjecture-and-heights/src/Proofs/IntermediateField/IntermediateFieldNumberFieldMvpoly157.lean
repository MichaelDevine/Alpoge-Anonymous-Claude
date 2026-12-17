import Proofs.NumberField.NumberFieldMatrixDet60
import Proofs.IntermediateField.IntermediateFieldPolyMatrixDefs

open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex MvPolynomial
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364)
def T.complexLogFinsetDef_2 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] (S : aux_sym_10109) : Prop := ∀ D₀, AuxNs363 D₀ → ∀ n, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D₀) (aux_sym_4729.T.aux_sym_10453 n)) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∃ (r : AuxStruct54 → ℕ → ℕ)
  (z : ∀ D M, aux_sym_3583 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, auxDef_194 D → D.n ≤ n → aux_sym_8415 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, AuxNs79 D M w (z D M) ((X + 2) ^ c) ∧ aux_sym_4529 D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', auxDef_194 D' → aux_sym_8415 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aux_sym_816 α y)) (z D' M')
end aux_sym_6671.aux_sym_10278
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex NumberField Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 Eqv AuxNs34 aux_sym_83 AuxNs57)
open W (aux_sym_816 aux_sym_8415 auxDef_194)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E hiding auxDef_3853 auxDef_3992 auxDef_388 auxDef_3293 auxDef_407 Ext auxDef_3029 auxDef_8240 auxDef_13467 auxDef_7093 auxDef_2708 aux_sym_8642 aux_sym_2937 aux_sym_3252 aux_sym_7815 AuxNs163
open Top (auxDef_13952 AuxNs3660)
def T.auxDef_11668 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D D' : AuxStruct54, AuxNs363 D → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_326 8) aux_sym_4729.T.aux_sym_10453 fun n : ℕ => ∀ j : ℕ, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 j)) (aux_sym_4729.T.aux_sym_326 8) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ y y' U U' t (B : ℕ) β e e' ψ (P : Polynomial ℚ),
  aux_sym_11009 D y U t B → AuxNs5436 D' U' y' → (∃ N ≤ B, D'.AuxNs313 (aux_sym_251 D' U') N) → AuxNs21 ψ U U' β e e' → ∃ (K : AuxStruct297) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ ∀ p (E : ℕ) x 𝔱 δ, p.Prime → minpoly ℚ δ = P → AuxNs104 D y U t E x 𝔱 δ → AuxNs3239 ψ p E δ →
    (discr K).natAbs ≤ (B + E + 2) ^ c ∧ ∀ p' x' h_step_6848 δ' N, p'.Prime → p ≠ p' → (p * p').Coprime 3 → AuxNs104 D y U t E x' h_step_6848 δ' →
    AuxNs3239 ψ p' E δ' → auxDef_5201 D K e h_step_6848 → IsLeast {N | complexDef_399 ψ (p * p') N} N → N ≤ (B + E + p + p' + 2) ^ c ∨
      ∃ (D₁ : AuxStruct54) (Γ : _) (M : ℕ) (A : Finset (aux_sym_3340 D D₁)) (𝒢 : _) (Y d R : ℕ), submoduleLogCardDef Γ M A n Y ∧ AuxNs3073 Γ M A 𝒢 ∧
        M.Coprime (p * p') ∧ M ≤ N ^ c ∧
        B + E + p + p' ≤ Y ∧ d * Y ^ j < R ∧ auxDef_150 D₁ Γ {b | ∃ α ∈ A, b = aux_sym_816 α x} d ∧ AuxNs6506 Γ M A p p' E Y R x' ∧
        ∀ (G : Type) [Group G] ρ ρ', aux_sym_96 D (G := G) ρ → ((∀ g, auxDef_8316 𝔱 (ρ g)) ∨ (∀ g, auxDef_8316 h_step_6848 (ρ g)) ∨ (aux_sym_96 D' ρ' ∧
          ∀ g, AuxNs339 (ρ g) U U ∧ auxDef_8316 (aux_sym_6077 D U t) (ρ g) ∧ aux_sym_2902.matrixDef_261 (ρ g) (ρ' g) U β β)) →
          ∃ G₁ : Subgroup G, G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢
end aux_sym_6671.aux_sym_2639
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix Complex MvPolynomial
open aux_sym_7836 (aux_sym_3395 aux_sym_10647 Eqv)
open W (aux_sym_816 aux_sym_8415 auxDef_194 AuxNs79 aux_sym_1830 AuxNs173)
open aux_sym_10278 (AuxNs363 aux_sym_9701)
open E (AuxStruct297 aux_sym_2561 AuxNs2409 auxDef_6276)
open aux_sym_2902 (AuxNs4273)
def T.complexSumDef_51 [aux_sym_4729.T.Sc] : Prop := ∀ n s, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_10453 s)) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (D : AuxStruct54) w r (z : _ → Fin r → ℂ) (Δ N M m : ℕ) (x : Fin m → _) (δ : Fin m → Fin s → aux_sym_5046 D.n ℚ),
  D.n ≤ n → AuxNs79 D 3 w z Δ → 0 < M → 3 * N ^ 2 ∣ M → (∀ i, x i ∈ D.X ∧ ∀ j, D.Hom D (δ i j) ∧ aux_sym_10647 N (δ i j) ∧ aux_sym_816 (δ i j) (x i) = x i) →
  (Function.Injective fun i => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 (aux_decl_816 (δ i)) (x i))) →
  ∃ d : Fin m → ℕ, ∑ i, d i ≤ (Δ + M + 2) ^ c ∧ ∀ i, D.aux_sym_7570 (aux_decl_816 (δ i)) (x i) ∧ aux_sym_4818 D (D.aux_sym_5807 M) (aux_decl_816 (δ i)) (x i) (d i)
def T.auxDef_3471 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D : AuxStruct54, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ x ∈ D.X, ∀ (a : aux_sym_3583 D.n ℤ) (B : ℕ), aux_sym_2902.aux_sym_8701 D x (aux_sym_7755 a) →
  ((∀ i, |a i| ≤ B) → ∃ G q m, AuxNs4721 D a ((B + 2) ^ c) G q m) ∧ (|a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ a| ≤ B → ∃ δ N, N ≤ (B + 2) ^ c ∧ D.Hom D δ ∧ aux_sym_10647 N δ ∧
    δ ∈ Algebra.adjoin ℚ {ad D.L ℚ (aux_sym_7755 a)} ∧ ∀ b, δ *ᵥ b = b ↔ ad D.L ℚ (aux_sym_7755 a) *ᵥ b = 0)
end aux_sym_6671.aux_sym_2639
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)
def T.auxDef_959 [aux_sym_4729.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} (_ : MatrixSumStruct n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), AuxNs149 L v c b → P c C L v b
def T.auxDef_9884 [aux_sym_4729.T.Sc] : Prop := T.auxDef_959 (aux_sym_4729.T.aux_sym_326 1) fun c C n L K _ _ v b => ∀ h, aux_sym_9732 L c h → AuxNs34 v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  aux_sym_8736 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : aux_sym_3583 n K))
def T.auxDef_9297 [aux_sym_4729.T.Sc] : Prop := T.auxDef_959 (aux_sym_4729.T.aux_sym_326 1) fun _ C n L K _ _ v b => aux_sym_9965 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), aux_sym_2678 L y g → aux_sym_10576 L k.1 → aux_sym_2678 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, aux_sym_2678 L y g ∧ aux_sym_2678 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → AuxNs34 v r y → aux_sym_8736 v (b ^ C * r) (g.1 - 1)
def T.auxDef_14023 [aux_sym_4729.T.Sc] : Prop := T.auxDef_959 (aux_sym_4729.T.aux_sym_326 2) fun c C _ L K _ _ v b => ∀ V h r, aux_sym_9732 L c h → AuxNs34 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), AuxNs34 v r m → ∃ u, aux_sym_3254 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, aux_sym_3254 L v c V h r u → u ∈ aux_sym_9965 L K ∧ aux_sym_8736 v (b ^ C * r) (u.1 - 1) ∧ aux_sym_3254 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', aux_sym_3254 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def T.aux_sym_4146 [aux_sym_4729.T.Sc] : Prop := T.auxDef_959 (aux_sym_4729.T.aux_sym_326 3) fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (aux_sym_3583 n K)) (I : Set ℤ), aux_sym_9732 L c h → AuxNs34 v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    aux_sym_7087 v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, aux_sym_3254 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def T.aux_sym_10213 [aux_sym_4729.T.Sc] : Prop := T.auxDef_959 (aux_sym_4729.T.aux_sym_326 4) fun c C _ L K _ _ v b => ∀ V h h' r s, aux_sym_9732 L c h → AuxNs34 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → aux_sym_9732 L c h' → h' ∈ V → AuxNs34 v s (h' - h) → b ^ C * r < 1 →
    (∀ i, aux_sym_7087 v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', aux_sym_3254 L v c V h (b ^ C * r) u ∧ aux_sym_3254 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', aux_sym_3254 L v c V h r u → aux_sym_3254 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, aux_sym_7087 v (b ^ C * r) (lo L h' i) (lo L h i) ∧ aux_sym_7087 v (b ^ C * r) (lo L h i) (lo L h' i)
def T.auxDef_1665 [aux_sym_4729.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l},
    aux_sym_5268 L l c a β B δ w t → Prop) : Prop := ∀ c, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C₀ : ℕ => ∀ C, C₀ ≤ C → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 c) (aux_sym_4729.T.aux_sym_10453 C)) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C' : ℕ => ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : aux_sym_5268 L l c a β B δ w t), P C C' d
def T.auxDef_650 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 5) fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1}, ∃ u,
  aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def T.auxDef_2849 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 6) fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, aux_sym_9554 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def T.auxDef_10127 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 2) fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ aux_sym_9965 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def T.auxDef_12242 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 5) fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ aux_sym_5953 L l → aux_sym_5701 (aux_sym_10744 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def T.auxDef_4493 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 2) fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} ⊓ MulAction.stabilizer (aux_sym_9710 n l) (↑(u * t) : aux_sym_9710 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (aux_sym_5953 L l).relIndex S ∧ ∀ s ∈ S, aux_sym_5701 (aux_sym_10744 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def T.auxDef_9279 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 6) fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, aux_sym_9554 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def T.auxDef_11408 [aux_sym_4729.T.Sc] : Prop := T.auxDef_1665 (aux_sym_4729.T.aux_sym_326 2) fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    aux_sym_5701 (aux_sym_10744 l) (l ^ (4 * a + C' * β)) g ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, AuxNs34 (aux_sym_10744 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, AuxNs34 (aux_sym_10744 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → AuxNs34 (aux_sym_10744 l) 1 ((k * t)⁻¹.1 *ᵥ y) → AuxNs34 (aux_sym_10744 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end aux_sym_6671.aux_sym_6929
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297 AuxNs5436)
open aux_sym_2639 (aux_sym_10136 aux_sym_11009 aux_sym_1505 AuxNs104 AuxNs21 AuxNs3239 aux_sym_251 aux_sym_6077)
open aux_sym_10278 (aux_sym_9701)
open W (auxDef_194)
def T.auxDef_5044 [aux_sym_4729.T.Sc] (𝔨 : ℕ) (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : MatrixSumStruct n} (_ : MatrixSumStruct n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (aux_sym_3583 n K)},
    AuxNs2394 L T → AuxNs2394 L T' → Val K → ℝ → aux_sym_5046 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_10453 n')) 𝔨 aux_sym_4729.T.aux_sym_10453 fun c₀ : ℕ => ∀ c, c₀ ≤ c → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_10453 n')) (aux_sym_4729.T.aux_sym_10453 c)) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C : ℕ =>
  ∀ (L : MatrixSumStruct n) (L' : MatrixSumStruct n') (K : Type) [Field K] [CharZero K] T T' (R : AuxNs2394 L T) (R' : AuxNs2394 L T') (v : Val K) b e e' ψ,
    aux_sym_6279 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def T.aux_sym_7279 [aux_sym_4729.T.Sc] : Prop := T.auxDef_5044 (aux_sym_4729.T.aux_sym_326 1) fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.aux_sym_9917 v e ψ (b ^ C) ∧ R.aux_sym_9917 v e e (b ^ C) ∧
  ∀ a ∈ T, aux_sym_9732 L c a → AuxNs34 v (b ^ C) a
def T.linearMapDef_97 [aux_sym_4729.T.Sc] : Prop := T.auxDef_5044 (aux_sym_4729.T.aux_sym_326 4) fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, AuxNs4126 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', aux_sym_3254 L v c V a r u ∧ aux_sym_3254 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def T.AuxNs3028 [aux_sym_4729.T.Sc] : Prop := ∀ n, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] T (R : AuxNs2394 L T) (e : aux_sym_5046 n K) μ a,
  (aux_sym_9261 L K).det ≠ 0 → aux_sym_10453 L e → R.aux_sym_9112 e → μ ∈ T → aux_sym_9732 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → aux_sym_9732 L c a →
  ∃ h x E F B, aux_sym_4952 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def T.auxDef_4762 [aux_sym_4729.T.Sc] : Prop := T.auxDef_5044 (aux_sym_4729.T.aux_sym_326 5) fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, aux_sym_9732 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, aux_sym_4952 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ aux_sym_6738 L v T c e ψ h hw r
def T.numberFieldFinrankRingHomDef_42 [aux_sym_4729.T.Sc] : Prop := ∀ d, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 d) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (F : AuxStruct297) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def T.aux_sym_10200 [aux_sym_4729.T.Sc] : Prop := aux_sym_4729.T.aux_sym_2678 .top (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ f, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 f) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun H : ℕ => ∃ F : AuxStruct297, aux_sym_9917 H F ∧ FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : aux_sym_360 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.AuxNs399 σ → ∃ τ ∈ s, aux_sym_9214 F σ τ
def T.auxDef_2625 [aux_sym_4729.T.Sc] : Prop := ∀ d, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 d) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (F K : AuxStruct297) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def T.auxDef_6581 [aux_sym_4729.T.Sc] : Prop := ∀ d, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 d) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (F : AuxStruct297) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, aux_sym_360 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).AuxNs399 ρ ∧ aux_sym_9214 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).AuxNs399 ρ ∧ aux_sym_9214 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def T.cardDef_110 [aux_sym_4729.T.Sc] : Prop := ∀ k : ℕ, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 k) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card
def T.polyComplexDef_4 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D : AuxStruct54, auxDef_194 D → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ y U t (E : ℕ) x 𝔱 δ, AuxNs104 D y U t E x 𝔱 δ → ∃ (R : AuxNs2394 D.L (aux_sym_13 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ aux_sym_9152 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
def T.auxDef_4398 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D : AuxStruct54, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_326 2) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : AuxNs2394 D.L (aux_sym_13 𝔱)) F, aux_sym_11009 D y U t B → aux_sym_1505 D U e →
  AuxNs104 D y U t E x 𝔱 δ → aux_sym_9152 x δ R F q → R.aux_sym_9112 e ∧ matrixComplexDef_135 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ aux_sym_2821 D U 𝔱 t e ε μ w q'
def T.auxDef_8735 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D D' : AuxStruct54, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 D') (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun H : ℕ => ∃ F₀ : AuxStruct297, aux_sym_9917 H F₀ ∧ FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.AuxNs458 U y → D'.AuxNs458 U' y' → AuxNs21 ψ U U' β e e' → D.AuxNs313 (aux_sym_251 D U) N → D'.AuxNs313 (aux_sym_251 D' U') N' →
    AuxNs30 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, aux_sym_9214 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : AuxNs2394 D.L T), R.aux_sym_9112 e →
      0 < c ∧ AuxNs5577 (c * N ^ 2) e ∧ AuxNs5577 (c * N' ^ 2) e'
end aux_sym_6671.aux_sym_6929
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576 aux_sym_2332)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297 AuxNs5436)
open aux_sym_2639 (aux_sym_10136 aux_sym_11009 aux_sym_1505 AuxNs104 AuxNs21 AuxNs3239 aux_sym_251 aux_sym_6077 complexDef_399 auxDef_5201 aux_sym_96 auxDef_8316 AuxNs5727 auxDef_150 AuxNs6506 AuxNs3073 submoduleLogCardDef aux_sym_3340)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639 AuxNs363)
open W (auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 aux_sym_1372)
def T.complexFinsetCardDef_5 [aux_sym_4729.T.Sc] : Prop := ∀ n, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_326 2) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (D : AuxStruct54) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : aux_sym_5566 D.n × aux_sym_5566 D.n → Set (aux_sym_5566 D.n)), D.n ≤ n →
  AuxNs79 D 3 k z Δ → AuxNs5727 D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ aux_sym_10647 N a.1) ∧
          ∀ γ ∈ (D.aux_sym_5807 3).map aux_sym_9587, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (aux_sym_5566 D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map aux_sym_9587) →
  auxDef_150 D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, aux_sym_816 δ.1.1 x = x ∧ aux_sym_816 δ.2.1 x = x ∧ y = aux_sym_816 g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def T.complexProdDef_20 [aux_sym_4729.T.Sc] : Prop := ∀ n, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_326 3) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (D : AuxStruct54) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : AuxStruct292 D M δ w), D.n ≤ n → AuxNs79 D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ aux_sym_10647 N a.1 ∧ aux_sym_816 a.1 x = x) →
  auxDef_150 D g.Γ {y | ∃ q ∈ g.aux_sym_4990, y = aux_sym_816 q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)
def T.numberFieldFinrankComplexDef_4 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D : AuxStruct54, auxDef_194 D → ∀ f, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ (F : AuxStruct297) [NumberField F] (ε : aux_sym_5046 D.n ℂ), aux_sym_1065 F → Module.finrank ℚ F ≤ f → matrixComplexDef_135 F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ aux_sym_5619 D.L ℂ → (∀ ω ∈ aux_sym_5619 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : AuxStruct54) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (aux_sym_7990 D D₁ F ε q)
def T.aux_sym_10523 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D D' : AuxStruct54, auxDef_194 D → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_326 3) aux_sym_4729.T.aux_sym_10453 fun c₀ : ℕ => ∀ c, c₀ ≤ c → ∀ f, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_326 3) aux_sym_4729.T.aux_sym_10453 fun n : ℕ => aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_326 3) aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ P : Polynomial ℚ, ∃ (K : AuxStruct297) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → AuxNs104 D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' h_step_6848 δ' N, aux_sym_11009 D y U t B → AuxNs5436 D' U' y' →
      (∃ N ≤ B, D'.AuxNs313 (aux_sym_251 D' U') N) → AuxNs21 ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → AuxNs3239 ψ p E δ →
      AuxNs104 D y U t E x' h_step_6848 δ' → AuxNs3239 ψ p' E δ' → auxDef_5201 D K e h_step_6848 → IsLeast {N | complexDef_399 ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (AuxNs2662 ⟨y, x, x', U, 𝔱, h_step_6848, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
def T.auxDef_2564 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] (𝔨 : ℕ) (P : ℕ → ∀ {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ}, AuxNs2662 i c q → Prop) : Prop := ∀ D D' : AuxStruct54, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) 𝔨 aux_sym_4729.T.aux_sym_10453 fun c₀ : ℕ => ∀ c, c₀ ≤ c → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 D')) (aux_sym_4729.T.aux_sym_10453 c)) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C : ℕ =>
  ∀ (i : AuxStruct101 D D') q (s : AuxNs2662 i c q), P C s
def T.auxDef_773 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := T.auxDef_2564 (aux_sym_4729.T.aux_sym_326 6) fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : aux_sym_5232 s, i.N ≤ (q * τ.N) ^ C
def T.auxDef_12483 [aux_sym_4729.T.Sc] : Prop := ∀ c₁, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c₁) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ (D D' D₁ : AuxStruct54) (i : AuxStruct101 D D') c q q₁ (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) (b : aux_sym_7990 D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (aux_sym_9261 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.aux_sym_10408 w s.w.1 → b.aux_sym_10408 δ δ₀ → AuxNs165 D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).AuxNs399 ρ → aux_sym_9214 i.F ρ (.refl ℂ) → aux_sym_9214 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : aux_sym_5268 D₁.L l c₁ (τ.a l) β τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) t₀), d.t₀ = t₀ ∧ b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def T.aux_sym_8900 [aux_sym_4729.T.Sc] : Prop := ∀ c₁, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 c₁) (aux_sym_4729.T.aux_sym_326 2) aux_sym_4729.T.aux_sym_10453 fun C : ℕ => ∀ (D D' D₁ : AuxStruct54) (i : AuxStruct101 D D') c q q₁ (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) (b : aux_sym_7990 D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).AuxNs399 ρ → aux_sym_9214 i.F ρ (.refl ℂ) → aux_sym_9214 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : aux_sym_5566 D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.aux_sym_10408 w s.w.1 ∧ b.aux_sym_10408 δ δ₀ ∧ AuxNs165 D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ aux_sym_10647 (q₁ ^ C) a.1 ∧ aux_sym_816 a.1 (aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x) = aux_sym_816 (aux_sym_7081 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ aux_decl_411 {δ.1, w.1} ∧
    ∀ l : aux_sym_7730, (l.1 ∣ i.p * i.p' → aux_sym_5701 (aux_sym_10744 l) 1 (aux_sym_8265 l t)) ∧ (l ∉ τ.𝓛 → aux_sym_5701 (aux_sym_10744 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (aux_sym_8265 l t)) ∧ (l ∈ τ.𝓛 →
      aux_sym_5701 (aux_sym_10744 l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (aux_sym_8265 l t) ∧ ∀ β t₀ (d : aux_sym_5268 D₁.L l c₁ (τ.a l) β τ.B (aux_sym_8265 l δ) (aux_sym_8265 l w) t₀),
        b.aux_sym_6097 (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → aux_sym_5701 (aux_sym_10744 l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * aux_sym_8265 l t))
def T.finrankDef_49 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := ∀ D D' : AuxStruct54, ∀ c f, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_326 7) aux_sym_4729.T.aux_sym_10453 fun c₁ : ℕ => aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_326 7) aux_sym_4729.T.aux_sym_10453 fun C₀ : ℕ => ∀ C, C₀ ≤ C → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.aux_sym_10453 D) (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 f)) (aux_sym_4729.T.aux_sym_10453 C)) (aux_sym_4729.T.aux_sym_326 7) aux_sym_4729.T.aux_sym_10453 fun C' : ℕ => ∀ (i : AuxStruct101 D D') q (s : AuxNs2662 i c q) (τ : aux_sym_5232 s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : aux_sym_5232 s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (AuxNs6178 τ' c₁ C C' q₁)
def T.auxDef_3007 [aux_sym_4729.T.Sc] (𝔨 : ℕ) (x : aux_sym_4729.T.AuxStruct232) (P : ℕ → ∀ {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} {c₁ C C' q₁ : ℕ}, AuxNs6178 τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 x (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 c₁)) 𝔨 aux_sym_4729.T.aux_sym_10453 fun C₀ : ℕ => ∀ C C', C₀ ≤ C → aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 (aux_sym_4729.T.AuxStruct232.aux_decl_400 x (aux_sym_4729.T.aux_sym_10453 c)) (aux_sym_4729.T.aux_sym_10453 c₁)) (aux_sym_4729.T.aux_sym_10453 C)) (aux_sym_4729.T.aux_sym_10453 C')) 𝔨 aux_sym_4729.T.aux_sym_10453 fun k : ℕ => ∀ (D D' : AuxStruct54) (i : AuxStruct101 D D') q (s : AuxNs2662 i c q) (τ : aux_sym_5232 s) q₁ (κ : AuxNs6178 τ c₁ C C' q₁), P k κ
end aux_sym_6671.aux_sym_6929
end
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix NumberField
open L (aux_sym_10576 aux_sym_2332)
open aux_sym_7836 (aux_sym_10647)
open E (AuxStruct297)
open aux_sym_2639 (aux_sym_6077 aux_sym_96 auxDef_8316 AuxNs5727 auxDef_150 AuxNs6506 AuxNs3073 submoduleLogCardDef AuxNs3832 auxDef_11668)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816 aux_sym_1372)
def T.comapDef_14 [aux_sym_4729.T.Sc] [aux_sym_4729.T.AuxNs302 AuxStruct54] : Prop := T.auxDef_2564 (aux_sym_4729.T.aux_sym_326 1) fun C D _ i _ _ s => ∀ τ : aux_sym_5232 s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* aux_sym_9710 D.n l), AuxNs181 i ρ ρ' →
  aux_sym_7591 ρ ϱ → let Γ₁ := (AuxNs49 τ l).comap ((aux_sym_3824 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def T.auxDef_12615 [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 2) .top fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ aux_sym_10459 D.L (aux_sym_10744 l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  aux_sym_3824 (τ.v l) k ∈ AuxNs49 τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def T.subgroupZmodFinsetDef [aux_sym_4729.T.Sc] : Prop := ∀ C₃ : ℕ, T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 3) (aux_sym_4729.T.aux_sym_10453 C₃) fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.aux_sym_4990 →
    (∀ q ∈ κ.g.aux_sym_4990, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map aux_sym_9587) → AuxNs3073 κ.g.Γ κ.M (κ.b.aux_sym_79 R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, aux_sym_96 D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* aux_sym_9710 D.n l, aux_sym_7591 ρ ϱ →
      let Γ₁ := (AuxNs49 τ l).comap ((aux_sym_3824 (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def T.auxDef_4130 [aux_sym_4729.T.Sc] : Prop := ∀ n, aux_sym_4729.T.aux_sym_2678 (aux_sym_4729.T.aux_sym_10453 n) (aux_sym_4729.T.aux_sym_326 1) aux_sym_4729.T.aux_sym_10453 fun c : ℕ => ∀ D : AuxStruct54, D.n ≤ n → ∀ y ∈ D.X, ∀ g : aux_sym_5566 D.n, D.Hom D g.1 →
  (aux_sym_8639 D y (aux_sym_816 g.1 y - y) ≤ 1 → ∀ j ≤ n, aux_decl_381 D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.aux_sym_5807 3).map aux_sym_9587 →
    (Z + (aux_sym_9261 D.L ℤ).det.natAbs + 2) ^ c * aux_sym_8639 D y (aux_sym_816 g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (aux_sym_7755 a)) ∧
      ad D.L ℚ (aux_sym_7755 a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * aux_sym_8639 D y (aux_sym_8218 (aux_sym_7755 a)) < 1 ∧ (a = 0 → g = 1)
def T.traceRingHomComplexDef [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 3) .top fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * aux_sym_9701 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      aux_sym_9701 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ) → ξ ≤ 1 ∧
      (aux_sym_9214 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def T.aux_sym_8085 [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 4) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.aux_sym_1065 q₂ a → κ.aux_sym_1065 q₂ a' →
  aux_decl_381 κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.aux_sym_6463 (a * a'⁻¹).1
def T.aux_sym_7659 [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 2) .top fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, aux_sym_10647 N d.1 ∧ κ.aux_sym_6463 d.1 ∧ A = aux_sym_9701 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def T.aux_sym_3096 [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 3) .top fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.aux_sym_1065 q₂ a → y' = a.1 *ᵥ aux_sym_7755 y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.aux_sym_6463 (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') < 1 → y = 0
def T.auxDef_11956 [aux_sym_4729.T.Sc] : Prop := T.auxDef_3007 (aux_sym_4729.T.aux_sym_326 5) .top fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.AuxNs163 R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  AuxNs6506 κ.g.Γ κ.M (κ.b.aux_sym_79 R) i.p i.p' E Z r i.x'
end aux_sym_6671.aux_sym_6929
end
