import Proofs.MvPolynomial.MvpolyMatrixFinrank8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ringHomComplexDef_52 (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ aux_sym_5808 g, ∃ τ' u, AuxNs1714 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def complexDistDef_12 (g M : ℕ) : Prop := ∀ (τ : ℂ → aux_sym_3628 g) (c₀ : aux_sym_6119 g M), AuxNs4853 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, aux_sym_9136 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, aux_sym_5787 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_179 𝔩 (τ 0)) ∧
    ∀ a b, mvpolyComplexDistDef_12 a (aux_sym_6188 τ) → mvpolyComplexDistDef_12 b (fun t => aux_sym_177 M c₀ (τ t)) → aux_sym_5355 𝔩 (τ 0) + 1 ≤ a + b
def complexDistFinsetDef (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (aux_sym_3628 g)) (ε : ℝ), aux_sym_223 (complexDef_327 M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (aux_sym_3628 g)) (v : aux_sym_3628 g → aux_decl_822 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ AuxNs143 c p ∧ AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
      AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ AuxNs5301 (w t) (τ t)
def auxDef_9522 : Prop := ∀ g (c : ℝ), 0 < c → AuxNs1460 fun M => complexDistFinsetDef g M c
theorem aux_lem_23844 (h : auxDef_12337) : auxDef_9522 := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def aux_sym_3023 (M : ℕ) (p : aux_sym_3628 g) : Set (aux_sym_3628 g) := aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 (aux_decl_364 p))
def auxDef_2384 (M : ℕ) (S : Set (aux_sym_3628 g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : aux_sym_3628 g), aux_sym_7570 𝔥 τ ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ S = aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)
def aux_sym_9820 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def aux_sym_255 (τ : aux_sym_3628 g) : AuxNs196 g ℂ := (-I) • toC (aux_sym_822 τ)
def Over (Γ : Subgroup (aux_sym_5458 g)) (M : ℕ) : Prop := ∀ γ : aux_sym_5458 g, AuxNs1940 M γ.1 1 → γ ∈ Γ

def aux_sym_8380 : Prop := ∀ g M, 0 < M → ringHomComplexDef_52 g M →
  (∀ σ : ℂ ≃+* ℂ, σ (aux_sym_9820 M) = aux_sym_9820 M → ∀ p ∈ aux_sym_5808 g, ∃ p' u, AuxNs1714 σ p p' u ∧ F.AuxNs39 (aux_sym_5808 g) (aux_sym_9136 M) σ p p') ∧
  ∀ p : aux_sym_3628 g, aux_sym_3590 p → ∀ c₀ c, aux_sym_177 M c₀ p c ∈ F.aux_sym_4014
def auxDef_4846 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 →
  (∀ S, AuxNs5216 (aux_sym_472 g M) S ↔ ∃ (𝔥 : Lie g) (τ : aux_sym_3628 g), aux_sym_7570 𝔥 τ ∧ S = aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔥 τ)) ∧
  (∀ S, AuxNs5216 (aux_sym_472 g M) S → ∀ γ : aux_sym_5458 g, AuxNs5216 (aux_sym_472 g M) (aux_sym_47 γ.1 '' S)) ∧
  ∀ p ∈ aux_sym_5808 g, IsLeast {S | AuxNs5216 (aux_sym_472 g M) S ∧ p ∈ S} (aux_sym_3023 M p) ∧ dim (complexDef_327 M) (aux_sym_3023 M p) = sd p ∧
    ∀ N, auxDef_2384 M (aux_sym_3023 M p) N ↔ ∃ 𝔥 : Lie g, aux_sym_7570 𝔥 p ∧ aux_sym_5355 𝔥 p = sd p ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N
def aux_sym_6951 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ringHomComplexDef_52 g M →
  F.Spec (aux_sym_5808 g) (aux_sym_9136 M) (AuxNs5216 (aux_sym_472 g M)) (aux_sym_3023 M) (auxDef_2384 M) (aux_sym_9820 M)
def auxDef_6107 : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def aux_sym_2976 : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), aux_sym_8435 s → aux_sym_8435 f → mvpolyComplexDistDef_12 r s →
  (∀ n, (κ' ≃ Fin n) → mvpolyComplexDistDef_12 (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → mvpolyComplexDistDef_12 r f)
def aux_sym_5722 : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), aux_sym_8435 w → aux_sym_8435 s → mvpolyComplexDistDef_12 r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    mvpolyComplexDistDef_12 (r + Module.finrank ℂ U) s
def complex_aux_4 : Prop := ∀ g, ∀ τ₀ ∈ aux_sym_5808 g, (∀ s, aux_sym_6817 τ₀ s * aux_sym_255 τ₀ = aux_sym_6817 τ₀ s ∧ aux_sym_255 τ₀ * aux_sym_6817 τ₀ s = -aux_sym_6817 τ₀ s) ∧
  (∀ s ∈ aux_sym_8326 τ₀, ∀ w, AuxNs5301 w (auxDef_12087 τ₀ s) →
    aux_sym_9036 τ₀ * (1 - aux_sym_6817 τ₀ s) * aux_sym_387 w (aux_sym_255 τ₀ + (2 : ℂ) • aux_sym_6817 τ₀ s) * (1 + aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, aux_sym_7570 𝔥 τ₀ → AuxNs244 𝔥 N v → aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_255 τ₀) = (N : ℂ) • aux_sym_255 τ₀ ∧
    ∀ s : aux_sym_3628 g, s.IsSymm →
      aux_sym_9036 τ₀ * (aux_sym_387 (v.map (Int.cast : ℤ → ℂ)) (aux_sym_6817 τ₀ s) - (N : ℂ) • aux_sym_6817 τ₀ s) * aux_sym_1179 τ₀ = 0 → s ∈ slice 𝔥 τ₀
def AuxNs475 : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : aux_decl_822 g ℤ) (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ), aux_sym_8435 (aux_sym_6188 τ) → aux_sym_8435 (aux_sym_6188 w) →
  mvpolyComplexDistDef_12 1 (aux_sym_6188 w) → w 0 = v.map (Int.cast : ℤ → ℂ) → AuxNs244 𝔥 N v → aux_sym_7570 𝔥 (τ 0) → aux_sym_5787 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ aux_sym_179 𝔩 (τ 0) ∧ AuxNs5301 (w t) (τ t)) →
    mvpolyComplexDistDef_12 (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (aux_sym_6188 τ)
def aux_sym_1183 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → complexDistDef_12 g M → ∀ (V : Set (aux_sym_3628 g)) (𝔥 : Lie g) N (v : aux_decl_822 g ℤ) (τ : ℂ → aux_sym_3628 g)
  (w : ℂ → aux_decl_822 g ℂ), aux_sym_223 (complexDef_327 M) V → AuxNs4853 τ → aux_sym_8435 (aux_sym_6188 w) → mvpolyComplexDistDef_12 1 (aux_sym_6188 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → AuxNs244 𝔥 N v → aux_sym_7570 𝔥 (τ 0) → aux_sym_5355 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ AuxNs5301 (w t) (τ t)) → F.AuxNs156 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) V (τ 0)
def aux_sym_6445 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ (γ : aux_sym_5458 g) (V : Set (aux_sym_3628 g)) p, V ⊆ aux_sym_5808 g → p ∈ aux_sym_5808 g →
  F.AuxNs156 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) (aux_sym_47 γ.1 '' V) (aux_sym_47 γ.1 p) → F.AuxNs156 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) V p
def aux_sym_3388 : Prop := ∀ g M 𝒯 (c : ℝ), AuxNs5727 g M 𝒯 → complexDistDef_12 g M → 0 < c →
  (∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)) → complexDistFinsetDef g M c →
  F.AuxNs139 (aux_sym_5808 g) (aux_sym_9136 M) (aux_sym_3023 M) (auxDef_2384 M)

def matrixNormDef : Prop := ∀ g (y : aux_sym_6975 g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖aux_sym_5344 τ y‖ ≤ C
def mvpolySubgroupComplexDef_13 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (aux_sym_5458 g)) k f, Over Γ M → AuxNs2025 Γ k f → ComplexNormStruct2 M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (aux_sym_6119 g M) ℂ), P.IsHomogeneous k →
    AuxNs2025 (aux_sym_472 g M) (e * k) fun τ => eval (aux_sym_9136 M τ) P ^ (2 * e)
def complexDef_527 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ b (u : aux_sym_3628 g → ℂ), ComplexNormStruct2 M b u →
  aux_sym_223 (complexDef_327 M) {τ ∈ aux_sym_5808 g | u τ = 0}
def auxDef_12942 : Prop := ∀ g (Γ Γ' : Subgroup (aux_sym_5458 g)) k h, Γ'.FiniteIndex → AuxNs2025 Γ' k h →
  ∃ f ∈ aux_sym_4531 Γ, ∀ τ ∈ aux_sym_5808 g, f τ = 0 ↔ ∃ γ ∈ Γ, h (aux_sym_47 γ.1 τ) = 0
def subgroupDef_25 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ Γ : Subgroup (aux_sym_5458 g), Over Γ M →
  ∀ W, aux_sym_223 (aux_sym_4531 Γ) W ↔ aux_sym_223 (complexDef_327 M) W ∧ aux_sym_1032 Γ W = W
def subgroupDef_58 : Prop := ∀ g M 𝒯, AuxNs5727 g M 𝒯 → ∀ Γ : Subgroup (aux_sym_5458 g), Over Γ M →
  F.auxDef_10868 (aux_sym_5808 g) (complexDef_327 M) (AuxNs5216 (aux_sym_472 g M)) → auxDef_7149 (complexDef_327 M) (aux_sym_472 g M) →
    auxDef_3 (aux_sym_4531 Γ) Γ ∧ auxDef_7149 (aux_sym_4531 Γ) Γ ∧ auxDef_13087 (aux_sym_4531 Γ) Γ

theorem AuxNs1460.aux_decl_400 {P Q : ℕ → Prop} (h : AuxNs1460 P) (h' : AuxNs1460 Q) : AuxNs1460 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem aux_lem_29753 (hR : auxDef_12687) (hL : auxDef_1590) (hG : auxDef_7294) (hA : aux_sym_5475) (hC : auxDef_9522) (hX : aux_sym_7375) (mod : auxDef_229) (aux_sym_4850 : auxDef_4846)
    (aux_sym_7758 : aux_sym_6951) (aux_sym_8421 : aux_sym_3388) (aux_sym_838 : F.aux_sym_7320) (aux_sym_9352 : F.auxDef_1729) (h_step_51988 : subgroupDef_58) : auxDef_11364 := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, h_step_23599⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).aux_decl_400 (hG g)).aux_decl_400 (hA g)).aux_decl_400 (hC g c hc)).aux_decl_400 (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, aux_sym_822⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := aux_sym_7758 g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine h_step_51988 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (aux_sym_838 _ _ _ _ _ _ _ _ _ hm hs).1
    (aux_sym_9352 _ _ _ _ _ _ _ _ _ hm hs ?_ (aux_sym_8421 g _ 𝒯 c l as hc h_step_23599 co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := aux_sym_822
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((aux_sym_4850 g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end aux_sym_9078
