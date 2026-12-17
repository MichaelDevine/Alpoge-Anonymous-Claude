import Proofs.General.Card8
import Proofs.Matrix.MatrixSubmoduleSubmonoid
import Proofs.MvPolynomial.MvpolyMatrixSubgroupDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_3620 (E aux_sym_6058)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure AuxStruct153 (G R : ℕ) : Prop where
  aux_sym_7269 : aux_sym_6058 R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem AuxStruct153.up {G R : ℕ} (h : AuxStruct153 G R) (k : ℕ) : AuxStruct153 G (E k R) := ⟨h.aux_sym_7269.E k, aux_sym_3620.aux_sym_8093 k h.lin, aux_sym_3620.aux_sym_8093 k h.sq⟩
theorem AuxStruct153.mono {G G' R : ℕ} (h : AuxStruct153 G R) (e : G' ≤ G) : AuxStruct153 G' R :=
  ⟨h.aux_sym_7269, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem AuxStruct153.aux_sym_73 {g r R : ℕ} (h : AuxStruct153 (g + r) R) : g ≤ R := by have := h.lin; omega
theorem AuxStruct153.r {g r R : ℕ} (h : AuxStruct153 (g + r) R) : r ≤ R := by have := h.lin; omega
theorem AuxStruct153.s {G R : ℕ} (h : AuxStruct153 G R) : G ≤ R := by have := h.lin; omega
theorem AuxStruct153.c {G R a b : ℕ} (h : AuxStruct153 G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem aux_sym_8258 {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := aux_sym_3620.aux_eq_lem_9873 a b R ▸ h

def auxDef_8290 : Prop := ∀ g R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ aux_sym_5808 g, ∃ γ : aux_sym_5458 g, AuxNs143 c (aux_sym_47 γ.1 τ)
def submoduleCardSumDef_3 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, aux_sym_6058 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def auxDef_2604 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, aux_sym_6058 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_5787 𝔩 T → aux_sym_1601 𝔩 N →
  ∃ (q : ℕ) (v₀ : aux_sym_8656 g r ℤ) (s₀ : AuxNs4330 r ℤ) (h_step_24355 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    aux_sym_8668 (aux_sym_175 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_24355 𝔩 ∧ aux_sym_237 g r ∈ h_step_24355.normalizer ∧
    (aux_sym_7570 𝔩 T → aux_sym_237 g r ∈ h_step_24355) ∧ AuxNs4273 (aux_decl_421 h_step_24355).toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 (aux_decl_233 h_step_24355) ((N + 2) ^ e) ∧
    AuxNs4273 (aux_decl_287 h_step_24355) ((N + 2) ^ e)
namespace aux_sym_7288
section
open aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
def mvpolySubgroupSubmonoidDef_3 : Prop := ∀ R₀ : ℕ, aux_sym_6058 R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (aux_sym_953 G (Option d) e)) (Γ : Subgroup (aux_sym_5458 G)) (f : complexDef_360 G → complexDef_360 G') (π : Γ →* aux_sym_5458 G'), 2 ≤ X → AuxNs32 X h →
  MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → IsConnected S → subgroupFinsetCardDef X S Γ → SubgroupComplexNormStruct2 S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β aux_sym_5201 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → AuxNs473 G e) (a : aux_sym_10005 G') (k : ℕ),
    MvpolySubgroupComplexStruct5 (mvpolyComplexDef_27 h) S Γ X s y n β aux_sym_5201 T ∧ (∀ u ∈ AuxNs14, ‖aux_sym_7026 s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → complexExpDef_3 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : complexDef_360 G' → complexDef_360 G''), AnalyticOnNhd ℂ F (aux_sym_7103 G') → Set.MapsTo F (aux_sym_7103 G') (aux_sym_7103 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace aux_sym_7279
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_10005 AuxNs1675 AuxStruct17 AuxStruct302 AuxNs457 Eqv auxDef_6215)
def auxDef_378 : Prop := ∀ g r, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ aux_sym_7103 (g + r), aux_decl_967 lam w ∈ aux_sym_10858 g r ∧
  (∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ → aux_decl_967 lam (auxDef_2809 γ w) = aux_sym_47 γ.1 (aux_decl_967 lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → aux_sym_5701 B (aux_sym_10930 w) → aux_sym_5701 (B ^ c) (aux_decl_967 lam w) ∧ aux_sym_1455 (B ^ c) (aux_decl_967 lam w)
def auxDef_3622 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ aux_sym_10858 g r, ∀ (γ : aux_sym_5458 (g + r)) (B : ℝ), 2 ≤ B → aux_sym_1455 B T → AuxNs3229 γ →
  auxDef_12497 c (aux_sym_47 γ.1 T) → aux_sym_5701 (B ^ e) γ.1 ∧ aux_sym_5701 (B ^ e) γ⁻¹.1
def auxDef_6230 : Prop := ∀ g r, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), AuxNs3239 N q v₀ s₀ 𝔥 B L 𝔮 →
    AuxNs4273 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : aux_sym_5458 (g + r)) (𝔮 h_step_15204 : Lie (g + r)), aux_sym_5701 N γ.1 → aux_sym_5701 N γ⁻¹.1 →
    aux_sym_9078.aux_sym_8668 (aux_sym_345 γ.1) 𝔮 h_step_15204 → AuxNs4273 h_step_15204.toSubmodule N → AuxNs4273 𝔮.toSubmodule ((N + 2) ^ e)
def auxDef_13299 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, aux_sym_6058 R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, AuxNs4273 U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, AuxNs4273 U N → x ∉ U → ∃ l : Matrix m n ℤ, aux_sym_5701 ((N + 2) ^ e) l ∧ aux_sym_297 l x ≠ 0 ∧
    ∀ y ∈ U, aux_sym_297 l y = 0
def auxDef_4697 : Prop := ∀ g r, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) τ (X : ℝ), 2 ≤ X → aux_sym_9078.aux_sym_7570 𝔥 τ →
  aux_sym_5701 X (aux_sym_822 τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → AuxNs196 g ℚ, (∀ x, AuxNs283 P x ∈ B) ∧ (∀ x ∈ B, AuxNs283 P x = x) ∧
    ∀ j k, aux_sym_5701 (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def auxDef_12000 : Prop := ∀ g r, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) (π : Γ →* aux_sym_5458 g) (𝒯 : Set (Bool → aux_sym_3628 g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, AuxStruct302 (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  aux_sym_9078.aux_sym_6091.AuxStruct242 π A B → AuxNs4273 𝔥.toSubmodule N → (∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T)) → aux_sym_2832.aux_sym_7570 𝔮 T₀ → (fun _ => aux_sym_358 T₀) ∈ 𝒯 →
  aux_sym_6115 B T₀ → (∀ γ, aux_sym_358 (aux_sym_47 (ρ γ).1 T₀) = aux_sym_47 (π γ).1 (aux_sym_358 T₀)) → (∀ γ, AuxNs457 A c γ → AuxNs6466 𝔮 B ε (aux_sym_47 (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, aux_sym_9078.aux_sym_7570 𝔥 (τ false)
def auxDef_2493 : Prop := ∀ g r, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : aux_sym_5458 (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  AuxNs3239 N q v₀ s₀ 𝔥 U L 𝔮 → aux_sym_2832.aux_sym_7570 𝔮 T₀ → AuxNs3229 γ → AuxNs6466 𝔮 B ε (aux_sym_47 γ.1 T₀) → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 (aux_sym_47 γ.1 T₀)) →
  (∀ x : AuxNs196 g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → aux_sym_345 (aux_sym_8626 γ.1) * x = x * aux_sym_345 (aux_sym_8626 γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 γ.1 T₀)
def complexDistExpDef_3 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : aux_sym_5458 (g + r)),
  SubmoduleSubmonoidComplexStruct c₀ ρ π 𝒯 A a lam Y → AuxNs3229 δ → aux_sym_5701 (Real.exp Y) (aux_sym_10930 (auxDef_2809 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ aux_decl_967 lam (a.β t) ∈ 𝒯 ∧
      aux_sym_10014 ⊥ (aux_sym_47 δ.1 (aux_decl_967 lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : aux_sym_5458 (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        aux_sym_1601 (aux_sym_10014 ⊥ (aux_decl_967 lam (a.β t))) N ∧ AuxNs4273 𝔮.toSubmodule N' ∧ AuxNs3229 γ ∧ aux_sym_5701 N' γ.1 ∧ aux_sym_5701 N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, AuxNs3239 N' q v₀ s₀ 𝔥 U L (aux_sym_10014 ⊥ (aux_sym_47 γ.1 (aux_sym_47 δ.1 (aux_decl_967 lam (a.β t)))))
def expDef_67 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, AuxStruct153 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : aux_sym_5458 (g + r)),
  SubmoduleSubmonoidComplexStruct c₀ ρ π 𝒯 A a lam Y → AuxNs3229 δ → aux_sym_5701 (Real.exp Y) (aux_sym_10930 (auxDef_2809 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_47 δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ T) P
end aux_sym_7279
end aux_sym_7288
end aux_sym_2832
