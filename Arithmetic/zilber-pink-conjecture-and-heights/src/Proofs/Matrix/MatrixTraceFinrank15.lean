import Proofs.NumberField.NumberFieldMatrixTrace7
import Proofs.NumberField.NumberFieldMvpolyMatrix118

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_13032 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def aux_sym_10647 {m n : Type} (D : ℕ) (α : Matrix m n ℚ) : Prop := 0 < D ∧ ∃ A : Matrix m n ℤ, A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def aux_sym_10453 {m n : Type} (X : ℕ) (α : Matrix m n ℚ) : Prop := ∃ (D : ℕ) (A : Matrix m n ℤ), 0 < D ∧ D ≤ X ∧
  (∀ i j, |A i j| ≤ X) ∧ A.map (Int.cast : ℤ → ℚ) = (D : ℚ) • α
def aux_sym_92 (r : ℕ) : Matrix (Fin (r + r)) (Fin r) ℤ := (1 : Matrix (Fin r) (Fin r) ℤ).submatrix (Fin.addCases id id) id
def aux_sym_4711 (T₀ : aux_sym_3628 (g₀ + r)) (T₁ : aux_sym_3628 (g₁ + r)) : aux_sym_3628 ((g₀ + g₁) + r) := pull ((aux_sym_92 r).map Int.cast) (aux_sym_2836 T₀ T₁)
def ih (r : ℕ) (f : Fin g₀ → Fin g) : Fin (g₀ + r) → Fin (g + r) :=
  Fin.addCases (fun i => Fin.castAdd r (f i)) (Fin.natAdd g)
def aux_decl_62 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : Matrix (aux_sym_6975 g) (aux_sym_6975 g₀) R := (1 : AuxNs196 g R).submatrix id (Sum.map f f)
def up {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : AuxNs196 g₀ R) : AuxNs196 g R := aux_decl_62 R f * A * (aux_decl_62 R f)ᵀ
def aux_sym_9600 (f : Fin g₀ → Fin g) (𝔩 : Lie g₀) : Lie g := LieSubalgebra.lieSpan ℚ _ (up f '' (𝔩 : Set (AuxNs196 g₀ ℚ)))
def aux_sym_5049 {R : Type} (w : aux_sym_2832.aux_sym_8656 g r R) : aux_sym_6975 g × Fin r → R := fun p => w p.1 p.2
def AuxNs61 (τ : aux_sym_3628 g) (D : ℕ) (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ) : Prop := 0 < D ∧ P * P = (D : ℤ) • P ∧
  Pᵀ * aux_sym_2926 (Fin r) (J (Fin g) ℤ) = aux_sym_2926 (Fin r) (J (Fin g) ℤ) * P ∧ aux_sym_2859.aux_sym_3395 P ∈ aux_sym_2859.aux_decl_845 (aux_sym_2926 (Fin r) (aux_sym_822 τ))
def aux_sym_4831 (D : ℕ) (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ) (w : aux_sym_2832.aux_sym_8656 g r ℚ) : Prop := aux_sym_2859.aux_sym_3395 P *ᵥ aux_sym_5049 w = (D : ℚ) • aux_sym_5049 w
def aux_sym_3755 (M : ℕ) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) : Prop := T ∈ aux_sym_10858 g r ∧ FiniteDimensional ℚ k ∧ aux_sym_7288.aux_sym_9820 M ∈ k ∧ aux_sym_9152 k (co M T)
def submoduleDef_97 (Y : ℕ) (𝔨 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (L : Sub r) : Prop :=
  AuxNs2322 𝔨 B L ∧ AuxNs4273 𝔨.toSubmodule Y ∧ AuxNs4273 B Y ∧ AuxNs4273 L Y
def AuxNs2423 (𝔨 : Lie g₁) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g₁ r ℚ)) (L : Sub r) (T : aux_sym_3628 ((g₀ + g₁) + r)) : Prop :=
  aux_sym_2832.aux_sym_179 (aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_364 T) T
def auxDef_8117 (Y : ℕ) (T : aux_sym_3628 ((g₀ + g₁) + r)) : Prop := ∃ (α : AuxNs196 ((g₀ + g₁) + r) ℚ) (D : ℕ), ∃ T₀ ∈ aux_sym_10858 g₀ r,
  ∃ T₁ ∈ aux_sym_10858 g₁ r, ∃ 𝔨 B L, aux_decl_405 α ∧ aux_sym_10647 D α ∧ D ≤ Y ∧ complexDef_601 α T = aux_sym_4711 T₀ T₁ ∧ submoduleDef_97 Y 𝔨 B L ∧ aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_358 T₁) ∧
    aux_sym_4028 T₁ ∈ aux_sym_9204 ℝ B ∧ AuxNs2423 𝔨 B L (aux_sym_4711 T₀ T₁)

def auxDef_11408 : Prop := ∀ g, ∃ c : ℕ, ∀ (X : ℕ) (ε : AuxNs196 g ℚ), aux_sym_10453 X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, aux_sym_10453 ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : aux_sym_6975 g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def auxDef_7438 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α : AuxNs196 (g + r) ℚ) D, aux_decl_405 α → aux_sym_10647 D α → ∃ γ, AuxNs3229 γ ∧ aux_sym_10453 ((D + 2) ^ c) (aux_sym_345 γ.1 * α)
def auxDef_10855 : Prop := ∀ g r, ∃ c : ℕ, ∀ (α α' : AuxNs196 (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', aux_decl_405 α → aux_decl_405 α' → aux_sym_10647 D α →
  aux_sym_10647 D α' → aux_sym_9860 𝔲 → auxDef_11161 𝔲 Y T T' → auxDef_11161 𝔲 ((D + Y + 2) ^ c) (complexDef_601 α T) (complexDef_601 α' T')
def auxDef_4278 : Prop := ∀ r, ∃ c : ℕ, ∀ (L : Sub r) (Y : ℕ), aux_sym_9860 L → AuxNs4273 L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → AuxNs4330 r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : AuxNs4330 r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ aux_sym_9204 K L
def auxDef_3040 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (Y : ℕ), AuxNs4273 B Y →
  (∀ w ∈ B, aux_sym_822 τ * aux_sym_4062 w ∈ aux_sym_9204 ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ AuxNs61 τ D P ∧ ∀ w, w ∈ B ↔ aux_sym_4831 D P w
def auxDef_4493 : Prop := ∀ g r, ∃ c : ℕ, ∀ τ ∈ aux_sym_5808 g, ∀ D (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ), AuxNs61 τ D P →
  ∃ (γ : aux_sym_5458 g) (𝔨 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)), aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_47 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    AuxNs4273 𝔨.toSubmodule ((D + 2) ^ c) ∧ AuxNs4273 B ((D + 2) ^ c) ∧ ∀ w : aux_sym_2832.aux_sym_8656 g r ℚ, aux_sym_345 γ.1 * w ∈ B ↔ aux_sym_4831 D P w
def matrixDef_252 : Prop := ∀ g r σ (τ τ' : aux_sym_3628 g) u D (P : Matrix (aux_sym_6975 g × Fin r) (aux_sym_6975 g × Fin r) ℤ), AuxNs1714 σ τ τ' u → AuxNs61 τ D P →
  ∃ P', AuxNs61 τ' D P' ∧ ∀ N : ℕ, 0 < N → aux_sym_6091.aux_sym_4569 N (aux_sym_2926 (Fin r) (u N) * P - P' * aux_sym_2926 (Fin r) (u N))
def auxDef_12506 : Prop := ∀ g r, ∃ c : ℕ, ∀ σ (T T' : aux_sym_3628 (g + r)) u (Y : ℕ) 𝔨 B L, RingHomComplexStruct2 σ T T' u → submoduleDef_97 Y 𝔨 B L →
  aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T → ∃ β D h_step_22272 B', aux_decl_405 β ∧ aux_sym_10647 D β ∧ D ≤ (Y + 2) ^ c ∧ submoduleDef_97 ((Y + 2) ^ c) h_step_22272 B' L ∧
    aux_sym_2832.aux_sym_7570 (mk true h_step_22272 B' L) (complexDef_601 β T')
def auxDef_13684 : Prop := ∀ g₀ g₁, ∀ τ₀ ∈ aux_sym_5808 g₀, ∀ τ₁ ∈ aux_sym_5808 g₁, ∀ y : aux_sym_6975 (g₀ + g₁) → ℝ,
  auxDef_4665 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ₀ 0 0 τ₁)) y =
    auxDef_4665 τ₀ (y ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) * auxDef_4665 τ₁ (y ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))
def AuxStruct134 : Prop := ∀ g₀ g r (f : Fin g₀ → Fin g), Function.Injective f → Function.Injective (ih r f) ∧
  (∀ (R : Type) [CommRing R], (aux_decl_62 R f)ᵀ * aux_decl_62 R f = 1 ∧ J (Fin g) R * aux_decl_62 R f = aux_decl_62 R f * J (Fin g₀) R ∧
    ∀ j, aux_decl_62 R (ih r f) *ᵥ low R g₀ j = low R g j) ∧
  (∀ (R : Type) [Field R] c a (v : aux_sym_2832.aux_sym_8656 g₀ r R) S, up (ih r f) (aux_sym_241 c a v S) = aux_sym_241 c (up f a) (aux_decl_62 R f * v) S) ∧
  ∀ 𝔩 : Lie g₀, (∀ A, A ∈ aux_sym_9600 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀) ∧ ∀ Y, Y ∈ aux_sym_2832.aux_sym_13 (aux_sym_9600 f 𝔩) ↔ ∃ Y₀ ∈ aux_sym_2832.aux_sym_13 𝔩, Y = up f Y₀
def aux_sym_6401 : Prop := ∀ g₀ g₁ r, (∀ T₀ ∈ aux_sym_10858 g₀ r, ∀ T₁ ∈ aux_sym_10858 g₁ r, aux_sym_4711 T₀ T₁ ∈ aux_sym_10858 (g₀ + g₁) r ∧
    aux_sym_822 (aux_sym_358 (aux_sym_4711 T₀ T₁)) = up (Fin.castAdd g₁) (aux_sym_822 (aux_sym_358 T₀)) + up (Fin.natAdd g₀) (aux_sym_822 (aux_sym_358 T₁)) ∧
    aux_sym_4028 (aux_sym_4711 T₀ T₁) = aux_decl_62 ℝ (Fin.castAdd g₁) * aux_sym_4028 T₀ + aux_decl_62 ℝ (Fin.natAdd g₀) * aux_sym_4028 T₁ ∧ aux_sym_9323 (aux_sym_4711 T₀ T₁) = aux_sym_9323 T₀ + aux_sym_9323 T₁ ∧
    aux_sym_8744 (aux_sym_4711 T₀ T₁) = up (ih r (Fin.castAdd g₁)) (aux_sym_8744 T₀) + up (ih r (Fin.natAdd g₀)) (aux_sym_8744 T₁) - I • aux_sym_2832.toC (aux_sym_237 (g₀ + g₁) r) ∧
    (∀ S : aux_sym_3628 r, S.IsSymm → aux_sym_4711 (T₀ + aux_sym_161 g₀ S) (T₁ + aux_sym_161 g₁ (-S)) = aux_sym_4711 T₀ T₁) ∧
    (∀ M o (c : aux_sym_6119 (g₀ + g₁) M), co M (aux_sym_4711 T₀ T₁) (o, c) = co M T₀ (o, c ∘ Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁)) *
      co M T₁ (o, c ∘ Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀))) ∧
    ∀ β D, aux_decl_405 β → aux_sym_10647 D β → ∃ β', aux_decl_405 β' ∧ aux_sym_10647 D β' ∧ complexDef_601 β' (aux_sym_4711 T₀ T₁) = aux_sym_4711 T₀ (complexDef_601 β T₁)) ∧
  ∀ T ∈ aux_sym_10858 (g₀ + g₁) r, aux_sym_822 (aux_sym_358 T) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * aux_sym_822 (aux_sym_358 T) →
    ∃ T₀ ∈ aux_sym_10858 g₀ r, ∃ T₁ ∈ aux_sym_10858 g₁ r, T = aux_sym_4711 T₀ T₁
def submoduleDef_136 : Prop := ∀ g r (T : aux_sym_3628 (g + r)) 𝔨 B L, AuxNs2322 𝔨 B L → aux_sym_2832.aux_sym_5787 (mk false 𝔨 B L) T →
  L ≤ Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = aux_sym_6869 b b'} → (∀ b ∈ B, aux_sym_241 0 0 b 0 ∈ aux_sym_2974 (submoduleDef_146 r) T) →
  aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T) ⊆ aux_sym_9078.aux_sym_179 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) (aux_sym_358 T) → aux_sym_2832.aux_sym_179 (mk false 𝔨 B L) T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_364 T) T
def aux_sym_349 : Prop := ∀ g r, ∃ c : ℕ, ∀ X : ℝ, ∀ T ∈ aux_sym_10858 g r, auxDef_13032 X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ auxDef_8117 Y (h ▸ T : aux_sym_3628 ((g₀ + g₁) + r))
def auxDef_1430 : Prop := ∀ g, AuxNs1460 fun M => ∀ r (T : aux_sym_3628 (g + r)) k σ, aux_sym_3755 M T k → aux_sym_2594.aux_sym_4831 k σ → ∃ u, RingHomComplexStruct2 σ T T u
def aux_sym_7776 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) k α D, aux_sym_3755 M T k → aux_decl_405 α → aux_sym_10647 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ aux_sym_3755 M (complexDef_601 α T) k' ∧
    complexDef_631 (co M (complexDef_601 α T)) ≤ (D + 2) ^ c * (complexDef_631 (co M T) + 1)
def auxDef_8112 : Prop := ∀ g₁, AuxNs1460 fun M => ∀ g₀ r, ∃ c : ℕ, ∀ T₀ ∈ aux_sym_10858 g₀ r, ∀ T₁ ∈ aux_sym_10858 g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  aux_sym_3755 M (aux_sym_4711 T₀ T₁) k → submoduleDef_97 Y 𝔨 B L → aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_358 T₁) → aux_sym_4028 T₁ ∈ aux_sym_9204 ℝ B → ∃ (S : aux_sym_3628 r) (k' : AuxStruct297), S.IsSymm ∧
    aux_sym_9323 T₁ - S ∈ aux_sym_9204 ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ aux_sym_3755 M (T₀ + aux_sym_161 g₀ S) k' ∧
    complexDef_631 (co M (T₀ + aux_sym_161 g₀ S)) ≤ (Y + 2) ^ c * (complexDef_631 (co M (aux_sym_4711 T₀ T₁)) + 1)
def auxDef_1935 : Prop := ∀ g₀ g₁ r (T₀ h_step_15948 : aux_sym_3628 (g₀ + r)) (T₁ T₁' : aux_sym_3628 (g₁ + r)) (N : ℕ) (Y : ℝ) 𝔨 B h_step_22272 B' (L 𝔲 : Sub r),
  submoduleDef_97 N 𝔨 B L → submoduleDef_97 N h_step_22272 B' L → aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T₁ → aux_sym_2832.aux_sym_7570 (mk true h_step_22272 B' L) T₁' → aux_sym_9860 𝔲 →
  AuxNs2423 𝔨 B L (aux_sym_4711 T₀ T₁) → auxDef_11161 (𝔲 ⊔ L) Y h_step_15948 T₀ → auxDef_11161 𝔲 (N + Y) (aux_sym_4711 h_step_15948 T₁') (aux_sym_4711 T₀ T₁)

def auxDef_10830 : Prop := Ext → auxDef_7438
def auxDef_13784 : Prop := Ext → auxDef_5463 → auxDef_7438 → auxDef_10855
def auxDef_7595 : Prop := Ext → auxDef_4278
def auxDef_12603 : Prop := Ext → auxDef_3040
def auxDef_5297 : Prop := Ext → auxDef_4493
def auxDef_12511 : Prop := Ext → matrixDef_252
def auxDef_3882 : Prop := Ext → auxDef_4278 → auxDef_3040 → auxDef_4493 → matrixDef_252 → auxDef_12506
def auxDef_7695 : Prop := Ext → AuxStruct134
def auxDef_2421 : Prop := Ext → auxDef_5463 → auxDef_13684 → AuxStruct134 → aux_sym_6401
def auxDef_10652 : Prop := Ext → submoduleDef_136
def auxDef_8352 : Prop := Ext → auxDef_11408 → AuxStruct134 → aux_sym_6401 → submoduleDef_136 → aux_sym_349
def auxDef_9372 : Prop := Ext → auxDef_1430
def auxDef_4633 : Prop := Ext → auxDef_6 → AuxNs474 → aux_sym_6067 → aux_sym_5841 → auxDef_1430 → numberFieldFinrankFinsetDef_15 → aux_sym_7776
def auxDef_1569 : Prop := Ext → auxDef_6 → AuxNs474 → aux_sym_6067 → auxDef_3040 → aux_sym_5841 → auxDef_1430 → numberFieldFinrankFinsetDef_15 → traceFinrankDef_2
def auxDef_14050 : Prop := Ext → auxDef_6 → AuxNs474 → auxDef_4278 → aux_sym_6401 → traceFinrankDef_2 → auxDef_8112
def auxDef_2457 : Prop := Ext → auxDef_2417 → auxDef_5463 → AuxStruct134 → aux_sym_6401 → auxDef_1935
def auxDef_8889 : Prop := Ext → auxDef_7251 → auxDef_6 → auxDef_10855 → auxDef_12506 → aux_sym_6401 → aux_sym_349 → aux_sym_7776 → auxDef_8112 → auxDef_1935 → numberFieldFinrankRingHomDef_39
end aux_sym_2832.aux_sym_6662
