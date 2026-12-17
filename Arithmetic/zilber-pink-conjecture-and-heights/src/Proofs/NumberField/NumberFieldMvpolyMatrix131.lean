import Proofs.IntermediateField.IntermediateFieldMvpolyPoly19
import Proofs.NumberField.NumberFieldMatrixFinrank10
import Proofs.MvPolynomial.MvpolyMatrixDet114

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 complexExpDef_3 aux_sym_907 aux_sym_81 aux_sym_68 AuxStruct302)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def submoduleDef_146 (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def aux_sym_10014 (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) : Lie (g + r) := (aux_sym_2974 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | auxDef_2505 A}
def numberFieldFinrankDef_75 (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def auxDef_1879 : Prop := ∀ g, AuxNs1460 (numberFieldFinrankDef_75 g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, aux_sym_8606 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ finsetCardDef_52 U) ∧ numberFieldFinrankDef_75 (g + g) M
def aux_sym_7490 {G : ℕ} (L : ℕ) (𝔥 h_step_36266 : Lie G) (u : AuxNs196 G ℤ) : Prop :=
  ∀ A, aux_sym_345 A ∈ 𝔥 → ∃ B, aux_sym_345 B ∈ h_step_36266 ∧ AuxNs1940 L (u * A) (B * u)
def AuxNs5404 {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : AuxNs196 G ℤ) : Prop := ∀ A, aux_sym_345 A ∈ 𝔥 → ∃ B, aux_sym_345 B ∈ 𝔥 ∧ AuxNs1940 L (N * A - A * N) B
def finrankDef_41 : Prop := ∀ g r σ (T T' : aux_sym_3628 (g + r)) u (𝔲 : Sub r), RingHomComplexStruct2 σ T T' u → aux_sym_9860 𝔲 →
  Module.finrank ℚ (aux_sym_10014 𝔲 T) = Module.finrank ℚ (aux_sym_10014 𝔲 T') ∧ ∀ L, 0 < L → aux_sym_7490 L (aux_sym_10014 𝔲 T) (aux_sym_10014 𝔲 T') (u L)
def AuxNs200 (N : ℕ) (T : aux_sym_3628 (g + r)) : Prop := ∃ (e : AuxNs196 g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ aux_sym_5701 (N ^ 2) e ∧ aux_sym_5701 (N ^ 2) v₀ ∧ auxDef_7669 𝔨 ∧
  AuxNs4273 𝔨.toSubmodule N ∧ AuxNs4273 B N ∧ (∀ A ∈ 𝔨, aux_sym_345 e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, aux_sym_345 e * b = N • b ∧ aux_sym_241 0 0 b 0 ∈ aux_sym_2974 (submoduleDef_146 r) T) ∧ toR (aux_sym_345 e) * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔨 ∧
  toR (aux_sym_345 e) * aux_sym_4028 T - v₀.map Int.cast ∈ aux_sym_9204 ℝ B ∧ aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T) ⊆ aux_sym_9078.aux_sym_179 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) (aux_sym_358 T) ∧
  ∃ τ' ∈ aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T), τ' ≠ aux_sym_358 T
def auxDef_13032 (X : ℝ) (T : aux_sym_3628 (g + r)) : Prop := ∃ (γ : aux_sym_5458 (g + r)) (N : ℕ), AuxNs3229 γ ∧ (N : ℝ) ≤ X ∧ AuxNs200 N (aux_sym_47 γ.1 T)
def numberFieldDef_75 : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y,
  aux_sym_7939 M T k y → aux_sym_7418 k (fun O => ¬ complexDef_463 M T O) (ht y / A + A ^ c) ∨ auxDef_13032 (A ^ c) T

def aux_sym_2578 (L : ℕ) (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (y : AuxStruct24 (g + r)) : ℂ :=
  aux_sym_376 T (fun i => (y i : ℚ) / (4 * L)) / aux_sym_2832.co M T (none, c₀)
def aux_sym_5109 (L : ℕ) (y : AuxStruct24 (g + r)) : Prop := ∃ (o : aux_sym_6554 r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * aux_sym_317 o j
def aux_sym_8115 (L : ℕ) (y : AuxStruct24 (g + r)) : Prop := ∃ a, aux_sym_5109 L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def aux_decl_220 (η : AuxStruct24 g) : AuxStruct24 (g + r) := Sum.elim η 0 ∘ (aux_sym_7858 g r).symm
structure aux_sym_6957 (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : aux_sym_3063 g r M → Fin m)
abbrev aux_sym_7292 (g r M : ℕ) := (Finset (aux_sym_3063 g r M) × aux_sym_3063 g r M) ⊕ (Finset (aux_sym_3063 g r M) × (aux_sym_3063 g r M → ℕ) × aux_sym_6119 g M)
def finsetDef_90 (U : Finset (aux_sym_3063 g r M)) : Prop := (∃ U₀, finsetCardDef_52 U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : aux_sym_6957 g r M m) (C X : ℕ) (ξ : Fin m → F) : aux_sym_7292 g r M → Prop
  | .inl (U, c₁) => finsetDef_90 U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, finsetDef_90 U ∧ Disjoint U Z) ∧ (∃ b : AuxStruct24 g, ∀ c, aux_sym_9078.aux_sym_6091.AuxNs2220 b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1)| ≤ N₀
def aux_sym_6738 (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) (T T' : aux_sym_3628 (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ aux_sym_10858 g r ∧ T' ∈ aux_sym_10858 g r ∧ aux_sym_2832.co M T (none, c₀) ≠ 0 ∧ aux_sym_2832.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = aux_sym_7288.aux_sym_9820 M ∧
    ∀ c, ξ (I.u c) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : AuxNs196 (g + r) ℤ → Prop) (ω z : F) (U U' : AuxStruct24 (g + r) → F) (O : ValuationSubring F)
def AuxNs297 (a : AuxNs196 (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, aux_sym_8115 L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def AuxStruct23 (M : ℕ) (γ : aux_sym_5458 (g + r)) : Prop := γ ∈ aux_sym_5353 g r M ∧ AuxNs1940 32 (aux_sym_8626 γ.1) 1
def aux_sym_9697 (M : ℕ) : Prop := ∃ γ, AuxStruct23 M γ ∧ AuxNs297 L ω U U' O γ.1
def aux_sym_7762 (N : AuxNs196 (g + r) ℤ) : Prop :=
  aux_sym_4569 L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def auxDef_6034 (a : AuxStruct24 (g + r)) (η : AuxStruct24 g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • aux_decl_220 η)) ^ D = O.valuation z ^ k
def aux_sym_10966 (N : AuxNs196 (g + r) ℤ) (s : ℤ) (a : AuxStruct24 (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * aux_sym_251 (N *ᵥ a) a) = D * L * b
def AuxStruct26 : aux_sym_7292 g r M → Prop
  | .inl _ => ∃ γ, AuxStruct23 M γ ∧ AuxNs297 L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ aux_sym_7762 L N ∧ 𝓗 N ∧ ∀ a, aux_sym_5109 L a → ∃ η D k, auxDef_6034 L z U' O a η D k ∧ aux_sym_10966 L N s a D k
def aux_sym_10006 : aux_sym_7292 g r M → Prop
  | .inl _ => ∀ γ, AuxStruct23 M γ → AuxNs297 L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ aux_sym_7762 L N ∧ 𝓗 N ∧ ∀ a η D k, aux_sym_5109 L a → auxDef_6034 L z U' O a η D k → aux_sym_10966 L N s a D k
end
def aux_decl_241 (L : ℕ) (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) : aux_sym_7292 g r M → AuxNs196 (g + r) ℤ → Prop
  | .inl _ => aux_sym_7490 L (aux_sym_10014 𝔲 T) (aux_sym_10014 𝔲 T')
  | .inr _ => AuxNs5404 L (aux_sym_10014 (submoduleDef_146 r) T')
def AuxStruct21 (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : aux_sym_3628 (g + r)) : aux_sym_7292 g r M → Prop
  | .inl _ => auxDef_11161 𝔲 Y T T' ∧ ∃ 𝔫, aux_sym_2832.aux_sym_5787 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ aux_sym_1601 𝔫 B ∧
      aux_sym_2832.aux_sym_179 𝔫 T' ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T') T' ∧ T ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔫 T')
  | .inr _ => auxDef_13032 Y T'
def numberFieldFinrankAlgHomDef_13 : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) t
  (T T' : aux_sym_3628 (g + r)) (𝔲 : Sub r) (k : AuxStruct297) [NumberField k] (y : Fin m → k), aux_sym_6738 I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → aux_sym_9860 𝔲 → Module.finrank ℚ (aux_sym_10014 𝔲 T) = Module.finrank ℚ (aux_sym_10014 𝔲 T') → AuxStruct21 𝔲 (P ^ c) B T T' t ∨
    aux_sym_7418 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → aux_sym_10006 (l ^ n) (aux_decl_241 (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (aux_sym_2578 (l ^ n) c₀ T)
          (aux_sym_2578 (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev aux_sym_4202 (g r : ℕ) := (g + g) + (r + r)
def aux_sym_9982 (j : Bool) (i : Fin (g + r)) : Fin (aux_sym_4202 g r) := aux_sym_6586 g r g r (cond j (.inr i) (.inl i))
def aux_sym_2646 (j : Bool) (v : complexDef_360 (aux_sym_4202 g r)) : aux_sym_3628 (g + r) := (sym v).submatrix (aux_sym_9982 j) (aux_sym_9982 j)
structure aux_sym_8690 {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (aux_sym_953 (aux_sym_4202 g r) d e))
    (Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))) (ρ : Bool → Γ →* aux_sym_5458 (g + r)) : Prop where
  size : AuxNs32 X h
  aux_sym_5928 : MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ
  conn : IsConnected S
  aux_sym_7739 : ∀ p ∈ S, sym p.2.1 ∈ aux_sym_10858 (g + g) (r + r) ∧ sym p.2.1 = aux_sym_2836 (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = aux_sym_5776 (ρ false γ).1 (ρ true γ).1 ∧ AuxNs1940 4 γ.1.1 1 ∧ ∀ j, AuxNs3229 (ρ j γ)
  fld_984 : subgroupFinsetCardDef X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((aux_sym_9323 (aux_sym_2646 j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (mvpolyComplexDef_27 h)‖ →
    ∀ j i i', |(aux_sym_9323 (aux_sym_2646 j p.2.1) i i').im| ≤ C * R
  aux_sym_4329 : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complexExpDef_3 Z p.1 → (∃ N : ℕ, aux_sym_1601 (aux_sym_10014 ⊥ (sym p.2.1 : aux_sym_3628 (aux_sym_4202 g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : aux_sym_5458 (g + r), AuxNs3229 α ∧ aux_sym_5701 (Real.exp ((X + Z) ^ c₀)) (aux_sym_8744 (aux_sym_47 α.1 (aux_sym_2646 j p.2.1)))
def complexTendstoNhdsDef (β : ℂ → aux_sym_3628 (g + r)) (b : aux_sym_3628 (g + r)) : Prop := b ∈ aux_sym_10858 g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def complexFrequentlyFilterDef (β : ℂ → aux_sym_3628 (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : aux_sym_5458 (g + r), AuxNs3229 γ ∧ aux_sym_5701 B (aux_sym_8744 (aux_sym_47 γ.1 (β (y * I))))
structure aux_sym_4373 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (aux_sym_953 (aux_sym_4202 g r) (Option d) e))
    (Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))) (ρ : Bool → Γ →* aux_sym_5458 (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → AuxNs473 (aux_sym_4202 g r) e) (aux_sym_5201 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ AuxNs14, MvPolynomial.eval (aux_sym_7026 s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  aux_sym_1028 : ∀ i, AuxNs364 S s y (β i)
  all : ∀ β', AuxNs364 S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β i u)
  aux_sym_7575 : ∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 s y u, q) ∈ S → ∃ β', AuxNs364 S s y β' ∧ β' u = q
  aux_sym_5201 : ∀ i, 0 < aux_sym_5201 i ∧ (aux_sym_5201 i : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β i (u + aux_sym_5201 i) = aux_sym_5466 (T i).1 (β i u)
  aux_sym_3790 : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ aux_sym_2941 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (complexFrequentlyFilterDef (fun u => aux_sym_2646 j (β i u).1) → ∃ b, complexTendstoNhdsDef (fun u => aux_sym_2646 j (β i u).1) b) ∧
    (aux_sym_8626 (ρ j (T i)).1 = 1 → ∃ b ∈ aux_sym_5808 g, Tendsto (fun y : ℝ => aux_sym_358 (aux_sym_2646 j (β i (y * I)).1)) atTop (𝓝 b))
def aux_sym_7835 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* aux_sym_5458 (g + r)) (κ : aux_sym_5458 (g + r)) (R γ : Γ) : aux_sym_7292 g r M → AuxNs196 (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def AuxNs2139 {G : ℕ} (l : ℕ) (b : Bool) (x y : AuxNs196 G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ AuxNs1940 l x (s • y)
def aux_sym_10325 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* aux_sym_5458 (g + r)) (β : ℂ → complexDef_360 (aux_sym_4202 g r)) (κ : aux_sym_5458 (g + r)) (R : Γ) : aux_sym_7292 g r M → Prop
  | .inl _ => AuxStruct23 M κ ∧ ∃ b, complexTendstoNhdsDef (fun u => aux_sym_2646 false (β u)) b ∧ complexTendstoNhdsDef (fun u => aux_sym_2646 true (β u)) (aux_sym_47 κ.1 b)
  | .inr _ => aux_sym_8626 (ρ true R).1 ≠ 1
def mvpolyFinrankPrimeDef_2 : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (aux_sym_4202 g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → aux_sym_8690 c₀ X h S Γ ρ →
  ∃ s y n β aux_sym_5201 T, aux_sym_4373 (mvpolyComplexDef_27 h) S Γ ρ X s y n β aux_sym_5201 T ∧ ∀ (K : ℕ) (κ : Fin n → aux_sym_5458 (g + r)) (t : aux_sym_7292 g r M), ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧
    (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, aux_sym_9860 𝔲 →
      Module.finrank ℚ (aux_sym_10014 𝔲 (aux_sym_2646 false p.2.1)) = Module.finrank ℚ (aux_sym_10014 𝔲 (aux_sym_2646 true p.2.1)) →
      AuxStruct21 𝔲 (X ^ c) B (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        aux_sym_10325 ρ (fun u => (β i u).1) (κ i) (T i) t → aux_sym_907 K c fun γ : Γ => ∃ γ', AuxNs2139 l t.isLeft (aux_sym_7835 ρ (κ i) (T i) γ t)
          (aux_sym_7835 ρ (κ i) (T i) γ' t) ∧ aux_decl_241 (l ^ n₀) 𝔲 (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) t (aux_sym_7835 ρ (κ i) (T i) γ' t)
end aux_sym_2832.aux_sym_7288
