import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly29
import Proofs.NumberField.NumberFieldMvpolyMatrix118

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex aux_sym_9078 NumberField Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 complexExpDef_3 aux_sym_907 aux_sym_81 AuxStruct302 AuxNs457 auxDef_9977 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure SumStruct3 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxStruct24 (g + r) → F) : Prop where
  pure : aux_sym_9078.aux_sym_6091.aux_sym_10109 h ζ fun a => u (aux_decl_220 a)
  even : ∀ a, u (-a) = u a
  aux_sym_5201 : ∀ a n, u (a + (2 * h) • aux_decl_220 n) = ζ (4 * h ^ 2 * aux_sym_178 n + 2 * h * aux_sym_251 (aux_decl_220 n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (aux_sym_251 (low ℤ g j) a) * u a
  aux_sym_4782 : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : aux_sym_6975 g → Fin 2,
    ζ (2 * h * aux_sym_251 y (aux_decl_220 (aux_sym_106 e))) * (u (a + y + h • aux_decl_220 (aux_sym_106 e)) * u (b + y + h • aux_decl_220 (aux_sym_106 e)) * u (c + y + h • aux_decl_220 (aux_sym_106 e)) *
      u (d + y + h • aux_decl_220 (aux_sym_106 e)))
  nz : ∀ a, ∃ e, u (a + h • aux_decl_220 e) ≠ 0
def auxDef_1105 : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ aux_sym_10858 g r, SumStruct3 h (aux_sym_10798 h) fun a => aux_sym_376 T fun i => (a i : ℚ) / (2 * h)
def AuxNs51 (L : ℕ) (a : AuxNs196 (g + r) ℤ) : Prop := AuxNs1940 32 (aux_sym_8626 a) 1 ∧
  AuxNs1940 (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (aux_sym_7858 g r (.inl i)) (.inr (Fin.natAdd g j))
def AuxStruct77 (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (aux_sym_3063 g r M), finsetDef_90 U ∧ ∀ c ∈ U, O.valuation (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) = 1
def complexDef_72 : Prop := ∀ g r M (L : ℕ) (c₀ : aux_sym_6119 g M), 64 ∣ M → Odd L → ∀ T ∈ aux_sym_10858 g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : AuxNs196 (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → AuxStruct77 c₀ T O → AuxNs51 L a → AuxNs51 L b →
  (∀ x, aux_sym_8115 L x → O.valuation (aux_sym_2578 L c₀ T (a *ᵥ x) - κ * aux_sym_2578 L c₀ T (b *ᵥ x)) < 1) → AuxNs1940 L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, aux_sym_8115 L x → aux_sym_2578 L c₀ T (a *ᵥ x) = κ * aux_sym_2578 L c₀ T (b *ᵥ x))
def ringHomComplexDef_50 : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : aux_sym_6119 g M), ∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r,
  aux_sym_2832.co M T (none, c₀) ≠ 0 → σ (aux_sym_7288.aux_sym_9820 M) = aux_sym_7288.aux_sym_9820 M → (∀ c, σ (F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T c) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T' c) →
  ∃ u, RingHomComplexStruct2 σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (aux_sym_10798 (2 * L) 1) = aux_sym_10798 (2 * L) 1 → AuxNs51 L (u N)) ∧
    ∀ a, σ (aux_sym_2578 L c₀ T a) = aux_sym_7288.aux_sym_9820 M ^ k * aux_sym_2578 L c₀ T' (u N *ᵥ a)
def auxDef_5434 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : aux_sym_6119 g M) (γ : aux_sym_5458 (g + r)), γ ∈ aux_sym_5353 g r M → AuxNs1940 4 (aux_sym_8626 γ.1) 1 → AuxStruct23 M γ ∧
  (∀ L, AuxNs51 L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, aux_sym_2578 L c₀ T a = aux_sym_7288.aux_sym_9820 M ^ k * aux_sym_2578 L c₀ (aux_sym_47 γ.1 T) (γ.1 *ᵥ a)) ∧
    (AuxNs1940 (32 * L ^ 2 * M ^ 2) γ.1 1 → aux_sym_2578 L c₀ (aux_sym_47 γ.1 T) = aux_sym_2578 L c₀ T)
def complexDef_368 : Prop := ∀ g r M m, Lw g M → ∀ (I : aux_sym_6957 g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  aux_sym_6738 I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → aux_sym_9860 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → AuxNs3849 O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    aux_sym_10006 L (aux_decl_241 L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (aux_sym_2578 L c₀ T) (aux_sym_2578 L c₀ T') O (.inl a : aux_sym_7292 g r M)
def numberFieldPrimeComplexDef_2 : Prop := ∀ g r M, Lw g M → ∀ (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), aux_sym_7939 M T k y → aux_sym_2832.co M T (none, c₀) ≠ 0 → aux_sym_9860 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ aux_sym_7762 (l ^ n) N ∧ AuxNs5404 (l ^ n) (aux_sym_10014 𝔲 T) N ∧
    ∀ a η D j, auxDef_6034 (l ^ n) z (aux_sym_2578 (l ^ n) c₀ T) O a η D j → aux_sym_10966 (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure aux_sym_9917 (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → AuxStruct24 (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : aux_sym_3628 (g + r))
def aux_sym_9917.aux_sym_2406 (G : aux_sym_9917 g r 𝕃) (c₀ : aux_sym_6119 g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : aux_sym_3628 (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = aux_sym_10798 (2 * L) k) ∧ ∀ a, aux_sym_8115 L a →
    φ (w ^ e * G.U L a) = φ w ^ e * aux_sym_2578 L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * aux_sym_2578 L c₀ T' a
def aux_sym_9917.AuxNs149 (G : aux_sym_9917 g r 𝕃) (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) (ξ : Fin m → 𝕃) : Prop := aux_sym_6738 I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = aux_sym_10798 (2 * L) k) ∧ ∀ a, G.j (G.U L a) = aux_sym_2578 L c₀ G.T a ∧ G.j (G.U' L a) = aux_sym_2578 L c₀ G.T' a
def aux_sym_9917.K (G : aux_sym_9917 g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (AuxNs187 T) 𝕃 :=
  IntermediateField.adjoin (AuxNs187 T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | aux_sym_8115 L a} ∪ G.U' L '' {a | aux_sym_8115 L a})
structure AuxStruct54 (I : aux_sym_6957 g r M m) (C : ℕ) (t : aux_sym_7292 g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : aux_sym_4464 T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : AuxNs400 S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, aux_sym_4958 Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := aux_sym_953 (aux_sym_4202 g r) (Option (Fin n)) (Fin m)
structure aux_sym_4159 (I : aux_sym_6957 g r M m) (c₀ : aux_sym_6119 g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))) (ρ : Bool → Γ →* aux_sym_5458 (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  aux_sym_3836 : aux_sym_8690 c Y (mvpolyOptionDef J) S Γ ρ
  st : ∀ j γ, AuxStruct23 M (ρ j γ)
  aux_sym_8060 : ∀ p ∈ S, aux_sym_6738 I c₀ (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1) p.2.2 ∧ ∃ φ : aux_sym_4464 T →+* ℂ,
    p.1 = aux_sym_4323 (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ aux_sym_4464 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * aux_sym_1037 T J) ^ k
def aux_sym_3254 (G : aux_sym_9917 g r 𝕃) (c₀ : aux_sym_6119 g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = aux_sym_4323 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.aux_sym_2406 c₀ (T 0) e L φ (aux_sym_2646 false p.2.1) (aux_sym_2646 true p.2.1)
end
def auxDef_9497 : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  AuxStruct54 I C t S X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, aux_sym_4159 I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = aux_sym_4323 (fun i => val ev (T i)) ∧ aux_sym_2646 false p.2.1 = T₁ ∧ aux_sym_2646 true p.2.1 = T₂ ∧ p.2.2 = S
def intermediateFieldFinrankCardDef_2 : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : aux_sym_9917 g r 𝕃) (L : ℕ), AuxStruct54 I C t S X Z T ξ ev N → Odd L → G.AuxNs149 I c₀ ξ → (∀ k, G.ζ L k ∈ aux_decl_700 T) ∧
  (∀ a, aux_sym_8115 L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ aux_decl_700 T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ aux_decl_700 T) ∧ FiniteDimensional (AuxNs187 T) (G.K L T ξ) ∧
  Module.finrank (AuxNs187 T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) ∧ ∀ i, aux_sym_4240 T (x i) (X ^ c) (2 ^ X ^ c)
def mvpolyAevalDef_20 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : aux_sym_9917 g r 𝕃) (l : ℕ), AuxStruct54 I C t S X Z T ξ ev N → aux_sym_4159 I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.AuxNs149 I c₀ ξ →
    AuxNs163 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def ringHomAlgHomComplexDef_5 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  AuxStruct54 I C t S X Z T ξ ev N → aux_sym_4159 I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : aux_sym_9917 g r 𝕃) (e₀ : ℕ),
    G.AuxNs149 I c₀ ξ ∧ G.T = aux_sym_2646 false p₀.2.1 ∧ G.T' = aux_sym_2646 true p₀.2.1 ∧ p₀.1 = aux_sym_4323 (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, aux_sym_3254 G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ aux_sym_3254 G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, aux_sym_3254 G c₀ e L T ξ (fun a => G.j (σ a)) p
def auxDef_8420 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β aux_sym_5201 R, AuxStruct54 I C t S X Z T ξ ev N → aux_sym_4159 I c₀ T ξ c Y J 𝒮 Γ ρ → aux_sym_4373 (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒮 Γ ρ Y s y k β aux_sym_5201 R → ∀ i,
    (∀ j, aux_sym_9484 s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) q) →
      ∃ κ, aux_sym_10325 ρ (fun u => (β i u).1) κ (R i) t)
def subgroupPrimeDef : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))) ρ s y k β aux_sym_5201 R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, AuxStruct54 I C t S X Z T ξ ev N →
  aux_sym_4159 I c₀ T ξ c Y J 𝒮 Γ ρ → aux_sym_4373 (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒮 Γ ρ Y s y k β aux_sym_5201 R → aux_sym_83 s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  aux_sym_10325 ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, AuxNs2139 (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := aux_sym_5466 γ.1 (β i u₀)
    (AuxStruct26 (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (aux_sym_2578 (l ^ n₀) c₀ (aux_sym_2646 false q.1)) (aux_sym_2578 (l ^ n₀) c₀ (aux_sym_2646 true q.1)) O t ↔
      𝓗 (aux_sym_7835 ρ κ (R i) γ t))
def mvpolyComplexDef_5 : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : aux_sym_9917 g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), AuxStruct54 I C t S X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ S → Odd L →
  G.AuxNs149 I c₀ ξ → G.aux_sym_2406 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, aux_sym_8115 L a → T 0 ^ e * G.U L a ∈ aux_sym_4464 T ∧ T 0 ^ e * G.U' L a ∈ aux_sym_4464 T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → aux_sym_10006 L 𝓗 (S I.ζ) (S I.z) (aux_sym_2578 L c₀ T₁) (aux_sym_2578 L c₀ T₂) w t →
  aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → auxDef_9977 T (G.K L T ξ) ev w O →
  (t.isLeft → aux_sym_9697 L (ξ I.ζ) (G.U L) (G.U' L) O M) → AuxStruct26 L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def mvpolyFinrankRingHomDef : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : aux_sym_6957 g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), AuxStruct54 I C t S X Z T ξ ev N → aux_sym_6738 I c₀ T₁ T₂ S → X ^ c ≤ Z → aux_sym_9860 𝔲 →
  Module.finrank ℚ (aux_sym_10014 𝔲 T₁) = Module.finrank ℚ (aux_sym_10014 𝔲 T₂) → AuxStruct21 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (aux_sym_2733 : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < aux_sym_2733 ∧
    aux_sym_2733 ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → X ^ c < l → ∃ (n₀ e : ℕ) (G : aux_sym_9917 g r 𝕃) (aux_sym_6025 : aux_sym_4464 T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[AuxNs187 T] 𝕃)), 0 < n₀ ∧ AuxStruct54 I C t S X Z T ξ aux_sym_6025 N ∧ G.AuxNs149 I c₀ ξ ∧
      G.aux_sym_2406 c₀ (T 0) e (l ^ n₀) (val aux_sym_6025) T₁ T₂ ∧
      (∀ a, aux_sym_8115 (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ aux_sym_4464 T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ aux_sym_4464 T) ∧
      AuxNs163 T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (AuxNs187 T) (G.K l T ξ) ∧ aux_sym_305 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → aux_sym_9697 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) M) ∧
        (AuxStruct26 (l ^ n₀) (aux_decl_241 (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (aux_sym_9078.aux_sym_6091.aux_sym_68 O σ) t → aux_sym_81 (G.K l T ξ) σ ∈ 𝓑)
def auxDef_9485 : Prop := mvpolyFinrankPrimeDef_2 → auxDef_9497 → intermediateFieldFinrankCardDef_2 → mvpolyAevalDef_20 → ringHomAlgHomComplexDef_5 → auxDef_8420 → subgroupPrimeDef → auxDef_5434 → aux_sym_9078.aux_sym_6091.mvpolyCardDef_18 → aux_sym_9078.aux_sym_6091.complexDef_549 → aux_sym_9078.aux_sym_6091.mvpolyComplexDef_15 →
  aux_sym_9078.aux_sym_6091.subgroupDef_57 → aux_sym_9078.aux_sym_6091.iUnionDef_8 → mvpolyFinrankRingHomDef
def auxDef_3919 : Prop := aux_sym_3096.mvpolyRingHomAevalDef → aux_sym_3096.algHomCardDef_3 → aux_sym_3096.auxDef_13006 → aux_sym_9078.aux_sym_6091.auxDef_3761 → mvpolyFinrankRingHomDef → intermediateFieldFinrankCardDef_2 → mvpolyComplexDef_5 → aux_sym_9078.aux_sym_6091.auxDef_9282 → aux_sym_9078.aux_sym_6091.auxDef_663 → numberFieldRingHomAlgHomDef_14 → aux_sym_10314 →
  aux_sym_9078.aux_sym_6091.auxDef_9964 → numberFieldFinrankAlgHomDef_13
def auxDef_1351 : Prop := aux_sym_4504 → numberFieldFinrankAlgHomDef_13 → complexDef_368 → ringHomComplexDef_50 → finrankDef_41 → aux_sym_9078.aux_sym_6091.complexDef_83 → aux_sym_10314 → aux_sym_7922 → auxDef_5463 → auxDef_13753
def auxDef_5930 : Prop := numberFieldFinrankAlgHomDef_13 → numberFieldPrimeComplexDef_2 → aux_sym_10314 → aux_sym_10729 → auxDef_13014 → numberFieldDef_75
end aux_sym_2832.aux_sym_7288
