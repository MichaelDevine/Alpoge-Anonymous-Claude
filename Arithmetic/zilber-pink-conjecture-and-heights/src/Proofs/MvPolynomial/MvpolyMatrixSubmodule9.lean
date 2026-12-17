import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.MvPolynomial.MvpolyMatrixDet115
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def aux_sym_5701 {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : aux_sym_3628 g) : Prop := ∀ x : aux_sym_6975 g → ℝ,
  x ⬝ᵥ aux_sym_9137 τ' *ᵥ x ≤ κ * (x ⬝ᵥ aux_sym_9137 τ *ᵥ x) ∧ x ⬝ᵥ aux_sym_9137 τ *ᵥ x ≤ κ * (x ⬝ᵥ aux_sym_9137 τ' *ᵥ x)

structure aux_sym_10005 (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → complexDef_360 g
def aux_sym_10005.aux_decl_7 (a : aux_sym_10005 g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (aux_sym_7103 g)
def aux_sym_10005.map {g' : ℕ} (f : complexDef_360 g → complexDef_360 g') (a : aux_sym_10005 g) : aux_sym_10005 g' := ⟨a.c, a.R, f ∘ a.β⟩
def AuxStruct17 (a b : aux_sym_10005 g) : Prop := a.aux_decl_7 ∧ b.aux_decl_7 ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def AuxNs1675 {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def AuxNs1120 (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def aux_sym_8070 (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def complexNormDef_29 (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def aux_sym_1389 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def aux_sym_7136 (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def AuxNs6603 (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (aux_sym_1389 h b o').ncard ≤ (aux_sym_1389 h b o).ncard
def aux_sym_8690 [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def AuxNs32 (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def mvpolyComplexDef_27 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def complexExpDef_3 (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def aux_sym_7026 (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev auxDef_7888 {d e : Type} (S : Set (aux_sym_953 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ aux_sym_7103 g
def subgroupFinsetCardDef {d e : Type} (X : ℝ) (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) : Prop :=
  ∀ w, ∃ T : Finset (AuxNs473 g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, aux_sym_5466 γ q ∈ T
def AuxNs364 {d e : Type} [Fintype e] (S : Set (aux_sym_953 g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → AuxNs473 g e) : Prop :=
  AnalyticOnNhd ℂ β AuxNs14 ∧ ∀ u ∈ AuxNs14, (aux_sym_7026 r y u, β u) ∈ S
def AuxNs6770 (β : ℂ → complexDef_360 g) (b : complexDef_360 g) : Prop := b ∈ aux_sym_7103 g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def AuxNs3567 (β : ℂ → complexDef_360 g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : aux_sym_5458 g, aux_sym_5701 B (aux_sym_10930 (auxDef_2809 γ (β (y * I))))

def e2 (g : ℕ) : aux_sym_8611 (g + g) ≃ aux_sym_8611 g ⊕ aux_sym_8611 g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def auxDef_4856 {R : Type} [Zero R] (a : Bool → AuxNs196 g R) : AuxNs196 (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def auxDef_4909 (v : Bool → complexDef_360 g) : complexDef_360 (g + g) :=
  aux_sym_1184 ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def aux_sym_240 (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def auxDef_10143 (j : Bool) (v : complexDef_360 (g + g)) : complexDef_360 g := aux_sym_1184 ((sym v).submatrix (aux_sym_240 j) (aux_sym_240 j))
def aux_sym_788 {d e : Type} (S : Set (aux_sym_953 (g + g) d e)) (Γ : Subgroup (aux_sym_5458 (g + g))) (ρ : Bool → Γ →* aux_sym_5458 g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = auxDef_4909 v) ∧ ∀ γ : Γ, γ.1.1 = auxDef_4856 fun j => (ρ j γ).1

def auxDef_6169 (γ : aux_sym_5458 g) : aux_decl_822 g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def aux_decl_677 {R : Type} [CommRing R] (a : AuxNs196 g R) : aux_decl_822 g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def aux_sym_7674 (y : aux_decl_822 g ℤ) : aux_decl_822 g ℝ := y.map (Int.cast : ℤ → ℝ)
def submoduleDef_133 (Λ : Set (aux_decl_822 g ℤ)) : Submodule ℝ (aux_decl_822 g ℝ) := Submodule.span ℝ (aux_sym_7674 '' Λ)
def aux_sym_4596 {R : Type} [CommRing R] (a b : AuxNs196 g R) : Module.End R (aux_decl_822 g R) :=
  LinearMap.mulLeft R (aux_decl_677 a) - LinearMap.mulRight R (aux_decl_677 b)
def Stab (D : Module.End ℝ (aux_decl_822 g ℝ)) (Λ : Set (aux_decl_822 g ℤ)) : Prop := ∀ y ∈ submoduleDef_133 Λ, D y ∈ submoduleDef_133 Λ
def aux_sym_4569 {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure AuxStruct302 {G : Type} [Group G] (ρ : Bool → G →* aux_sym_5458 g) (𝒯 : Set (Bool → aux_sym_3628 g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ aux_sym_5808 g
  aux_sym_472 : ∀ γ, ∀ τ ∈ 𝒯, (fun j => aux_sym_47 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, AuxNs1940 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (aux_decl_822 g ℤ)), (∀ γ, ∀ y ∈ Λ, auxDef_6169 (ρ j γ) * y * auxDef_6169 (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (aux_sym_4596 (aux_sym_822 (τ j) - aux_sym_822 (τ' j)) (aux_sym_822 (τ i) - aux_sym_822 (τ' i))) Λ
  split : ∀ j, ∃ Z : AuxNs196 g ℝ, (∀ γ, auxDef_13176 ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (AuxNs196 g ℝ),
    (∀ γ, ∀ x ∈ U, auxDef_13176 ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, AuxNs285 (aux_sym_822 (τ j) - Z) U
def auxDef_6215 {G : Type} [Group G] (α : aux_sym_5458 g) (ρ : G →* aux_sym_5458 g) : G →* aux_sym_5458 g := (MulAut.conj α).toMonoidHom.comp ρ
def AuxNs457 {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def aux_sym_907 {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def auxDef_4041 (𝔥 : Lie g) (τ : aux_sym_3628 g) : Prop := aux_sym_7570 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ aux_decl_364 τ
def aux_sym_270 (τ : aux_sym_3628 g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ AuxNs458 𝔫 τ ∧ 𝔫 ≤ aux_decl_364 τ ∧ AuxNs313 (𝔫 : Set (AuxNs196 g ℚ)) N ∧ (N : ℝ) ≤ Y
def expDef_74 {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (aux_sym_953 (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, complexExpDef_3 Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), auxDef_4041 𝔥 (sym (auxDef_10143 false p.2.1)) ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : aux_sym_5458 g, aux_sym_5701 (Real.exp ((X + Z) ^ c₀)) (aux_sym_10930 (auxDef_2809 α (auxDef_10143 false p.2.1)))

structure MvpolySubgroupComplexStruct3 {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (aux_sym_953 (g + g) (Option d) e))
    (Γ : Subgroup (aux_sym_5458 (g + g))) (ρ : Bool → Γ →* aux_sym_5458 g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → AuxNs473 (g + g) e) (aux_sym_5201 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ AuxNs14, MvPolynomial.eval (aux_sym_7026 r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  aux_sym_1028 : ∀ i, AuxNs364 S r y (β i)
  all : ∀ β', AuxNs364 S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β i u)
  aux_sym_7575 : ∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 r y u, q) ∈ S → ∃ β', AuxNs364 S r y β' ∧ β' u = q
  aux_sym_5201 : ∀ i, 0 < aux_sym_5201 i ∧ (aux_sym_5201 i : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β i (u + aux_sym_5201 i) = aux_sym_5466 (T i).1 (β i u)
  aux_sym_3790 : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ aux_sym_2941 ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, AuxNs6770 (fun u => auxDef_10143 j (β i u).1) b
  aux_sym_6435 : ∀ i j, AuxNs3567 (fun u => auxDef_10143 j (β i u).1) → ρ j (T i) = 1

def auxDef_11478 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (g + g) (Option d) e)) (Γ : Subgroup (aux_sym_5458 (g + g)))
  (ρ : Bool → Γ →* aux_sym_5458 g), 2 ≤ X → AuxNs32 X h → MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → auxDef_7888 S → IsConnected S →
  aux_sym_788 S Γ ρ → (∀ γ ∈ Γ, AuxNs1940 4 γ.1 1) → subgroupFinsetCardDef X S Γ → expDef_74 c₀ X S →
  ∃ r y n β aux_sym_5201 T, MvpolySubgroupComplexStruct3 (mvpolyComplexDef_27 h) S Γ ρ X r y n β aux_sym_5201 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : aux_decl_822 g ℤ) (K : ℕ) (κ : Fin n → aux_sym_5458 g),
      auxDef_4041 𝔥 (sym (auxDef_10143 false s.2.1)) → AuxNs244 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      aux_sym_270 (sym (auxDef_10143 false s.2.1)) (X ^ c) ∨ ∃ aux_sym_2733 : ℕ, 0 < aux_sym_2733 ∧ (aux_sym_2733 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ aux_sym_2733 → ∀ i,
          ((∃ b, AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧ AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 (κ i) b)) →
            auxDef_10143 true s.2.1 ≠ auxDef_2809 (κ i) (auxDef_10143 false s.2.1) → ∀ v' : aux_decl_822 g ℤ, aux_sym_907 K c fun γ : Γ =>
              aux_sym_4569 l (auxDef_6169 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → aux_sym_907 K c fun γ : Γ =>
            aux_sym_4569 l (aux_decl_677 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end aux_sym_9078.aux_sym_6091
