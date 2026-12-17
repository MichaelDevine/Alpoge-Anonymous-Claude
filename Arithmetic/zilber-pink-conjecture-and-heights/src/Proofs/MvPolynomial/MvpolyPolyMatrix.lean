import Proofs.MvPolynomial.MvpolyMatrixSubgroup6
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def aux_decl_70 (τ : aux_sym_3628 g) (x : aux_sym_6975 g → ℝ) : ℝ := x ⬝ᵥ aux_sym_9137 τ *ᵥ x

def complexDerivDistDef_14 : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) AuxNs14 →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def distNormDef : Prop := ∀ (g : ℕ) (a : aux_sym_10005 g), a.aux_decl_7 → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def auxDef_4776 : Prop := aux_sym_5475.aux_sym_6704 → aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → complexDerivDistDef_14 → distNormDef
def aux_sym_2883 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ aux_sym_5808 g, (∀ (γ : aux_sym_5458 g) x, aux_decl_70 (aux_sym_47 γ.1 τ) (aux_sym_2041 ℝ γ *ᵥ x) = aux_decl_70 τ x) ∧
  (∀ B, 1 ≤ B → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ aux_sym_5808 g,
    (∀ (B μ : ℝ) (A : AuxNs196 g ℝ), 0 ≤ μ → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 B (aux_sym_822 τ') → (∀ x, aux_decl_70 τ' (A *ᵥ x) ≤ μ ^ 2 * aux_decl_70 τ x) →
      aux_sym_5701 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : aux_sym_5458 g, Eqv κ (aux_sym_47 γ.1 τ) (aux_sym_47 γ.1 τ')) ∧
      (∀ B, aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (κ * B) (aux_sym_822 τ')) ∧
      ∀ (B : ℝ) (γ : aux_sym_5458 g), τ' = aux_sym_47 γ.1 τ → aux_sym_5701 B (aux_sym_822 τ) → aux_sym_5701 (C * B * κ) γ.1 ∧ aux_sym_5701 (C * B * κ) (γ⁻¹).1
def auxDef_8975 : Prop := AuxNs382 → AuxNs459 → aux_sym_2883
def complexNormDef_27 : Prop := ∀ (g : ℕ) (β : ℂ → complexDef_360 g), AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → ∀ u₀ ∈ AuxNs14, ∀ u ∈ AuxNs14,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def auxDef_6129 : Prop := distNormDef → aux_sym_2883 → complexNormDef_27
def aux_sym_8136 : Prop := ∀ (g k : ℕ) (a : aux_sym_10005 g), a.aux_decl_7 → (∀ b, AuxNs1675 AuxStruct17 k a b → b.aux_decl_7 ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : complexDef_360 g → complexDef_360 g'), AnalyticOnNhd ℂ f (aux_sym_7103 g) → Set.MapsTo f (aux_sym_7103 g) (aux_sym_7103 g') →
      (a.map f).aux_decl_7 ∧ AuxNs1675 AuxStruct17 k (a.map f) (b.map f)) ∧
  (∀ b : aux_sym_10005 g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → AuxStruct17 a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* aux_sym_5458 g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (ρ δ)))) → AuxNs457 A m γ → AuxNs1675 AuxStruct17 (m * (k + 1) + 1) a (a.map (auxDef_2809 (ρ γ)))
def auxDef_5087 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → aux_sym_9833 → distNormDef → aux_sym_2883 → aux_sym_8136
def auxDef_6783 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), aux_sym_4569 4 (T - 1) →
  (∀ n : ℕ, aux_sym_5701 (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def auxDef_6681 : Prop := ∀ (g m : ℕ) (β : ℂ → complexDef_360 g), AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → 0 < m →
  (∀ u ∈ AuxNs14, β (u + m) = β u) → ∃ b, AuxNs6770 β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def auxDef_13021 : Prop := distNormDef → aux_sym_2883 → auxDef_6681
def complexDef_431 : Prop := ∀ (g m : ℕ) (β : ℂ → complexDef_360 g) (T : aux_sym_5458 g), AnalyticOnNhd ℂ β AuxNs14 → Set.MapsTo β AuxNs14 (aux_sym_7103 g) → 0 < m →
  AuxNs1940 4 T.1 1 → (∀ u ∈ AuxNs14, β (u + m) = auxDef_2809 T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ aux_sym_2941 (T.1 - 1) ∧
    (T = 1 → ∃ b, AuxNs6770 β b) ∧ (AuxNs3567 β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (aux_sym_47 T.1 (sym (β I))) ∧
    ∀ b, AuxNs6770 β b → Eqv (4 * m) (sym (β I)) (sym b)
def auxDef_5406 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → aux_sym_2883 → complexNormDef_27 → auxDef_6783 → auxDef_6681 → complexDef_431
def aux_sym_5368 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (aux_sym_953 g (Option d) e)) (Γ : Subgroup (aux_sym_5458 g)) (X r : ℝ) (y : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → subgroupFinsetCardDef X S Γ →
  (∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) h ≠ 0) → (∀ u ∈ AuxNs14, ∀ q, (aux_sym_7026 r y u, q) ∈ S → ∃ β, AuxNs364 S r y β ∧ β u = q) ∧
    ∀ β, AuxNs364 S r y β → (∀ β', AuxNs364 S r y β' → ∀ γ ∈ Γ, β' I = aux_sym_5466 γ (β I) → ∀ u ∈ AuxNs14, β' u = aux_sym_5466 γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ AuxNs14, β (u + m) = aux_sym_5466 T (β u)
def auxDef_2790 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → aux_sym_5475.mvpolySubgroupComplexDef_14 → mvpolySubgroupComplexDef_8 → aux_sym_5368
def auxDef_6945 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def auxDef_1195 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → distNormDef → aux_sym_2883 → auxDef_6945
def auxDef_13919 : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def AuxNs3175 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), AuxNs32 X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (mvpolyComplexDef_27 h)
def mvpolyComplexDistDef_3 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → AuxNs32 X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (mvpolyComplexDef_27 h) ≠ 0
def auxDef_3543 : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def aux_sym_4503 : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → AuxNs32 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := aux_sym_7026 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ AuxNs14, eval (aux_sym_7026 r y u) (mvpolyComplexDef_27 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → AuxNs6603 (mvpolyComplexDef_27 h) b o') ∧ eval o D ≠ 0 ∧ (aux_sym_1389 (mvpolyComplexDef_27 h) b o).Finite ∧
    (aux_sym_1389 (mvpolyComplexDef_27 h) b o).Nonempty ∧ ((aux_sym_1389 (mvpolyComplexDef_27 h) b o).ncard : ℝ) ≤ X ∧ complexNormDef_29 (aux_sym_1389 (mvpolyComplexDef_27 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → complexExpDef_3 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def auxDef_4811 : Prop := auxDef_11107 → auxDef_13919 → AuxNs3175 → mvpolyComplexDistDef_3 → aux_sym_4503

def algHomDef_243 : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → AuxNs196 g R) →ₐ[R] AuxNs196 (g + g) R, (∀ a, φ a = auxDef_4856 a) ∧
    (∀ a : Bool → AuxNs196 g R, (auxDef_4856 a)ᵀ = auxDef_4856 fun j => (a j)ᵀ) ∧ auxDef_4856 (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → AuxNs196 g R) i j p q, auxDef_4856 a (Sum.map (aux_sym_240 i) (aux_sym_240 i) p) (Sum.map (aux_sym_240 j) (aux_sym_240 j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : aux_sym_8611 (g + g), ∃ j p, x = Sum.map (aux_sym_240 j) (aux_sym_240 j) p) ∧
  ∃ φ : (Bool → aux_sym_5458 g) →* aux_sym_5458 (g + g), ∀ γ, (φ γ).1 = auxDef_4856 fun j => (γ j).1
def complexDef_123 : Prop := ∀ g, (∀ j, ∃ π : complexDef_360 (g + g) →L[ℂ] complexDef_360 g, ∀ v, π v = auxDef_10143 j v) ∧
  (∃ ι : (Bool → complexDef_360 g) →L[ℂ] complexDef_360 (g + g), ∀ v, ι v = auxDef_4909 v) ∧ (∀ j, Set.MapsTo (auxDef_10143 j) (aux_sym_7103 (g + g)) (aux_sym_7103 g)) ∧
  ∀ v : Bool → complexDef_360 g, (∀ j, auxDef_10143 j (auxDef_4909 v) = v j) ∧ ((∀ j, v j ∈ aux_sym_7103 g) → auxDef_4909 v ∈ aux_sym_7103 (g + g) ∧
    aux_sym_10930 (auxDef_4909 v) = auxDef_4856 (fun j => aux_sym_10930 (v j)) ∧
    (∀ (γ : aux_sym_5458 (g + g)) (δ : Bool → aux_sym_5458 g), γ.1 = auxDef_4856 (fun j => (δ j).1) →
      auxDef_2809 γ (auxDef_4909 v) = auxDef_4909 fun j => auxDef_2809 (δ j) (v j)) ∧
    ∀ κ (v' : Bool → complexDef_360 g), (∀ j, v' j ∈ aux_sym_7103 g) → Eqv κ (sym (auxDef_4909 v)) (sym (auxDef_4909 v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def auxDef_13482 : Prop := AuxNs382 → aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → algHomDef_243 → complexDef_123
def auxDef_3002 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (aux_sym_953 g d e))
  (Γ : Bool → Subgroup (aux_sym_5458 g)), (∀ j, MvpolySubgroupComplexStruct6 h (S j) (Γ j) ∧ auxDef_7888 (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (aux_sym_5458 (g + g))) (ρ : Bool → Γ' →* aux_sym_5458 g),
    MvpolySubgroupComplexStruct6 h {p | ∃ v, p.2.1 = auxDef_4909 v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = auxDef_4856 fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → aux_sym_5458 g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def auxDef_14177 : Prop := aux_sym_5475.aux_sym_2033 → algHomDef_243 → complexDef_123 → auxDef_3002
def auxDef_9628 : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → aux_sym_907 K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def auxDef_4982 : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : aux_sym_5475.MvpolyMatrixLinearMapStruct g p), ∃ R' : aux_sym_5475.MvpolyMatrixLinearMapStruct g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.aux_sym_9310 a = kroneckerMap (· * ·) (R.aux_sym_9310 a) 1 + kroneckerMap (· * ·) 1 (R.aux_sym_9310 a)
def auxDef_11639 : Prop := aux_sym_5475.aux_sym_4540 → aux_sym_5475.aux_sym_8014 → auxDef_4982
def mvpolySubgroupComplexDef_16 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → IsConnected S → ∀ Λ : Set (aux_decl_822 g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, auxDef_6169 γ * y * auxDef_6169 γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (aux_sym_4596 (aux_sym_10930 p.2.1 - aux_sym_10930 q.2.1) (aux_sym_10930 p.2.1 - aux_sym_10930 q.2.1)) Λ
def auxDef_10156 : Prop := aux_sym_5475.auxDef_7665 → auxDef_4982 → aux_sym_5475.aux_sym_10644 → mvpolySubgroupComplexDef_16
def auxDef_11408 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → IsConnected S → ∃ Z : AuxNs196 g ℝ, (∀ γ ∈ Γ, auxDef_13176 ℝ γ Z = Z) ∧
    ∀ p ∈ S, aux_sym_5475.subgroupFinsetSumDef Γ (aux_sym_10930 p.2.1 - Z)
def auxDef_10137 : Prop := aux_sym_5475.aux_sym_8014 → aux_sym_5475.auxDef_11167 → aux_sym_5475.subgroupComplexDef_7 → aux_sym_3740 → auxDef_11408
def aux_sym_9687 {d e : Type} (S : Set (aux_sym_953 (g + g) d e)) : Set (Bool → aux_sym_3628 g) := (fun p j => sym (auxDef_10143 j p.2.1)) '' S
def auxDef_4949 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 (g + g) d e))
  (Γ : Subgroup (aux_sym_5458 (g + g))) (ρ : Bool → Γ →* aux_sym_5458 g), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → IsConnected S → aux_sym_788 S Γ ρ →
  (∀ γ ∈ Γ, AuxNs1940 4 γ.1 1) → AuxStruct302 ρ (aux_sym_9687 S)
def auxDef_1000 : Prop := aux_sym_5475.aux_sym_2033 → algHomDef_243 → complexDef_123 → mvpolySubgroupComplexDef_16 → auxDef_11408 → auxDef_4949

structure AuxStruct77 {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* aux_sym_5458 g) (𝒯 : Set (Bool → aux_sym_3628 g)) (A : Set G) (a : aux_sym_10005 g)
    (τ₀ : Bool → aux_sym_3628 g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  aux_sym_425 : AuxStruct302 ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.aux_decl_7 ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (aux_sym_47 (ρ j γ).1 (τ₀ j))
  aux_sym_6827 : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), auxDef_4041 𝔥 (τ false) ∧ AuxNs313 (𝔥 : Set (AuxNs196 g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def mvpolySubgroupExpDef : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (aux_sym_953 (g + g) (Option d) e)) (Γ : Subgroup (aux_sym_5458 (g + g)))
  (ρ : Bool → Γ →* aux_sym_5458 g), 2 ≤ X → AuxNs32 X h → MvPolynomial.X none ∣ h → MvpolySubgroupComplexStruct6 (mvpolyComplexDef_27 h) S Γ → auxDef_7888 S → IsConnected S →
  aux_sym_788 S Γ ρ → (∀ γ ∈ Γ, AuxNs1940 4 γ.1 1) → subgroupFinsetCardDef X S Γ → expDef_74 c₀ X S →
  ∃ r y n β aux_sym_5201 T A a τ₀, MvpolySubgroupComplexStruct3 (mvpolyComplexDef_27 h) S Γ ρ X r y n β aux_sym_5201 T ∧ AuxStruct77 c₀ ρ (aux_sym_9687 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : aux_sym_5458 g, aux_sym_5701 (Real.exp (X ^ c)) (aux_sym_822 (aux_sym_47 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (aux_sym_47 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, AuxNs6770 (fun u => auxDef_10143 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def auxDef_1341 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → aux_sym_5475.auxDef_1825 → aux_sym_9833 → complexDef_271 → mvpolySubgroupSubmonoidDef_2 → aux_sym_2883 → aux_sym_8136 → complexDef_431 → aux_sym_5368 → auxDef_6945 → auxDef_3543 → aux_sym_4503 →
  complexDef_123 → auxDef_4949 → mvpolySubgroupExpDef
end aux_sym_9078.aux_sym_6091
