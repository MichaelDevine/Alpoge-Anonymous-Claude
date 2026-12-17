import Proofs.MvPolynomial.MvpolyMatrixSubmodule9
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev aux_decl_165 := unitInterval

def mvpolySubgroupComplexDef_8 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → AuxNs473 g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def auxDef_13956 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)), MvpolySubgroupComplexStruct6 h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → AuxNs473 g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def auxDef_1857 : Prop := aux_sym_5475.mvpolySubgroupComplexDef_14 → auxDef_13956
def aux_sym_3383 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  aux_sym_8690 h S → (∀ (f : C(aux_decl_165, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(aux_decl_165, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(aux_decl_165 × aux_decl_165, d → ℂ)) (a c : C(aux_decl_165, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(aux_decl_165, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def auxDef_11580 : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → complexNormDef_29 P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ aux_sym_8070 P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def auxDef_899 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), aux_sym_8690 h S → (aux_sym_1389 h b o).Finite → complexNormDef_29 (aux_sym_1389 h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ, t ∉ aux_sym_1389 h b ((1 - s) • o + s • o')) →
  JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q') → JoinedIn (aux_sym_7136 S b o' (aux_sym_8070 (aux_sym_1389 h b o) ρ)) (0, q) (0, q')
def auxDef_4207 : Prop := aux_sym_3383 → auxDef_11580 → auxDef_899
def auxDef_11107 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (aux_sym_1389 h b o).Finite ∧ (aux_sym_1389 h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → AuxNs6603 h b o
def auxDef_692 : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (aux_sym_1389 h b o).Finite) → AuxNs6603 h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, complexNormDef_29 (aux_sym_1389 h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ aux_sym_8070 (aux_sym_1389 h b o) ρ, t ∉ aux_sym_1389 h b o'
def mvpolyComplexEvalDef_7 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), aux_sym_8690 h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → AuxNs6603 h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q') → JoinedIn (aux_sym_7136 S b o' Set.univ) (0, q) (0, q')
def auxDef_6284 : Prop := aux_sym_5475.mvpolyComplexEvalDef_10 → auxDef_11107 → auxDef_692 → auxDef_899 → mvpolyComplexEvalDef_7
def mvpolyComplexDistDef_7 : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def mvpolyComplexEventuallyDef_9 : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), aux_sym_8690 h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (aux_sym_7136 S b (x - b) Set.univ) (1, σ x) (0, q)
def auxDef_11880 : Prop := aux_sym_3383 → auxDef_11107 → mvpolyComplexEventuallyDef_9
def complexDef_271 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → AuxNs6603 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')
def auxDef_2287 : Prop := aux_sym_5475.aux_sym_8014 → aux_sym_5475.mvpolySubgroupComplexDef_12 → mvpolyComplexEvalDef_7 → mvpolyComplexDistDef_7 → mvpolyComplexEventuallyDef_9 → complexDef_271

def aux_sym_9833 : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → AuxNs1675 r k a b → AuxNs1675 r m a b) ∧ (AuxNs1675 r k a b → AuxNs1675 r m b c → AuxNs1675 r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → AuxNs1675 r k a b → AuxNs1675 r k b a) ∧ (r a b ↔ AuxNs1675 r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → AuxNs1675 r k a b → AuxNs1675 r' k (f a) (f b)) ∧
  (AuxNs1675 (AuxNs1675 r k) m a b → AuxNs1675 r (m * k) a b)
def complexDef_334 : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → AuxNs1675 (AuxNs1120 P) k a (a + x * u)
def aux_sym_7009 : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → complexNormDef_29 P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ aux_sym_8070 P ρ → C * Y ^ 2 ≤ k → AuxNs1675 (AuxNs1120 P) k t 0
def auxDef_2594 : Prop := aux_sym_9833 → complexDef_334 → aux_sym_7009
def aux_sym_5618 : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F aux_sym_4578 : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ aux_sym_4578, ∃ f ∈ F, AuxNs1675 r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_4578 ∧ y ∈ aux_sym_4578) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | AuxNs1675 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, AuxNs1675 r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def auxDef_8482 : Prop := aux_sym_9833 → aux_sym_5618
def mvpolySubgroupComplexDef : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (aux_sym_953 g d e))
  (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → (aux_sym_1389 h b o).Finite → (aux_sym_1389 h b o).Nonempty →
  ∃ σ : ℂ × AuxNs473 g e → ℂ → AuxNs473 g e, let P := aux_sym_1389 h b o
    let el : ℂ × AuxNs473 g e → aux_sym_10005 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × AuxNs473 g e → ℂ × AuxNs473 g e → Prop := fun p q => AuxNs1120 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ aux_sym_7136 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ AuxStruct17 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, aux_sym_5466 γ p.2) (q.1, aux_sym_5466 γ q.2)) ∧
      ∀ γ ∈ Γ, AuxStruct17 (el (p.1, aux_sym_5466 γ p.2)) ((el p).map (auxDef_2809 γ))) ∧
    ∀ A p q, JoinedIn (aux_sym_7136 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ aux_sym_7136 S b o A ∧ y ∈ aux_sym_7136 S b o A) p q
def auxDef_6849 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.aux_sym_8014 → mvpolySubgroupComplexDef_8 → auxDef_13956 → mvpolySubgroupComplexDef
def mvpolySubgroupSubmonoidDef_2 : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (aux_sym_953 g d e)) (Γ : Subgroup (aux_sym_5458 g)) (b o : d → ℂ) (ρ Y : ℝ), MvpolySubgroupComplexStruct6 h S Γ → auxDef_7888 S → (aux_sym_1389 h b o).Finite →
  (aux_sym_1389 h b o).Nonempty → complexNormDef_29 (aux_sym_1389 h b o) ρ → 1 ≤ Y → ((aux_sym_1389 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  subgroupFinsetCardDef Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (aux_sym_7136 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : aux_sym_10005 g) (k : ℕ), a.aux_decl_7 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | AuxNs1675 AuxStruct17 k a (a.map (auxDef_2809 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', AuxNs1675 AuxStruct17 k a a' ∧ a'.β a'.c = auxDef_2809 γ q.1
def auxDef_12590 : Prop := aux_sym_5475.aux_sym_2033 → aux_sym_5475.mvpolySubgroupComplexDef_12 → aux_sym_9833 → auxDef_899 → aux_sym_7009 → aux_sym_5618 → mvpolySubgroupComplexDef → mvpolySubgroupSubmonoidDef_2
end aux_sym_9078.aux_sym_6091
