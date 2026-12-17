import Proofs.MvPolynomial.MvpolyMatrixDet114
import Proofs.MvPolynomial.MvpolyMatrixComplex32

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev AuxNs119 (G : ℕ) := Fin G × Fin G
def aux_sym_261 {G : ℕ} (T : aux_sym_3628 G) (p : AuxNs119 G) : ℂ := T p.1 p.2
def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def subfieldComplexDef_10 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ := sSup {n | ∃ j : Fin n → κ, AlgebraicIndependent K (x ∘ j)}
def AuxNs6773 {κ : Type} (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ) (ξ : κ → ℂ) : Prop :=
  ∀ P, Over K P → (eval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P = 0)
def aux_decl_308 {κ : Type} {G : ℕ} (η : aux_sym_3628 G → κ → ℂ) (T Δ : aux_sym_3628 G) (k : κ) : ℂ := deriv (fun t : ℂ => η (T + t • Δ) k) 0
structure AuxNs536 (g r M : ℕ) where
  n : ℕ
  c₀ : aux_sym_3063 g r M
  Ω : Set (aux_sym_3628 (g + r))
  φ : aux_sym_3628 (g + r) → Fin n → ℂ
  k₀ : Subfield ℂ
  aux_sym_4293 : Countable k₀ ∧ F.aux_sym_4014 ≤ k₀
  op : ∀ T ∈ Ω, T ∈ aux_sym_10858 g r ∧ co M T c₀ ≠ 0 ∧ (∀ᶠ T' in 𝓝[aux_sym_10858 g r] T, T' ∈ Ω) ∧
    ∃ ψ : (Fin (g + r) → Fin (g + r) → ℂ) → Fin n → ℂ, AnalyticAt ℂ ψ T ∧ ∀ᶠ T' : aux_sym_3628 (g + r) in 𝓝[aux_sym_10858 g r] T, φ T' = ψ T'
def AuxNs536.η {M : ℕ} (𝒥 : AuxNs536 g r M) (T : aux_sym_3628 (g + r)) : AuxNs119 (g + r) ⊕ aux_sym_3063 g r M ⊕ Fin 𝒥.n → ℂ :=
  Sum.elim (aux_sym_261 T) (Sum.elim (F.aux_sym_138 (co M) 𝒥.c₀ T) (𝒥.φ T))
def AuxNs536.aux_sym_5475 {M : ℕ} (𝒥 : AuxNs536 g r M) : Prop :=
  ∀ (z : ℕ) (ξ : AuxNs119 (g + r) ⊕ aux_sym_3063 g r M ⊕ Fin 𝒥.n → ℂ) (D : Fin z → Derivation ℚ ℂ ℂ) (C : Subfield ℂ),
    (∀ t, t ∈ C ↔ ∀ j, D j t = 0) → 𝒥.k₀ ≤ C → 0 < z →
    (∀ P, Over 𝒥.k₀ P → (∀ T ∈ 𝒥.Ω, ∀ Δ : aux_sym_3628 (g + r), Δ.IsSymm → eval (Sum.elim (𝒥.η T) (aux_decl_308 𝒥.η T Δ)) P = 0) →
      ∀ j, eval (Sum.elim ξ fun k => D j (ξ k)) P = 0) →
    LinearIndependent ℂ (fun j k => D j (ξ (.inr (.inl k)))) →
    ∃ T ∈ 𝒥.Ω, F.aux_sym_138 (co M) 𝒥.c₀ T = (fun k => ξ (.inr (.inl k))) ∧ ∃ 𝔫, aux_sym_5787 𝔫 T ∧
      (∀ j, ∃ Δ ∈ aux_sym_5617 𝔫 T, aux_decl_308 (F.aux_sym_138 (co M) 𝒥.c₀) T Δ = fun k => D j (ξ (.inr (.inl k)))) ∧
      aux_sym_5355 𝔫 T + z ≤ subfieldComplexDef_10 C (fun p => ξ (.inl p)) + aux_sym_332 C (co M T) ∧
      (∃ T₀ ∈ aux_sym_179 𝔫 T, ∀ c k, co M T₀ k / co M T₀ c ∈ C) ∧
      ∀ 𝔮 T₁, aux_sym_7570 𝔮 T₁ → F.aux_decl_367 (aux_sym_10858 g r) (co M) C T ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T₁) →
        ∃ γ ∈ aux_sym_5353 g r M, ∃ h_step_31483, aux_sym_8668 (aux_sym_345 γ.1) 𝔫 h_step_31483 ∧ h_step_31483 ≤ 𝔮 ∧ aux_sym_7570 𝔮 (aux_sym_47 γ.1 T)
def auxDef_2462 : Prop := ∀ g, AuxNs1460 fun M => ∀ r, ∃ 𝒮 : Set (AuxNs536 g r M), 𝒮.Finite ∧ (∀ 𝒥 ∈ 𝒮, 𝒥.aux_sym_5475) ∧
  ∀ T ∈ aux_sym_10858 g r, ∃ 𝒥 ∈ 𝒮, T ∈ 𝒥.Ω

def AuxNs5132 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (x : ℕ → κ → ℂ), Countable K →
  (∃ ξ, AuxNs6773 K 𝒰 x ξ) ∧ ∀ ξ, AuxNs6773 K 𝒰 x ξ → (∀ᶠ m in (𝒰 : Filter ℕ), ∀ P, Over K P → eval ξ P = 0 → eval (x m) P = 0) ∧
    ∀ (κ' : Type) [Fintype κ'] (υ : κ' → ℂ), (∀ k, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range ξ)) (υ k)) →
      ∃ y : ℕ → κ' → ℂ, AuxNs6773 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ υ)
def auxDef_1437 : Prop := (∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (ξ aux_sym_444 : κ → ℂ),
    (∀ P, Over K P → eval ξ P = 0 → ∑ k, eval ξ (pderiv k P) * aux_sym_444 k = 0) →
      ∃ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) ∧ ∀ k, D (ξ k) = aux_sym_444 k) ∧
  ∀ (z : ℕ) (D : Fin z → Derivation ℚ ℂ ℂ), ∃ C : Subfield ℂ, (∀ t, t ∈ C ↔ ∀ j, D j t = 0) ∧ IsAlgClosed C ∧
    (∀ (κ : Type) [Fintype κ] (P : MvPolynomial κ ℂ) (x : κ → ℂ), Over C P → ∀ j,
      D j (eval x P) = ∑ k, eval x (pderiv k P) * D j (x k)) ∧
    ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), LinearIndependent ℂ (fun j k => D j (x k)) → z ≤ subfieldComplexDef_10 C x
def subfieldComplexEventuallyDef : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → aux_sym_3628 (g + r)),
  Countable K → F.aux_sym_4014 ≤ K → (∀ m, p m ∈ aux_sym_10858 g r) →
  (∀ p' : ℕ → aux_sym_3628 (g + r), (∀ m, p' m ∈ aux_sym_10858 g r) → ∃ q ∈ aux_sym_10858 g r, ∃ q' ∈ aux_sym_10858 g r, ∃ c₀ h_step_49064, co M q c₀ ≠ 0 ∧
    co M q' h_step_49064 ≠ 0 ∧ AuxNs6773 K 𝒰 (fun m => Sum.elim (F.aux_sym_138 (co M) c₀ (p m)) (F.aux_sym_138 (co M) h_step_49064 (p' m)))
      (Sum.elim (F.aux_sym_138 (co M) c₀ q) (F.aux_sym_138 (co M) h_step_49064 q'))) ∧
  ∀ 𝔲 (D : AuxNs462 g r M 𝔲), (∀ q ∈ aux_sym_10858 g r, ∀ c₀, co M q c₀ ≠ 0 →
      AuxNs6773 K 𝒰 (fun m => F.aux_sym_138 (co M) c₀ (p m)) (F.aux_sym_138 (co M) c₀ q) → D.AuxNs6770 K 𝒰 p q) ∧
    ∀ q, D.AuxNs6770 K 𝒰 p q → (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ D.aux_decl_367 K q) ∧ ∀ q', D.AuxNs6770 K 𝒰 p q' → D.aux_decl_367 K q' = D.aux_decl_367 K q
def matrixComplexDerivDef_24 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ 𝔲 (D : AuxNs462 g r M 𝔲) 𝔮,
  aux_decl_215 g 𝔲 ≤ 𝔮 → ∀ p, aux_sym_7570 𝔮 p →
  ∃ (β : (Fin (D.aux_sym_7125 p) → ℂ) → aux_sym_3628 (g + r)) (ρ : ℝ), 0 < ρ ∧ (∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ)) ∧
    ∀ w ∈ Metric.ball (0 : Fin (D.aux_sym_7125 p) → ℂ) ρ, aux_sym_7570 𝔮 (β w) ∧ β w ∈ D.aux_decl_367 F.aux_sym_4014 p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ aux_sym_5617 (aux_decl_215 g 𝔲) (β w) → y = 0

def mvpolyComplexDistDef_5 : Prop := ∀ (g r M δ : ℕ) (c ε : ℝ) (ι L κ β : Type) [Fintype ι] [Fintype L] [Fintype κ] [Fintype β],
  0 < M → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (X : ℝ) (S : Finset (aux_sym_3628 (g + r))) (v : aux_sym_3628 (g + r) → ι → ℤ)
    (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ) (R : L → MvPolynomial (ι ⊕ AuxNs119 (g + r)) ℂ), 1 ≤ X →
    (∀ k, (f k).totalDegree ≤ δ) → (∀ l, (R l).totalDegree ≤ δ) →
    (∀ p ∈ S, auxDef_12497 c p ∧ (∀ k, eval (co M p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun e => (v p e : ℂ)) (aux_sym_261 p)) (R l) = 0) ∧ ∀ e, |(v p e : ℝ)| ≤ X) →
    (∀ p' ∈ S, ∃ A : κ → AuxNs119 (g + r) → ℤ, (∀ k j, |(A k j : ℝ)| ≤ X) ∧
      (∀ Δ T : aux_sym_3628 (g + r), Δ.IsSymm → T.IsSymm → (∀ k, ∑ j, (A k j : ℂ) * aux_sym_261 Δ j = 0) →
        (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (aux_sym_261 T)) (R l) = 0) →
          ∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (aux_sym_261 (T + Δ))) (R l) = 0) ∧
      ∀ p ∈ S, (∀ l, eval (Sum.elim (fun e => (v p' e : ℂ)) (aux_sym_261 p)) (R l) = 0) → ∀ k, ‖∑ j, (A k j : ℂ) * aux_sym_261 p j‖ ≤ X) →
    C * X ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → aux_sym_3628 (g + r)) (d : ℂ → ι → ℂ), complexDistDef_15 T ∧ aux_sym_8435 d ∧ T 0 = p ∧
      (d 0 = fun e => (v p' e : ℂ)) ∧ mvpolyComplexDistDef_12 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (aux_sym_261 (T t))) (R l) = 0
def aux_sym_5170 {G : ℕ} (U : Set (AuxNs196 G ℂ)) (T : aux_sym_3628 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => aux_sym_9036 T * A * aux_sym_1179 T) '' U))
def aux_sym_10299 {G : ℕ} (U : Set (AuxNs196 G ℂ)) (T : aux_sym_3628 G) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun A => (aux_sym_9036 T * A, A * aux_sym_1179 T)) '' U))
def auxDef_10196 : Prop := ∀ g r, (∀ (𝔥 : Lie (g + r)) T₀, aux_sym_7570 𝔥 T₀ →
    (∀ T ∈ aux_sym_10858 g r, aux_sym_7570 𝔥 T ↔ aux_sym_5170 (aux_sym_13 𝔥) T ≤ aux_sym_5170 (aux_sym_13 𝔥) T₀ ∧ aux_sym_10299 (aux_sym_13 𝔥) T ≤ aux_sym_10299 (aux_sym_13 𝔥) T₀) ∧
    (∀ T Δ : aux_sym_3628 (g + r), fromBlocks 0 Δ 0 0 ∈ aux_sym_13 𝔥 →
      aux_sym_5170 (aux_sym_13 𝔥) (T + Δ) = aux_sym_5170 (aux_sym_13 𝔥) T ∧ aux_sym_10299 (aux_sym_13 𝔥) (T + Δ) = aux_sym_10299 (aux_sym_13 𝔥) T) ∧
    aux_sym_9036 T₀ * aux_sym_8744 T₀ * aux_sym_1179 T₀ = 0 ∧ ∀ Δ : aux_sym_3628 (g + r),
      (aux_sym_9036 Δ - aux_sym_9036 0) * aux_sym_8744 T₀ * aux_sym_1179 T₀ + aux_sym_9036 T₀ * aux_sym_8744 T₀ * (aux_sym_1179 Δ - aux_sym_1179 0) = (-2 * I) • Δ) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ (𝔥 : Lie (g + r)) T, auxDef_12497 c T → aux_sym_7570 𝔥 T →
    ∃ Y ∈ aux_sym_13 𝔥, ∀ i j, ‖(fromBlocks 0 T 0 0 : AuxNs196 (g + r) ℂ) i j - Y i j‖ ≤ C
def mvpolyFinrankSubmoduleDef : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ), ∃ (n : ℕ) (P : Fin n → MvPolynomial (ι × κ) ℂ),
  ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x))
def complexDef_491 : Prop := ∀ g r (𝔩 : Lie (g + r)) T₀, aux_sym_5787 𝔩 T₀ → ∃ 𝒬 : Set (MvPolynomial (AuxNs119 (g + r)) ℂ),
  (∀ P ∈ 𝒬, ∀ T ∈ aux_sym_179 𝔩 T₀, eval (aux_sym_261 T) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (aux_sym_261 (T₀ + t • Δ)) P) 0 = 0) → Δ ∈ aux_sym_5617 𝔩 T₀
def traceSubmoduleComplexDef : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ (𝔥 : Lie (g + r)) T N, auxDef_12497 c T → aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 N →
  ∃ (h l : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) → AuxNs196 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    aux_sym_13 𝔥 = Submodule.span ℂ (Set.range fun k => toC (aux_sym_345 (h k))) ∧
    ∀ Y, Y ∈ aux_sym_13 𝔥 ↔ ∀ k, (toC (aux_sym_345 (l k)) * Y).trace = 0
def complexDistDef_21 : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ V (Z : aux_sym_4509 g r M 𝔲) (T : ℂ → aux_sym_3628 (g + r)), F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V →
  complexDistDef_15 T → T 0 ∈ Z.AuxStruct4 → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, aux_sym_5787 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ aux_sym_179 𝔩 (T 0)) →
    mvpolyComplexDistDef_12 (1 + aux_sym_5355 (𝔩 ⊓ aux_sym_2974 𝔲 (T 0)) (T 0)) (aux_sym_6188 T)) → D.AuxNs156 V (T 0)
def aux_sym_8091 : Prop := aux_sym_9184 fun g r _ _ D => ∀ V, F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 V → ∀ p ∈ aux_sym_10858 g r,
  (∀ p' ∈ aux_sym_10858 g r, aux_sym_5591 (D.θ p) (D.θ p') → D.aux_sym_251 p' = D.aux_sym_251 p ∧ (D.AuxNs156 V p' → D.AuxNs156 V p)) ∧
  ∀ γ, AuxNs3229 γ → F.aux_sym_223 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_47 γ.1 '' V) ∧ D.aux_sym_251 (aux_sym_47 γ.1 p) = aux_sym_47 γ.1 '' D.aux_sym_251 p ∧
    (D.AuxNs156 (aux_sym_47 γ.1 '' V) (aux_sym_47 γ.1 p) → D.AuxNs156 V p)
def auxDef_13518 : Prop := aux_sym_9184 fun g r _ _ D => F.AuxNs139 (aux_sym_10858 g r) D.θ D.aux_sym_251 D.AuxStruct232

def schemeRingHomSubfieldDef : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ,
  F.AuxNs400 X θ 𝒯 → F.Spec X θ aux_sym_1043 sp AuxStruct232 ζ → F.AuxNs139 X θ sp AuxStruct232 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  ∀ V, F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ E) V → ∀ c k : ℕ,
    {S | ∃ p ∈ V, (∀ c₀ i, IsAlgebraic E (F.aux_sym_138 θ c₀ p i)) ∧ ¬ F.AuxNs156 X θ sp V p ∧ S = sp p ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.AuxNs39 X θ σ p p' → ∀ d, F.AuxNs823 E d (θ p') →
        AuxStruct232 (sp p') (c * d ^ k)}.Finite
def aux_decl_271 (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def aux_sym_240 {n : ℕ} (T : aux_sym_3628 (g + r)) (w : Fin n → ℂ) : aux_sym_3628 (g + (r + n)) :=
  pull (aux_decl_271 r n) T + aux_sym_161 g (diagonal (Fin.addCases (fun _ => 0) w))
def AuxNs99 (cls : AuxNs2220) : Prop := ∀ g r M 𝔲 V, cls g r M 𝔲 V → (∀ S ∈ 𝔲, S.IsSymm) → (∀ V' ⊆ V, cls g r M 𝔲 V') ∧
  (∃ 𝔮 T, aux_sym_7570 𝔮 T ∧ aux_decl_215 g 𝔲 ≤ 𝔮 ∧ V ∩ aux_sym_10858 g r ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T) ∧ cls g r M 𝔲 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T))) ∧
  (∀ 𝔮 h_step_41492 𝔟 T, aux_sym_7570 h_step_41492 T → h_step_41492 ≤ 𝔮 → aux_sym_7570 𝔮 T → V = aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔮 T) → 𝔟 ≤ h_step_41492 → h_step_41492 ≤ 𝔟.normalizer →
    aux_decl_215 g 𝔲 ≤ 𝔟 → ∃ h_step_15204 aux_sym_2540, AuxNs386 h_step_41492 𝔟 h_step_15204 aux_sym_2540 ∧ cls g r M aux_sym_2540 V) ∧
  ∀ n (h_step_2034 : Sub (r + n)), (∀ S', S' ∈ h_step_2034 ↔ ∃ S ∈ 𝔲, S' = (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n) →
    ∃ 𝔮 T₀, aux_sym_7570 𝔮 T₀ ∧ aux_decl_215 g h_step_2034 ≤ 𝔮 ∧ cls g (r + n) M h_step_2034 (aux_sym_1032 (aux_sym_5353 g (r + n) M) (aux_sym_179 𝔮 T₀)) ∧
      ∀ T ∈ V ∩ aux_sym_10858 g r, ∃ γ ∈ aux_sym_5353 g r M, ∀ w : Fin n → ℂ, aux_sym_7570 𝔮 (aux_sym_240 (aux_sym_47 γ.1 T) w)
def auxDef_4493 : Prop := AuxNs99 AuxNs366
def auxDef_3543 : Prop := ∀ cls, AuxNs99 cls → finrankComplexDef_4 cls → auxDef_11668 cls
def auxDef_4593 : Prop := aux_sym_9184 fun g r M 𝔲 D => ∀ (n : ℕ) (h_step_2034 : Sub (r + n)) (D' : AuxNs462 g (r + n) M h_step_2034) (κ : Fin n → ℂ),
  (∀ S', S' ∈ h_step_2034 ↔ ∃ S ∈ 𝔲, S' = (aux_decl_271 r n)ᵀ * S * aux_decl_271 r n) →
  AlgebraicIndependent ℚ κ → ∀ (K : Subfield ℂ) (w : ℕ → Fin n → ℂ), IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → (∀ k j, ex (w k j / 2) = κ j + k) →
  (∀ k, ∃ (π : aux_sym_3063 g (r + n) M → aux_sym_3063 g r M) (t : aux_sym_3063 g (r + n) M → ℂ), (∀ i, t i ∈ K) ∧
    ∀ T ∈ aux_sym_10858 g r, aux_sym_240 T (w k) ∈ aux_sym_10858 g (r + n) ∧ ∀ i, co M (aux_sym_240 T (w k)) i = co M T (π i) * t i) ∧
  ∀ T ∈ aux_sym_10858 g r, (∀ k, D'.aux_sym_7125 (aux_sym_240 T (w k)) = aux_sym_332 K (D.θ T) + n ∧
      aux_sym_5355 (aux_sym_2974 h_step_2034 (aux_sym_240 T (w k))) (aux_sym_240 T (w k)) ≤ aux_sym_5355 (aux_sym_2974 𝔲 T) T + n) ∧
    ∃ k, aux_sym_5355 (aux_sym_2974 𝔲 T) T + n ≤ aux_sym_5355 (aux_sym_2974 h_step_2034 (aux_sym_240 T (w k))) (aux_sym_240 T (w k))
def auxDef_2580 : Prop := ∀ cls, AuxNs99 cls → auxDef_11668 cls → auxDef_9695 cls

def complexDef_390 : Prop := ∀ g r M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ (f : aux_sym_3628 (g + r) → ℂ) (e N : ℕ) (C : ℝ),
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ aux_sym_10858 g r} →
  (∀ T ∈ aux_sym_10858 g r, ∀ T' ∈ aux_sym_10858 g r, ∀ s : ℂ, co M T' = s • co M T → f T' = s ^ e * f T) →
  (∀ T ∈ aux_sym_10858 g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ‖f T‖ ≤ C * X ^ N * ‖co M T‖ ^ e) →
  F.aux_sym_223 (aux_sym_10858 g r) (F.aux_sym_4243 (co M)) {T ∈ aux_sym_10858 g r | f T = 0}
def auxDef_13267 : Prop := ∀ (A A' : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (aux_sym_1043 : Set A → Prop) (X' : Set A') (𝓕' : Set (A' → ℂ))
  (h_step_11405 : Set A' → Prop) (φ : Set A → Set A'), F.AuxStruct322 X' 𝓕' → F.auxDef_10868 X' 𝓕' h_step_11405 → aux_sym_1043 X →
  (∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁) → φ ∅ = ∅ →
  Set.BijOn φ {W | F.aux_sym_223 X 𝓕 W} {W' | F.aux_sym_223 X' 𝓕' W' ∧ W' ⊆ φ X} →
  (∀ W W₁, F.aux_sym_223 X 𝓕 W → F.aux_sym_223 X 𝓕 W₁ → F.aux_sym_223 X 𝓕 (W ∪ W₁)) → F.aux_sym_223 X 𝓕 ∅ →
  (∀ S, aux_sym_1043 S ↔ F.aux_sym_223 X 𝓕 S ∧ h_step_11405 (φ S)) →
  F.AuxStruct322 X 𝓕 ∧ F.auxDef_10868 X 𝓕 aux_sym_1043 ∧ F.aux_decl_20 X 𝓕 X = F.aux_decl_20 X' 𝓕' (φ X) ∧
    ((∀ V', F.auxDef_14139 X' 𝓕' V' → V' ⊆ φ X → {W | F.auxDef_1201 X' 𝓕' h_step_11405 V' W}.Finite) → F.auxDef_7149 X 𝓕 aux_sym_1043)
def auxDef_7059 : Prop := auxDef_9695 AuxNs366 → subgroupDef_41
def auxDef_10100 : Prop := auxDef_9695 submoduleDef_29 → subgroupDef_17
theorem aux_lem_17182 (h : auxDef_9695 AuxNs366) : auxDef_9695 submoduleDef_29 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b r 𝔲 D V c _ => h₁ M a b r 𝔲 D V c trivial⟩
end aux_sym_2832
