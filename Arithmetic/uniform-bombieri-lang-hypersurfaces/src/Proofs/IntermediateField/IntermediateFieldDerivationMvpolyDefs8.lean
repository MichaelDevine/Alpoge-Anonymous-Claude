import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.NumberField.NumberFieldMvpolyMatrix56
set_option autoImplicit false

namespace AuxNs5267.S
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs ENNReal Matrix
noncomputable section
structure AuxStruct302 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (AuxStruct153 M Ω)
  hom : Hom I
  aux_sym_3431 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (AuxStruct153 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → AuxStruct153 M Ω
  aux_sym_2222 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  aux_sym_5331 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ aux_sym_407 Ω x → aux_sym_9734 O (aux_sym_387 F x) = aux_sym_9734 O x ^ δ
def matrixDetAlgHomDef_5 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : AuxStruct302 ℚ Ω), ∃ (A : AuxStruct17 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), AuxNs6671 ℚ D y → AuxNs292 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 D (η * (C.map (algebraMap Ω L) *ᵥ aux_sym_4751 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, aux_sym_9734 O ((aux_sym_387 Φ.F)^[ν] (x i)) ^ w a

structure AuxStruct28 (d : ℕ) (σ : AuxStruct286) extends AuxNs5267.AuxStruct28 σ where
  K : σ.I → aux_sym_349
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : AuxStruct286} {d : ℕ}
def aux_sym_9152 (K : σ.I → aux_sym_349) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def AuxStruct28.aux_sym_8100 (D : AuxStruct28 d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ aux_sym_407 σ.Q x ∧ (∀ j, aux_sym_9152 D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, aux_decl_372 ((aux_sym_387 (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def AuxStruct28.P (D : AuxStruct28 d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.aux_sym_8100 c
structure AuxStruct249 (d : ℕ) (σ : AuxStruct286) extends toS : AuxStruct28 d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (AuxStruct153 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  aux_sym_472 : ∀ x ∈ toS.P, ∃ c : σ.Q, c • aux_sym_387 F x ∈ toS.P
  dense : ∀ (G : AuxStruct153 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.aux_sym_8100 1, eval x G ≠ 0
def AuxStruct249.aux_sym_3136 (D : AuxStruct249 d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  aux_sym_407 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ aux_sym_9734 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure AuxStruct77 (d : ℕ) (σ : AuxStruct286) extends AuxStruct249 d σ where
  aux_sym_7045 : toAuxStruct249.aux_sym_3136
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.aux_decl_25 ω = 0
  one : σ.aux_sym_9676 y.uncurry = 1
  aux_sym_3724 : aux_sym_7622 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev AuxStruct77.E (D : AuxStruct77 d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev AuxStruct77.J (D : AuxStruct77 d σ) : Ideal (AuxStruct153 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def AuxStruct249.auxDef_12108 (D : AuxStruct249 d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def auxDef_12687 : Prop := ¬ aux_sym_270 → ∃ σ, ∃ D : AuxStruct249 1 σ, D.auxDef_12108
def AuxNs6120 : Prop := ∀ σ (D : AuxStruct249 1 σ), D.auxDef_12108 → ∃ D : AuxStruct249 1 σ, D.auxDef_12108 ∧ D.aux_sym_3136
def auxDef_12162 : Prop := ∀ σ (D : AuxStruct249 1 σ), D.auxDef_12108 → D.aux_sym_3136 → ∃ σ', Nonempty (AuxStruct77 1 σ')
def auxDef_1699 : Prop := ¬ AuxNs5666 → ∃ d σ, Nonempty (AuxStruct77 d σ)
def auxDef_2876 : Prop := aux_sym_270 → AuxNs4035
def aux_sym_2880 : Prop := ∀ d σ (D : AuxStruct77 d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.aux_sym_9676 x ≤ C
def aux_sym_8538 (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : AuxStruct286) (K : σ.I → aux_sym_349) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, aux_sym_9152 K a ∧ σ.aux_sym_9676 ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), AuxNs6671 ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, auxDef_7729 D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.eventuallyEnnrealNnrealDef (fun u : U => e (auxDef_7729 D u.1)) (fun u i => e (u.1 i)) (c * H)
def aux_sym_7320 (d : ℕ) : Prop := ∀ σ (D : AuxStruct77 d σ), ∃ (A : AuxStruct17 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → AuxNs292 D.J D.κ x → σ.aux_sym_9676 (C *ᵥ aux_sym_4751 (A.P a) x) ≤ C₀
def aux_sym_10572 (d : ℕ) : Prop := ∀ σ (D : AuxStruct77 d σ), ∃ (A : AuxStruct17 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : AuxStruct153 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, aux_sym_387 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.aux_sym_9676 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def aux_decl_891 : Prop := aux_sym_2880 → (aux_sym_8538 1 → AuxNs5267.matrixDetAlgHomDef_5 → aux_sym_7320 1) ∧ ∀ d, aux_sym_8538 d → matrixDetAlgHomDef_5 → aux_sym_7320 d
def auxDef_2173 : Prop := ∀ d, aux_sym_7320 d → aux_sym_10572 d
def auxDef_11421 : Prop := aux_sym_2880 → ∀ d, aux_sym_10572 d → ∀ σ, IsEmpty (AuxStruct77 d σ)

theorem aux_lem_2887 (red : auxDef_12687) (aux_sym_2804 : AuxNs6120) (aux_sym_7649 : auxDef_12162) (hb : aux_sym_2880) (aux_sym_6865 : aux_sym_8538 1) (aux_sym_3640 : AuxNs5267.matrixDetAlgHomDef_5) (aux_sym_838 : aux_decl_891) (cr : auxDef_2173) (en : auxDef_11421) : aux_sym_270 :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := aux_sym_2804 σ D t
    obtain ⟨σ, ⟨G⟩⟩ := aux_sym_7649 σ D t c
    exact (en hb 1 (cr 1 ((aux_sym_838 hb).1 aux_sym_6865 aux_sym_3640)) σ).false G
theorem aux_lem_12865 (red : auxDef_1699) (hb : aux_sym_2880) (aux_sym_6865 : ∀ d, aux_sym_8538 d) (aux_sym_3640 : matrixDetAlgHomDef_5) (aux_sym_838 : aux_decl_891) (cr : auxDef_2173) (en : auxDef_11421) : AuxNs5666 := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((aux_sym_838 hb).2 d (aux_sym_6865 d) aux_sym_3640)) σ).false G

end
end AuxNs5267.S
