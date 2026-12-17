import Proofs.NumberField.NumberFieldFinrank9
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation10
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleNeZero
set_option autoImplicit false

namespace AuxNs5267
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs ENNReal Matrix
noncomputable section
abbrev AuxStruct153 (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def aux_sym_387 {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → AuxStruct153 M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def AuxNs2529 (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure AuxNs6671 (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def aux_sym_8954 (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, AuxNs2529 k O u → O.valuation g ^ A < O.valuation (auxDef_7729 D u) ^ A * w O
end
def auxDef_1665 (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, AuxNs6671 k D y → P k L n D y
def auxDef_9151 : Prop := auxDef_1665 fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → aux_sym_8954 D g A (aux_sym_9734 · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < aux_sym_9734 O s
def aux_sym_672 : Prop := auxDef_1665 fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, aux_sym_8954 D (g i) A (aux_sym_9734 · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → aux_sym_9734 O s = aux_sym_9734 O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, auxDef_7729 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      aux_sym_9734 O g ^ A ≤ O.valuation (auxDef_7729 D u) ^ A * (aux_sym_9734 O s * max 1 (aux_sym_9734 O b) ^ A)

structure AuxStruct302 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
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
structure AuxStruct17 {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (AuxStruct153 M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → AuxStruct153 M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def aux_sym_4751 {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → AuxStruct153 M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def AuxNs292 {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (AuxStruct153 M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ aux_sym_407 Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, aux_sym_79 Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def matrixDetAlgHomDef_5 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : AuxStruct302 ℚ Ω), ∃ (A : AuxStruct17 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), AuxNs6671 ℚ D y → AuxNs292 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 D (η * (C.map (algebraMap Ω L) *ᵥ aux_sym_4751 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, aux_sym_9734 O ((aux_sym_387 Φ.F)^[ν] (x i)) ^ w a

instance (σ : AuxStruct286) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 σ.Q).injective
structure AuxStruct28 (σ : AuxStruct286) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → AuxStruct153 M aux_sym_7787
  fld_2081 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → AuxStruct153 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (AuxStruct153 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ aux_sym_407 σ.Q x → aux_sym_387 F x = 0 → x = 0
variable {σ : AuxStruct286}
def aux_sym_9152 (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def AuxStruct28.P (D : AuxStruct28 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ aux_sym_407 σ.Q x ∧ (∀ j, aux_sym_9152 (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : aux_sym_7787), m < n ∧ (aux_sym_387 (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (aux_sym_387 (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure AuxStruct249 (σ : AuxStruct286) extends AuxStruct28 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (AuxStruct153 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  aux_sym_472 : ∀ x ∈ toAuxStruct28.P, ∃ c : σ.Q, c • aux_sym_387 F x ∈ toAuxStruct28.P
  dense : ∀ (G : AuxStruct153 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toAuxStruct28.P, eval x G ≠ 0
def AuxStruct249.aux_sym_3136 (D : AuxStruct249 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  aux_sym_407 σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ aux_sym_9734 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def aux_sym_7622 {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (AuxStruct153 M Q)) (F : Fin (M + 1) → AuxStruct153 M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure AuxStruct77 (σ : AuxStruct286) extends AuxStruct249 σ where
  aux_sym_7045 : toAuxStruct249.aux_sym_3136
  frame : 1 ∈ toAuxStruct28.P ∧ ∀ j, Pi.single j 1 ∈ toAuxStruct28.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toAuxStruct28.P ∧ y i 0 = 1
  one : σ.aux_sym_9676 y.uncurry = 1
  aux_sym_3724 : aux_sym_7622 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev AuxStruct77.E (D : AuxStruct77 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev AuxStruct77.J (D : AuxStruct77 σ) : Ideal (AuxStruct153 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def auxDef_12687 : Prop := ¬ auxDef_122 → ∃ σ, Nonempty (AuxStruct249 σ)
def AuxNs6120 : Prop := ∀ σ, AuxStruct249 σ → ∃ D : AuxStruct249 σ, D.aux_sym_3136
def auxDef_4493 : Prop := ∀ σ (D : AuxStruct28 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → aux_sym_9152 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, aux_sym_7622 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → AuxStruct153 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def auxDef_6004 : Prop := ∀ (σ : AuxStruct286) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def auxDef_11151 : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (AuxStruct153 M Q))
  (F : Fin (M + 1) → AuxStruct153 M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ aux_sym_407 Q x → aux_sym_387 F x = 0 → x = 0) → (∀ (G : AuxStruct153 M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ aux_sym_407 Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * aux_sym_387 F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → AuxStruct153 M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ aux_sym_7622 E I F'
def auxDef_12162 : Prop := ∀ σ (D : AuxStruct249 σ), D.aux_sym_3136 → ∃ σ', Nonempty (AuxStruct77 σ')
def aux_sym_2880 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.aux_sym_9676 x ≤ C
def aux_sym_8538 : Prop := ∀ (σ : AuxStruct286) (T : Set σ.Q), (∀ a ∈ T, aux_sym_9152 a ∧ σ.aux_sym_9676 ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), AuxNs6671 ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, auxDef_7729 D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.eventuallyEnnrealNnrealDef (fun u : U => e (auxDef_7729 D u.1)) (fun u i => e (u.1 i)) 0
def aux_sym_7320 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ (A : AuxStruct17 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AuxNs292 D.J D.κ x → σ.aux_sym_9676 (C *ᵥ aux_sym_4751 (A.P a) x) ≤ C₀
def aux_decl_891 : Prop := auxDef_4493 → aux_sym_2880 → aux_sym_8538 → aux_sym_672 → matrixDetAlgHomDef_5 → aux_sym_7320
def auxDef_3486 : Prop := ∀ (σ : AuxStruct286) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.aux_sym_9676 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.aux_sym_9676 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def aux_sym_10572 : Prop := ∀ σ (D : AuxStruct77 σ), ∃ (A : AuxStruct17 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : AuxStruct153 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, aux_sym_387 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.aux_sym_9676 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def auxDef_2173 : Prop := auxDef_4493 → auxDef_6004 → auxDef_3486 → aux_sym_7320 → aux_sym_10572
def auxDef_11421 : Prop := auxDef_4493 → auxDef_11151 → aux_sym_2880 → aux_sym_10572 → ∀ σ, IsEmpty (AuxStruct77 σ)

theorem aux_lem_11626 (red : auxDef_12687) (aux_sym_2804 : AuxNs6120) (aux_sym_5353 : auxDef_4493) (sat : auxDef_6004) (aux_sym_3724 : auxDef_11151) (aux_sym_7649 : auxDef_12162) (hb : aux_sym_2880) (aux_sym_6865 : aux_sym_8538) (loc : aux_sym_672) (aux_sym_3640 : matrixDetAlgHomDef_5)
    (aux_sym_838 : aux_decl_891) (det : auxDef_3486) (cr : auxDef_2173) (en : auxDef_11421) : auxDef_122 := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := aux_sym_2804 σ D
  obtain ⟨σ, ⟨G⟩⟩ := aux_sym_7649 σ D c
  exact (en aux_sym_5353 aux_sym_3724 hb (cr aux_sym_5353 sat det (aux_sym_838 aux_sym_5353 hb aux_sym_6865 loc aux_sym_3640)) σ).false G

end
end AuxNs5267
