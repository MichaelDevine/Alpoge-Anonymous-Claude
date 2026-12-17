import Proofs.General.AuxDefs37
import Proofs.Scheme.SchemeIntermediateFieldNumberField29

noncomputable section
namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open AuxNs409 AuxStruct314 MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def aux_sym_77 (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, algHomDef_4 q f w}

def schemeRingHomEventuallyDef (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, aux_sym_234 q ∈ U ↔ ∀ᶠ k in 𝒰, aux_sym_234 (p k) ∈ U) ∧ ∀ f w, algHomDef_4 q f (ℓ w) ↔ ∀ᶠ k in 𝒰, algHomDef_4 (p k) f (w k)

def AuxNs3351 (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, algHomDef_4 p f a → ∃ w, algHomDef_4 q f w ∧ W.valuation (w - algebraMap K L a) < 1

def aux_decl_652 (Φ : AuxStruct314) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (aux_sym_77 q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.auxDef_13980 (aux_sym_234 t)

structure SchemeStruct9 (Φ : AuxStruct323) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  aux_sym_7162 : aux_decl_652 Φ.toAuxStruct314 (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  aux_sym_3745 : ∀ j, AuxNs3351 q (W j) (p j)
  mem : ∀ j : Fin n, aux_sym_234 (p j.succ) ∈ Set.range Φ.z

def mvpolyAlgHomDef_8 {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  AuxNs3650 N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def auxDef_10770 (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  AuxNs1035 b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def schemeRingHomDef_21 (P : ∀ (Φ : AuxStruct314) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : AuxStruct314) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, ringHomEventuallyDef 𝒰 e → P Φ 𝒰 e p

def auxDef_13816 : Prop := schemeRingHomDef_21 fun _ 𝒰 _ _ _ _ e p => ∃ q, schemeRingHomEventuallyDef 𝒰 e p q

def eventuallyDef_13 : Prop := schemeRingHomDef_21 fun _ 𝒰 _ _ _ _ e p => ∀ p' q, schemeRingHomEventuallyDef 𝒰 e p q → schemeRingHomEventuallyDef 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def ringHomDef_93 : Prop := schemeRingHomDef_21 fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', ringHomEventuallyDef 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → schemeRingHomEventuallyDef 𝒰 e p p' →
    schemeRingHomEventuallyDef 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def auxDef_4178 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), aux_sym_77 q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def schemeRingHomAlgHomDef_4 : Prop := ∀ (Φ : AuxStruct314) (P : Φ.AuxStruct203) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → aux_sym_234 q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, schemeDef_249 t (V := P.V) g (t' g)) ∧ (∀ a, algHomDef_4 q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (aux_sym_77 q)

def schemeMvpolyRingHomDef_4 : Prop := ∀ (Φ : AuxStruct323) (χ : Φ.AuxStruct121) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), ringHomEventuallyDef 𝒰 e → (∀ k, SchemeStruct9 Φ (q k) (W k) (p k) ∧
    mvpolyAlgHomDef_8 (W k) N (z k) (G k) (a k) ∧ aux_sym_234 (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), SchemeStruct9 Φ q' W' p' ∧
        mvpolyAlgHomDef_8 W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          schemeRingHomEventuallyDef 𝒰 e (fun k => p k 0) (p' 0)

def schemeDef_204 (P : ∀ (Φ : AuxStruct323) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : AuxStruct323) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), SchemeStruct9 Φ q W p → P Φ q W p

def ringHomAlgHomComapDef_4 : Prop := schemeDef_204 fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    SchemeStruct9 Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def schemeRingHomAlgHomDef_2 : Prop := ∀ (Φ : AuxStruct314) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), aux_decl_652 Φ t q →
    ∃ (φ : Φ.aux_sym_2892 K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def schemeDef_14 : Prop := auxDef_6653 fun {Φ E} _ _ φ => aux_decl_652 Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.AuxStruct13 => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.AuxStruct13,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.AuxStruct13) W, AuxNs3351 φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = aux_sym_5398 x.aux_decl_415

def AuxNs339 : Prop := ∀ (F : Type) [Field F] (C C' : AuxNs2369 F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.AuxStruct13) (x' : C'.AuxStruct13),
    (∀ g, e g ∈ aux_sym_5398 x.aux_decl_415 ↔ g ∈ aux_sym_5398 x'.aux_decl_415) → x.1 ≫ f.hom = x'.1

def schemeDef_196 : Prop := schemeDef_204 fun Φ {n K _} _ _ _ _ W _ => Φ.schemeDef_181 n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, SchemeStruct9 Φ q W p ∧ p 0 = x}.Finite

def ringHomSubfieldDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def auxDef_3283 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → AuxNs3650 N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def schemeMvpolySubfieldDef (Φ : AuxStruct323) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.schemeDef_181 n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, mvpolyAlgHomDef_8 W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ aux_sym_77 x, IsAlgebraic k α

def auxDef_13206 : Prop := schemeDef_204 fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → schemeMvpolySubfieldDef Φ W (p 0)

def auxDef_8711 : Prop := schemeDef_204 fun Φ _ _ _ _ _ _ _ W p => schemeMvpolySubfieldDef Φ W (p 0)

def schemeNumberFieldMvpolyDef (Φ : AuxStruct323) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.schemeDef_181 n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, SchemeStruct9 Φ q W p →
    mvpolyAlgHomDef_8 W N z G a → aux_sym_234 q ∈ U → algHomDef_4 (p 0) f α →
      logHeight₁ α ≤ c * (numberFieldMvpolyCoeffDef G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def auxDef_4474 : Prop := ∀ (Φ : AuxStruct323) (χ : Φ.AuxStruct121) (u : χ.B), schemeNumberFieldMvpolyDef Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def auxDef_6364 : Prop := ∀ Φ : AuxStruct323, schemeNumberFieldMvpolyDef Φ ⊤

def auxDef_13279 (Φ : AuxStruct323) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E), φ.C.AuxStruct13 → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (x : φ.C.AuxStruct13) (y : Fin n → φ.C.AuxStruct13) H,
  Function.Injective y → φ.i x.aux_decl_415 ∉ Set.range Φ.z → (∀ j, φ.i (y j).aux_decl_415 ∈ Set.range Φ.z) → 0 ≤ H →
    intermediateFieldNumberFieldMvpolyDef_8 (insert x (Set.range y)) N H → P φ x H

def auxDef_1243 : Prop := ∀ (Φ : AuxStruct323) (n N : ℕ) (f : Φ.K), Φ.schemeDef_181 n → ∃ c : ℕ,
  auxDef_13279 Φ n N fun {E} _ _ φ x H => ∀ α, algHomDef_4 (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def auxDef_231 : Prop := derivationDef_111 fun {A B} _ _ _ δ => IsDualising2 δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def auxDef_1580 : Prop := ∀ Φ : AuxStruct323, auxDef_7880 Φ.f ∧ auxDef_7880 Φ.aux_decl_95 ∧
  ∀ y, Φ.f y ∈ aux_sym_5398 y ∧ (AuxNs5534 y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def auxDef_843 : Prop := ∀ (Φ : AuxStruct323) (χ : Φ.AuxStruct121) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  AuxNs5534 y (χ.ι a / Φ.f y) → AuxNs5534 y (χ.ι (χ.δ a))

def AuxNs304 : Prop := ∀ Φ : AuxStruct323, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.AuxNs4935) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, AuxNs5534 z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, AuxNs5534 z ((P j).ι (a j))) ∨ ∀ z ∈ U j, AuxNs5534 z ((P j).ι ((P j).δ (a j))))

def schemeCompactDef : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → auxDef_7880 c → auxDef_7880 f →
  (∀ z ∈ U, s / c z ∈ aux_sym_5398 z ∧ (AuxNs5534 z (s / c z) → g / f z ∈ aux_sym_5398 z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ aux_sym_5398 z

def iSupDef_6 : Prop := ∀ (Φ : AuxStruct314) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), auxDef_7880 c → auxDef_7880 f →
  schemeDef_130 Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, AuxNs5534 z (η i / c z ^ m) ∧ AuxNs5534 z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ aux_sym_5398 z ∧ η i / c z ^ m * (f (y i) / f z) ∈ aux_sym_5398 z

def ringHomComplexNormDef_9 : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), numberFieldDef_95 fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, auxDef_2399 τ M H z) → (∀ χ : AuxNs43 K σ, ∃ z ∈ Z, auxDef_10770 {x | ‖χ.1 x‖ ≤ N} m s z) →
      integralRingHomComplexDef σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def AuxNs6155 : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def numberFieldAlgHomFinsetDef_4 {E : Type} [Field E] [NumberField E] {C : AuxNs2369 E} (x : C.AuxStruct13) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), auxDef_14182 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, AuxNs6166 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, auxDef_2399 τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, aux_decl_937 β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, aux_decl_937 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, auxDef_10770 (β' N) m y.1 z

def numberFieldFinrankDef_98 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : AuxNs2369 E) (x : C.AuxStruct13) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  numberFieldAlgHomFinsetDef_4 x T a b m k M N H → AuxNs785 x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def numberFieldFinsetCardDef_10 (Φ : AuxStruct314) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.AuxNs2025 (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, schemeDef_249 φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, auxDef_2399 τ M H z) ∧ ∀ β (η : Φ.K) η', aux_decl_937 β →
        AuxNs314 φ.q (β N) U (S η) → algHomDef_4 φ.q (η / Φ.c (aux_sym_234 φ.q) ^ m) η' →
          ∃ z ∈ Z, auxDef_10770 (β (N * N')) m (η' * κ ^ m) z

def auxDef_4456 : Prop := ∀ (Φ : AuxStruct314) (P : Φ.AuxNs4935) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  numberFieldFinsetCardDef_10 Φ U (fun η => insert (η / P.e ^ m) P.aux_sym_10183) (V := P.V) P.g m

def auxDef_6408 : Prop := ∀ (Φ : AuxStruct314) (P : Φ.AuxNs4935) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, AuxNs5534 z (P.ι (P.δ a))) →
    numberFieldFinsetCardDef_10 Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def auxDef_9803 : Prop := ∀ Φ : AuxStruct323, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.AuxNs4935), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, numberFieldFinsetCardDef_10 Φ.toAuxStruct314 (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.aux_decl_95 z ^ m * Φ.f z) ∈ aux_sym_5398 z → S η ⊆ aux_sym_5398 z

def finrankDef_75 : Prop := ∀ (Φ : AuxStruct323) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  schemeDef_130 Φ.π Φ.aux_decl_95 → Φ.schemeDef_181 n → aux_decl_163 Φ.aux_decl_95 s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    auxDef_13279 Φ n N₀ fun {E} _ _ φ x H => ∀ a b, auxDef_197 (x.1 ≫ φ.i) s a → auxDef_197 (x.1 ≫ φ.i) r b →
      numberFieldAlgHomFinsetDef_4 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end aux_sym_5167.AuxNs2369.aux_sym_126
