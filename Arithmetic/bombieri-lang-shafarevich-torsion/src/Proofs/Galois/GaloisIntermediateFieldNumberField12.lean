import Mathlib
import Proofs.NumberField.NumberFieldMvpolyFinrank47
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly38
import Proofs.Scheme.SchemeMvpolyFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs4326

open Filter NumberField IsDedekindDomain aux_sym_2662.Z aux_sym_1422 aux_sym_8266

noncomputable section

def aux_sym_6281 {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem aux_eq_lem_14273 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : aux_sym_176 a x = aux_sym_6281 a x := rfl

def aux_sym_9569 {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => aux_sym_6281 (b l) x

def aux_sym_1148 {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def aux_sym_2064 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | aux_sym_6281 a x = 1}

def submoduleAlgHomDef_6 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = aux_sym_6281 a x}

def submoduleEventuallyDef_2 {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, aux_sym_6281 a (x m) = 1}

def submoduleEventuallyDef (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = aux_sym_6281 a (x m)}

abbrev finrankSubmoduleDef_9 {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def submodule_aux_2 (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def aux_sym_7125 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (aux_sym_2662.aux_sym_332 C (Set.range x)).toNat

def aux_sym_212 {F ι : Type} (x : ℕ → ι → F) : ι → aux_sym_2662.Z.aux_sym_348 F := fun i => Germ.ofFun fun m => x m i

instance h_step_37591 (F : Type) [Field F] [CharZero F] : CharZero (aux_sym_2662.Z.aux_sym_348 F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* aux_sym_2662.Z.aux_sym_348 F))

abbrev aux_sym_4859 (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (aux_sym_2662.Z.aux_sym_348 C) (aux_sym_2662.Z.aux_sym_348 F) :=
  (ringHomFilterDef (algebraMap C F)).toAlgebra

def auxDef_10493 (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := aux_sym_4859 C F
  aux_sym_7125 (aux_sym_2662.Z.aux_sym_348 C) (aux_sym_212 x)

def auxDef_12725 {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ aux_sym_2064 x, a ⬝ᵥ e = 0) → e = 0

def aux_decl_254 {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, aux_decl_372 (x i)

abbrev aux_decl_973 : Type := aux_sym_4014 ≃ₐ[ℚ] aux_sym_4014

def aux_sym_4629 {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def aux_sym_92 {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def aux_sym_2741 {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) (m : ℕ) : ℕ := aux_sym_92 (x m) + 2

def AuxNs5939 (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → aux_sym_4014, (∀ m, aux_sym_1148 (x m)) → submoduleEventuallyDef_2 x = ⊥ → ∀ᶠ m in hyp, finrankSubmoduleDef_9 (aux_sym_2064 (x m)) ≤ aux_sym_7125 ℚ (aux_sym_212 x)

def submoduleLinIndepEventuallyDef {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, aux_sym_7125 ℚ (aux_sym_212 x) + k <
      aux_sym_7125 ℚ (aux_sym_212 fun m => aux_sym_9569 b (x m)) + finrankSubmoduleDef_9 (Submodule.span ℤ (Set.range b) ⊔ aux_sym_2064 (x m))

def aux_sym_10729 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, aux_sym_1148 x → ∀ a b : ι → ℤ, aux_sym_6281 (a + b) x = aux_sym_6281 a x * aux_sym_6281 b x ∧ aux_sym_6281 a x ≠ 0 ∧
      (∀ r : ℤ, aux_sym_6281 (r • a) x = aux_sym_6281 a x ^ r) ∧ (a ∈ aux_sym_2064 x ↔ aux_sym_6281 a x = 1) ∧
      (a ∈ submoduleAlgHomDef_6 C x ↔ ∃ c : C, algebraMap C F c = aux_sym_6281 a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, aux_sym_1148 (x m)) →
      (∀ a, a ∈ submoduleEventuallyDef_2 x ↔ ∀ᶠ m in hyp, aux_sym_6281 a (x m) = 1) ∧
      (∀ a, a ∈ submoduleEventuallyDef C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = aux_sym_6281 a (x m)) ∧
      (∀ᶠ m in hyp, submoduleEventuallyDef_2 x ≤ aux_sym_2064 (x m)) ∧ (∀ᶠ m in hyp, submoduleEventuallyDef C x ≤ submoduleAlgHomDef_6 C (x m)) ∧
      aux_sym_1148 (aux_sym_212 x) ∧ ∀ a, aux_sym_6281 a (aux_sym_212 x) = Germ.ofFun fun m => aux_sym_6281 a (x m)

def aux_sym_7296 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    finrankSubmoduleDef_9 (B ⊔ L) + finrankSubmoduleDef_9 (B ⊓ L) = finrankSubmoduleDef_9 B + finrankSubmoduleDef_9 L ∧
    (∃ b : Fin (finrankSubmoduleDef_9 B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + finrankSubmoduleDef_9 B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ finrankSubmoduleDef_9 B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → finrankSubmoduleDef_9 L ≤ finrankSubmoduleDef_9 B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, finrankSubmoduleDef_9 (B ⊔ L) ≤ T.card + finrankSubmoduleDef_9 B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ submodule_aux_2 C B → ∀ l ∈ T, lam l = 0

def aux_sym_1455 : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def aux_sym_6115 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → aux_sym_7125 C y ≤ aux_sym_7125 C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), aux_sym_1148 x → aux_sym_1148 y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      aux_sym_7125 ℚ (aux_sym_9569 b x) = aux_sym_7125 ℚ (aux_sym_9569 b y) ∧ aux_sym_7125 ℚ x = aux_sym_7125 ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, aux_sym_9569 b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      aux_sym_7125 C (Sum.elim p y) + aux_sym_7125 ℚ (aux_sym_9569 b y) ≤ aux_sym_7125 C p + aux_sym_7125 ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = aux_sym_7125 C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def aux_sym_6350 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ aux_decl_372 u ∧ aux_decl_372 (u * v) ≤ aux_decl_372 u + aux_decl_372 v ∧ aux_decl_372 (u / v) ≤ aux_decl_372 u + aux_decl_372 v ∧
      aux_decl_372 (u - 1) ≤ aux_decl_372 u + 1 ∧ ∀ r : ℤ, aux_decl_372 (u ^ r) = |(r : ℝ)| * aux_decl_372 u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      aux_decl_372 (MvPolynomial.aeval y G) ≤ G.totalDegree * aux_decl_254 y + aux_sym_8266.G.aux_sym_1060 G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      aux_decl_372 (aux_sym_6281 a y) ≤ T * aux_decl_254 y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), aux_sym_1148 y → (∀ i, aux_decl_372 (y i) ≤ H) → a ≠ 0 →
      aux_sym_6281 a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        aux_decl_372 (aux_sym_6281 b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (aux_sym_92 y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ aux_sym_6281 c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (aux_sym_92 y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def AuxNs3085 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (finrankSubmoduleDef_9 L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def aux_sym_5200 : Prop :=
  ∀ (n : ℕ) (x : Fin n → aux_sym_4014), (Set.range fun σ : aux_decl_973 => aux_sym_4629 σ x).Finite ∧
    (Set.range fun σ : aux_decl_973 => aux_sym_4629 σ x).ncard = aux_sym_92 x ∧ 1 ≤ aux_sym_92 x ∧
    ∀ σ : aux_decl_973, aux_sym_2064 (aux_sym_4629 σ x) = aux_sym_2064 x ∧ aux_sym_92 (aux_sym_4629 σ x) = aux_sym_92 x ∧ (∀ i, aux_decl_372 (aux_sym_4629 σ x i) = aux_decl_372 (x i)) ∧
      ∀ a, aux_sym_6281 a (aux_sym_4629 σ x) = σ (aux_sym_6281 a x)

def auxDef_10730 : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def AuxNs3175 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), aux_sym_1148 η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ submodule_aux_2 C (submoduleAlgHomDef_6 C η)

def algHomCardDef_3 : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (aux_sym_9982 : Z → ι), aux_sym_1148 η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ submodule_aux_2 C (submoduleAlgHomDef_6 C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (aux_sym_9982 k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ aux_sym_7125 C (Sum.elim η w)

def auxDef_2668 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, aux_sym_1148 (η m)) →
      ∀ᶠ m in hyp, finrankSubmoduleDef_9 (submoduleAlgHomDef_6 C (η m)) + aux_sym_7125 C (η m) ≤ finrankSubmoduleDef_9 (submoduleEventuallyDef C η) + auxDef_10493 C η

def auxDef_11921 : Prop := aux_sym_10729 → aux_sym_6115 → auxDef_10730 → AuxNs3175
def auxDef_13632 : Prop := aux_sym_6115 → AuxNs3175 → algHomCardDef_3
def auxDef_2915 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → auxDef_10730 → algHomCardDef_3 → auxDef_2668

def aux_sym_9380 {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) : Prop := 0 < n ∧ (∀ m, aux_sym_1148 (x m)) ∧ submoduleEventuallyDef_2 x = ⊥ ∧ submoduleLinIndepEventuallyDef x

def aux_sym_1090 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), (∀ k < n, AuxNs5939 k) → (∀ m, aux_sym_1148 (x m)) → submoduleEventuallyDef_2 x = ⊥ →
    (∀ᶠ m in hyp, aux_sym_7125 ℚ (aux_sym_212 x) < finrankSubmoduleDef_9 (aux_sym_2064 (x m))) → aux_sym_9380 x

def AuxNs358 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → (∀ σ : ℕ → aux_decl_973, aux_sym_9380 fun m => aux_sym_4629 (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, auxDef_12725 (x m) L

def aux_sym_7414 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → ∀ B : Submodule ℤ (Fin n → ℤ), finrankSubmoduleDef_9 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (aux_sym_9569 b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (aux_sym_9569 b (x m)) (g i) * aux_sym_6281 (α i) (x m) = 0

def auxDef_1931 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_1090
def auxDef_11230 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → aux_sym_5200 → AuxNs358
def auxDef_8743 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → aux_sym_7414

abbrev aux_sym_9571 : Type := FractionRing (PowerSeries ℂ)

def powerSeriesAlgHomComplexDef_2 {ι : Type} (f : ι → PowerSeries ℂ) : ι → aux_sym_9571 := fun i => algebraMap (PowerSeries ℂ) aux_sym_9571 (f i)

def mvpolyPowerSeriesComplexDef {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def AuxNs335 : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (aux_sym_4881 : Finset (MvPolynomial (aux_sym_2662.AuxNs667.AuxNs3910 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : aux_sym_2662.AuxNs667.AuxNs3910 0 k → ℂ), aux_sym_2662.AuxNs667.mvpolyComplexAnalyticDef_2 pr aux_sym_4881 a p →
      ∃ η W : Fin k → PowerSeries ℂ, mvpolyPowerSeriesComplexDef a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = aux_sym_2662.F.aux_sym_2758 (p (Sum.inr j))) ∧
        ∀ G ∈ aux_sym_4881, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def submoduleAlgHomComplexDef {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → aux_sym_9571) : Prop :=
  finrankSubmoduleDef_9 (submoduleAlgHomDef_6 ℂ η) < k ∧ finrankSubmoduleDef_9 (submoduleAlgHomDef_6 ℂ η ⊔ L) ≤ finrankSubmoduleDef_9 (submoduleAlgHomDef_6 ℂ η) + aux_sym_7125 ℂ η ∧
    ∀ b ∈ submoduleAlgHomDef_6 ℂ η, aux_sym_6281 b η = algebraMap ℂ aux_sym_9571 (aux_sym_6281 b y)

def aux_sym_2246 : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    mvpolyPowerSeriesComplexDef a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      submoduleAlgHomComplexDef L (fun j => PowerSeries.constantCoeff (η j)) (powerSeriesAlgHomComplexDef_2 η)

def AuxNs1907 {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∃ (σ : ℕ → aux_decl_973) (η : ℕ → Fin n → aux_sym_9571), (∀ m, aux_sym_1148 (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, submoduleAlgHomComplexDef (aux_sym_2064 (x m)) (fun j => ((aux_sym_4629 (σ m) (x m) j : aux_sym_4014) : ℂ)) (η m)

def aux_sym_6164 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → (∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_254 (x m) ≤ (aux_sym_2741 x m : ℝ) ^ j) → AuxNs1907 x

def aux_sym_8862 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → AuxNs1907 x → False

def auxDef_7609 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → algHomCardDef_3 → aux_sym_2246
def auxDef_7798 : Prop := aux_sym_10729 → aux_sym_6350 → AuxNs3085 → aux_sym_5200 → AuxNs335 → aux_sym_2246 → aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_3 → aux_sym_6164
def auxDef_2627 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → aux_sym_5200 → auxDef_2668 → aux_sym_8862

def auxDef_8159 (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def algHomDef_255 {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, aux_sym_4629 σ u ≠ u → ∃ b : Fin n → ℤ, aux_sym_6281 b (aux_sym_4629 σ u / u) ≠ 1 ∧ aux_decl_372 (aux_sym_6281 b (aux_sym_4629 σ u / u)) ≤ θ

def aux_sym_918 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), aux_sym_1148 u → 1 ≤ Q →
    auxDef_12725 u (Q ^ (n * n)) → algHomDef_255 u (2 * n * aux_decl_254 u / Q)

def aux_sym_3199 : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), aux_sym_1148 y →
    auxDef_8159 F y (2 * aux_decl_254 y) ∧ (∀ L : ℕ, 1 ≤ L → auxDef_12725 y L → auxDef_8159 F y (2 * aux_decl_254 y / L)) ∧
    0 ≤ numberFieldFinrankLogDef_22 F y ∧ 0 ≤ numberFieldFinrankLogDef_31 F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), numberFieldFinrankLogDef_22 F (y ∘ f) ≤ numberFieldFinrankLogDef_22 F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), auxDef_8159 F z θ → auxDef_8159 F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → numberFieldFinrankLogDef_22 F y ≤ θ + θ'

def up {aux_sym_1797 : Type} [Field aux_sym_1797] [Algebra ℚ aux_sym_1797] {F : IntermediateField ℚ aux_sym_1797} {n : ℕ} (u : Fin n → F) :
    Fin n → aux_sym_1797 := fun i => (u i : aux_sym_1797)

def aux_sym_7320 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (F : IntermediateField ℚ aux_sym_1797) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797)), aux_sym_1148 u → 0 ≤ θ → auxDef_8159 F u θ → algHomDef_255 (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => aux_sym_4629 σ (up u)) '' (H : Set (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 aux_sym_1797), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ∧ aux_sym_4629 σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def aux_sym_2948 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (F : IntermediateField ℚ aux_sym_1797) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), aux_sym_1148 u → 0 ≤ θ → auxDef_8159 F u θ → algHomDef_255 (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 aux_sym_1797), (p : 𝓞 aux_sym_1797) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal, aux_sym_4629 σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def aux_sym_2651 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [NumberField aux_sym_1797] [IsGalois ℚ aux_sym_1797] (K : IntermediateField ℚ aux_sym_1797) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797)) (Ps : Finset ℕ), aux_sym_1148 s → 0 ≤ θ → auxDef_8159 K s θ →
    algHomDef_255 (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => aux_sym_4629 σ (up s)) '' (H : Set (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 aux_sym_1797),
      (p : 𝓞 aux_sym_1797) ∈ w.asIdeal → Ideal.inertia (aux_sym_1797 ≃ₐ[ℚ] aux_sym_1797) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      numberFieldFinrankLogDef_31 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      numberFieldFinrankLogDef_31 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def aux_sym_34 {n : ℕ} (s u : Fin n → aux_sym_4014) (Y : ℝ) : Set aux_decl_973 :=
  {σ | (∀ (τ : aux_decl_973) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : aux_decl_973,
    (∀ k, aux_decl_372 (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def aux_decl_482 {n : ℕ} (s u : Fin n → aux_sym_4014) (Y : ℝ) : Set (Fin n → aux_sym_4014) := (fun σ => aux_sym_4629 σ s) '' aux_sym_34 s u Y

def AuxStruct297 {n : ℕ} (s : Fin n → aux_sym_4014) (μ : ℕ) (aux_sym_10280 E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* aux_sym_4014) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = aux_sym_92 s ∧
      Module.finrank K1 K ≤ μ ∧ numberFieldFinrankLogDef_31 K1 ≤ aux_sym_10280 ∧ numberFieldFinrankLogDef_31 K ≤ E ∧ auxDef_8159 K s' θ

def aux_sym_9809 : Prop :=
  ∀ (n μ aux_sym_4884 aux_sym_6486 : ℕ) (s : Fin n → aux_sym_4014) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → aux_sym_1148 s → 1 ≤ aux_sym_4884 → 1 ≤ aux_sym_6486 →
    0 ≤ Y → auxDef_12725 s (aux_sym_4884 ^ (n * n)) → auxDef_12725 (aux_sym_9569 A s) (aux_sym_6486 ^ (n * n)) → (aux_decl_482 s (aux_sym_9569 A s) Y).ncard ≤ μ →
      AuxStruct297 s μ (10 * n * (aux_sym_92 s : ℝ) ^ 9 * (Y + 2 * n * aux_decl_254 (aux_sym_9569 A s) / aux_sym_6486 + 1))
        (10 * n * (aux_sym_92 s : ℝ) ^ 9 * (Y + 2 * n * aux_decl_254 (aux_sym_9569 A s) / aux_sym_6486 + 1) +
          μ * (2 * n * aux_decl_254 s / aux_sym_4884 + 2 * (μ : ℝ) ^ 2 * (2 * n * aux_decl_254 s / aux_sym_4884 + 1))) (2 * n * aux_decl_254 s / aux_sym_4884)

def Proj {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ aux_sym_3336 : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ aux_sym_3336) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ aux_sym_2064 (x m), ∑ l, a l • A m l = q • a

def aux_sym_4887 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014) (X : ℕ → ℕ), (∀ m, aux_sym_1148 (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, auxDef_12725 (aux_sym_9569 (A m) (x m)) (X m ^ j)

def auxDef_5572 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6350 → AuxNs3085 → aux_sym_918
def auxDef_10809 : Prop := aux_sym_10729 → aux_sym_3199
def auxDef_5498 : Prop := aux_sym_10729 → aux_sym_6350 → aux_sym_3199 → aux_sym_7320
def auxDef_1990 : Prop := aux_sym_7320 → aux_sym_2948
def auxDef_12250 : Prop := aux_sym_7320 → aux_sym_2651
def auxDef_3767 : Prop := aux_sym_10729 → aux_sym_6350 → aux_sym_5200 → aux_sym_918 → aux_sym_3199 → aux_sym_2948 → aux_sym_2651 → aux_sym_9809
def auxDef_1108 : Prop := aux_sym_10729 → aux_sym_4887

def mvpolyPolyCoeffDef_8 {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, aux_sym_8266.G.AuxStruct232 (m.coeff i) δ

def aux_sym_7206 {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def aux_sym_6736 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ mvpolyPolyCoeffDef_8 (m j) δ ∧ aux_sym_7206 t (η j) (m j) = 0) → aux_sym_8266.G.AuxStruct232 G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ mvpolyPolyCoeffDef_8 R (δ ^ c) ∧ aux_sym_7206 t (MvPolynomial.aeval η G) R = 0

def aux_sym_7689 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def aux_sym_4211 : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ aux_sym_7206 z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, aux_sym_7206 t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def aux_sym_9861 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, aux_sym_8266.G.AuxStruct232 G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → aux_decl_372 (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def mvpolyComplexEventuallyDef : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → aux_sym_4014) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, aux_sym_1148 (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, aux_sym_1148 (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (aux_sym_212 η) G = 0 ↔ MvPolynomial.aeval (aux_sym_212 y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (aux_sym_6281 a (y m) = 1 → aux_sym_6281 a (η m) = 1) ∧ (a ∈ submoduleAlgHomDef_6 aux_sym_4014 (η m) → aux_decl_372 (aux_sym_6281 a (y m)) ≤ (X m : ℝ) ^ j')

def aux_sym_7739 {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def aux_sym_1902 : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), finrankSubmoduleDef_9 L = ∑ i, finrankSubmoduleDef_9 (aux_sym_7739 i L) ∧ ∀ i a, a ∈ aux_sym_7739 i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, aux_sym_7125 C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        aux_sym_7125 C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → aux_sym_7125 C y ≤ ∑ i, e i

def prodDef_71 {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → aux_sym_4014) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → aux_sym_4014) : Prop :=
  0 < r ∧ ∀ l, aux_decl_372 (s' l ^ r / ∏ k : Fin i, aux_sym_6281 (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def aux_sym_5882 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → aux_decl_973), aux_sym_9380 x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, aux_sym_9569 (A m) (aux_sym_4629 (σ k m) (x m)) = aux_sym_9569 (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        prodDef_71 X (fun k m => aux_sym_4629 (σ k m) (x m)) i r φ j m (aux_sym_4629 (σ i m) (x m))

def aux_sym_3315 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), aux_sym_9380 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : aux_decl_973 → Fin (t0 + 1), ∀ σ τ : aux_decl_973,
      aux_sym_9569 (A m) (aux_sym_4629 σ (x m)) = aux_sym_9569 (A m) (x m) → aux_sym_9569 (A m) (aux_sym_4629 τ (x m)) = aux_sym_9569 (A m) (x m) → cl σ = cl τ →
        ∀ l, aux_decl_372 (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def aux_sym_4799 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), aux_sym_9380 x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (aux_decl_482 (x m) (aux_sym_9569 (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def auxDef_1546 : Prop := aux_sym_7689 → aux_sym_4211
def auxDef_2745 : Prop := aux_sym_6736 → aux_sym_4211 → aux_sym_9861
def auxDef_5351 : Prop := aux_sym_10729 → aux_sym_9861 → mvpolyComplexEventuallyDef
def auxDef_9885 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → aux_sym_5200 → auxDef_2668 → AuxNs358 → mvpolyComplexEventuallyDef → aux_sym_1902 → aux_sym_5882
def auxDef_12846 : Prop := aux_sym_10729 → aux_sym_1455 → aux_sym_6350 → aux_sym_5882 → aux_sym_3315
def auxDef_737 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_5200 → aux_sym_7414 → aux_sym_3315 → aux_sym_4799

def AuxNs6177 {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (aux_sym_2741 x m : ℝ) ^ j < aux_decl_254 (x m)

def AuxNs397 {n : ℕ} (x : ℕ → Fin n → aux_sym_4014) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    AuxStruct297 (x m) μ (aux_decl_254 (x m) / (aux_sym_2741 x m : ℝ) ^ j) (ε * aux_decl_254 (x m)) (ε * aux_decl_254 (x m))

def aux_sym_10280 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → AuxNs6177 x → AuxNs397 x
def AuxNs119 : Prop := numberFieldFinrankSumDef → ∀ (n : ℕ) (x : ℕ → Fin n → aux_sym_4014), aux_sym_9380 x → AuxNs6177 x → AuxNs397 x → False
def auxDef_9553 : Prop := aux_sym_6350 → aux_sym_5200 → AuxNs358 → aux_sym_9809 → aux_sym_4887 → aux_sym_4799 → aux_sym_10280
def auxDef_10966 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6350 → aux_sym_5200 → aux_sym_7414 → aux_sym_3199 → AuxNs119

theorem aux_lem_22871 (m1 : aux_sym_1090) (aux_sym_10146 : aux_sym_6164) (aux_sym_10046 : aux_sym_8862) (e1 : aux_sym_10280) (e2 : AuxNs119) (h : numberFieldFinrankSumDef) (n : ℕ) : AuxNs5939 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : aux_sym_9380 x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, aux_decl_254 (x m) ≤ (aux_sym_2741 x m : ℝ) ^ j
    · exact aux_sym_10046 n x hb (aux_sym_10146 n x hb hs)
    · have hl : AuxNs6177 x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def eventuallyDef_21 : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → aux_sym_4014), (∀ m, aux_sym_1148 (x m)) →
    ∀ᶠ m in hyp, finrankSubmoduleDef_9 (aux_sym_2064 (x m)) ≤ finrankSubmoduleDef_9 (submoduleEventuallyDef_2 x) + aux_sym_7125 ℚ (aux_sym_212 x)

def aux_sym_1183 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → aux_sym_4014) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def aux_sym_6445 : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), aux_sym_1148 x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      aux_sym_6281 a x * aux_sym_6281 c (fun i => T i + (k : E)) = 1 → c = 0

def complexEventuallyCardDef : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, aux_sym_1148 (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      finrankSubmoduleDef_9 (aux_sym_2064 (x m)) + Fintype.card κ ≤ finrankSubmoduleDef_9 (submoduleEventuallyDef_2 x) + aux_sym_7125 ℚ (Sum.elim (aux_sym_212 x) (aux_sym_212 T))

def aux_sym_3143 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), AuxNs104 p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ aux_sym_10817 p, aux_sym_176 a x ≠ 1) ∧ ∀ q, AuxNs104 q → p ≤ q → aux_sym_3781 q < aux_sym_3781 p →
      ∃ a ∈ S, ∀ x ∈ aux_sym_10817 q, aux_sym_176 a x = 1

def auxDef_9303 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → (∀ n, AuxNs5939 n) → eventuallyDef_21
def auxDef_2447 : Prop := aux_sym_6115 → aux_sym_7689 → aux_sym_1183
def auxDef_728 : Prop := aux_sym_10729 → aux_sym_6445
def auxDef_2137 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → aux_sym_1183 → aux_sym_6445 → eventuallyDef_21 → complexEventuallyCardDef
def auxDef_3653 : Prop := aux_sym_10729 → aux_sym_7296 → aux_sym_6115 → complexEventuallyCardDef → aux_sym_3143
def auxDef_13028 : Prop := aux_sym_10729 → (numberFieldFinrankSumDef → aux_sym_3143) → mvpolyIdealComplexDef_31
def auxDef_1629 : Prop := mvpolyIdealComplexDef_31 → auxDef_11480
def auxDef_7575 : Prop := aux_sym_10729 → aux_sym_7296 → (numberFieldFinrankSumDef → aux_sym_3143) → mvpolyFinrankSubmoduleDef_2
def auxDef_8593 : Prop := aux_sym_3199 → auxDef_6934 ∧ auxDef_3732

theorem aux_lem_28438 (aux_sym_8407 : aux_sym_10729) (aux_sym_6691 : aux_sym_7296) (aux_sym_5404 : aux_sym_1455) (aux_sym_9087 : aux_sym_6115) (aux_sym_7089 : aux_sym_6350) (aux_sym_4226 : AuxNs3085) (aux_sym_3940 : aux_sym_5200) (ext : auxDef_10730)
    (res : auxDef_11921) (aux_sym_3354 : auxDef_13632) (wz : auxDef_2915) (m1 : auxDef_1931) (aux_sym_1112 : auxDef_11230) (aux_sym_9946 : auxDef_8743) (c1 : AuxNs335) (c2 : auxDef_7609)
    (aux_sym_10146 : auxDef_7798) (aux_sym_10046 : auxDef_2627) (h_step_49627 : aux_sym_2662.AuxNs667.mvpolyComplexFinsetDef_3) (p1 : auxDef_5572) (p2 : auxDef_10809) (aux_sym_838 : auxDef_5498) (aux_sym_2364 : auxDef_1990)
    (aux_sym_7726 : auxDef_12250) (aux_sym_8279 : auxDef_3767) (aux_sym_9678 : auxDef_1108) (r1 : aux_sym_6736) (r2 : aux_sym_7689) (aux_sym_1252 : auxDef_1546) (aux_sym_8663 : auxDef_2745) (aux_sym_7592 : auxDef_5351)
    (aux_sym_1726 : aux_sym_1902) (aux_sym_9842 : auxDef_9885) (aux_sym_6830 : auxDef_12846) (aux_sym_10713 : auxDef_737) (e1 : auxDef_9553) (e2 : auxDef_10966) (aux_sym_5270 : auxDef_9303) (t2 : auxDef_2447)
    (aux_sym_9222 : auxDef_728) (aux_sym_5653 : auxDef_2137) (aux_sym_9003 : auxDef_3653) (aux_sym_10418 : auxDef_13028) (opt : auxDef_1629) (h_step_5923 : auxDef_7575) (rel : auxDef_8593) :
    mvpolyFinrankSubmoduleDef_2 ∧ mvpolyIdealComplexDef_31 ∧ auxDef_11480 ∧ auxDef_6934 ∧ auxDef_3732 := by
  have h_step_34477 := aux_sym_3354 aux_sym_9087 (res aux_sym_8407 aux_sym_9087 ext)
  have aux_sym_1113 := wz aux_sym_8407 aux_sym_6691 aux_sym_9087 ext h_step_34477
  have hM2 := aux_sym_1112 aux_sym_8407 aux_sym_6691 aux_sym_9087 aux_sym_3940
  have hM3 := aux_sym_9946 aux_sym_8407 aux_sym_6691 aux_sym_9087
  have hP2 := p2 aux_sym_8407
  have h_step_9506 := aux_sym_838 aux_sym_8407 aux_sym_7089 hP2
  have h_step_15482 := aux_sym_8279 aux_sym_8407 aux_sym_7089 aux_sym_3940 (p1 aux_sym_8407 aux_sym_6691 aux_sym_7089 aux_sym_4226) hP2 (aux_sym_2364 h_step_9506) (aux_sym_7726 h_step_9506)
  have h_step_56185 := aux_sym_10713 aux_sym_8407 aux_sym_6691 aux_sym_3940 hM3 (aux_sym_6830 aux_sym_8407 aux_sym_5404 aux_sym_7089 (aux_sym_9842 aux_sym_8407 aux_sym_6691 aux_sym_9087 aux_sym_3940 aux_sym_1113 hM2 (aux_sym_7592 aux_sym_8407 (aux_sym_8663 r1 (aux_sym_1252 r2))) aux_sym_1726))
  have hO : numberFieldFinrankSumDef → aux_sym_3143 := fun h => aux_sym_9003 aux_sym_8407 aux_sym_6691 aux_sym_9087 (aux_sym_5653 aux_sym_8407 aux_sym_6691 aux_sym_9087 (t2 aux_sym_9087 r2) (aux_sym_9222 aux_sym_8407) (aux_sym_5270 aux_sym_8407 aux_sym_6691 aux_sym_9087
    (aux_lem_22871 (m1 aux_sym_8407 aux_sym_6691) (aux_sym_10146 aux_sym_8407 aux_sym_7089 aux_sym_4226 aux_sym_3940 c1 (c2 aux_sym_8407 aux_sym_6691 aux_sym_9087 h_step_34477) h_step_49627) (aux_sym_10046 aux_sym_8407 aux_sym_6691 aux_sym_9087 aux_sym_3940 aux_sym_1113)
      (e1 aux_sym_7089 aux_sym_3940 hM2 h_step_15482 (aux_sym_9678 aux_sym_8407) h_step_56185) (e2 aux_sym_8407 aux_sym_6691 aux_sym_7089 aux_sym_3940 hM3 hP2) h)))
  exact ⟨h_step_5923 aux_sym_8407 aux_sym_6691 hO, aux_sym_10418 aux_sym_8407 hO, opt (aux_sym_10418 aux_sym_8407 hO), rel hP2⟩

end

end AuxNs4326
