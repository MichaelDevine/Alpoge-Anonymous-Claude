import Proofs.IntermediateField.IntermediateFieldDerivationPoly19

noncomputable section
namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def auxDef_5598 (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L], P K L

def auxDef_3935 (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  auxDef_5598 fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def auxDef_13084 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  auxDef_3935 fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def auxDef_14027 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → aux_sym_360 K L}, AuxNs6813 W f Q → Prop) : Prop :=
  auxDef_3935 fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → aux_sym_360 K L) (ν : AuxNs6813 W f Q), P ν

def AuxNs362 : Prop := auxDef_3935 fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : AuxNs5 L W, aux_sym_6047 (ResidueField W) V.auxDef_206 ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, AuxNs3684 K V.V x ↔ Transcendental (ResidueField W) (V.aux_sym_27 x)) ∧ ∀ x, AuxNs3684 K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : AuxNs364 L W, AuxNs4698 W b.ring ∧ ∀ x, ¬ AuxNs3684 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.aux_sym_27 x) < 1)) ∧
  ∀ Q : aux_sym_360 K L, AuxNs4698 W (aux_sym_4787 W Q) ∧ ∀ x, ¬ AuxNs3684 K (aux_sym_4787 W Q) x ∧ (x ∈ aux_sym_4787 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((aux_sym_4787 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def AuxNs101 : Prop := auxDef_13084 fun {K L} _ _ _ W f => (aux_decl_481 W f).Finite ∧ (aux_decl_481 W f).Nonempty ∧ aux_decl_481 W f⁻¹ = aux_decl_481 W f ∧
  (∀ x, x ∈ aux_sym_2147 (⊤ : Subring K) f ↔ ∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ aux_sym_2147 W.toSubring f ↔ x ∈ aux_sym_2147 (⊤ : Subring K) f ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V) ∧
  (∀ x ∈ aux_sym_2147 W.toSubring f, ∃ p, polyTraceAevalDef f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ aux_decl_481 W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ aux_sym_2147 W.toSubring f) ∧
  (∀ V ∈ aux_decl_481 W f, ∀ x ∈ V.V, ∃ s ∈ aux_sym_2147 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ aux_sym_2147 W.toSubring f) ∧
  ∀ y : ∀ V : AuxNs5 L W, V.auxDef_206, ∃ x, ∀ V ∈ aux_decl_481 W f, x ∈ V.V ∧ V.aux_sym_27 x = y V

def Frame : Prop := auxDef_13084 fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ aux_decl_481 W f, finrank (ResidueField W)⟮V.aux_sym_27 f⟯ V.auxDef_206 = finrank K⟮f⟯ L ∧
  (∀ y ∈ aux_sym_2147 W.toSubring f, (∀ β ∈ aux_sym_2147 W.toSubring f, ∀ p n, polyTraceAevalDef f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ aux_decl_481 W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ aux_sym_2147 W.toSubring f) ∧
    (∀ a a', polyTraceAevalDef f (β a * β a') (p a a')) ∧ subringDef_37 W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) → ∀ a, ∀ V ∈ aux_decl_481 W f, (β.repr x a : L) ∈ V.V

def AuxNs460 : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : aux_decl_481 W f) => V.1.aux_sym_27 (e i)) ∧
      ∀ x, AuxNs1362 W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V

def auxDef_10453 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : AuxNs5 L W) x, AuxNs3684 K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.auxDef_206 V.auxDef_206, δ (V.aux_sym_27 x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.aux_sym_27 (d y / d x) = δ (V.aux_sym_27 y)

def algHomDef_13 : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, AuxNs4698 W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ aux_decl_367 W f U ↔ ∃ s ∈ aux_sym_2147 W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ aux_sym_2147 W.toSubring φ) ∧ aux_decl_367 W f⁻¹ U = aux_decl_367 W f U ∧ aux_decl_367 W f U ≤ U.toSubring ∧
  (∀ x ∈ aux_decl_367 W f U, U.valuation x = 1 → x⁻¹ ∈ aux_decl_367 W f U) ∧ (∀ x, IsIntegral (aux_decl_367 W f U) x → x ∈ aux_decl_367 W f U) ∧
  (AuxNs3684 K U f → aux_decl_367 W f U = U.toSubring) ∧
  (¬ AuxNs3684 K U f → ∀ x ∈ aux_decl_367 W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', AuxNs4698 W U' → (aux_decl_367 W f U = aux_decl_367 W f U' ↔ ∀ x ∈ aux_decl_367 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ aux_decl_367 W f U ∨ f'⁻¹ ∈ aux_decl_367 W f U → aux_decl_367 W f' U ≤ aux_decl_367 W f U ∧
    ∀ U', AuxNs4698 W U' → aux_decl_367 W f U = aux_decl_367 W f U' → aux_decl_367 W f' U = aux_decl_367 W f' U'

def auxDef_9662 : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, AuxNs4698 W U → ¬ AuxNs3684 K U f →
  (∃ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f ∧ b.aux_decl_367 f = aux_decl_367 W f U) ∧ (∃ Q, aux_decl_367 W f (aux_sym_4787 W Q) = aux_decl_367 W f U) ∧
  (∀ V ∈ aux_decl_481 W f, aux_decl_367 W f U ≤ V.V.toSubring → ∃ P, AuxNs364.aux_decl_367 ⟨V, P⟩ f = aux_decl_367 W f U) ∧
    ∀ Q : aux_sym_360 K L, (∀ x ∈ aux_decl_367 W f U, Q.1 x ≤ 1) → aux_decl_367 W f (aux_sym_4787 W Q) = aux_decl_367 W f U

def auxDef_2020 : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, AuxNs4698 W U → ¬ AuxNs3684 K U f → ∀ x,
  (∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = aux_decl_367 W f U → x ∈ b.1.V) →
  (∀ Q : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q) = aux_decl_367 W f U → Q.1 x ≤ 1) → x ∈ aux_decl_367 W f U

def auxDef_107 : Prop := auxDef_13084 fun {_ L} _ _ _ W f => ∀ S ⊆ aux_decl_481 W f, S.Nonempty →
  (∀ b b' : AuxNs364 L W, b.1 ∈ S → b'.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b'.aux_decl_367 f → b'.1 ∈ S) → S = aux_decl_481 W f

def AuxNs1114 : Prop := auxDef_5598 fun K L _ _ _ => (∀ D : aux_sym_4569 K L, 2 * (aux_sym_2928 K L : ℤ) - 1 ≤ D.degree →
  (aux_sym_284 D : ℤ) + aux_sym_2928 K L = D.degree + 1) ∧ ∀ D E : aux_sym_4569 K L, E ≤ D → 2 * (aux_sym_2928 K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ aux_sym_7833 D, ∃ x ∈ aux_sym_2217 D, (α - fun _ => x) ∈ aux_sym_7833 E

def auxDef_208 : Prop := auxDef_13084 fun {K _} _ _ _ W f => (∀ (c : AuxNs4263 W f), (∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f →
    c.t (aux_decl_367 W f U) ≠ 0) ∧ ∀ x ∈ aux_sym_2217 c.D, (∀ V ∈ aux_decl_481 W f, x ∈ V.V) →
  (∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → x / c.t (aux_decl_367 W f U) ∈ aux_decl_367 W f U) ∧ c.auxDef_9412 fun V => V.aux_sym_27 x) ∧
  (∃ c : AuxNs4263 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (aux_sym_3308 K f)⁻ ∧
    ∀ V ∈ aux_decl_481 W f, c.E V = (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻) ∧
  ∀ (c c' : AuxNs4263 W f) (n : ℤ), ∃ c'' : AuxNs4263 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def auxDef_12644 : Prop := auxDef_13084 fun {K L} _ _ _ W f => ∀ (c : AuxNs4263 W f) (N : Finset (AuxNs364 L W)),
  (∀ b ∈ N, b.1 ∈ aux_decl_481 W f) → c.D.degree + ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ aux_decl_481 W f, (c.E V).degree + ((aux_sym_2928 K L : ℤ) - 1) + (N.image fun b => b.aux_decl_367 f).card

def AuxNs124 : Prop := auxDef_14027 fun {K L} _ _ _ {W f _ Q} ν => 2 * (aux_sym_2928 K L : ℤ) - 2 = ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b'.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b'.aux_decl_367 f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : AuxNs364 L W, b''.1 ∈ aux_decl_481 W f → b.aux_decl_367 f = b''.aux_decl_367 f → b'' = b ∨ b'' = b') ∧
  (∀ c : AuxNs4263 W f, c.D.degree = ∑ᶠ V ∈ aux_decl_481 W f, (c.E V).degree) ∧
  ∃ ν' : AuxNs6813 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.aux_sym_6215 = ν.aux_sym_6215

def Lift : Prop := auxDef_14027 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : AuxNs4263 W f) (S : Set (AuxNs5 L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.aux_decl_367 f = b'.aux_decl_367 f → b = b') →
  (∀ V ∈ aux_decl_481 W f, V ∉ S → 2 * V.g - 1 + ν.aux_decl_114 V ≤ (c.E V).degree) →
    ∀ y, c.auxDef_9412 y → ∃ x ∈ aux_sym_2217 c.D, ∀ V ∈ aux_decl_481 W f, x ∈ V.V ∧ V.aux_sym_27 x = y V

def auxDef_68 : Prop := auxDef_13084 fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (aux_sym_2147 W.toSubring f : Set L) ∧
  ∀ x ∈ aux_sym_2147 W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def AuxNs3403 : Prop := auxDef_14027 fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : AuxNs5 L W, V.auxDef_206,
  (∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.aux_decl_367 f = b'.aux_decl_367 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ aux_sym_2147 W.toSubring f, ∀ V ∈ aux_decl_481 W f, V.aux_sym_27 x = y V) ∧
  ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → b ∉ ν.N → ∀ Q : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q) = b.aux_decl_367 f →
    (∃ c : AuxNs4263 W f, c.D = aux_sym_283 Q ∧ c.E b.1 = aux_sym_283 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.aux_decl_367 f, b.2.aux_sym_61 (b.1.aux_sym_27 u) = 1 → Q.1 u < 1 → Q.aux_sym_61 u = 1 ∧
      ∀ Q' : aux_sym_360 K L, aux_decl_367 W f (aux_sym_4787 W Q') = b.aux_decl_367 f → Q'.1 u < 1 → Q' = Q

def AuxNs404 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ aux_decl_481 W f = ⋃ x ∈ s, aux_decl_481 W x ∧ ∀ U, AuxNs4698 W U → ∀ x ∈ s, x ∈ aux_decl_367 W f U ∨ x⁻¹ ∈ aux_decl_367 W f U

def auxDef_13867 : Prop := auxDef_5598 fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (aux_sym_360 K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (aux_sym_2928 K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (aux_sym_2928 K L : ℤ) - 2 + A.card)

def AuxNs4104 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L), Function.Injective Q →
  ∃ f, Nonempty (AuxNs6813 W f Q)

def AuxNs373 : Prop := auxDef_14027 fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * aux_sym_2928 K L + m → ¬ ν.aux_decl_355 →
  ∃ f', Nonempty (AuxNs6813 W f' Q) ∧ (aux_decl_481 W f').ncard < (aux_decl_481 W f).ncard

def aux_decl_755 : Prop := auxDef_14027 fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : AuxNs4263 W f,
  (∀ V ∈ aux_decl_481 W f, 2 * V.g + 2 * ν.aux_sym_2069 V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : AuxNs6813 W f' Q),
    aux_sym_3308 _ η + c.D = (aux_sym_3308 _ f')⁻ ∧ aux_decl_481 W f' = aux_decl_481 W f ∧ ν'.N = ν.N ∧ ν'.aux_sym_6215 = ν.aux_sym_6215 ∧ ν'.AuxNs627 ∧
      ∀ V ∈ aux_decl_481 W f, V.V.valuation η = 1 ∧ (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f'))⁻.degree = (c.E V).degree

def AuxStruct121.auxDef_1945 {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : AuxStruct121 K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ aux_sym_2147 W.toSubring c.φ ∧ aux_sym_2147 W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def AuxNs1909 : Prop := auxDef_14027 fun {K L} _ _ _ {W f m _} ν => ∀ b : AuxNs364 L W, b.1 ∈ aux_decl_481 W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.aux_decl_367 f = b.aux_decl_367 f → ∃ a ∈ W, b'.2.aux_sym_61 (b'.1.aux_sym_27 (f - algebraMap K L a)) = 1) →
  ∃ c : AuxStruct121 K L m, c.φ = f ∧ c.auxDef_1945 W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def auxDef_2470 {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : aux_sym_4569 K L) (φ η : L) : Prop := (∀ V ∈ aux_decl_481 W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : aux_sym_360 K L, P.1 φ ≤ 1 → P.aux_sym_61 η = -(k • D) P

def AuxNs6103 : Prop := auxDef_14027 fun {K L} _ _ _ {W f m Q} ν => ν.AuxNs627 → ∀ (d : Derivation K L L) C, d ≠ 0 → AuxNs5102 d C →
  (∃ ν' : AuxNs6813 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.aux_sym_6215 = ν.aux_sym_6215 ∧ ν'.AuxNs627) ∧ (∃ c : AuxNs4263 W f,
    c.D = C + ∑ j, aux_sym_283 (Q j) + aux_sym_3308 K (d f) ∧ ∀ V ∈ aux_decl_481 W f, (c.E V).degree = 2 * V.g - 2 + ν.aux_sym_2069 V) ∧
  ∀ k η, auxDef_2470 W d k (C + ∑ j, aux_sym_283 (Q j)) f η → ∀ U, AuxNs4698 W U → ¬ AuxNs3684 K U f → f ∈ U → ∃ c : AuxStruct121 K L m,
    c.φ = f ∧ c.auxDef_1945 W U ∧ c.aux_sym_8606 W.toSubring Q ∧ subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ k)

def AuxNs3832 : Prop := auxDef_14027 fun {K L} _ _ _ {W f m Q} ν => ν.AuxNs627 → ∀ (d : Derivation K L L) C, d ≠ 0 → AuxNs5102 d C →
  ∀ k η, auxDef_2470 W d k (C + ∑ j, aux_sym_283 (Q j)) f η → ∃ (c : AuxStruct121 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.auxDef_1945 W ⊤ ∧ c.aux_sym_8606 W.toSubring Q ∧ subringDef_37 (c.ring W.toSubring) (η / c.aux_decl_95 Q d ^ k)

def auxDef_5462 : Prop := auxDef_14027 fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ aux_decl_481 W f, 2 * V.g - 1 + ν.aux_decl_114 V ≤ (aux_sym_3308 (ResidueField W) (V.aux_sym_27 f))⁻.degree) →
    aux_sym_2147 W.toSubring f ≤ gen W.toSubring {x | x ∈ aux_sym_2217 (2 • (aux_sym_3308 K f)⁻) ∧ ∀ V ∈ aux_decl_481 W f, x ∈ V.V}

def AuxNs1157 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * aux_sym_2928 K L + m → d ≠ 0 → ∃ Δ : aux_sym_2482 K L m, Δ.aux_sym_8606 W.toSubring Q d 16

def polyRingHomAlgHomDef_13 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) (R : Subring K) (c : AuxStruct121 K L m),
  c.aux_sym_8606 R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def subringFinsetDef {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def AuxNs96 : Prop := auxDef_5598 fun K L _ _ _ => (∀ (s : Set L) y, subringFinsetDef fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → aux_sym_360 K L) d k (Δ : aux_sym_2482 K L m), (subringFinsetDef fun R => Δ.aux_sym_8606 R Q d k) ∧ ∀ R R', Δ.aux_sym_8606 R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def AuxNs98 : Prop := auxDef_3935 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) d k (Δ : aux_sym_2482 K L m), d ≠ 0 →
  Δ.aux_sym_8606 W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = aux_sym_2147 W.toSubring (Δ.φ b)) ∧ ∀ y, AuxNs1362 W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : AuxNs5 L W) x, AuxNs3684 K V.V x → y / d x ^ k ∈ V.V

def finsetDef_181 : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def algHomSubringDef_9 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) d k (Δ : aux_sym_2482 K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.aux_sym_8606 R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (auxDef_11972 (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (auxDef_11972 (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def linIndepFinsetDef : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, AuxNs1362 W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (aux_sym_172 ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, aux_sym_172 ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ aux_sym_172 ρ j ∧ ∀ a, AuxNs1362 (aux_sym_172 ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def auxDef_8338 : Prop := auxDef_5598 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → aux_sym_360 K L) (d : Derivation K L L) (Δ : aux_sym_2482 K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * aux_sym_2928 K L + m → d ≠ 0 → Δ.aux_sym_8606 ⊤ Q d 16 →
    ∃ A : AuxStruct20 Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (aux_sym_172 A.ρ j : Set K)

end aux_sym_5167.AuxNs99
