import Proofs.NumberField.NumberFieldPlaceMvpoly95

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_4157 NumberField Height MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934
open Fintype (card)

def aux_sym_271 (X : AuxStruct121) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure AuxNs4166 (X : AuxStruct121) where
  aux_sym_1508 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (aux_sym_271 X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  intermediate_field_fld_2 : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, aux_sym_1508 i (aux_sym_271 X j) = if i = j then 1 else 0
  vertical : ∀ a, aux_sym_1508 (Fin.natAdd X.m a) = X.D a

abbrev AuxNs4166.aux_sym_7565 {X : AuxStruct121} (A : AuxNs4166 X) : AuxStruct121 where
  K := X.K
  κ := ⊥
  fld_2344 := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := aux_sym_271 X
  basis := A.basis
  D := A.aux_sym_1508
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.aux_sym_1508 i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold aux_sym_271
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, AuxStruct121.y] using X.mem.1 (X.j k)
    · simpa [h, AuxStruct121.y] using X.mem.2.2 a⟩

def AuxNs6171 : Prop := ∀ (X : AuxStruct121) (g : ℕ), X.AuxNs32 g → ∃ A : AuxNs4166 X, A.aux_sym_7565.AuxNs32 (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (aux_sym_6190 e (φ ∘ A.aux_sym_7565.y) ↔ aux_sym_6190 e (φ ∘ X.y)) ∧
      ∀ f, aux_sym_9536 e (φ ∘ A.aux_sym_7565.y) f ↔ aux_sym_9536 e (φ ∘ X.y) f

def AuxNs226 : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def AuxNs33 : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), auxDef_7966 E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, aux_sym_5179 w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, auxDef_7966 E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def AuxNs250 : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (auxDef_7966 E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, AuxNs562 N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    aux_sym_270 (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def AuxNs6724 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def AuxNs5831 : Prop := ∀ (X : AuxStruct121) (A : AuxNs4166 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.AuxNs1374 g (G g) J →
  X.AuxNs2493 g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    aux_sym_5179 w (t * X.row A.aux_sym_1508 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def AuxNs6499 : Prop := ∀ (X : AuxStruct121) (A : AuxNs4166 X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.aux_decl_607 G g J → AuxNs1384 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    auxDef_7966 E (aux_sym_127 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.aux_sym_1508 f

def AuxNs2150 : Prop := ∀ (E : AuxNs1828) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : AuxStruct13 E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.AuxStruct302 g x → auxDef_12161 (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, auxDef_10386 g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      aux_decl_392 g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def AuxNs509 : Prop := ∀ (X : AuxStruct121) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.aux_decl_607 G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → auxDef_182 g (G g) (J / (g + 1)) x

def AuxNs6646 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → aux_sym_6190 (G g) fun _ : Fin 1 => x) ∧
    ((aux_sym_6190 g fun _ : Fin 1 => x) → ht x ≤ G g)

def auxDef_907 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), AuxNs6103.aux_sym_4393 w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def auxDef_11417 : Prop := auxDef_12438 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs370.intermediateFieldDerivationSumDef_2 → AuxNs6171
def auxDef_9298 : Prop := AuxNs5228 → AuxNs250
def auxDef_6358 : Prop := AuxNs226 → aux_sym_6479.aux_sym_66.AuxNs1230 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G →
  intermediateFieldDerivationRingHomDef_4 G → AuxNs5831 G'
def auxDef_5627 : Prop := auxDef_9063 → AuxNs1934.aux_sym_66.finsetDef_199 → AuxNs33 → ∀ G G', Lift G G' →
  AuxNs1781 G → AuxNs5831 G → AuxNs1934.aux_sym_340.AuxNs5821 G → AuxNs6499 G'
def auxDef_9474 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  AuxNs32.AuxNs1834 G → AuxNs2150 G'
def auxDef_7605 : Prop := auxDef_9063 → AuxNs6171 → AuxNs250 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → AuxNs1781 G →
  AuxNs1934.aux_sym_340.AuxNs5811 G → AuxNs228.numberFieldAlgHomFinsetDef_3 G → AuxNs6499 G → AuxNs2150 G → AuxNs509 G'
def auxDef_13880 : Prop := AuxNs1934.aux_sym_340.numberFieldFinrankCoeffDef → ∀ G G', Lift G G' → AuxNs5666.AuxNs1919 G → AuxNs6646 G'
def auxDef_2962 : Prop := AuxNs47.AuxNs1299 → AuxNs1934.aux_sym_340.numberFieldFinrankCoeffDef → ∀ G H G', aux_sym_8606 G → (∀ b, G b ≤ H b) →
  Lift H G' → auxDef_78 G H → AuxNs509 G → AuxNs6646 H → numberFieldFinrankCardDef_2 G'
def auxDef_9504 : Prop := AuxNs5228 → ∀ G G', Lift G G' → AuxNs6646 G → numberFieldFinrankCardDef_2 G → numberFieldFinrankLogDef_53 G'
def AuxNs5787 : Prop := AuxNs5228 → ∀ G G', Lift G G' → numberFieldSumDef_3 G → numberFieldFinrankLogDef_53 G → numberFieldPlaceMvpolyDef_25 G'
def auxDef_10995 : Prop := AuxNs5228 → AuxNs6724 → ∀ G, numberFieldFinrankCardDef_2 G → numberFieldPlaceMvpolyDef_10 G
def auxDef_7711 : Prop := ∀ G G', Lift G G' → numberFieldFinrankLogDef_53 G → auxDef_907 G'

structure AuxNs5867 : Prop where
  absolute : auxDef_11417
  aux_sym_9457 : AuxNs226
  fld_2522 : AuxNs33
  aux_sym_3674 : auxDef_9298
  aux_sym_5772 : AuxNs6724
  lifts : auxDef_6358
  pole : auxDef_5627
  aux_sym_10816 : auxDef_9474
  deep : auxDef_7605
  low : auxDef_13880
  aux_sym_1170 : auxDef_2962
  tautological : auxDef_9504
  fld_2434 : AuxNs5787
  tensor : auxDef_10995

theorem aux_sym_9494 {G : ℕ → ℕ} (s : AuxNs5867) (k : AuxStruct341) (l : SumStruct2) (g : AuxStruct89) (h₀ : aux_sym_8606 G)
    (aux_sym_6476 : AuxNs5983 G AuxStruct311) : AuxNs5983 (aux_sym_1727^[4] G) fun H =>
      numberFieldFinrankCardDef_2 H ∧ numberFieldFinrankLogDef_53 H ∧ numberFieldPlaceMvpolyDef_25 H ∧ numberFieldPlaceMvpolyDef_10 H := by
  have t : AuxNs5983 G^[99 ^ 0] AuxStruct311 := aux_sym_6476
  have h₁ := h₀.aux_sym_1727
  have h₃ := h₁.aux_sym_1727.aux_sym_1727
  have li := h₀.aux_lem_28837 0 fun _ h => s.lifts s.aux_sym_9457 k.aux_sym_7738 _ _ h (t.at h₀ 0).aux_sym_10633.1.1 (t.at h₀ 0).aux_sym_10633.2.1
    (t.at h₀ 0).aux_sym_10633.1.2.2.2.2.2.1
  have ta := h₀.aux_lem_28837 0 fun _ h => s.aux_sym_10816 k.aux_sym_6266 k.ext _ _ h (t.at h₀ 0).aux_sym_10633.1.1 (t.at h₀ 0).aux_sym_10633.1.2.1
  have lo := h₀.aux_lem_28837 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.aux_sym_7000
  have aux_sym_6979 := h₀.aux_lem_28837 1 fun _ h => s.pole l.mono l.level s.fld_2522 _ _ h (t.at h₀ 1).aux_sym_10633.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.aux_lem_28837 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.aux_sym_3674 k.above) _ _ h
    (t.at h₀ 2).aux_sym_10633.1.1 (t.at h₀ 2).aux_sym_10633.2.1 (t.at h₀ 2).aux_sym_10633.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).aux_sym_10633.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (aux_sym_6979.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.aux_sym_1727
  have t₃ := ((t.next h₀).next h₁).next h₁.aux_sym_1727
  have d := h₃.aux_lem_28837 0 fun _ h => s.aux_sym_1170 g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.aux_sym_5424 b).trans (h₁.aux_sym_1727.aux_sym_5424 b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.aux_lem_28837 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.aux_lem_28837 2 fun _ h => s.fld_2434 k.above _ _ h (t₃.at h₃ 2).aux_sym_10633.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.aux_sym_5772 _ ((d.next h₃) H le)⟩

theorem aux_lem_1697 (s : AuxNs5867) (k : AuxStruct341) (l : SumStruct2) (g : AuxStruct89) (j : computableDef_3) (e : computableDef_67) :
    AuxNs3439 :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (aux_sym_1727^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, aux_sym_9494 s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end aux_sym_5167.AuxNs436
