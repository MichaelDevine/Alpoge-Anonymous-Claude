module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

namespace aux_sym_5167.AuxNs2660
def auxDef_1305 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_13708
def auxDef_9367 : ℕ → ℕ := V.aux_sym_7037.aux_sym_1727^[3] V.AuxNs1934.auxDef_12757
end aux_sym_5167.AuxNs2660

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890

def numberFieldMvpolyFinrankDef_58 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), auxDef_12992 g P T m k f → (∀ i, P.prodDef_20 m k (f i)) →
    (∀ i, aux_sym_388 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y →
      aux_sym_6190 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.logSumDef_13 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def AuxNs6543 (E : AuxNs1828) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, aux_sym_9536 g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, aux_sym_9536 g E.y s → IsIntegral R (D s / s)

def valuationDerivationSubalgebraDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def derivationSubalgebraDef_6 (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def intermediateFieldSubalgebraDef (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def auxDef_3132 : Prop := numberFieldMvpolyFinrankDef_58 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def auxDef_12794 : Prop := numberFieldMvpolyFinrankDef_58 (auxDef_4561 G) fun g m d L => m * (L / d) + G (g + d)
def auxDef_11103 : Prop :=
  numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, P.prodDef_20 m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def auxDef_4249 : Prop :=
  numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, P.prodDef_20 m 0 (f i)) G (auxDef_4561 G) fun g d L => G g * (L / d) + G (g + d)
def auxDef_9927 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  auxDef_4018 g P T → (∀ i, P.prodDef_20 m k (f i)) → AuxNs3507 (G g) P m k f

def auxDef_8498 : Prop := ∀ (E : AuxNs1828) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.AuxStruct302 g c → AuxNs6543 E O (gen c) (G g) ξ R →
    ∃ R', AuxNs6543 E O {x | IsAlgebraic (gen c) x} g ξ R'
def subalgebraOptionDef : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.AuxStruct302 g c →
    Transcendental (gen (c ∘ some)) (c none) → AuxNs6543 E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ aux_sym_9536 (G g) E.y (c none - α) ∧
        AuxNs6543 E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def subalgebraCardDef : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, aux_sym_9536 (G g) E.y (ξ j)) ∧ AuxNs6543 E O Set.univ g ξ R
def derivationCardDef_2 : Prop := ∀ (E : AuxNs1828) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, aux_sym_9536 g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      derivationDef_5 E O False D Set.univ (G g) → D u / u ∈ O

def auxDef_11585 : Prop := AuxNs5957.intermediateFieldValuationMvpolyDef → valuationDerivationSubalgebraDef_2 → derivationSubalgebraDef_6 intermediateFieldSubalgebraDef
def auxDef_8312 : Prop := derivationSubalgebraDef_6 intermediateFieldSubalgebraDef → derivationSubalgebraDef_6 fun _ _ _ _ => True
def AuxNs6810 : Prop := (derivationSubalgebraDef_6 fun _ _ _ _ => True) → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G →
  AuxNs5400 G → auxDef_8498 G'
def auxDef_4330 : Prop := ∀ G G', Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → finsetOptionProdDef G → subalgebraOptionDef G'
def auxDef_7481 : Prop := ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G → auxDef_8498 G → subalgebraOptionDef G → subalgebraCardDef G'
def auxDef_10859 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → (derivationSubalgebraDef_6 fun _ _ _ _ => True) →
  ∀ G, subalgebraCardDef G → derivationCardDef_2 G
def auxDef_13444 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → ∀ G G', Lift G G' → AuxNs32.AuxNs263 G →
  auxDef_3752 G → auxDef_4300 G → derivationCardDef_2 G → auxDef_9927 G'
def auxDef_6392 : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → auxDef_9927 G →
  (auxDef_5776 L → auxDef_3132 G') ∧ (auxDef_9033 L → auxDef_12794 G') ∧
    (auxDef_13057 L → auxDef_11103 G') ∧ (auxDef_9059 L → auxDef_4249 G')

structure AuxStruct341 : Prop where
  pole : AuxNs5957.intermediateFieldValuationMvpolyDef
  dual : AuxNs5957.intermediateFieldDerivationDef_9
  ext : AuxNs5957.intermediateFieldDerivationDef_13
  aux_sym_9085 : auxDef_8525
  root : AuxNs1070
  minpoly : auxDef_3722
  factor : auxDef_5708
  aux_sym_4310 : ∀ G G', AuxNs156 1 G G' → AuxNs32.AuxNs263 G → polyCardCoeffDef G → AuxNs5400 G → auxDef_4300 G'
  aux_sym_7016 : computableDef_3

structure AuxNs5867 : Prop where
  place : valuationDerivationSubalgebraDef_2
  finite : auxDef_11585
  pole : auxDef_8312
  aux_sym_4310 : AuxNs6810
  simple : auxDef_4330
  model : auxDef_7481
  unit : auxDef_10859
  aux_sym_7556 : auxDef_13444
  aux_sym_1114 : auxDef_6392

variable {G} in
theorem aux_lem_32036 (k : AuxStruct341) (s : AuxNs5867) (h₀ : aux_sym_8606 G) (aux_sym_8186 : AuxNs5983 G AuxNs32.AuxNs263) :
    AuxNs5983 (aux_sym_1727 (aux_sym_1727 G))^[99 ^ 1] auxDef_9927 := by
  replace aux_sym_8186 : AuxNs5983 G^[99 ^ 0] AuxNs32.AuxNs263 := aux_sym_8186
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  have aux_sym_10535 := s.pole (s.finite k.pole s.place)
  have ce := h₀.aux_lem_28837 0 fun _ h => k.aux_sym_9085 _ _ h
  have aux_sym_8154 := h₀.aux_lem_28837 0 fun _ h => k.root _ _ h (aux_sym_8186.at h₀ 0)
  have aux_sym_3 := h₀.aux_lem_28837 0 fun _ h => k.minpoly _ _ h (aux_sym_8186.at h₀ 0)
  have fa := h₀.aux_lem_28837 1 fun _ h => k.factor _ _ h (aux_sym_8186.at h₀ 1) (aux_sym_8154.at h₀ 1)
  have al := h₀.aux_lem_28837 1 fun _ h => s.aux_sym_4310 aux_sym_10535 _ _ h (aux_sym_8186.at h₀ 1) (ce.at h₀ 1) (aux_sym_3.at h₀ 1)
  have aux_sym_2891 := h₀.aux_lem_28837 2 fun _ h => s.simple _ _ h (aux_sym_8186.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have aux_sym_1403 := h₁.aux_lem_2203 fun _ h => s.model _ _ h ((aux_sym_8186.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((aux_sym_2891.next h₀).at h₁ 0)
  have aux_sym_1303 := h₁.aux_lem_2203 fun _ h => k.aux_sym_4310 _ _ h ((aux_sym_8186.next h₀).at h₁ 0) ((aux_sym_8154.next h₀).at h₁ 0)
    ((aux_sym_3.next h₀).at h₁ 0)
  exact h₂.aux_lem_28837 0 fun _ h => s.aux_sym_7556 k.dual k.ext _ _ h (((aux_sym_8186.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (aux_sym_1303.at h₂ 0) (s.unit k.dual k.ext aux_sym_10535 _ (aux_sym_1403.at h₂ 0))

variable {G} in
theorem aux_lem_1849 (k : AuxStruct341) (s : AuxNs5867) (h₀ : aux_sym_8606 G) (aux_sym_8186 : AuxNs5983 G AuxNs32.AuxNs263) : auxDef_9927 (aux_sym_1727^[3] G) ∧
    (auxDef_5776 (aux_sym_1727 G) → auxDef_3132 (aux_sym_1727^[3] G)) ∧ (auxDef_9033 (aux_sym_1727 G) → auxDef_12794 (aux_sym_1727^[3] G)) ∧
    (auxDef_13057 (aux_sym_1727 G) → auxDef_11103 (aux_sym_1727^[3] G)) ∧
    (auxDef_9059 (aux_sym_1727 G) → auxDef_4249 (aux_sym_1727^[3] G)) := by
  have fr := aux_lem_32036 k s h₀ aux_sym_8186
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.aux_sym_1727
  have low := h₁.aux_sym_5424
  have h₂ := h₁.aux_sym_1727
  generalize aux_sym_1727 (aux_sym_1727 G) = H at fr low h₂
  exact ⟨fr _ (h₂.aux_sym_1554 (by norm_num)),
    s.aux_sym_1114 _ _ _ (h₂.aux_sym_1034 1 (h₂.aux_sym_1554 (by norm_num)))
      (fun b => (low b).trans (h₂.aux_sym_10940 (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def AuxNs3439 : Prop := (Computable auxDef_1305 ∧ auxDef_9927 auxDef_1305 ∧ auxDef_3132 auxDef_1305 ∧ auxDef_11103 auxDef_1305) ∧
  Computable auxDef_9367 ∧ auxDef_12794 auxDef_9367 ∧ auxDef_4249 auxDef_9367

theorem aux_lem_1697 (k : AuxStruct341) (s : AuxNs5867) (weak : auxDef_190) (aux_sym_8652 : AuxNs890.aux_sym_6479) (w : computableDef_40) (e : computableDef_67) :
    AuxNs3439 := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (aux_sym_1727^[3] H) := fun h =>
    k.aux_sym_7016 _ (k.aux_sym_7016 _ (k.aux_sym_7016 _ h))
  have a := aux_lem_1849 k s w.1 fun _ h => (w.2.2 _ h).aux_sym_5867.1
  have b := aux_lem_1849 k s e.1 fun _ h => (e.2.2 _ h).weak.aux_sym_5867.1
  unfold auxDef_190 auxDef_9936 at weak
  unfold AuxNs890.aux_sym_6479 auxDef_1633 at aux_sym_8652
  unfold AuxNs3439 auxDef_1305 auxDef_9367
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 aux_sym_8652.2.1, b.2.2.2.2 aux_sym_8652.2.2⟩

end aux_sym_5167.AuxNs2660
