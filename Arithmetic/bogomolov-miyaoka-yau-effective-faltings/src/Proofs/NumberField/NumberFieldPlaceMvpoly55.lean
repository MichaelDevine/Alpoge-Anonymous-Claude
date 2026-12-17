module
public import Proofs.WittVector.WittMvpolyPoly42
public import Proofs.NumberField.NumberFieldPlaceMvpoly76
public import Proofs.WittVector.WittNumberFieldPlace5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_5167.V.aux_sym_309 (numberFieldPlaceDef_4 AuxNs770 auxDef_6669)
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210)
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

def mvpolyPrimeCoeffDef_10 {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p), wittMvpolyPrimeDef_5 S D x₀ →
  ∃ P R : AuxNs536 (aux_sym_1256.aux_sym_7932 p) 2 ι, P ∈ submoduleDef_45 p _ _ τ γ ∧ P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧
    ev (aux_sym_1256.aux_sym_7932 p) _ x₀ P ≠ 0 ∧ ∀ x : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p), wittMvpolyPrimeDef_5 S D x →
      ev (aux_sym_1256.aux_sym_7932 p) _ x P = (x u).coeff 0 ^ p * ev (aux_sym_1256.aux_sym_7932 p) _ x R

variable (G : ℕ → ℕ)

def numberFieldFinrankNormDef_10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : AuxNs385 ι) (u : ι) (g : ℕ), 𝒟.AuxNs302 g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * aux_sym_7133 F ≤ J → mvpolyAevalDef_105 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, aux_sym_2211 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    mvpolyPrimeCoeffDef_10 (Set.range 𝒟.rel) 𝒟.E u g τ γ → aux_sym_17 (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def numberFieldMvpolyFinrankDef_61 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → mvpolyDef_104 g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * aux_sym_7133 F ≤ J → mvpolyAevalDef_105 S (Sum.elim (fun l => (x l : F)) t) → (∀ l, aux_sym_2211 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    mvpolyIdealPrimeDef_7 (Ideal.span S) u g τ γ → aux_sym_17 (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def numberFieldPlaceMvpolyDef_21 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → mvpolyDef_104 g S → mvpolyIdealPrimeDef_2 (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * aux_sym_7133 F ≤ J → mvpolyAevalDef_105 S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * numberFieldPlaceLogDef_2 (fun f => t (β f)) a b < J

def auxDef_2875 : Prop := numberFieldPlaceDef_4 → AuxNs210 → mvpolyPrimeCoeffDef_20 → ∀ G G', Lift G G' → wittNumberFieldMvpolyDef_12 G →
  numberFieldMvpolyCoeffDef_5 G → auxDef_2855 G → AuxNs6495 G → mvpolyPrimeAevalDef_19 G → numberFieldFinrankNormDef_10 G'
def auxDef_9593 : Prop := numberFieldPlaceDef_4 → ∀ G G', Lift G G' → AuxNs318 G → auxDef_11713 G →
  numberFieldFinrankNormDef_10 G → numberFieldMvpolyFinrankDef_61 G'
def auxDef_1977 : Prop := numberFieldPlaceDef_4 → AuxNs210 → ∀ G G', Lift G G' → numberFieldPlaceFinrankDef_58 G → numberFieldMvpolyFinrankDef_61 G →
  numberFieldPlaceMvpolyDef_21 G'
def auxDef_8168 : Prop := numberFieldPlaceDef_4 → ∀ G, aux_sym_8606 G → numberFieldPlaceMvpolyDef_21 G → numberFieldPlaceMvpolyDef_12

structure AuxNs5867 : Prop where
  aux_sym_8186 : auxDef_9374
  house : numberFieldPlaceDef_4
  aux_sym_6476 : AuxNs210
  aux_sym_4647 : AuxNs770
  denominator : auxDef_6669
  dual : aux_sym_10678.Core.matrixDetCardDef
  wide : auxDef_11394
  specialize : AuxNs2467
  aux_sym_2240 : auxDef_8171
  merge : AuxNs4001
  power : mvpolyPolyCoeffDef_26
  extract : finsetDef_8
  root : wittPolyPrimeDef_17
  aux_sym_1557 : auxDef_8273
  determinant : auxDef_3495
  aux_sym_9968 : auxDef_7399
  transfer : auxDef_4231
  aux_sym_3750 : auxDef_2676
  step : AuxNs5897
  aux_sym_7565 : auxDef_13138
  aux_sym_723 : AuxNs6156
  projection : auxDef_801
  components : mvpolyPrimeCoeffDef_20
  simple : mvpolyPolyIdealDef_23
  reduced : mvpolyPolyIdealDef_5
  aux_sym_10313 : auxDef_10828
  retraction : auxDef_1873
  one : auxDef_3475
  zero : AuxNs5564
  normal : auxDef_13876
  kill : AuxNs5804
  algebra : auxDef_465
  diagonal : auxDef_2875
  integral : auxDef_9593
  point : auxDef_1977

theorem aux_lem_8996 (aux_sym_8186 : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (i j : ℕ) :
    AuxNs156 1 (aux_sym_1727^[i] G) (aux_sym_1727^[1 + j + i] G) ∧ Lift (aux_sym_1727^[i] G) (aux_sym_1727^[1 + j + i] G) := by
  have good : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (aux_sym_8186 _ ih).2.2.1
  have h : AuxNs156 1 (aux_sym_1727^[i] G) (aux_sym_1727^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (aux_sym_8186 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((aux_sym_8186 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem aux_lem_26953 (s : AuxNs5867) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_2185 : cardDef_54 G) :
    numberFieldPlaceMvpolyDef_21 (aux_sym_1727^[7] G) := by
  have L := fun i j => (aux_lem_8996 s.aux_sym_8186 hG i j).2
  have J := fun i j => (aux_lem_8996 s.aux_sym_8186 hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have aux_sym_9307 := s.aux_sym_9968 _ _ (L 0 0)
  have aux_sym_3750 := s.aux_sym_3750 _ _ (L 0 0)
  have aux_sym_5695 := fun j => s.aux_sym_10313 _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (aux_sym_5695 1)
    (s.one s.components _ _ (L 1 0) (aux_sym_5695 0)) (s.zero s.components s.power _ _ (L 1 0) (aux_sym_5695 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (aux_sym_5695 2) form
  have diag := s.diagonal s.house s.aux_sym_6476 s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) aux_sym_2185)
    (s.specialize _ _ (L 0 3)) (aux_sym_5695 3) kill (s.algebra s.aux_sym_6476 s.components _ _ (L 0 3))
  have aux_sym_7565 := s.aux_sym_7565 s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det aux_sym_9307) (s.step _ _ (L 1 0) det aux_sym_9307 aux_sym_3750)
  have proj := s.projection _ _ (J 2 2)
    (s.aux_sym_723 s.root _ _ (L 1 0) (s.aux_sym_1557 s.power _ _ (L 0 0)) det aux_sym_9307 aux_sym_3750)
  exact s.point s.house s.aux_sym_6476 _ _ (L 6 0)
    (s.merge s.aux_sym_4647 s.denominator _ _ (L 1 4) (s.aux_sym_2240 s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj aux_sym_7565 diag)

end aux_sym_5167.aux_sym_3096.aux_sym_7037
