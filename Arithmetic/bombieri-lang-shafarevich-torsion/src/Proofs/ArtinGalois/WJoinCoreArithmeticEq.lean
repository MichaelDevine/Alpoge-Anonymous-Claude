import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.W
open MvPolynomial IntermediateField ArtinGaloisNs3042 Filter

def core_arithmetic_eq_lem_154 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (X : Set Ω) : IntermediateField ℂ Ω := (algebraicClosure (adjoin ℂ X) Ω).restrictScalars ℂ
structure MatrixLinearNs1644 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (s : Ω ≃ₐ[ℂ] Ω) (d : ℕ) (K : IntermediateField ℂ Ω) where
  b : ℕ
  S : WittSubspaceNs1120 ℂ
  y : S.ι → Ω
  deg : 0 < b ∧ S.d = d ^ b
  on : S.ArtinGaloisNs2186 y ∧ y ≠ 0 ∧ mvpoly_poly_eq_lem_4 ℂ (linear_recurrence_le_lem y) + 1 = S.n ∧ core_arithmetic_eq_lem_154 (linear_recurrence_le_lem y) = K
  step : ∃ c : Ω, (s ^ b) ∘ y = c • S.matrix_linear_exists_lem_20 y
structure ArtinGaloisJoinNs where
  Ω : Type
  [polynomialRingsDef_528 : Field Ω]
  [alg : Algebra ℂ Ω]
  [acl : IsAlgClosed Ω]
  s : Ω ≃ₐ[ℂ] Ω
  d : ℕ
  matrix_linear_mem_of_mvpoly_poly_lem_134 : Nonempty (MatrixLinearNs1644 s d ⊤)
attribute [instance] ArtinGaloisJoinNs.polynomialRingsDef_528 ArtinGaloisJoinNs.alg ArtinGaloisJoinNs.acl
abbrev ArtinGaloisJoinNs.F (W : ArtinGaloisJoinNs) := IntermediateField ℂ W.Ω
abbrev ArtinGaloisJoinNs.V (W : ArtinGaloisJoinNs) := ValuationSubring W.Ω
abbrev AbelianHeightsNs252 := ∀ (ι : Type) [Fintype ι], (ι → ℂ) → ℝ
section
variable {W : ArtinGaloisJoinNs} (h : AbelianHeightsNs252) (O : W.V) (K T : W.F)
def ConvexMeasureNs2114 : Prop := core_arithmetic_eq_lem_154 (K : Set W.Ω) = K ∧ ∃ b, 0 < b ∧ ∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K
def mvpolyPolyIdealDef_142 : ℕ := (Algebra.trdeg ℂ K).toNat
def IsMvpolyPolyExistsPred54 {ι : Type} (y : ι → W.Ω) (D : Ideal (MvPolynomial ι ℂ)) : Prop := ∃ j, y j ≠ 0 ∧ IsMvpolyPolyPropPred34 O (fun i => y i / y j) D
def AbelianHeightsNs490 (j : ℕ) : Prop := ∀ (m : MatrixLinearNs1644 W.s W.d K) D, IsMvpolyPolyExistsPred54 O m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) = j
def ConvexMeasureNs58 : Prop := Over ℂ O ∧ ∀ Z : Finset W.Ω, 0 ∉ Z → ∀ b, 0 < b → ∃ j, ∀ a ∈ Z, O.valuation ((W.s ^ (b * j)) a) = 1
def IsArtinGaloisEventuallyPred12 {K : W.F} (m : MatrixLinearNs1644 W.s W.d K) : Prop := ∀ D, IsMvpolyPolyExistsPred54 O m.y D → ∀ ε > (0 : ℝ), ∀ g ∉ D, ∃ x : m.S.ι → ℂ,
  D ≤ polyIdealPrimeDef ℂ x ∧ eval x g ≠ 0 ∧ ∀ᶠ l in atTop, h _ (m.S.matrix_linear_exists_lem_20^[l] x) ≤ ε * m.S.d ^ l
def ConvexMeasurePermNs : Prop := ConvexMeasureNs58 O ∧ ∀ (K : W.F) (m : MatrixLinearNs1644 W.s W.d K), IsArtinGaloisEventuallyPred12 h O m
def IsSaturated : Prop := ∃ j j', AbelianHeightsNs490 O K j ∧ AbelianHeightsNs490 O T j' ∧ j' + mvpolyPolyIdealDef_142 K = j + mvpolyPolyIdealDef_142 T
def IsArtinGaloisLtPred : Prop := ConvexMeasureNs2114 K ∧ ConvexMeasureNs2114 T ∧ K < T ∧ ∀ K', ConvexMeasureNs2114 K' → K < K' → ¬ K' < T
def IsArtinGaloisLtPred26 : Prop := ∀ K, ConvexMeasureNs2114 K → K < T → ¬ IsSaturated O K T
def IsIdealValExistsPred2 {T : W.F} (m : MatrixLinearNs1644 W.s W.d T) : Prop := ∀ Z : Finset W.Ω, 0 ∉ Z → ↑Z ⊆ (T : Set W.Ω) → ∃ (V : W.V) (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ) (D : Ideal m.S.R),
  (∀ a ∈ K, a ∈ V ∧ σ a = a) ∧ (∀ a ∈ linear_recurrence_le_lem m.y, σ ((W.s ^ (m.b * n)) a) = (W.s ^ (m.b * n)) a) ∧ IsMvpolyPolyExistsPred54 V m.y D ∧
    Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1 ∧ V.valuation (σ a) = 1) ∧
      ¬ IsValExistsPred116 V (adjoin ℂ (linear_recurrence_le_lem m.y)) (adjoin ℂ (linear_recurrence_le_lem (σ ∘ m.y)))
def IsArtinGaloisEqPred166 : Prop := ∀ m : MatrixLinearNs1644 W.s W.d T, IsIdealValExistsPred2 K m
def MatrixLinearNs1204 (F : W.F) (b : ℕ) : Prop := F.FG ∧ 0 < b ∧ ∀ a ∈ F, (W.s ^ b) a ∈ F
def MatrixLinearNs556 : Prop := ConvexMeasureNs2114 K ∧ ConvexMeasureNs2114 T ∧ ∃ u ∉ K, T = core_arithmetic_eq_lem_154 (insert u K) ∧ ∃ b, (∃ F, MatrixLinearNs1204 F b ∧ u ∈ F) ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K
end
abbrev MatrixLinearNs2814 := ∀ W : ArtinGaloisJoinNs, W.F → Prop
variable (H : MatrixLinearNs2814) (h : AbelianHeightsNs252)
def IsArtinGaloisLePred132 {W : ArtinGaloisJoinNs} (K T : W.F) : Prop := ConvexMeasureNs2114 K ∧ K ≤ T ∧ H W K ∧ ∀ K' ≤ T, H W K' → K' ≤ K

def ArtinGaloisStruct8 : Prop := ∀ (W : ArtinGaloisJoinNs) (K F : W.F) (b : ℕ), ConvexMeasureNs2114 K → F ≤ K → F.FG → 0 < b → (∀ a ∈ F, (W.s ^ b) a ∈ F) →
  ∀ (n : ℕ) (K' : Fin n → W.F) (m' : ∀ i, MatrixLinearNs1644 W.s W.d (K' i)), (∀ i, K' i ≤ K) →
  ∃ m : MatrixLinearNs1644 W.s W.d K, b ∣ m.b ∧ F ≤ adjoin ℂ (linear_recurrence_le_lem m.y) ∧ ∀ i, (m' i).b ∣ m.b ∧ ∀ (V : W.V) D, IsMvpolyPolyExistsPred54 V m.y D → ∃ (e : ℕ) (P : (m' i).S.ι → m.S.R) (c : W.Ω), (∀ j, (P j).IsHomogeneous e) ∧
    (∃ j, P j ∉ D) ∧ (m' i).y = c • fun j => aeval m.y (P j)
def IsArtinGaloisExistsPred476 : Prop := ∀ (W : ArtinGaloisJoinNs) (K T : W.F), ConvexMeasureNs2114 K → ConvexMeasureNs2114 T → (K < T → mvpolyPolyIdealDef_142 K < mvpolyPolyIdealDef_142 T) ∧ ∀ O, ConvexMeasureNs58 O → (∃! j, AbelianHeightsNs490 O K j) ∧
  (K ≤ T → ∀ j j', AbelianHeightsNs490 O K j → AbelianHeightsNs490 O T j' → j ≤ j' ∧ j' + mvpolyPolyIdealDef_142 K ≤ j + mvpolyPolyIdealDef_142 T)
def IsArtinGaloisLePred158 : Prop := ∀ (W : ArtinGaloisJoinNs) (K T : W.F) (m : MatrixLinearNs1644 W.s W.d T), ConvexMeasureNs2114 K → K ≤ T → IsIdealValExistsPred2 K m → IsArtinGaloisEqPred166 K T
def MvpolyPolyIdealStruct166 : Prop := ∀ W : ArtinGaloisJoinNs, {K : W.F | ConvexMeasureNs2114 K}.Countable
def IsArtinGaloisExistsPred520 : Prop := ∀ (W : ArtinGaloisJoinNs) (T : W.F), ConvexMeasureNs2114 T → ∃ K, IsArtinGaloisLePred132 H K T
def IsArtinGaloisEqPred728 : Prop := ∀ (W : ArtinGaloisJoinNs) (K T : W.F), H W K → MatrixLinearNs556 K T → H W T
def CardStruct : Prop := ∀ W : ArtinGaloisJoinNs, H W ⊥ ∧ ∀ K, H W K → ConvexMeasureNs2114 K
def IsMatrixLinearExistsPred648 : Prop := ∀ (W : ArtinGaloisJoinNs) (K T : W.F), IsArtinGaloisLtPred K T → ¬ IsArtinGaloisEqPred166 K T → (∀ K' ≤ T, H W K' → K' ≤ K) → MatrixLinearNs556 K T
def IsValIffPred22 : Prop := ∀ (W : ArtinGaloisJoinNs) (K T : W.F), MatrixLinearNs556 K T → ∃ (u : W.Ω) (b n : ℕ) (a a' : Fin n → W.Ω), u ∉ K ∧ T = core_arithmetic_eq_lem_154 (insert u K) ∧ 0 < b ∧ a ≠ 0 ∧ a' ≠ 0 ∧
  (∀ i, a i ∈ K ∧ a' i ∈ K) ∧ (∀ x, (W.s ^ b) x ∈ K ↔ x ∈ K) ∧ (W.s ^ b) u / u ^ W.d ^ b ∈ K ∧ ∀ V : W.V, Over ℂ V →
    V.valuation ((W.s ^ b) u) * valDef_34 V ((W.s ^ b) ∘ a') * valDef_34 V a ^ W.d ^ b = (V.valuation u * valDef_34 V a') ^ W.d ^ b * valDef_34 V ((W.s ^ b) ∘ a)
def ArtinGaloisNs26 : Prop := ∀ (W : ArtinGaloisJoinNs) (O : W.V) (T : W.F), ConvexMeasurePermNs h O → ConvexMeasureNs2114 T → AbelianHeightsNs490 O T 0 → mvpolyPolyIdealDef_142 T = 0
def IsArtinGaloisEqPred1606 : Prop := ∀ (W : ArtinGaloisJoinNs) (O : W.V) (K₀ K T : W.F), ConvexMeasurePermNs h O → IsArtinGaloisLtPred K T → IsArtinGaloisLePred132 H K₀ K → IsSaturated O K₀ K → IsArtinGaloisLtPred26 O T → ¬ IsArtinGaloisEqPred166 K T
def IsArtinGaloisEqPred454 (n : ℕ) : Prop := ∀ (W : ArtinGaloisJoinNs) (O : W.V) (K₀ T : W.F), ConvexMeasurePermNs h O → ConvexMeasureNs2114 T → mvpolyPolyIdealDef_142 T = n → IsArtinGaloisLePred132 H K₀ T → IsSaturated O K₀ T
def MatrixLinearNs2604 : Prop := ∀ (W : ArtinGaloisJoinNs) (O : W.V) (K' K T : W.F), ConvexMeasurePermNs h O → MatrixLinearNs556 K' K → MatrixLinearNs556 K T → IsSaturated O K' K → ¬ IsArtinGaloisLtPred26 O T
def MatrixLinearNs1398 : Prop := IsArtinGaloisEqPred1606 H h → ∀ (W : ArtinGaloisJoinNs) (O : W.V) (K' K T : W.F), (∀ n < mvpolyPolyIdealDef_142 T, IsArtinGaloisEqPred454 H h n) → ConvexMeasurePermNs h O → IsArtinGaloisLtPred K' K → IsArtinGaloisEqPred166 K' K →
  (∀ K₁ ≤ K, H W K₁ → K₁ ≤ K') → MatrixLinearNs556 K T → IsSaturated O K' K → ¬ IsArtinGaloisLtPred26 O T

section join
variable {H h} (polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476) {W : ArtinGaloisJoinNs} {O : W.V} (o : ConvexMeasureNs58 O)
include polynomial_rings_ne_zero_of_matrix_abs_lem
theorem artin_galois_exists_lem_1016 {K T : W.F} (k : ConvexMeasureNs2114 K) (t : ConvexMeasureNs2114 T) (l : K < T) : ∃ K', K ≤ K' ∧ IsArtinGaloisLtPred K' T := by
  obtain ⟨_, ⟨K', ⟨a, b, c⟩, rfl⟩, m⟩ := Set.exists_max_image (mvpolyPolyIdealDef_142 '' {K' | ConvexMeasureNs2114 K' ∧ K ≤ K' ∧ K' < T}) id
    ((Set.finite_lt_nat (mvpolyPolyIdealDef_142 T)).subset (by rintro _ ⟨x, ⟨a, -, c⟩, rfl⟩; exact (polynomial_rings_ne_zero_of_matrix_abs_lem W x T a t).1 c)) ⟨_, K, ⟨k, le_rfl, l⟩, rfl⟩
  exact ⟨K', b, a, t, c, fun x p q r => (m _ ⟨x, ⟨p, b.trans q.le, r⟩, rfl⟩).not_gt ((polynomial_rings_ne_zero_of_matrix_abs_lem W K' x a p).1 q)⟩
include o
theorem IsSaturated.trans {A B C : W.F} (b : ConvexMeasureNs2114 B) : IsSaturated O A B → IsSaturated O B C → IsSaturated O A C := by
  rintro ⟨i, j, p, q, e⟩ ⟨j', k, q', r, e'⟩
  obtain rfl := ((polynomial_rings_ne_zero_of_matrix_abs_lem W B B b b).2 O o).1.unique q q'
  exact ⟨i, k, p, r, by omega⟩
theorem IsSaturated.up {A B C : W.F} (a : ConvexMeasureNs2114 A) (b : ConvexMeasureNs2114 B) (c : ConvexMeasureNs2114 C) (matrixLinearDef_184 : A ≤ B) (complexAnalyticDef_134 : B ≤ C) : IsSaturated O A C → IsSaturated O B C := by
  rintro ⟨i, k, p, r, e⟩
  obtain ⟨j, q⟩ := ((polynomial_rings_ne_zero_of_matrix_abs_lem W B B b b).2 O o).1.exists
  have := ((polynomial_rings_ne_zero_of_matrix_abs_lem W A B a b).2 O o).2 matrixLinearDef_184 i j p q
  have := ((polynomial_rings_ne_zero_of_matrix_abs_lem W B C b c).2 O o).2 complexAnalyticDef_134 j k q r
  exact ⟨j, k, q, r, by omega⟩
end join

theorem ideal_exists_of_prime_lem (polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476) (tendstoDef_18 : IsArtinGaloisExistsPred520 H) (absDef_436 : IsArtinGaloisEqPred728 H) (g : IsMatrixLinearExistsPred648 H) (st : IsArtinGaloisEqPred1606 H h) (core_arithmetic_le_lem_6554 : MatrixLinearNs2604 h) (h_eq_hyp_6982 : MatrixLinearNs1398 H h) (n : ℕ) : IsArtinGaloisEqPred454 H h n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro W O K₀ T matrix_linear_le_lem_2338 t rfl ⟨linear_recurrence_eq_lem_476, le, h0, IsMatrixLinearLePred76⟩
  by_cases u : IsArtinGaloisLtPred26 O T
  swap
  · simp only [IsArtinGaloisLtPred26, not_forall, not_not] at u
    obtain ⟨K, k, l, s⟩ := u
    obtain ⟨K₁, q⟩ := tendstoDef_18 W K k
    exact ((ih _ ((polynomial_rings_ne_zero_of_matrix_abs_lem W K T k t).1 l) W O K₁ K matrix_linear_le_lem_2338 k rfl q).trans polynomial_rings_ne_zero_of_matrix_abs_lem matrix_linear_le_lem_2338.1 k s).up polynomial_rings_ne_zero_of_matrix_abs_lem matrix_linear_le_lem_2338.1 q.1 linear_recurrence_eq_lem_476 t
      (IsMatrixLinearLePred76 _ (q.2.1.trans l.le) q.2.2.1) le
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨j, q⟩ := ((polynomial_rings_ne_zero_of_matrix_abs_lem W K₀ K₀ t t).2 O matrix_linear_le_lem_2338.1).1.exists
    exact ⟨j, j, q, q, rfl⟩
  obtain ⟨K, l, m⟩ := artin_galois_exists_lem_1016 polynomial_rings_ne_zero_of_matrix_abs_lem linear_recurrence_eq_lem_476 t lt
  have q : IsArtinGaloisLePred132 H K₀ K := ⟨linear_recurrence_eq_lem_476, l, h0, fun x a b => IsMatrixLinearLePred76 x (a.trans m.2.2.1.le) b⟩
  have s := ih _ ((polynomial_rings_ne_zero_of_matrix_abs_lem W K T m.1 t).1 m.2.2.1) W O K₀ K matrix_linear_le_lem_2338 m.1 rfl q
  have artinGaloisDef_1108 := g W K T m (st W O K₀ K T matrix_linear_le_lem_2338 m q s u) fun x a b => (IsMatrixLinearLePred76 x a b).trans l
  rcases l.eq_or_lt with rfl | schemes_curves_lt_lem_130
  · exact absurd (IsMatrixLinearLePred76 T le_rfl (absDef_436 W _ T h0 artinGaloisDef_1108)) lt.not_ge
  obtain ⟨K', l', m'⟩ := artin_galois_exists_lem_1016 polynomial_rings_ne_zero_of_matrix_abs_lem linear_recurrence_eq_lem_476 m.1 schemes_curves_lt_lem_130
  have s' := s.up polynomial_rings_ne_zero_of_matrix_abs_lem matrix_linear_le_lem_2338.1 linear_recurrence_eq_lem_476 m'.1 m.1 l' m'.2.2.1.le
  have hh : ∀ K₁ ≤ K, H W K₁ → K₁ ≤ K' := fun x a b => (q.2.2.2 x a b).trans l'
  by_cases r : IsArtinGaloisEqPred166 K' K
  · exact absurd u (h_eq_hyp_6982 st W O K' K T ih matrix_linear_le_lem_2338 m' r hh artinGaloisDef_1108 s')
  · exact absurd u (core_arithmetic_le_lem_6554 W O K' K T matrix_linear_le_lem_2338 (g W K' K m' r hh) artinGaloisDef_1108 s')

end PolynomialRingsNs2250.W
