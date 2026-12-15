import Proofs.MatrixLinear.LMvpolyPolyCoeff
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  sum_le_lem_288 : IsNonarchimedean ν
def polynomialRingsDef_1212 (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def ConvexMeasureSitesNs (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def MatrixLinearNs2280 (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def MatrixLinearExpansionNs (r : ℝ) (P Q : Submodule K (IsPolynomialRingsEqPred490 n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ Q, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem sum_le_lem_10 {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.sum_le_lem_288 a b).trans (max_le p q)) (by simpa using h0) h
theorem ConvexMeasureSitesNs.add {x y : ι → K} (a : ConvexMeasureSitesNs v r x) (b : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x + y) := fun i => (v.sum_le_lem_288 _ _).trans (max_le (a i) (b i))
theorem MatrixLinearNs2280.add {A B : Matrix ι κ K} (a : MatrixLinearNs2280 v r A) (b : MatrixLinearNs2280 v r B) : MatrixLinearNs2280 v r (A + B) := fun i => ConvexMeasureSitesNs.add (a i) (b i)
theorem MatrixLinearNs2280.suppCoeffDef [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : MatrixLinearNs2280 v r A) (b : ConvexMeasureSitesNs v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    ConvexMeasureSitesNs v (r * s) (A *ᵥ x) := fun i => sum_le_lem_10 _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem MatrixLinearNs2280.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : MatrixLinearNs2280 v r A) (b : MatrixLinearNs2280 v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    MatrixLinearNs2280 v (r * s) (A * B) := fun i j => a.suppCoeffDef (x := fun k => B k j) (fun k => b k j) p q i
theorem mvpoly_poly_matrix_le_lem_16 : MatrixLinearNs2280 v 1 (1 : CoreArithmeticNs1920 n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : IsPolynomialRingsEqPred490 n K) (i : ℤ) : Submodule K (IsPolynomialRingsEqPred490 n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : IsPolynomialRingsEqPred490 n K) (i : ℤ) : Submodule K (IsPolynomialRingsEqPred490 n K) := ⨆ j ≤ i, wt L h j
def MatrixLinearNs2588 (c : ℕ) (h : IsPolynomialRingsEqPred490 n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def ConvexMeasureSitesNs2 (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (matrix_linear_mem_lem_2370 L K).det)
def cen (K : Type) [Field K] : Set (CoreArithmeticNs1920 n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def sum_iff_lem (S : Set (CoreArithmeticNs1920 n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def abs_exists_lem (x : IsPolynomialRingsEqPred490 n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | MatrixLinearNs2814 L g}, MatrixLinearNs2814.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ sum_iff_lem (cen L K)
def IsMvpolyPolyTotDegEqZeroPred2 (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | MatrixLinearNs2280 v 1 g ∧ MatrixLinearNs2280 v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact MatrixLinearNs2280.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, mvpoly_poly_matrix_le_lem_16, fun i j => by simp⟩
def CoreArithmeticNs2718 (h : IsPolynomialRingsEqPred490 n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | MatrixLinearNs2280 v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := b.2 i x m s p q
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := a.2 i y core_arithmetic_le_lem_1694 s p y2
    refine ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact ConvexMeasureSitesNs.add (one_mul (|r| * s) ▸ a.1.suppCoeffDef h_val_hyp_172 one_pos.le (by positivity)) matrix_linear_mem_lem_616⟩⟩,
  mvpoly_poly_matrix_le_lem_16, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def AbelianHeightsNs314 (b : ℝ) (g : GL (Fin n) K) : Prop := MatrixLinearNs2280 v b g.1 ∧ MatrixLinearNs2280 v b g⁻¹.1
variable [CharZero K]
def WittSubspaceNs304 (y : IsPolynomialRingsEqPred490 n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def IsSubmoduleAbsExistsPred80 (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, WittSubspaceNs304 L y g}
def CoreArithmeticNs1252 (c : ℕ) (V : Submodule K (IsPolynomialRingsEqPred490 n K)) (h : IsPolynomialRingsEqPred490 n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), ConvexMeasureSitesNs v r y ∧ WittSubspaceNs304 L y g
structure SchemesCurvesNs588 (c : ℕ) (e : CoreArithmeticNs1920 n K) (h x E F : IsPolynomialRingsEqPred490 n K) (B : Prop) : Prop where
  ideal_mem_of_mvpoly_poly_lem_26 : e * e = e ∧ eᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  sum_prop_of_coeff_lem : MatrixLinearNs2588 L c h ∧ MatrixLinearNs2588 L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  IsConvexMeasureLtPred44 : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def MatrixLinearStruct36 (P : ℕ → ℕ → ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), ConvexMeasureSitesNs2 L v c b → P c C L v b
def IsFinrankEqPred26 : Prop := MatrixLinearStruct36 fun c C n L K _ _ v b => ∀ h, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  MatrixLinearNs2280 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : IsPolynomialRingsEqPred490 n K))
def IsArtinGaloisExistsPred356 : Prop := MatrixLinearStruct36 fun _ C n L K _ _ v b => IsSubmoduleAbsExistsPred80 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), WittSubspaceNs304 L y g → MatrixLinearNs2814 L k.1 → WittSubspaceNs304 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, WittSubspaceNs304 L y g ∧ WittSubspaceNs304 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → ConvexMeasureSitesNs v r y → MatrixLinearNs2280 v (b ^ C * r) (g.1 - 1)
def IsArtinGaloisExistsPred586 : Prop := MatrixLinearStruct36 fun c C _ L K _ _ v b => ∀ V h r, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), ConvexMeasureSitesNs v r m → ∃ u, CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, CoreArithmeticNs1252 L v c V h r u → u ∈ IsSubmoduleAbsExistsPred80 L K ∧ MatrixLinearNs2280 v (b ^ C * r) (u.1 - 1) ∧ CoreArithmeticNs1252 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', CoreArithmeticNs1252 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def CoreArithmeticNs1604 : Prop := MatrixLinearStruct36 fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (IsPolynomialRingsEqPred490 n K)) (I : Set ℤ), MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    MatrixLinearExpansionNs v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def IsFinrankExistsPred178 : Prop := MatrixLinearStruct36 fun c C _ L K _ _ v b => ∀ V h h' r s, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → MatrixLinearNs2588 L c h' → h' ∈ V → ConvexMeasureSitesNs v s (h' - h) → b ^ C * r < 1 →
    (∀ i, MatrixLinearExpansionNs v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', CoreArithmeticNs1252 L v c V h (b ^ C * r) u ∧ CoreArithmeticNs1252 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', CoreArithmeticNs1252 L v c V h r u → CoreArithmeticNs1252 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, MatrixLinearExpansionNs v (b ^ C * r) (lo L h' i) (lo L h i) ∧ MatrixLinearExpansionNs v (b ^ C * r) (lo L h i) (lo L h' i)
def IsNormExistsPred60 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] c (S : Set (IsPolynomialRingsEqPred490 n K)), (matrix_linear_mem_lem_2370 L K).det ≠ 0 →
  (∀ a ∈ S, MatrixLinearNs2588 L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def IsArtinGaloisEqPred1374 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ j)⁻¹
def MatrixLinearStruct132 : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {l : ℕ} [Fact l.Prime]
abbrev PolynomialRingsNs2040 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def PolynomialRingsNs1298 (l : ℕ) [Fact l.Prime] : Subgroup (PolynomialRingsNs2040 n l) := IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖
structure ArtinGaloisNs1516 (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : PolynomialRingsNs2040 n l) where
  (e₁ e : CoreArithmeticNs1920 n ℚ_[l])
  (h h' x E F : IsPolynomialRingsEqPred490 n ℚ_[l])
  t₀ : PolynomialRingsNs2040 n l
  ok : ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c (l ^ β) ∧ 0 < a
  ty : SchemesCurvesNs588 L c e h x E F B ∧ MatrixLinearNs2588 L c h'
  IsMvpolyPolyCardExistsPred10 : (∀ y ∈ [h, h', x], ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ β) y) ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ β) e ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ β) e₁ ∧ AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ cen L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ abs_exists_lem h → k ∈ sum_iff_lem {δ.1}) ∧
    (k ∈ sum_iff_lem {δ.1} → k ∈ abs_exists_lem h ⊓ abs_exists_lem h') ∧ (B → k ∈ sum_iff_lem {w.1} ⊓ abs_exists_lem h → k ∈ sum_iff_lem {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l} (d : ArtinGaloisNs1516 L l c a β B δ w t)
def ArtinGaloisNs1516.K' : Subgroup (PolynomialRingsNs2040 n l) := PolynomialRingsNs1298 L l ⊓ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' (l ^ a)⁻¹
def ArtinGaloisNs1516.P (C : ℕ) : Subgroup (PolynomialRingsNs2040 n l) := IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ (C * β))⁻¹ ⊓ sum_iff_lem {d.e, w.1} ⊓ abs_exists_lem (d.x - d.e *ᵥ d.x) ⊓
  CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h (l ^ (a + C * β))⁻¹ ⊓ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure CoreArithmeticNs3500 (K' P : Subgroup (PolynomialRingsNs2040 n l)) (δ w t : PolynomialRingsNs2040 n l) (e : CoreArithmeticNs1920 n ℚ_[l]) (m I J : ℕ) : Prop where
  core_arithmetic_eq_of_matrix_lem_476 : K' ≤ PolynomialRingsNs1298 L l ∧ P ≤ PolynomialRingsNs1298 L l ∧ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ m) t
  matrixLinearDef_184 : ∃ 𝒱 : Finset (PolynomialRingsNs2040 n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l], z⁻¹ * g * k * t ∈ PolynomialRingsNs1298 L l
  sp : ∃ 𝒮 : Finset (PolynomialRingsNs2040 n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ PolynomialRingsNs1298 L l → k = k'
end
def IsConvexMeasureNeZeroPred (P : ℕ → ℕ → ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l},
    ArtinGaloisNs1516 L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : ArtinGaloisNs1516 L l c a β B δ w t), P C C' d
def IsMatrixExistsPred16 : Prop := IsConvexMeasureNeZeroPred fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ PolynomialRingsNs1298 L l ⊓ sum_iff_lem {δ.1, w.1}, ∃ u,
  CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def IsArtinGaloisExistsPred96 : Prop := IsConvexMeasureNeZeroPred fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, CoreArithmeticNs3500 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def IsArtinGaloisExistsPred396 : Prop := IsConvexMeasureNeZeroPred fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ IsSubmoduleAbsExistsPred80 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def IsArtinGaloisMemPred62 : Prop := IsConvexMeasureNeZeroPred fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ PolynomialRingsNs1298 L l → AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def MatrixLinearStruct122 : Prop := IsConvexMeasureNeZeroPred fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  CoreArithmeticNs1252 L (polynomialRingsDef_1212 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} ⊓ MulAction.stabilizer (PolynomialRingsNs2040 n l) (↑(u * t) : PolynomialRingsNs2040 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (PolynomialRingsNs1298 L l).relIndex S ∧ ∀ s ∈ S, AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def IsArtinGaloisExistsPred354 : Prop := IsConvexMeasureNeZeroPred fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, CoreArithmeticNs3500 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def IsIdealPrimeValExistsPred : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (δ w t : PolynomialRingsNs2040 n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ sum_iff_lem {δ.1, w.1} →
  AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ m) t → (l = 3 → 0 < m) → CoreArithmeticNs3500 L (PolynomialRingsNs1298 L l) (IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def IsMvpolyPolyExistsPred266 : Prop := IsConvexMeasureNeZeroPred fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    AbelianHeightsNs314 (polynomialRingsDef_1212 l) (l ^ (4 * a + C' * β)) g ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 ((k * t)⁻¹.1 *ᵥ y) → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end PureShimura.CoreArithmeticNs2568
