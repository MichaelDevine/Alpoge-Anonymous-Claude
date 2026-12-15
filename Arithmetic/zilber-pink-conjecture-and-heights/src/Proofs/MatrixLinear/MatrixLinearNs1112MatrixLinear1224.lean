import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.MatrixLinear.AbelianHeightsNs16CoreArithmeticEq
import Proofs.MatrixLinear.PolynomialRingsNs8TendstoSumEq
import Proofs.MatrixLinear.MatrixLinearNs2150DetNeZero
import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixLinearNs1520
import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs1112
open Matrix Complex PureShimura PureShimura.L MixedShimura.AbelianHeightsNs16 Set
open MixedShimura.PolynomialRingsNs8 (CoreArithmeticNs2664 CoreArithmeticNs3388 matrix_linear_eq_lem_11064)
open PureShimuraBounds.B.MatrixLinearNs1568 (CoreArithmeticNs3552 MatrixLinearNs972 CombinatoricsGraphNs356)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 IsPolynomialRingsExistsPred466)
open MatrixLinearNs2372.F (IsAbsExistsPred10)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ : IsPolynomialRingsEqPred490 n ℂ} {Γ Γ' N : Subgroup (matrixLinearDef_768 n)} {γ : matrixLinearDef_768 n} {k k' a a' b b' δ δ' i R : ℕ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ}
  {f f' : MatrixLinearNs718 D μ₀ → ℂ} {B B' : MatrixLinearNs718 D μ₀} {V : Set (IsPolynomialRingsEqPred490 n ℂ)}

theorem matrix_linear_prop_lem_1224 {A : Type} {C S : Set A → Prop} {K K' : ℕ → Set A → Prop} {F F' : ℕ → ℕ} (φ ψ : ℕ → ℕ)
    (a : ∀ δ δ' V, φ δ ≤ δ' → K δ V → K' δ' V) (b : ∀ δ V, K' δ V → K (ψ δ) V) (l : ∀ x, x ≤ φ x) (h : CombinatoricsGraphNs356 C S K F)
    (m : ∀ δ, φ (F (ψ δ)) ≤ F' δ) : CombinatoricsGraphNs356 C S K' F' := fun V v => ⟨(h V v).1.elim fun δ k => ⟨_, a δ _ V le_rfl k⟩, fun δ k =>
  have := (h V v).2 _ (b δ V k)
  ⟨this.1, this.2.1.trans ((l _).trans (m δ)), fun W o => (this.2.2 W o).imp fun Z z => ⟨a _ _ Z (m δ) z.1, z.2⟩⟩⟩
theorem matrix_linear_eq_lem_11224 {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) : IsPolynomialRingsExistsPred466 X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) := fun 𝒞 ne cl => by
  obtain ⟨_, ⟨W, w, rfl⟩, m⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial κ ℂ) (MvPolynomial κ ℂ))
    ((fun W => ⨅ x ∈ W, RingHom.ker (MvPolynomial.eval (θ x))) '' 𝒞) (ne.image _)
  refine ⟨W, w, fun Y y l x u => by_contra fun z => ?_⟩
  obtain ⟨_, ⟨_, P, -, -, rfl⟩, p, q⟩ := (linear_recurrence_iff_lem_94.1 (cl Y y)).2 x ((linear_recurrence_iff_lem_94.1 (cl W w)).1 u) z
  refine m _ ⟨Y, y, rfl⟩ (lt_of_le_not_ge (biInf_mono l) fun e => p ?_)
  exact (e.trans (biInf_le _ u)) (by simpa only [Submodule.mem_iInf, RingHom.mem_ker] using q)
def IsMatrixLinearEqPred2036 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ, SchemesCurvesGaloisNs D μ₀ Γ → IsPolynomialRingsExistsPred466 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ)
theorem matrix_linear_eq_lem_12066 (mu : OptimalSubvarieties.IsTensorLiouvilleMemPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (emb : IsComplexAnalyticExistsPred32) (grp : IsMatrixLinearExistsPred648) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (aut : IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) : IsMatrixLinearEqPred2036 := fun n D μ₀ p Γ a => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := core_arithmetic_eq_of_matrix_lem_476 (core_arithmetic_eq_of_matrix_lem_476 (grp n D μ₀ p g r B 𝔲 e) (polynomial_rings_eq_lem_776 g)) (mu g)
  obtain ⟨⟨⟨Γ₀, gp⟩, polynomial_rings_eq_lem_776⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.IsMatrixSumEqPred2.1
  obtain ⟨_, θ, _, bs⟩ := poly_prop_of_coeff_lem_4 B.D _ (mul_pos three_pos M0) (dvd_mul_right 3 M)
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a gp.1
  exact fun 𝒞 ne cl => (SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p gp.1 b (l.trans inf_le_right) nm).polynomial_rings_eq_lem_6392 (fun 𝒞 ne cl => matrix_linear_eq_lem_11224 _ _ 𝒞 ne fun Y y =>
    polynomial_rings_eq_lem_776 r 𝔲 𝒟 (dvd_mul_right 3 M) B _ _ _ bs n D μ₀ e Γ₀ p gp Y (cl Y y)) 𝒞 ne fun Y y =>
      (((SchemesCurvesNs32 aut mvpolyPolyIdealDef_138 p a b (l.trans inf_le_left) nm).cl Y).1 (cl Y y)).1

def CoreArithmeticNs2000 (a b : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) : Prop := ∀ i, (χ i).den ∣ a ∧ |χ i| ≤ b
def CoreArithmeticNs3798 (Γ : Subgroup (matrixLinearDef_768 n)) (a b : ℕ) (f : MatrixLinearNs718 D μ₀ → ℂ) : Prop :=
  ∃ k ≤ b, ∃ χ, f ∈ Submodule.span ℂ {F | ∃ χ', IsForm D μ₀ Γ k χ' F ∧ CoreArithmeticNs3388 D χ' χ ∧ CoreArithmeticNs2000 a b χ'}
variable (D μ₀ Γ δ) in
def artinGaloisDef_710 : Set (IsPolynomialRingsEqPred490 n ℂ → ℂ) := {F | ∃ f : MatrixLinearNs718 D μ₀ → ℂ, CoreArithmeticNs3798 Γ δ.factorial δ f ∧ ∀ μ B, IsFrame D μ₀ μ B → (F μ = 0 ↔ f B = 0)}
variable (D μ₀ Γ δ) in
def K : Set (IsPolynomialRingsEqPred490 n ℂ) → Prop := MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (artinGaloisDef_710 D μ₀ Γ δ)
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, Nat.abs_cast]
theorem matrix_linear_le_lem_2156 (h : MixedShimuraBounds.AbelianHeightsNs252 δ χ) : CoreArithmeticNs2000 δ.factorial δ χ := fun i => ⟨Nat.dvd_factorial (χ i).den_pos (h i).2,
  ((le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.2 (χ i).den_pos)).trans_eq (polynomial_rings_dvd_of_mvpoly_poly_lem _).symm).trans (Nat.cast_le.2 (h i).1)⟩
theorem CoreArithmeticNs2000.ht (h : CoreArithmeticNs2000 δ.factorial δ χ) (l : (δ + 1).factorial ≤ δ') : MixedShimuraBounds.AbelianHeightsNs252 δ' χ := fun i =>
  have d := Nat.le_of_dvd δ.factorial_pos (h i).1
  ⟨(Nat.cast_le (α := ℚ).1 ((polynomial_rings_dvd_of_mvpoly_poly_lem _).trans_le ((mul_le_mul (h i).2 (Nat.cast_le.2 d) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq
    (Nat.cast_mul _ _).symm))).trans ((Nat.mul_le_mul_right _ δ.le_succ).trans l), d.trans ((Nat.factorial_le δ.le_succ).trans l)⟩
theorem CoreArithmeticNs3798.mono (h : CoreArithmeticNs3798 Γ a b f) (d : a ∣ a') (l : b ≤ b') : CoreArithmeticNs3798 Γ a' b' f :=
  let ⟨k, u, χ, s⟩ := h
  ⟨k, u.trans l, χ, Submodule.span_mono (by exact fun _ ⟨χ', x, y, z⟩ => ⟨χ', x, y, fun i => ⟨(z i).1.trans d, (z i).2.trans (Nat.cast_le.2 l)⟩⟩) s⟩
theorem CoreArithmeticNs3798.map (s : CoreArithmeticNs3798 Γ a b f) (L : (MatrixLinearNs718 D μ₀ → ℂ) →ₗ[ℂ] (MatrixLinearNs718 D μ₀ → ℂ)) (h : ∀ k χ F, IsForm D μ₀ Γ k χ F → IsForm D μ₀ Γ' k χ (L F)) :
    CoreArithmeticNs3798 Γ' a b (L f) :=
  let ⟨k, u, χ, s⟩ := s
  ⟨k, u, χ, Submodule.mem_comap.1 (Submodule.span_le.2 (by exact fun _ ⟨χ', x, y⟩ => Submodule.subset_span ⟨χ', h _ _ _ x, y⟩) s)⟩
theorem combinatorics_graph_eq_lem_1122 (g : IsForm D μ₀ Γ k χ f) (g' : IsForm D μ₀ Γ k' χ' f') : IsForm D μ₀ Γ (k + k') (χ + χ') (f * f') :=
  have s := (PolynomialRingsNs8.matrix_linear_eq_lem_4790 (PolynomialRingsNs8.matrix_linear_eq_lem_13388 g)).mul (PolynomialRingsNs8.matrix_linear_eq_lem_4790 (PolynomialRingsNs8.matrix_linear_eq_lem_13388 g'))
  ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun γ c μ B v => congrArg₂ (· * ·) (g.inv γ c μ B v) (g'.inv γ c μ B v),
    fun t u μ B v => s.index t u B ⟨μ, v⟩, fun μ B v =>
      let ⟨_, c⟩ := g.bdd μ B v; let ⟨_, c'⟩ := g'.bdd μ B v; ⟨_, fun q t => norm_mul_le_of_le (c q t) (c' q t)⟩⟩
theorem CoreArithmeticNs3798.mul (h : CoreArithmeticNs3798 Γ a b f) (h' : CoreArithmeticNs3798 Γ a b' f') : CoreArithmeticNs3798 Γ a (b + b') (f * f') := by
  obtain ⟨k, u, χ, s⟩ := h
  obtain ⟨k', u', χ', s'⟩ := h'
  refine ⟨k + k', add_le_add u u', χ + χ', Submodule.span_mono ?_ ((Submodule.span_mul_span _ _ _).le (Submodule.mul_mem_mul s s'))⟩
  rintro _ ⟨F, ⟨ψ, x, y, z⟩, F', ⟨ψ', x', y', z'⟩, rfl⟩
  exact ⟨_, combinatorics_graph_eq_lem_1122 x x', fun t v => by rw [add_dotProduct, add_dotProduct, y t v, y' t v], fun i =>
    ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (z i).1 (z' i).1), (abs_add_le _ _).trans ((add_le_add (z i).2 (z' i).2).trans_eq
      (Nat.cast_add _ _).symm)⟩⟩
theorem core_arithmetic_eq_of_matrix_lem_34 : CoreArithmeticNs3798 Γ a 0 (1 : MatrixLinearNs718 D μ₀ → ℂ) :=
  have s := PolynomialRingsNs8.CoreArithmeticStepNs2.c (D := D) (μ₀ := μ₀) 1
  ⟨0, le_rfl, 0, Submodule.subset_span ⟨0, ⟨s.holo, fun μ B v => s.wt B ⟨μ, v⟩, fun _ _ _ _ _ => rfl, fun t u μ B v => s.index t u B ⟨μ, v⟩,
    fun _ _ _ => ⟨_, fun _ _ => (le_rfl : ‖(1 : ℂ)‖ ≤ _)⟩⟩, fun _ _ => rfl, fun _ => ⟨one_dvd _, by simp⟩⟩⟩
theorem prod_mem_of_card_lem_12 {ι : Type} (s : Finset ι) {f : ι → MatrixLinearNs718 D μ₀ → ℂ} (h : ∀ i, CoreArithmeticNs3798 Γ a b (f i)) : CoreArithmeticNs3798 Γ a (s.card * b) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using core_arithmetic_eq_of_matrix_lem_34
  | cons i s n e => rw [Finset.card_cons, Finset.prod_cons, add_one_mul, add_comm]; exact (h i).mul e
theorem CoreArithmeticNs3798.matrix_linear_exists_lem_22 (h : CoreArithmeticNs3798 Γ a b f) : ∃ k ≤ b, ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (g : IsPolynomialRingsEqPred490 n ℚ → MatrixLinearNs718 D μ₀ → ℂ),
    (∀ χ ∈ s, CoreArithmeticNs2000 a b χ ∧ IsForm D μ₀ Γ k χ (g χ) ∧ ∀ χ' ∈ s, CoreArithmeticNs3388 D χ χ') ∧ ∀ B, f B = ∑ χ ∈ s, g χ B := by
  classical
  obtain ⟨k, u, χ, h⟩ := h
  obtain ⟨m, c, F, rfl⟩ := Submodule.mem_span_set'.1 h
  choose ψ x y z using fun j => (F j).2
  refine ⟨k, u, Finset.univ.image ψ, fun χ B => ∑ j with ψ j = χ, (c j • (F j).1) B, fun χ v => ⟨?_, sum_mem_lem_1086 _ fun j w => ?_, fun χ' v' t w => ?_⟩,
    fun B => (Finset.sum_apply _ _ _).trans (Finset.sum_fiberwise_of_maps_to (fun j w => Finset.mem_image_of_mem _ w) _).symm⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    exact z j
  · obtain ⟨-, rfl⟩ := Finset.mem_filter.1 w
    simpa using matrix_linear_eq_lem_11064 (x j) (x j) (c j) 0
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 v
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 v'
    exact (y j t w).trans (y j' t w).symm
theorem submodule_sum_le_lem_2 : MixedShimuraBounds.formsLe D μ₀ Γ δ ⊆ artinGaloisDef_710 D μ₀ Γ δ := fun _ ⟨k, u, s, g, x, y⟩ =>
  ⟨∑ χ ∈ s, g χ, ⟨k, u, s.eq_empty_or_nonempty.elim (fun e => ⟨0, by rw [e]; exact zero_mem _⟩) fun ⟨χ, v⟩ =>
    ⟨χ, sum_mem fun χ' w => Submodule.subset_span ⟨χ', (x χ' w).2.1, (x χ' w).2.2 χ v, matrix_linear_le_lem_2156 (x χ' w).1⟩⟩⟩,
      fun μ B v => (y μ B v).trans (by rw [Finset.sum_apply])⟩
theorem matrix_linear_subset_lem_96 (l : (δ + 1).factorial ≤ δ') : artinGaloisDef_710 D μ₀ Γ δ ⊆ MixedShimuraBounds.formsLe D μ₀ Γ δ' := fun _ ⟨_, h, y⟩ =>
  let ⟨k, u, s, g, x, e⟩ := h.matrix_linear_exists_lem_22
  ⟨k, u.trans (δ.le_succ.trans ((Nat.self_le_factorial _).trans l)), s, g, fun χ v => ⟨(x χ v).1.ht l, (x χ v).2⟩,
    fun μ B v => (y μ B v).trans (by rw [e])⟩
theorem matrix_linear_subset_lem_12 (l : δ ≤ δ') : artinGaloisDef_710 D μ₀ Γ δ ⊆ artinGaloisDef_710 D μ₀ Γ δ' := fun _ ⟨f, h, y⟩ => ⟨f, h.mono (Nat.factorial_dvd_factorial l) l, y⟩
theorem matrix_linear_subset_lem_64 : artinGaloisDef_710 D μ₀ Γ δ ⊆ forms D μ₀ Γ := fun _ h =>
  let ⟨k, _, s, g, x, y⟩ := matrix_linear_subset_lem_96 le_rfl h; ⟨k, s, g, fun χ v => (x χ v).2, y⟩
theorem matrix_linear_exists_lem_672 {F} (h : F ∈ forms D μ₀ Γ) : ∃ δ, F ∈ artinGaloisDef_710 D μ₀ Γ δ := by
  obtain ⟨k, s, g, x, y⟩ := h
  obtain ⟨m, z⟩ := (((s ×ˢ Finset.univ).image fun p : _ × Fin n => max (p.1 p.2).num.natAbs (p.1 p.2).den).finite_toSet).bddAbove
  exact ⟨max k m, submodule_sum_le_lem_2 ⟨k, le_max_left _ _, s, g, fun χ v => ⟨fun i => max_le_iff.1 ((z (Finset.mem_image_of_mem _
    (Finset.mk_mem_product v (Finset.mem_univ i)))).trans (le_max_right _ _)), x χ v⟩, y⟩⟩
theorem matrix_linear_le_lem_368 (h : IsPolynomialRingsExistsPred466 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ)) : CoreArithmeticNs3552 (MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ)) (K D μ₀ Γ) := by
  refine ⟨fun ⟨T, t, e⟩ => ⟨T, t.trans matrix_linear_subset_lem_64, e⟩, ?_, fun l ⟨T, t, e⟩ => ⟨T, t.trans (matrix_linear_subset_lem_12 l), e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ : ℕ => {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∀ F ∈ T ∩ artinGaloisDef_710 D μ₀ Γ δ, F μ = 0}) (range_nonempty _) (by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, inter_subset_left.trans t, rfl⟩)
  refine ⟨δ, _, inter_subset_right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := matrix_linear_exists_lem_672 (t b)
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, matrix_linear_subset_lem_12 (le_max_left _ _) b.2⟩⟩) a).2 f ⟨b, matrix_linear_subset_lem_12 (le_max_right _ _) z⟩

def matrix_linear_eq_lem_120 (γ : matrixLinearDef_768 n) : MatrixLinearNs718 D μ₀ → MatrixLinearNs718 D μ₀ := PolynomialRingsNs8.matrix_linear_eq_lem_120 (artinGaloisDef_1108 ℂ γ⁻¹)
theorem submodule_eq_lem_418 (γ β : matrixLinearDef_768 n) (B : MatrixLinearNs718 D μ₀) : matrix_linear_eq_lem_120 (γ * β) B = matrix_linear_eq_lem_120 γ (matrix_linear_eq_lem_120 β B) := by
  rw [matrix_linear_eq_lem_120, _root_.mul_inv_rev, matrix_eq_lem_940]; exact (PolynomialRingsNs8.submodule_eq_lem_418 _ _).symm
theorem matrix_linear_eq_lem_8908 (h : IsForm D μ₀ Γ k χ f) (u : γ ∈ Γ) (v : IsFrame D μ₀ μ B) : f (matrix_linear_eq_lem_120 γ B) = f B := h.inv _ (inv_mem u) μ B v
variable (c : CoreArithmeticNs2664 D μ₀)
def H : Subgroup (matrixLinearDef_768 n) where
  carrier := {γ | LinearRecurrenceNs94 D μ₀ γ}
  mul_mem' := fun {γ β} u v => show IsMatrixLinearEqPred634 D μ₀ _ by rw [matrix_eq_lem_940]; exact (c.grp _ _ u v).1
  one_mem' := show IsMatrixLinearEqPred634 D μ₀ _ by rw [matrix_eq_lem_1670]; exact ⟨by simp, by simp, by simp, by simp⟩
  inv_mem' := fun {γ} u => show IsMatrixLinearEqPred634 D μ₀ _ by rw [← inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1]; exact (c.grp _ _ u u).2
variable {c}
theorem matrix_linear_exists_lem (h : γ ∈ H c) (v : IsFrame D μ₀ μ B) : IsFrame D μ₀ (ac γ μ) (matrix_linear_eq_lem_120 γ B) := LinearRecurrenceNs94.matrix_linear_exists_lem (inv_mem h :) v
theorem matrix_det_eq_lem_308 (h : γ ∈ H c) (m : ∀ β ∈ Γ', γ * β * γ⁻¹ ∈ Γ) (a : IsForm D μ₀ Γ k χ f) : IsForm D μ₀ Γ' k χ (f ∘ matrix_linear_eq_lem_120 γ) :=
  ⟨a.holo.comp (fun B _ => (PolynomialRingsNs8.matrix_linear_eq_of_matrix_lem_658 _ B).analyticWithinAt) fun _ ⟨_, v⟩ => ⟨_, matrix_linear_exists_lem h v⟩,
    fun _ _ v g d => (congrArg (f · * _) (PolynomialRingsNs8.matrix_det_ne_zero_lem_82 _)).trans (a.wt _ _ (matrix_linear_exists_lem h v) g d),
    fun β u _ B v => (congrArg f (show matrix_linear_eq_lem_120 γ (matrix_linear_eq_lem_120 β⁻¹ B) = matrix_linear_eq_lem_120 (γ * β⁻¹ * γ⁻¹) (matrix_linear_eq_lem_120 γ B) by
      rw [← submodule_eq_lem_418, ← submodule_eq_lem_418, inv_mul_cancel_right])).trans (matrix_linear_eq_lem_8908 a (m _ (inv_mem u)) (matrix_linear_exists_lem h v)),
    fun s u _ B v => (congrArg f ((PolynomialRingsNs8.submodule_eq_lem_418 _ _).trans ((congrArg (PolynomialRingsNs8.matrix_linear_eq_lem_120 · B) (LinearRecurrenceNs94.nu_2 (inv_mem h :) u).symm).trans
      (PolynomialRingsNs8.submodule_eq_lem_418 _ _).symm))).trans (a.index s u _ _ (matrix_linear_exists_lem h v)),
    fun μ B v => (a.bdd μ B v).imp fun _ e b t => (congrArg (‖f ·‖) ((PolynomialRingsNs8.submodule_eq_lem_418 _ _).trans (congrArg (PolynomialRingsNs8.matrix_linear_eq_lem_120 · B) (by
      rw [← matrix_eq_lem_1366]; exact (Matrix.map_mul (f := ofRealHom)).symm)))).trans_le (e _ (c.grp _ _ t (inv_mem h :)).1)⟩
variable (c)
include c
theorem matrix_linear_ne_zero_lem_628 : K D μ₀ Γ δ V ↔ V ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ∧ ∀ y B, IsFrame D μ₀ y B → y ∉ V → ∃ f : MatrixLinearNs718 D μ₀ → ℂ, CoreArithmeticNs3798 Γ δ.factorial δ f ∧ f B ≠ 0 ∧
    ∀ x ∈ V, ∀ B', IsFrame D μ₀ x B' → f B' = 0 := by
  classical
  refine linear_recurrence_iff_lem_94.trans (and_congr_right fun _ => ⟨fun h y B v z => ?_, fun h y u z => ?_⟩)
  · obtain ⟨F, ⟨f, s, e⟩, p, q⟩ := h y v.1 z
    exact ⟨f, s, mt (e y B v).2 p, fun x u B' w => (e x B' w).1 (q x u)⟩
  obtain ⟨B, v⟩ := c.ex y u
  obtain ⟨f, s, p, q⟩ := h y B v z
  obtain ⟨k, -, t, g, x, e⟩ := s.matrix_linear_exists_lem_22
  refine ⟨fun μ => if ∀ B, IsFrame D μ₀ μ B → f B = 0 then 0 else 1, ⟨f, s, fun μ B u => ⟨fun e => by_contra fun z =>
    one_ne_zero ((if_neg fun y => z (y B u)).symm.trans e), fun z => if_pos fun B' u' => ?_⟩⟩,
    (if_neg fun y => p (y B v)).trans_ne one_ne_zero, fun x u => if_pos (q x u)⟩
  obtain ⟨w, d, rfl⟩ := c.two μ B' B u' u
  rw [e, ← Finset.sum_congr rfl fun χ v => (x χ v).2.1.wt μ B' u' w d, ← Finset.sum_mul]
  exact mul_eq_zero_of_left ((e _).symm.trans z) _
theorem core_arithmetic_eq_lem_90 (a : SchemesCurvesGaloisNs D μ₀ Γ) (h : MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) V) : IsAbsExistsPred10 ac Γ V ⊆ V :=
  fun _ ⟨_, u, x, v, e⟩ => (c.IsAbsExistsPred14 a h).le ⟨x, v, e ▸ sum_eq_lem_4 u x⟩
omit c in
theorem artin_galois_eq_lem_3910 (h : MixedShimuraBounds.WittSubspaceNs16 D μ₀ Γ i) : SchemesCurvesGaloisNs D μ₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (nm : ∀ γ ∈ H c, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N)
include nm
theorem matrix_linear_eq_lem_10880 (h : γ ∈ H c) (v : K D μ₀ N δ V) : K D μ₀ N δ (ac γ '' V) := by
  rw [matrix_linear_ne_zero_lem_628 c] at v ⊢
  refine ⟨forall_mem_image.2 fun x u => LinearRecurrenceNs94.convex_measure_mem_lem_12 h (v.1 u), fun y B w z => ?_⟩
  obtain ⟨f, s, p, q⟩ := v.2 _ _ (matrix_linear_exists_lem (inv_mem h) w) fun u => z ⟨_, u, matrix_linear_eq_lem_13912 γ⁻¹ y⟩
  exact ⟨_, s.map (LinearMap.funLeft ℂ ℂ (matrix_linear_eq_lem_120 γ⁻¹)) fun _ _ _ => matrix_det_eq_lem_308 (inv_mem h) (nm _ (inv_mem h)), p,
    forall_mem_image.2 fun x u B' w => q x u _ (matrix_linear_eq_lem_13912 γ x ▸ matrix_linear_exists_lem (inv_mem h) w)⟩
theorem matrix_linear_eq_lem_13208 (h : MixedShimuraBounds.WittSubspaceNs16 D μ₀ N i) (l : Γ ≤ H c) (v : K D μ₀ N δ V) : K D μ₀ Γ (i ^ 2 * δ) (IsAbsExistsPred10 ac Γ V) := by
  have core_arithmetic_iff_lem_206 := core_arithmetic_eq_lem_90 c (artin_galois_eq_lem_3910 h) (v.imp fun T t => ⟨t.1.trans matrix_linear_subset_lem_64, t.2⟩)
  obtain ⟨-, S, s1, s2⟩ := h
  obtain ⟨Q, _, o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := PureShimuraBounds.B.ArtinGaloisNs2082.abelian_heights_eq_lem_8 (Λ := Γ) fun γ u => s2 γ (l u)
  replace matrix_linear_le_lem_2040 := matrix_linear_le_lem_2040.trans s1
  refine (matrix_linear_ne_zero_lem_628 c).2 ⟨fun _ ⟨γ, u, x, w, e⟩ => e ▸ LinearRecurrenceNs94.convex_measure_mem_lem_12 (l u) (((matrix_linear_ne_zero_lem_628 c).1 v).1 w), fun y B w z => ?_⟩
  choose f f1 f2 linear_recurrence_eq_lem_228 using fun q => ((matrix_linear_ne_zero_lem_628 c).1 (matrix_linear_eq_lem_10880 c nm (l (inv_mem (polynomial_rings_le_lem_1078 q))) v)).2 y B w fun ⟨x, u, e⟩ =>
    z ⟨_, inv_mem (polynomial_rings_le_lem_1078 q), x, u, e.symm⟩
  have h1 := prod_mem_of_card_lem_12 Finset.univ f1
  have h2 : (∏ q, f q) B ≠ 0 := (Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun q _ => f2 q)
  have h3 : ∀ γ ∈ Γ, ∀ x ∈ V, ∀ B', IsFrame D μ₀ (ac γ x) B' → (∏ q, f q) B' = 0 := fun γ u x t B' w =>
    (core_arithmetic_le_lem_1400 γ u).1.elim fun q d => (Finset.prod_apply _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ q)
      (linear_recurrence_eq_lem_228 q _ ⟨_, core_arithmetic_iff_lem_206 ⟨_, d, x, t, rfl⟩, by rw [matrix_linear_eq_lem_6616, matrix_linear_eq_lem_13912]⟩ B' w))
  generalize ∏ q, f q = g at h1 h2 h3
  obtain ⟨q₀, d⟩ := (core_arithmetic_le_lem_1400 1 (one_mem _)).1
  rw [mul_one] at d
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ : ∃ j < Fintype.card Q, ∑ q, g (matrix_linear_eq_lem_120 (o q) B) ^ (j + 1) ≠ 0 := by_contra fun e => h2 (by
    obtain ⟨_, -, t, g', x, y⟩ := h1.matrix_linear_exists_lem_22
    rw [y, ← Finset.sum_congr rfl fun χ u => matrix_linear_eq_lem_8908 (x χ u).2.1 d w, ← y]
    exact PureShimuraBounds.B.ArtinGaloisNs2082.IsSumLePred (fun q => g (matrix_linear_eq_lem_120 (o q) B)) (fun j u => by_contra fun t => e ⟨j, u, t⟩) q₀)
  have e : ∀ F : MatrixLinearNs718 D μ₀ → ℂ, (∑ q, LinearMap.funLeft ℂ ℂ (matrix_linear_eq_lem_120 (o q))) F = fun B => ∑ q, F (matrix_linear_eq_lem_120 (o q) B) := fun F =>
    (LinearMap.sum_apply _ _ _).trans (funext fun B => Finset.sum_apply _ _ _)
  have a := (prod_mem_of_card_lem_12 (Finset.range (j + 1)) fun _ => h1).map (Γ' := Γ) (∑ q, LinearMap.funLeft ℂ ℂ (matrix_linear_eq_lem_120 (o q))) fun k χ F a => by
    have b := sum_mem_lem_1086 Finset.univ fun q _ => matrix_det_eq_lem_308 (l (polynomial_rings_le_lem_1078 q)) (nm _ (l (polynomial_rings_le_lem_1078 q))) a
    rw [e]
    refine ⟨b.holo, b.wt, fun β u x B' t => ?_, b.index, b.bdd⟩
    obtain ⟨π, p⟩ := (core_arithmetic_le_lem_1400 _ (inv_mem u)).2
    exact (π.sum_comp fun q => F (matrix_linear_eq_lem_120 (o q) (matrix_linear_eq_lem_120 β⁻¹ B'))).symm.trans (Finset.sum_congr rfl fun q _ => (congrArg F (by
      rw [← submodule_eq_lem_418, ← submodule_eq_lem_418, inv_mul_cancel_right])).trans (matrix_linear_eq_lem_8908 a (p q) (matrix_linear_exists_lem (l (polynomial_rings_le_lem_1078 q)) t)))
  rw [e, Finset.prod_const, Finset.card_range] at a
  have i0 := mvpolyPolyDef_950.trans_le matrix_linear_le_lem_2040
  refine ⟨_, a.mono (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left _ (pow_pos (Nat.zero_lt_of_lt i0) 2)))
    ((Nat.mul_le_mul i0 (Nat.mul_le_mul_right δ matrix_linear_le_lem_2040)).trans_eq (by ring)), core_arithmetic_eq_lem_9840, ?_⟩
  rintro _ ⟨γ, u, x, t, rfl⟩ B' w
  exact Finset.sum_eq_zero fun q _ => (congrArg (· ^ (j + 1)) (h3 _ (mul_mem (polynomial_rings_le_lem_1078 q) u) x t _ (matrix_linear_eq_lem_6616 _ γ x ▸ matrix_linear_exists_lem (l (polynomial_rings_le_lem_1078 q)) w))).trans
    (zero_pow j.succ_ne_zero)
omit c nm in
@[reducible] def matrix_eq_lem_2602 (n : ℕ) : MulAction (matrixLinearDef_768 n) (IsPolynomialRingsEqPred490 n ℂ) where
  smul := ac
  one_smul := core_arithmetic_eq_lem_3796
  mul_smul := matrix_linear_eq_lem_6616
attribute [local instance] matrix_eq_lem_2602
theorem core_arithmetic_eq_lem_856 (aut : IsArtinGaloisExistsPred448) (sp : IsComplexAnalyticEqPred336) (supp_coeff_eq_lem_16 : IsMatrixLinearEqPred2036) (p : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (h : MixedShimuraBounds.WittSubspaceNs16 D μ₀ N i) (h' : MixedShimuraBounds.WittSubspaceNs16 D μ₀ Γ R) (l : N ≤ Γ) :
    ∃ T : Finset (matrixLinearDef_768 n), T.card ≤ i ∧ MatrixLinearNs972 Γ T (i ^ 2) (MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ N)) (MatrixLinearNs2372.F.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ))
      (WittSubspaceNs904 D μ₀ N) (WittSubspaceNs904 D μ₀ Γ) (K D μ₀ N) (K D μ₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have d := supp_coeff_eq_lem_16 _ D μ₀ p N (artin_galois_eq_lem_3910 h)
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_linear_le_lem_368 d, matrix_linear_le_lem_368 (supp_coeff_eq_lem_16 _ D μ₀ p Γ (artin_galois_eq_lem_3910 h')),
    (matrix_linear_le_lem_368 d).IsNormNormLePred ((matrix_linear_ne_zero_lem_628 c (δ := 0)).2 ⟨empty_subset _, fun _ _ _ _ => ⟨1, core_arithmetic_eq_of_matrix_lem_34, one_ne_zero, nofun⟩⟩), fun Y Z y z =>
      linear_recurrence_iff_lem_94.2 ⟨union_subset (linear_recurrence_iff_lem_94.1 y).1 (linear_recurrence_iff_lem_94.1 z).1, fun x u n =>
        let ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, matrix_linear_eq_lem_12938⟩ := (linear_recurrence_iff_lem_94.1 z).2 x u fun v => n (.inr v)
        ⟨_, matrix_linear_mem_lem_708 mvpoly_poly_eq_lem_1986 c1, mul_ne_zero polynomial_rings_eq_lem_4406 c2, fun σ v => mul_eq_zero.2 (v.imp (polynomial_rings_eq_lem_3516 σ) (matrix_linear_eq_lem_12938 σ))⟩⟩, d, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun F m => (z m).imp fun f y => ⟨y.1.map .id fun _ _ _ a =>
      ⟨a.holo, a.wt, fun γ g => a.inv γ (l g), a.index, a.bdd⟩, y.2⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => linear_recurrence_iff_lem_94.2 ⟨(sInter_subset_of_mem v).trans (linear_recurrence_iff_lem_94.1 (k V v)).1, fun x u z => ?_⟩,
    fun k => ⟨fun γ g => matrix_linear_eq_lem_10880 c nm (h'.1 γ g) k, matrix_linear_eq_lem_13208 c nm h h'.1 k⟩, core_arithmetic_eq_lem_90 c (artin_galois_eq_lem_3910 h'), fun Y => ?_, fun z => ⟨(sp _ D μ₀ p N _ (artin_galois_eq_lem_3910 h) z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => PureShimuraBounds.B.MatrixLinearNs1568.matrix_iff_lem (core_arithmetic_eq_lem_90 c (artin_galois_eq_lem_3910 h) y) u⟩
  · obtain ⟨W, w, y⟩ : ∃ W ∈ 𝒱, x ∉ W := by simpa using z
    exact ((linear_recurrence_iff_lem_94.1 (k W w)).2 x u y).imp fun F a => ⟨a.1, a.2.1, fun σ s => a.2.2 σ (s W w)⟩
  · simp only [matrix_linear_iff_lem_374 aut p]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (core_arithmetic_eq_lem_5028 l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t,
      e'.trans ((congrArg _ e).trans (core_arithmetic_eq_lem_5028 l))⟩⟩
  · intro γ g
    replace g : γ ∈ H c := h'.1 γ g
    obtain ⟨U, u, t, rfl⟩ := (matrix_linear_iff_lem_374 aut p).1 z
    obtain ⟨U', u', e⟩ := matrix_linear_exists_lem_714 g u
    refine (matrix_linear_iff_lem_374 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨β, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ g β v, _, ⟨x, m, rfl⟩, show ac γ _ = _ by rw [matrix_linear_eq_lem_6616, matrix_linear_eq_lem_13912, matrix_linear_eq_lem_6616]⟩
    · rintro _ ⟨β, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (inv_mem g) β v, x, m, rfl⟩, show ac γ _ = _ by simp only [← matrix_linear_eq_lem_6616]; simp [mul_assoc]⟩
end MixedShimura.MatrixLinearNs1112
namespace MixedShimuraBounds
open PureShimura MixedShimura MixedShimura.MatrixLinearNs1112 CoreArithmeticNs1418

theorem matrix_linear_eq_lem_660 (aut : IsArtinGaloisExistsPred448) (sp : IsComplexAnalyticEqPred336) (supp_coeff_eq_lem_16 : IsMatrixLinearEqPred2036) : IsMatrixLinearLtPred70 := fun n D μ₀ p Λ Γ R C matrix_linear_mem_of_mvpoly_poly_lem_134 _ a b mvpolyPolyDef_182 h => by
  have c : PolynomialRingsNs8.CoreArithmeticNs2664 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => MatrixLinearNs2150.submodule_eq_lem_74 aut p, fun _ _ _ => MatrixLinearNs2150.det_ne_zero_lem_44 aut p⟩
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_eq_hyp_3670, h_eq_hyp_7284⟩ := a.2
  obtain ⟨N, U, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := PureShimuraBounds.B.MatrixLinearNs1568.matrix_linear_prop_of_matrix_lem (H := H c) t2 h_eq_hyp_7284
  have i : WittSubspaceNs16 D μ₀ N (R * R).factorial := ⟨fun γ g => b.1 γ (n1 g), U, polynomial_rings_le_lem_1608.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_eq_hyp_3670)), polynomial_rings_le_lem_1756⟩
  obtain ⟨P, -, u⟩ := core_arithmetic_eq_lem_856 c convexMeasureDef_106 aut sp supp_coeff_eq_lem_16 p i b n1
  obtain ⟨Q, witt_subspace_eq_lem_336, q⟩ := core_arithmetic_eq_lem_856 c convexMeasureDef_106 aut sp supp_coeff_eq_lem_16 p i a polynomial_rings_not_lem_24
  let := matrix_eq_lem_2602 n
  refine matrix_linear_prop_lem_1224 (fun x => (x + 1).factorial) id (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (matrix_linear_subset_lem_96 l), e⟩) (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans submodule_sum_le_lem_2, e⟩)
    (fun x => x.le_succ.trans (Nat.self_le_factorial _)) (u.up (pow_pos (Nat.factorial_pos _) 2) (q.ideal_prime_eq_zero_lem (matrix_linear_prop_lem_1224 (K := CutOutInWeight D μ₀ Λ) id
      (fun x => (x + 1).factorial) (fun _ _ _ l ⟨T, t, e⟩ => ⟨T, t.trans (submodule_sum_le_lem_2.trans (matrix_linear_subset_lem_12 l)), e⟩)
      (fun _ _ ⟨T, t, e⟩ => ⟨T, t.trans (matrix_linear_subset_lem_96 le_rfl), e⟩) (fun _ => le_rfl) h fun _ => le_rfl))) fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.coreArithmeticDef_56 (Nat.le_add_left _ _)).mul (Le.coreArithmeticDef_56 (Nat.le_add_left _ _))).core_arithmetic_eq_lem_178
  have s : ∀ {x a}, Le 99 (x + R) a → a ≤ PureShimuraBounds.A 1 (x + R) := fun l =>
    have : 65536 ≤ R := matrix_linear_mem_of_mvpoly_poly_lem_134
    (matrix_linear_prop_of_surj_lem_4 (ContainsSpecialLinear.mono matrix_linear_mem_of_mvpoly_poly_lem_134 (Nat.le_add_left _ _)) l).trans (core_arithmetic_le_lem_6708 (by omega) (by omega))
  exact s (((f.pow Le.abelian_heights_le_lem_14).mul ((Le.pow Le.abelian_heights_le_lem_14 (Le.core_arithmetic_le_lem_78 witt_subspace_eq_lem_336 f)).mul ((Le.core_arithmetic_le_lem_78 witt_subspace_eq_lem_336 f).mul (Le.coreArithmeticDef_56 ((mvpolyPolyDef_182
    (s (((f.pow Le.abelian_heights_le_lem_14).mul (Le.coreArithmeticDef_56 (Nat.le_add_right _ _))).add Le.abelian_heights_le_lem_14).core_arithmetic_eq_lem_178)).trans (Nat.le_add_right _ _)))))).add Le.abelian_heights_le_lem_14).core_arithmetic_eq_lem_178
theorem IsArtinGaloisLtPred2 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (emb : IsComplexAnalyticExistsPred32) (grp : IsMatrixLinearExistsPred648) (polynomial_rings_eq_lem_776 : IsWittSubspaceEqPred1246) (aut : IsArtinGaloisExistsPred448) (mvpolyPolyIdealDef_138 : IsComplexAnalyticIffPred12) (sp : IsComplexAnalyticEqPred336) : IsMatrixLinearLtPred70 :=
  matrix_linear_eq_lem_660 aut sp (matrix_linear_eq_lem_12066 a.b.val_fld_5882 x.base emb grp polynomial_rings_eq_lem_776 aut mvpolyPolyIdealDef_138)
end MixedShimuraBounds
