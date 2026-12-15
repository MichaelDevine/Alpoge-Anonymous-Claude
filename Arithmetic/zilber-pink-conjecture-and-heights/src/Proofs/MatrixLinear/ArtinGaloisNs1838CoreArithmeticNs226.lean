import Proofs.MatrixLinear.ArtinGaloisNs1838Abs12
import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.TensorLiouville.MatrixLinearNs2372MatrixLinearLe
import Proofs.CombinatoricsGraph.MatrixLinearNs2372CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart7
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology Kronecker
open CoreArithmeticNs1418 (E ContainsSpecialLinear Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def CoreArithmeticNs226 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem CoreArithmeticNs226.mono (x : CoreArithmeticNs226 i R f) (y : i ≤ j := by decide) : CoreArithmeticNs226 j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem CoreArithmeticNs226.const (R c : ℕ) (x : Le 2 R c := by first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)) :
    CoreArithmeticNs226 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem CoreArithmeticNs226.polynomial_rings_eq_lem_6 (R : ℕ) : CoreArithmeticNs226 0 R fun N => N := ⟨1, Le.abelian_heights_le_lem_14, fun N => by simp⟩
theorem CoreArithmeticNs226.mul : CoreArithmeticNs226 i R f → CoreArithmeticNs226 j R h → CoreArithmeticNs226 (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem CoreArithmeticNs226.add : CoreArithmeticNs226 i R f → CoreArithmeticNs226 j R h → CoreArithmeticNs226 (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.abelian_heights_le_lem_14, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem CoreArithmeticNs226.pow' {k : ℕ} : CoreArithmeticNs226 i R f → Le j R k → CoreArithmeticNs226 (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem CoreArithmeticNs226.pow (k : ℕ) (x : CoreArithmeticNs226 i R f) (y : k ≤ 65536 := by decide) : CoreArithmeticNs226 (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.core_arithmetic_eq_lem_126 y)
theorem CoreArithmeticNs226.comp : CoreArithmeticNs226 i R f → CoreArithmeticNs226 j R h → CoreArithmeticNs226 (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (CoreArithmeticNs226.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem CoreArithmeticNs226.val {N : ℕ} (x : CoreArithmeticNs226 i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.abelian_heights_le_lem_14).pow (a.mono (Nat.le_succ i))).core_arithmetic_le_lem_78 (b N)
end
theorem matrix_linear_eq_of_card_lem_14 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : CoreArithmeticNs226 6 R (IsMvpolyPolyCardExistsPred10 κ) :=
  ((CoreArithmeticNs226.const R _ (Le.core_arithmetic_eq_lem_178 (j := 0) (Le.coreArithmeticDef_56 h))).mul
    (((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).add (CoreArithmeticNs226.const R 1)).pow' (Le.coreArithmeticDef_56 (j := 0) h))).mono
theorem card_eq_lem_484 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : CoreArithmeticNs226 7 R (coreArithmeticDef_352 κ) :=
  ((matrix_linear_eq_of_card_lem_14 R κ).comp ((CoreArithmeticNs226.const R (Fintype.card κ)).mul ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)))).mono
def MatrixLinearNs1998 (g r R : ℕ) : Prop := Fintype.card (artinGaloisDef_1040 g) ≤ R ∧ Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ≤ R ∧ Fintype.card (artinGaloisDef_1040 g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (artinGaloisDef_1040 (g + r)) ≤ R ∧ Fintype.card (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) ≤ R
theorem submodule_matrix_card_lt_lem {R₀ R : ℕ} (hB : ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : MatrixLinearNs1998 g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.coreArithmeticDef_56 hg | exact Le.coreArithmeticDef_56 hr | apply Le.mul | apply Le.add

theorem submodule_matrix_prop_lem {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    MatrixLinearNs1724 (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, submodule_matrix_le_lem_12 i j⟩)
theorem matrix_linear_prop_lem_1576 (m1 : IsMatrixLinearIffPred110) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : MatrixLinearNs1724 q 1) (hs : MatrixLinearNs1724 s 1) :
    MatrixLinearNs1724 (MatrixLinearNs258 (g := g) (r := r) m1 p q s) (1 + Fintype.card (artinGaloisDef_1040 g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, MatrixLinearNs1146 1 a → MatrixLinearNs1146 1 v → MatrixLinearNs1146 1 S → MatrixLinearNs1146 (1 + Fintype.card (artinGaloisDef_1040 g) * (1 * 1)) (matrixLinearDef_1478 ℚ m1 ((0 : ℚ), a, v, S) : AbelianHeightsNs14 (g + r) ℚ) :=
    fun a v S x y z => by have := card_prop_lem_56 (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (AbelianHeightsNs14 (g + r) ℚ) := {A ∈ MatrixLinearNs258 m1 p q s | MatrixLinearNs1146 (1 + Fintype.card (artinGaloisDef_1040 g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (matrixLinearDef_1478 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ matrix_eq_lem_1320 matrix_eq_lem_1320⟩) a h2))
    (push (s := Z) hs (matrixLinearDef_1478 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 matrix_eq_lem_1320 ⟨B, b, rfl⟩ matrix_eq_lem_1320⟩) v h3))
    (push (s := Z) submodule_matrix_prop_lem (matrixLinearDef_1478 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ matrix_eq_lem_1320 matrix_eq_lem_1320 ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := card_prop_lem_56 (g := g) (r := r) (k := 1) le_rfl matrix_eq_lem_1320 matrix_eq_lem_1320 matrix_eq_lem_1320
    rwa [Nat.cast_one] at this
theorem abs_eq_lem_230 (c : ℚ) (a v S) (j : Fin r) : linearRecurrenceDef c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) 1 from rfl, linearRecurrenceDef, core_arithmetic_eq_lem_17920, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem matrix_linear_exists_lem_270 (m1 : IsMatrixLinearIffPred110) (R : ℕ) (hd : MatrixLinearNs1998 g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : MatrixLinearNs1724 q 1) (hs : MatrixLinearNs1724 s 1) :
    ∃ f, CoreArithmeticNs226 14 R f ∧ ∀ U N, ComplexAnalyticNs60 U N → MatrixLinearNs1724 (U ⊓ MatrixLinearNs258 (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, matrix_eq_zero_lem_198⟩ := hd
  exact ⟨_, ((card_eq_lem_484 R _ matrix_eq_zero_lem_198).comp ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).add ((card_eq_lem_484 R _ matrix_eq_zero_lem_198).comp ((CoreArithmeticNs226.const R 1).add
    ((CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))).mul (CoreArithmeticNs226.const R (1 * 1))))))).mono,
    fun _ _ hU => matrix_linear_eq_lem_2854 (hU.convex_measure_prop_lem_8 (matrix_linear_eq_lem_7846 (matrix_linear_prop_lem_1576 m1 hp hq hs)))⟩
theorem matrix_linear_exists_of_submodule_lem_42 (m1 : IsMatrixLinearIffPred110) (R : ℕ) (hd : MatrixLinearNs1998 g r R) {𝔭 : Submodule ℚ (AbelianHeightsNs14 (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ IsTensorLiouvilleExistsPred10 A) :
    ∃ f, CoreArithmeticNs226 17 R f ∧ ∀ U N, ComplexAnalyticNs60 U N → MatrixLinearNs1724 (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := matrix_linear_exists_lem_270 m1 R hd (.inr rfl) submodule_matrix_prop_lem submodule_matrix_prop_lem
  have combinatorics_graph_eq_lem_3330 := hd.2.2.2.2.1
  let Φ : AbelianHeightsNs14 (g + r) ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : ComplexAnalyticNs60 (LinearMap.ker Φ) (Fintype.card (artinGaloisDef_1040 (g + r)) * (1 * 1) + Fintype.card (artinGaloisDef_1040 (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact matrix_abs_le_lem_22.2 fun a b => matrix_abs_le_lem_22.1 (((submodule_matrix_le_lem_12 a b).mvpoly_poly_eq_lem_4.mul matrix_abs_lt_lem_74).add (matrix_abs_lt_lem_74.mul (submodule_matrix_le_lem_12 a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 (g + r)))).mul (CoreArithmeticNs226.const R (1 * 1))
  refine ⟨_, (pf.comp ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ MatrixLinearNs258 m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 x
      exact (matrix_linear_iff_lem_1014 m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (matrix_linear_iff_lem_1014 m1).1 x.2
      exact ⟨-c, abs_eq_lem_230 c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.convex_measure_prop_lem_8 e)

theorem submodule_matrix_exists_of_card_lem (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, CoreArithmeticNs226 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    MatrixLinearNs1724 𝔪.toSubmodule N → ComplexAnalyticNs60 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, CoreArithmeticNs226.mono ((CoreArithmeticNs226.const R (Fintype.card (n × n))).mul ((card_eq_lem_484 R (n × n)).mul
    (((CoreArithmeticNs226.const R (Fintype.card n)).mul ((CoreArithmeticNs226.const R 1).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R))).add
      ((CoreArithmeticNs226.const R (Fintype.card n)).mul ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).mul (CoreArithmeticNs226.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := matrix_linear_eq_lem_7846 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, MatrixLinearNs1146 N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact matrix_abs_le_lem_22.2 fun i j => (h1 l hl).val (((submodule_matrix_le_lem_12 i j).mul hy).core_arithmetic_prop_lem_12 (hy.mul (submodule_matrix_le_lem_12 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem core_arithmetic_eq_lem_6244 (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : ContainsSpecialLinear R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : CoreArithmeticNs1418.E 5 R₀ ≤ R) :
    ∃ f, CoreArithmeticNs226 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), ConvexMeasureNs1494 c Q χ → ConvexMeasureNs1494 c Q' χ' →
      (∀ x ∈ 𝒢, abs_mem_lem_412 ℚ x ∈ U) → U ≤ Submodule.span ℚ (abs_mem_lem_412 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ submoduleMatrixSubmoduleDef ℝ U, Q * submoduleMatrixMatrixDef_2 x * Q' = abs_mem_lem_412 ℝ E * z * abs_mem_lem_412 ℝ E') → MatrixLinearNs1724 U (f X) := by
  obtain ⟨C, d2, hC⟩ := matrix_linear_eq_lem_5724 (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have core_arithmetic_le_lem_3474 : Fintype.card (m × n) ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, CoreArithmeticNs226.mono ((CoreArithmeticNs226.const R ⌈C⌉₊).mul ((((matrix_linear_eq_of_card_lem_14 R (m × n)).pow 2).mul (CoreArithmeticNs226.const R (Fintype.card (m × n)))).add (CoreArithmeticNs226.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 => ?_⟩
  have hw := ((witt_subspace_eq_lem_2272 m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixDef_446 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := artin_galois_eq_lem_10278 _ (g1 x.1 x.2)
      refine ⟨matrixDef_446 ℝ z, matrix_linear_le_of_submodule_matrix_lem_4 ℝ g2 ((Submodule.span ℝ _).comap (matrixDef_446 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [matrix_abs_iff_lem_10]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [submoduleMatrixMatrixDef_2, matrix_abs_iff_lem_10] at e
        rw [← w'.1.eq, show matrixMatrixDef_80 (E ⊗ₖ E'ᵀ) = abs_mem_lem_412 ℝ E ⊗ₖ (abs_mem_lem_412 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          matrix_linear_eq_of_matrix_lem_168, ← e]
        exact matrix_linear_eq_of_matrix_lem_168 Q Q' (abs_mem_lem_412 ℝ x.1))
    fun x y => by rw [matrix_linear_eq_of_matrix_lem_168, matrix_eq_lem_986]; exact coreArithmeticDef_2204 _ x.2 _ y.2
  have h_dvd_hyp_98 := hC _ _ ((IsMvpolyPolyCardExistsPred10 (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, matrixMatrixDef_80, ← matrix_linear_eq_of_matrix_lem_492]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_eq_hyp_32 : (D : ℚ) • abs_mem_lem_412 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • abs_mem_lem_412 ℚ ((matrixDef_446 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_eq_hyp_32]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨matrix_linear_mem_of_submodule_matrix_lem_40 (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h_dvd_hyp_98 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem submodule_exists_lem_38 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_4138 : IsMatrixLinearIffPred74)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, CoreArithmeticNs226 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : IsMultiplicativeSpectrumPoint g) b s N, s.IsSymm →
      CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b s) 𝔨 𝔪 → MatrixLinearNs1724 𝔪.toSubmodule N → ArtinGaloisNs1668 𝔨 T → CombinatoricsGraphNs10 c (tau_2 T) → IsConvexMeasureLtPred g r ∈ 𝔨.normalizer →
      MatrixLinearNs1724 (tensorLiouvilleDef_20 𝔨).toSubmodule (f N) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 𝔨) (f N) ∧ MatrixLinearNs1724 (core_arithmetic_eq_lem_192 𝔨) (f N) := by
  have hd : MatrixLinearNs1998 g r R := submodule_matrix_card_lt_lem hB hg hr₀ ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := id hd
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ : MatrixLinearNs1998 g r (E 2 R₀) := submodule_matrix_card_lt_lem hB hg hr₀ (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := combinatorics_graph_eq_lem_3918 g c hc R₀ hB hg hc'
  obtain ⟨c2, h_lt_hyp_1872, norm_le_lem_26, h1⟩ := tensor_liouville_eq_lem_382 (artinGaloisDef_1040 g) c1 hc1 _ (hB.E 2) u1 u4
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_lt_hyp_1872
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have h_eq_hyp_2792 : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [CoreArithmeticNs1418.core_arithmetic_le_lem_6560 u4, h_lt_hyp_1872]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have h_le_hyp_13770 : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_968 hB (CoreArithmeticNs1418.CoreArithmeticNs580.pow (CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (by positivity) h_eq_hyp_2792) Le.abelian_heights_le_lem_14)
  have h_step_hyp_22606 : E 5 (E 4 R₀) ≤ R := (CoreArithmeticNs1418.abs_le_lem_1444 5 4 R₀).trans_le hR
  obtain ⟨abelianHeightsDef_526, absDef_564, hr0⟩ := core_arithmetic_eq_lem_6244 s1 witt_subspace_eq_lem_2272 (artinGaloisDef_1040 g) (artinGaloisDef_1040 g) hc3 _ R (hB.E 4) (CoreArithmeticNs1418.up core_arithmetic_eq_lem_20322) h_le_hyp_13770 h_step_hyp_22606
  obtain ⟨r1, tensorLiouvilleDef_136, hr1⟩ := core_arithmetic_eq_lem_6244 s1 witt_subspace_eq_lem_2272 (artinGaloisDef_1040 g) (Fin r) hc3 _ R (hB.E 4) (CoreArithmeticNs1418.up wittMvpolyPolyDef_84) h_le_hyp_13770 h_step_hyp_22606
  obtain ⟨linear_recurrence_eq_lem_96, mvpoly_poly_tot_deg_exists_lem_6, core_arithmetic_eq_zero_lem_46⟩ := matrix_linear_exists_lem_270 m1 R hd (.inl rfl) submodule_matrix_prop_lem submodule_matrix_prop_lem
  obtain ⟨f1, polynomial_rings_eq_lem_2220, hf1⟩ := matrix_linear_exists_lem_270 m1 R hd (q := ⊥) (.inl rfl) bot_le submodule_matrix_prop_lem
  obtain ⟨f2, pf2, hf2⟩ := matrix_linear_exists_lem_270 m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have linear_recurrence_eq_lem_476 := mvpoly_poly_tot_deg_exists_lem_6.comp (card_eq_lem_484 R (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))
  have linear_recurrence_eq_lem_486 := polynomial_rings_eq_lem_2220.comp (card_eq_lem_484 R (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))
  have n0 := CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))
  refine ⟨_, CoreArithmeticNs226.mono (((absDef_564.comp ((CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g))).mul
      ((n0.mul ((n0.mul ((CoreArithmeticNs226.const R 1).mul linear_recurrence_eq_lem_476)).mul (CoreArithmeticNs226.const R 1))).mul linear_recurrence_eq_lem_476))).add
    (tensorLiouvilleDef_136.comp ((CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g × Fin r))).mul ((n0.mul ((CoreArithmeticNs226.const R 1).mul linear_recurrence_eq_lem_486)).mul linear_recurrence_eq_lem_486)))).add
    (pf2.comp (card_eq_lem_484 R (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r))))), fun 𝔨 𝔪 T γ b s N hs val_lt_lem_128 hm hN hr hw => ?_⟩
  have hγ := ((sqrtNormIntegralDef g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := val_fld_4138 g r T hN.1
  obtain ⟨t1, -, -, matrix_linear_lt_lem_352⟩ := a3 𝔨 hp hw
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := (a2 _ _ _ t1).2.1 (matrix_linear_lt_lem_352 hN).1
  have polynomial_rings_lt_lem_158 := (h4 _ hr).1
  have abelianHeightsDef_260 := (witt_subspace_eq_lem_2272 _ Unit c1 _ _ hc1 polynomial_rings_lt_lem_158).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have complexAnalyticDef_38 := (witt_subspace_eq_lem_2272 _ Unit c2 _ _ norm_le_lem_26 (h1 _ _ polynomial_rings_lt_lem_158).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have complexAnalyticDef_128 := (witt_subspace_eq_lem_2272 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := matrix_linear_eq_lem_7846 hm
  have core_arithmetic_le_lem_4728 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have mvpolyPolyDef_950 := SymplecticGroup.mem_iff'.1 γ.2
  have core_arithmetic_eq_lem_9840 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : abs_mem_lem_412 ℚ γ⁻¹.1 = (combinatoricsGraphDef_32 γ.1)⁻¹ := (matrix_mem_lem_264 γ).symm
  refine ⟨matrix_linear_eq_of_matrix_lem_1150 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | abs_mem_lem_412 ℚ z ∈ tensorLiouvilleDef_20 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ linear_recurrence_eq_lem_96 (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) N)} _
      abelianHeightsDef_260 complexAnalyticDef_38 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    matrix_linear_eq_of_matrix_lem_1150 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | abs_mem_lem_412 ℚ z ∈ submoduleAbsDef_2 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) N)} _
      abelianHeightsDef_260 complexAnalyticDef_128 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), matrix_linear_eq_of_matrix_lem_1150 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (val_lt_lem_128 _).1 ((matrix_linear_iff_lem_96 m1 hp).1 hx)
    rw [core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (core_arithmetic_eq_zero_lem_46 _ _ e) (mulRightLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)⁻¹ ∘ₗ absAbsDef_14 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (combinatoricsGraphDef_32 γ.1)⁻¹ * absAbsDef_14 ℚ _ * combinatoricsGraphDef_32 γ.1
      rw [matrix_eq_lem_1850, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
      have e2 : abs_mem_lem_412 ℚ (γ⁻¹.1 * absAbsDef_14 ℤ B * γ.1) = (combinatoricsGraphDef_32 γ.1)⁻¹ * absAbsDef_14 ℚ (abs_mem_lem_412 ℚ B) * combinatoricsGraphDef_32 γ.1 := by
        rw [matrix_linear_eq_of_matrix_lem_492, matrix_linear_eq_of_matrix_lem_492, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, matrix_eq_lem_1850]
        exact (matrix_linear_iff_lem_96 m1 hp).2 (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, core_arithmetic_le_lem_4728, Matrix.mul_one, ← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) mvpolyPolyDef_950 core_arithmetic_eq_lem_9840]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact card_abs_le_of_matrix_lem_8 (card_abs_le_of_matrix_lem_20 (card_abs_le_of_matrix_lem_20 abs_le_lem_1772 hx.2) abs_le_lem_1772) hy.2
  · refine ⟨_, (core_arithmetic_le_lem_6338 g _ _ n1).1 _ (submodule_matrix_mem_lem_38 hx), ?_⟩
    have e1 : (matrixMatrixDef_250 (tau_2 T))⁻¹ = -(artinGaloisDef_132 (tau_2 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [matrixMatrixDef_250, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_132 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, matrixMatrixDef_250, abs_lt_lem_434]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (val_lt_lem_128 _).1 ((submodule_abs_iff_lem_8 m1).1 hx)
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)⁻¹ ∘ₗ coreArithmeticDef_2466 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, matrix_eq_lem_2666, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
      have e2 : abs_mem_lem_412 ℚ (γ⁻¹.1 * coreArithmeticDef_2466 ℤ B) = (combinatoricsGraphDef_32 γ.1)⁻¹ * coreArithmeticDef_2466 ℚ (abs_mem_lem_412 ℚ B) := by rw [matrix_linear_eq_of_matrix_lem_492, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, matrix_eq_lem_2666, ← (polynomial_rings_eq_lem_4406 rfl rfl).1]
        exact (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).2.1
      · rw [← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mvpolyPolyDef_950]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact card_abs_le_of_matrix_lem_8 (card_abs_le_of_matrix_lem_20 abs_le_lem_1772 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (polynomial_rings_not_lem_24 x hx).1, ?_⟩
    rw [matrixMatrixDef_250, abs_lt_lem_434, abs_mem_lem_412, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (val_lt_lem_128 _).1 ((submodule_abs_iff_lem_4 m1).1 hx)
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, matrix_linear_eq_zero_lem_1008, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (matrix_eq_lem_1266 0 0 0 x).symm (push (hf2 _ _ e) (artinGaloisDef_1286 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
    obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, artinGaloisDef_1286 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, matrix_eq_lem_1266, ← (polynomial_rings_eq_lem_4406 rfl rfl).2 rfl]
    exact (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).2.2
theorem submodule_exists_lem_14 (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (g r : ℕ)
    (R : ℕ) (hd : MatrixLinearNs1998 g r R) : ∃ f, CoreArithmeticNs226 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : IsMultiplicativeSpectrumPoint (g + r)) N, MatrixLinearNs1276 γ → CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔪 → MatrixLinearNs1724 𝔪.toSubmodule N → ConvexMeasureNs1540 𝔥 T →
      ∃ (z : ℤ) (v : MatrixLinearNs2262 g r ℤ) (S : MatrixLinearNs1734 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ linearRecurrenceDef (z : ℚ) 0 (abs_mem_lem_412 ℚ v) (abs_mem_lem_412 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := id hd
  obtain ⟨f, pf, hf⟩ := matrix_linear_exists_lem_270 m1 R hd (q := ⊥) (.inr rfl) bot_le submodule_matrix_prop_lem
  refine ⟨_, CoreArithmeticNs226.mono ((pf.comp (card_eq_lem_484 R (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))).add (CoreArithmeticNs226.const R 1)), fun 𝔥 𝔪 T γ N hγ val_lt_lem_128 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(core_arithmetic_eq_lem_3184 _ 0 _ 0 (abs_mem_lem_412 ℚ 0) 0 (abs_mem_lem_412 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (matrixDef_370 ℚ).map_zero, (matrixDef_370 ℚ).map_zero⟩, matrix_linear_eq_zero_lem_534 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := matrix_linear_exists_lem_426 log_sum_prod_exists_lem hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := val_fld_4138 g r T hA.1
  have witt_subspace_eq_lem_336 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := det_exists_lem_54 (det_iff_lem_4 witt_subspace_eq_lem_336) 𝔥
  obtain ⟨v, S, h3, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem (one_mem _) v₀ h1 hA.2.1 c1 (((val_fld_5106 g r).2.2 _ ((val_fld_1812 g r T hA.1).2.2.2 _ witt_subspace_eq_lem_336).1).2.1 𝔨
    ((((val_fld_2816 g r _ witt_subspace_eq_lem_336).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, val_lt_lem_128, e, matrix_linear_eq_lem_2780 log_sum_prod_exists_lem h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (matrix_linear_eq_lem_7846 hm)) (entryLinearMap ℚ ℚ (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, hr⟩))) (matrix_linear_eq_lem_9940 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v, S, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem h0 b hs hA.2.1 (e ▸ val_lt_lem_128) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
      rw [← e, e1, matrix_mem_lem_264, combinatoricsGraphDef_32, combinatoricsGraphDef_32, ← matrix_linear_eq_of_matrix_lem_492, ← matrix_linear_eq_of_matrix_lem_492] at polynomial_rings_eq_lem_4406
      have t1 := (matrix_linear_eq_lem_938 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, coreArithmeticDef_2466 ℤ (γ⁻¹.1 * B * γ.1), artinGaloisDef_1286 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (matrix_eq_lem_2666 t 0 v S).symm.trans (congrArg (coreArithmeticDef_2466 ℚ) polynomial_rings_eq_lem_4406), (matrix_eq_lem_1266 t 0 v S).symm.trans (congrArg (artinGaloisDef_1286 ℚ) polynomial_rings_eq_lem_4406)] at mvpoly_poly_eq_lem_1986
      exact mvpoly_poly_eq_lem_1986) _ ⟨h3, (matrix_linear_iff_lem_1014 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((matrix_linear_eq_lem_938 _ _ _ _ _).symm.trans h4)
def IsSubmoduleAbsExistsPred36 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → ArtinGaloisNs1668 𝔩 T → MatrixLinearNs466 𝔩 N →
  ∃ (q : ℕ) (v₀ : MatrixLinearNs2262 g r ℤ) (s₀ : MatrixLinearNs1734 r ℤ) (h_step_hyp_27536 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_step_hyp_27536 𝔩 ∧ IsConvexMeasureLtPred g r ∈ h_step_hyp_27536.normalizer ∧
    (ConvexMeasureNs1540 𝔩 T → IsConvexMeasureLtPred g r ∈ h_step_hyp_27536) ∧ MatrixLinearNs1724 (tensorLiouvilleDef_20 h_step_hyp_27536).toSubmodule ((N + 2) ^ e) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 h_step_hyp_27536) ((N + 2) ^ e) ∧
    MatrixLinearNs1724 (core_arithmetic_eq_lem_192 h_step_hyp_27536) ((N + 2) ^ e)
theorem matrix_linear_exists_lem_1030 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ContainsSpecialLinear R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ IsSubmoduleAbsExistsPred36 g r c e := by
  have hd : MatrixLinearNs1998 g r R := submodule_matrix_card_lt_lem hB hg hr₀ ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := id hd
  obtain ⟨sum_le_lem_864, pp, hp⟩ := submodule_exists_lem_38 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 s1 witt_subspace_eq_lem_2272 m1 log_sum_prod_exists_lem val_fld_4138 g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, polynomial_rings_eq_lem_2220, hf1⟩ := submodule_exists_lem_14 m1 log_sum_prod_exists_lem val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (val_fld_5106 g r).2.1
  obtain ⟨fn, suppCoeffSumDef_2, hn⟩ := submodule_matrix_exists_of_card_lem (artinGaloisDef_1040 (g + r)) R combinatorics_graph_eq_lem_3330 matrix_eq_zero_lem_198
  obtain ⟨artin_galois_mem_lem_526, pi, hi⟩ := matrix_linear_exists_of_submodule_lem_42 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).add (pi.comp suppCoeffSumDef_2)
  have PolynomialRingsNs244 := (CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g × Fin r))).mul ((card_eq_lem_484 R (artinGaloisDef_1040 g × Fin r)).comp (pp.comp P0))
  have BinaryPolynomial := (CoreArithmeticNs226.const R (Fintype.card (Fin r × Fin r))).mul ((card_eq_lem_484 R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))
  obtain ⟨e, matrix_linear_eq_zero_lem_1192, he⟩ := (((CoreArithmeticNs226.const R 2).mul ((polynomial_rings_eq_lem_2220.comp P0).pow 2)).mul ((((CoreArithmeticNs226.const R 1).add PolynomialRingsNs244).add BinaryPolynomial).add
    (n0.mul (n0.mul (((CoreArithmeticNs226.const R 1).add PolynomialRingsNs244).mul PolynomialRingsNs244))))).add pp
  refine ⟨e, matrix_linear_eq_zero_lem_1192.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, val_lt_lem_128, hm⟩ := submodule_exists_lem_4 sqrtNormIntegralDef hS
  have val_fld_110 := ((log_sum_prod_exists_lem g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := matrix_linear_exists_lem_426 log_sum_prod_exists_lem hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 b s) 𝔨 𝔥 → CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔫 → MatrixLinearNs1724 𝔫.toSubmodule M →
      ArtinGaloisNs1668 𝔥 T → IsConvexMeasureLtPred g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((matrix_card_abs_le_lem_8 b₀ (combinatoricsGraphDef_32 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := polynomial_rings_prop_lem_216 c1 c2
      rwa [eγ, (((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((matrix_linear_prop_lem_668 log_sum_prod_exists_lem val_fld_2816 hs c1 hT.1).1 h2)
      ((matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ : ∃ 𝔥 𝔫, CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔥 𝔫 ∧ MatrixLinearNs1724 𝔫.toSubmodule (N + artin_galois_mem_lem_526 (fn N)) ∧ ConvexMeasureNs1540 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (ConvexMeasureNs1540 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : ConvexMeasureNs1540 𝔩 T
    · exact ⟨𝔩, 𝔪, val_lt_lem_128, matrix_linear_eq_of_matrix_lem_1150 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128, -⟩ := (val_fld_5106 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (matrix_linear_prop_lem_706 (det_iff_lem_4 val_fld_110) val_lt_lem_128 A) ?_,
      matrix_linear_eq_of_matrix_lem_1150 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((polynomial_rings_le_lem_1128 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, matrix_linear_eq_lem_12938⟩ := det_exists_lem_54 (det_iff_lem_4 val_fld_110) 𝔭
    obtain ⟨h_step_hyp_25170, combinatoricsGraphDef_634⟩ := matrix_linear_exists_lem_996 (det_iff_lem_4 val_fld_110) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((val_fld_2816 g r _ val_fld_110).2.2.2 _ _ matrix_linear_eq_lem_12938).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((matrix_linear_eq_lem_12938 A).1 h)),
      fun h => (hp1 _).2 (((((val_fld_2816 g r _ (val_fld_2816 g r _ val_fld_110).1).2.2.2 _ _ (artin_galois_eq_lem_822 (det_iff_lem_4 val_fld_110) combinatoricsGraphDef_634)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((combinatoricsGraphDef_634 A).2 h))⟩
  obtain ⟨z, v, S, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have matrix_linear_mem_lem_616 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • abs_mem_lem_412 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, sum_eq_lem_1098⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • abs_mem_lem_412 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := sum_eq_lem_1098 ▸ ((matrix_linear_exists_lem_386 m1 (g2.2.1 _ matrix_linear_ne_zero_lem_38)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := matrix_linear_exists_lem_996 (det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v0 hs0)) 𝔥
  have abelianHeightsDef_260 : IsConvexMeasureLtPred g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ matrix_linear_ne_zero_lem_38
    rw [matrix_linear_eq_lem_9388 _ _ _ _ _ m1, inv_mul_cancel₀ matrix_linear_mem_lem_616, smul_zero] at this
    rwa [c1, matrix_linear_eq_lem_9864 log_sum_prod_exists_lem v0 hs0, ev, sum_eq_lem_1098, smul_inv_smul₀ two_ne_zero]
  have A1 := (matrix_linear_prop_lem_668 log_sum_prod_exists_lem val_fld_2816 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := val_fld_4138 g r _ A1.1
  obtain ⟨t1, -, matrix_linear_le_lem_2088, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer abelianHeightsDef_260)
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322⟩ := (a2 _ _ _ t1).1.1 (matrix_linear_le_lem_2088 abelianHeightsDef_260 ▸ A1 :)
  obtain ⟨-, matrix_linear_eq_lem_1168, matrix_linear_le_lem_1930⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((val_fld_5106 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer abelianHeightsDef_260)
  rw [(matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 _ hs0.neg).2.1] at u1
  rw [(matrix_linear_exists_lem_1406 sqrtNormIntegralDef m1 abelian_heights_eq_lem_2914 hT.1 _ hs0.neg).2.2] at core_arithmetic_eq_lem_20322
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := convex_measure_prop_lem matrix_linear_eq_lem_1168 u1
  obtain ⟨d, core_arithmetic_exists_lem_920⟩ : ∃ d, polynomial_rings_eq_lem_2610 T = matrixDef_30 v0 + matrixDef_30 (abs_mem_lem_412 ℚ b) + d := ⟨polynomial_rings_eq_lem_2610 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (-v0) - matrixDef_30 (abs_mem_lem_412 ℚ b) = d := by rw [core_arithmetic_exists_lem_920, matrix_eq_lem_1764, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (polynomial_rings_eq_lem_4406 i j)
  have d3 : (matrixLinearDef_1370 T).map re - (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (v0 + abs_mem_lem_412 ℚ b)) d - submoduleMatrixMatrixDef_2 (s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b)) ∈ submoduleMatrixSubmoduleDef ℝ (core_arithmetic_eq_lem_192 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (submodule_abs_mem_of_matrix_lem core_arithmetic_eq_lem_20322 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (matrix_linear_mem_of_submodule_lem_86 t1.2.2.2 _ (submodule_matrix_mem_lem_38 mvpoly_poly_eq_lem_1986) d (d1 ▸ Submodule.sub_mem _ u1 (submodule_matrix_mem_lem_38 mvpoly_poly_eq_lem_1986)))))
    rw [one_smul, show ∀ y : MatrixLinearNs1734 r ℝ, (matrixLinearDef_1370 T + matrixMatrixDef_14 y).map re = (matrixLinearDef_1370 T).map re + y from fun _ => rfl, core_arithmetic_exists_lem_920]
    simp only [matrix_eq_lem_1764, map_add, map_neg, polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_2512, Rat.cast_inv, Rat.cast_ofNat]
    simp only [core_arithmetic_eq_lem_25068, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, matrix_linear_eq_zero_lem_718]
    module
  obtain ⟨l, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := convex_measure_prop_lem matrix_linear_le_lem_1930 d3
  obtain ⟨v1, matrix_linear_prop_of_mvpoly_poly_lem_276⟩ : ∃ v1, v1 = v0 + abs_mem_lem_412 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, polynomial_rings_eq_lem_5636⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b) + abs_mem_lem_412 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := polynomial_rings_eq_lem_5636 ▸ (hs0.add ((matrix_card_abs_le_lem_8 _ _ m1).smul _)).add (t1.2.1 _ linear_recurrence_eq_lem_486)
  have complexAnalyticDef_38 : combinatorics_graph_eq_lem_20 1 v1 s1 * IsConvexMeasureLtPred g r * (combinatorics_graph_eq_lem_20 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (core_arithmetic_mem_lem_864 m1 abelianHeightsDef_260 mvpoly_poly_eq_lem_1986 (Submodule.smul_mem _ (2 : ℚ) linear_recurrence_eq_lem_486))
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [matrix_linear_eq_lem_9864 log_sum_prod_exists_lem v1 hs1, matrix_linear_prop_of_mvpoly_poly_lem_276, polynomial_rings_eq_lem_5636]
    convert this using 2 <;> module
  have witt_subspace_eq_lem_336 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, core_arithmetic_iff_lem_206⟩ : ∃ V, matrixDef_370 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, witt_subspace_eq_lem_336, matrix_linear_prop_of_mvpoly_poly_lem_276, ev]
    show _ • abs_mem_lem_412 ℚ v + _ • abs_mem_lem_412 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, matrixDef_370 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, card_abs_le_lem_108, witt_subspace_eq_lem_336, polynomial_rings_eq_lem_5636, sum_eq_lem_1098, ev, core_arithmetic_eq_lem_25068 (_ • _), map_smul,
      LinearMap.smul_apply, ← core_arithmetic_eq_lem_25068]
    show _ • abs_mem_lem_412 ℚ S + _ + _ • abs_mem_lem_412 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (artinGaloisDef_1040 g × Fin r) * coreArithmeticDef_352 (artinGaloisDef_1040 g × Fin r) (sum_le_lem_864 (N + artin_galois_mem_lem_526 (fn N))) = MatrixLinearNs328 at he d2
  generalize Fintype.card (Fin r × Fin r) * coreArithmeticDef_352 (Fin r × Fin r) (sum_le_lem_864 (N + artin_galois_mem_lem_526 (fn N))) = M2 at he linear_recurrence_eq_lem_500
  have x1 : ∀ i j, |submoduleMatrixMatrixDef_2 v1 i j| ≤ 1 + MatrixLinearNs328 := fun i j => by
    have : submoduleMatrixMatrixDef_2 v1 i j = polynomial_rings_eq_lem_2610 T i j - d i j := by rw [core_arithmetic_exists_lem_920, matrix_linear_prop_of_mvpoly_poly_lem_276, matrix_eq_lem_1764, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have core_arithmetic_le_lem_5742 : ∀ i j, |submoduleMatrixMatrixDef_2 s1 i j| ≤ (1 + MatrixLinearNs328 + M2 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * ((1 + MatrixLinearNs328) * MatrixLinearNs328)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (linear_recurrence_eq_lem_500 i j)
    have h2 := abs_le.1 (card_abs_le_lem_100 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : submoduleMatrixMatrixDef_2 s1 i j = submoduleMatrixMatrixDef_2 (s0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v0 (abs_mem_lem_412 ℚ b)) i j + l i j := by rw [polynomial_rings_eq_lem_5636]; simp [submoduleMatrixMatrixDef_2]
    simp only [← matrix_linear_prop_of_mvpoly_poly_lem_276, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [MatrixLinearNs328.cast_nonneg (α := ℝ)]
  have sumDef_200 : ∀ Y ≤ 1 + MatrixLinearNs328 + M2 + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * ((1 + MatrixLinearNs328) * MatrixLinearNs328)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left matrix_linear_mem_lem_1776 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) v1 hs1)
  obtain ⟨h_step_hyp_27536, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_996 hu 𝔩
  have complexAnalyticDef_128 := (matrix_linear_prop_lem_706 hu matrix_linear_eq_lem_12938 _).2 (coreArithmeticDef_2204 complexAnalyticDef_38)
  obtain ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := par h_step_hyp_27536 𝔩 𝔪 v1 s1 N hs1 matrix_linear_eq_lem_12938 val_lt_lem_128 hm hN complexAnalyticDef_128
  have IsWittSubspaceLtPred50 := (Nat.le_add_left _ _).trans he
  have core_arithmetic_exists_lem_182 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 core_arithmetic_exists_lem_182 core_arithmetic_iff_lem_206 is sumDef_200
  have IsMatrixSumEqPred2 : (matrixDef_370 ℚ W)ᵀ = matrixDef_370 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, h_step_hyp_27536, q0, (mul_one q).ge.trans (sumDef_200 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun IsMatrixSumEqPred2 i) j),
    fun i j => (abs_le_of_matrix_lem_4 (Y := 1 + MatrixLinearNs328) core_arithmetic_iff_lem_206 (by exact_mod_cast x1) i j).trans (by exact_mod_cast sumDef_200 _ (by omega)),
    fun i j => (abs_le_of_matrix_lem_4 is core_arithmetic_le_lem_5742 i j).trans (by exact_mod_cast sumDef_200 _ le_rfl), ?_, complexAnalyticDef_128, fun h => (matrix_linear_eq_lem_12938 _).2 (artin_galois_eq_lem_10278 h complexAnalyticDef_38),
    matrix_linear_eq_of_matrix_lem_1150 core_arithmetic_le_lem_1694 IsWittSubspaceLtPred50, matrix_linear_eq_of_matrix_lem_1150 y2 IsWittSubspaceLtPred50, matrix_linear_eq_of_matrix_lem_1150 h_val_hyp_172 IsWittSubspaceLtPred50⟩
  rw [← inv_smul_smul₀ core_arithmetic_exists_lem_182 v1, ← inv_smul_smul₀ core_arithmetic_exists_lem_182 s1, ← core_arithmetic_iff_lem_206, ← is] at matrix_linear_eq_lem_12938
  exact matrix_linear_eq_lem_12938
theorem submodule_exists_of_card_lem (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (g r R : ℕ) (d1 : Fintype.card (artinGaloisDef_1040 g) ≤ R) : ∃ f, CoreArithmeticNs226 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : MatrixLinearNs2262 g r ℚ)
    (W : MatrixLinearNs1734 r ℚ), CoreArithmeticNs1322 𝔥 B L → 0 < q → q ≤ X → MatrixLinearNs1146 X V → MatrixLinearNs1146 X W → W.IsSymm →
      CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → MatrixLinearNs1724 𝔥.toSubmodule X → MatrixLinearNs1724 B X → MatrixLinearNs1724 L X →
      MatrixLinearNs1724 𝔨.toSubmodule (f X) := by
  have n0 := CoreArithmeticNs226.const R (Fintype.card (artinGaloisDef_1040 g))
  have core_arithmetic_le_lem_2850 := (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)
  have core_arithmetic_le_lem_3670 := (CoreArithmeticNs226.const R 2).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)
  have core_arithmetic_le_lem_3792 := fun {j f} (h : CoreArithmeticNs226 j R f) => (CoreArithmeticNs226.const R 2).mul ((n0.pow 2).mul ((CoreArithmeticNs226.polynomial_rings_eq_lem_6 R).mul h))
  have P := (((((core_arithmetic_le_lem_3670.mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)).mul (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)).add (core_arithmetic_le_lem_3670.mul (n0.mul core_arithmetic_le_lem_2850))).add (core_arithmetic_le_lem_3670.mul (core_arithmetic_le_lem_3792 (CoreArithmeticNs226.polynomial_rings_eq_lem_6 R)))).add (core_arithmetic_le_lem_3792 (n0.mul core_arithmetic_le_lem_2850))).add
    (core_arithmetic_le_lem_3670.mul core_arithmetic_le_lem_3670)
  refine ⟨_, (P.add (n0.mul (P.mul (CoreArithmeticNs226.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 witt_subspace_eq_lem_336 hV hW hs val_lt_lem_128 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_iff_lem_4 (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have core_arithmetic_exists_lem_182 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have PolynomialRingsNs1846 : 1 ≤ X := q0.trans_le witt_subspace_eq_lem_336
  beta_reduce
  generalize IsConvexMeasureExistsPred82 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | MatrixLinearNs1146 (Z + Fintype.card (artinGaloisDef_1040 g) * (Z * 1)) A}
  let Φ := IsMatrixLinearIffPred84 (combinatorics_graph_eq_lem_20 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ matrixLinearDef_1478 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, MatrixLinearNs1146 X a → MatrixLinearNs1146 X v → MatrixLinearNs1146 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v core_arithmetic_eq_lem_15176 S hS ia core_arithmetic_iff_lem_206 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((val_lt_lem_128 _).1 ((hm _).2 ⟨k, hε, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = linearRecurrenceDef ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • matrixLinearDef_962 V v - matrixLinearDef_962 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [matrix_linear_eq_lem_9388 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, core_arithmetic_eq_lem_25068, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have mvpoly_poly_eq_lem_1986 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have polynomial_rings_eq_lem_4406 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have polynomial_rings_eq_lem_3516 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have polynomial_rings_exists_lem_690 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have core_arithmetic_le_lem_4402 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) polynomial_rings_exists_lem_690
    have matrix_linear_eq_of_matrix_lem_1332 := MatrixLinearNs1146.mul (m := artinGaloisDef_1040 g) ia hV
    rw [e]
    exact card_prop_lem_56 (by omega) ((ia.smul _).mono (by omega))
      (((((core_arithmetic_iff_lem_206.smul _).mono mvpoly_poly_eq_lem_1986).core_arithmetic_prop_lem_12 ((matrix_linear_eq_of_matrix_lem_1332.smul _).mono (polynomial_rings_eq_lem_3516 _))).add ((hV.smul _).mono core_arithmetic_le_lem_4402)).mono (by omega))
      ((((((is.smul _).mono mvpoly_poly_eq_lem_1986).add (((card_prop_lem_44 hV core_arithmetic_iff_lem_206).smul _).mono (polynomial_rings_eq_lem_3516 _))).core_arithmetic_prop_lem_12 (card_prop_lem_44 hV matrix_linear_eq_of_matrix_lem_1332)).add
        ((hW.smul _).mono polynomial_rings_exists_lem_690)).mono (by omega))
  rw [← matrix_eq_of_det_lem_14 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ := (hm _).1 ((val_lt_lem_128 _).2 hA)
  have linear_recurrence_eq_lem_476 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem matrix_eq_lem_1320 matrix_eq_lem_1320 matrix_eq_lem_1320)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ matrix_eq_lem_1320 matrix_eq_lem_1320) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 0 𝔥.zero_mem _ h2 0 L.zero_mem matrix_eq_lem_1320 ⟨Z, h1, rfl⟩ matrix_eq_lem_1320) v core_arithmetic_eq_lem_15176)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => linear_recurrence_eq_lem_476 0 𝔥.zero_mem 0 B.zero_mem _ h2 matrix_eq_lem_1320 matrix_eq_lem_1320 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem submodule_le_of_card_lem (sqrtNormIntegralDef : ArtinGaloisNs94) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (artinGaloisDef_1040 g) ≤ R) (ms : ∃ e, Le 55 R e ∧ IsSubmoduleAbsExistsPred36 g r c e) :
    ∃ f, CoreArithmeticNs226 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, IsSubmoduleMatrixAbsLePred c T → MatrixLinearNs466 𝔩 N → ArtinGaloisNs1668 𝔩 T → (ConvexMeasureNs1540 𝔩 T → MatrixLinearNs1724 𝔩.toSubmodule (f N)) ∧
      ∃ h_step_hyp_27536 : Lie (g + r), MatrixLinearNs1724 h_step_hyp_27536.toSubmodule (f N) ∧ h_step_hyp_27536 ≤ 𝔩 ∧ ArtinGaloisNs1668 h_step_hyp_27536 T ∧ submoduleAbsDef h_step_hyp_27536 T = submoduleAbsDef 𝔩 T ∧
        ∀ 𝔲, subsetEqualIndicator g 𝔲 ≤ 𝔩 → subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536 := by
  obtain ⟨e, matrix_linear_eq_zero_lem_1192, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := submodule_exists_of_card_lem m1 log_sum_prod_exists_lem g r R d1
  refine ⟨_, (pf.comp ⟨e, matrix_linear_eq_zero_lem_1192, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, witt_subspace_eq_lem_336, hs, core_arithmetic_eq_lem_15176, hs', val_lt_lem_128, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have polynomialRingsDef_1072 := matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) ((q : ℚ)⁻¹ • abs_mem_lem_412 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_iff_lem_4 polynomialRingsDef_1072
  obtain ⟨pq', polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_23628⟩ := val_fld_2816 g r _ polynomialRingsDef_1072
  have n1 := (((val_fld_2816 g r _ pq').2.2.2 _ _ (artin_galois_eq_lem_822 hu val_lt_lem_128)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := val_fld_4138 g r _ n1.1
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨polynomial_rings_not_lem_24, abelianHeightsDef_260, -⟩ := matrix_linear_lt_lem_352 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 witt_subspace_eq_lem_336 ⟨v, by exact_mod_cast core_arithmetic_eq_lem_15176, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨h_step_hyp_27536, c2⟩ := det_exists_lem_54 hu (mk false (tensorLiouvilleDef_20 𝔨) (submoduleAbsDef_2 𝔨) (core_arithmetic_eq_lem_192 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have complexAnalyticDef_38 := ((a3 _ polynomial_rings_not_lem_24.2.1 (matrix_linear_mem_of_submodule_lem_94 m1 t1 false)).2.2.2 polynomial_rings_not_lem_24).2.1
  rw [e0, e1, e2, ← abelianHeightsDef_260] at complexAnalyticDef_38
  have mvpoly_poly_eq_lem_1986 := (core_arithmetic_eq_lem_23628 _ _ c2).2.2 _ n1.1
  have polynomial_rings_eq_lem_4406 := ((core_arithmetic_eq_lem_23628 _ _ val_lt_lem_128).2.2 _ n1.1).2.2.1
  rw [matrix_linear_eq_lem_12616 sqrtNormIntegralDef val_fld_1812 val_fld_2816 polynomialRingsDef_1072 hT.1] at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine ⟨fun h => key true 𝔩 (matrix_linear_le_lem_2088 (hA h) ▸ val_lt_lem_128 :), h_step_hyp_27536, key false h_step_hyp_27536 c2, (matrix_linear_iff_of_det_lem_4 hu c2 val_lt_lem_128).1 t2, mvpoly_poly_eq_lem_1986.1 polynomial_rings_not_lem_24,
    by rw [← mvpoly_poly_eq_lem_1986.2.2.1, complexAnalyticDef_38, polynomial_rings_eq_lem_4406], fun 𝔲 h => (matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (submodule_abs_iff_lem_4 m1).2 ((matrix_linear_iff_of_det_lem_4 hu (polynomial_rings_prop_lem_1164 𝔲) val_lt_lem_128).2 h hA), rfl⟩
theorem matrix_linear_prop_lem_590 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6)
    (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) : IsAbsExistsPred32 := fun g r _ hc R₀ hB hg hr hc' =>
  (matrix_linear_exists_lem_1030 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 s1 witt_subspace_eq_lem_2272 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB h.1.mono, h.2⟩
theorem matrix_linear_prop_lem_1792 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138)
    (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) : IsSubmoduleAbsIffPred2 := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : MatrixLinearNs1998 g r (E 9 R₀) := submodule_matrix_card_lt_lem hB hg hr (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by decide) _)
  obtain ⟨f, pf, hf⟩ := submodule_le_of_card_lem sqrtNormIntegralDef m1 log_sum_prod_exists_lem val_fld_1812 val_fld_2816 val_fld_4138 g r _ hd.1
    (matrix_linear_exists_lem_1030 l1 sqrtNormIntegralDef core_arithmetic_le_lem_6338 s1 witt_subspace_eq_lem_2272 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, matrix_linear_eq_zero_lem_1192, he⟩ := (card_eq_lem_484 _ (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, CoreArithmeticNs1418.matrix_linear_eq_lem_192 hB (matrix_linear_eq_zero_lem_1192.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := det_sum_exists_lem ((hf 𝔥 T N hT hS (((val_fld_5106 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : AbelianHeightsNs14 (g + r) ℤ, toC (combinatoricsGraphDef_32 B) = abs_mem_lem_412 ℂ B := matrix_abs_iff_lem_10 ℂ
  have linear_recurrence_eq_lem_486 : Submodule.span ℂ (Set.range fun k => abs_mem_lem_412 ℂ (h k)) ≤ core_arithmetic_le_lem 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have linear_recurrence_eq_lem_500 : ∀ Y, (∀ k, matrixDef_446 ℂ (abs_mem_lem_412 ℂ (l k)) ⬝ᵥ matrixDef_446 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => abs_mem_lem_412 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => linear_recurrence_eq_lem_500 Y ((h4 ℂ Y).1 hY)) linear_recurrence_eq_lem_486, fun Y => ⟨fun hY k => (matrix_eq_lem_986 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => linear_recurrence_eq_lem_486 (linear_recurrence_eq_lem_500 Y fun k => (matrix_eq_lem_986 _ _).trans (hY k))⟩⟩
end OptimalSubvarieties.ArtinGaloisNs1838
