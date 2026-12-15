import Proofs.CombinatoricsGraph.CoreArithmeticNs1874MatrixLinearNs44
import Proofs.ArtinGalois.CoreArithmeticNs1734WittSubspaceNs282
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : CoreArithmeticNs1920 n R} {ϖ : Rˣ}
variable (H R) in
structure CoreArithmeticNs1036 : Prop where
  x : MatrixLinearNs2206 H R
  d : CoreArithmeticNs654 H R
theorem CoreArithmeticNs1036.map (γ : CoreArithmeticNs1036 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : CoreArithmeticNs1036 H R' := ⟨γ.x.map φ, γ.d.map φ⟩
theorem CoreArithmeticNs1036.top (γ : CoreArithmeticNs1036 H R) : CoreArithmeticNs1036 H (⊤ : Subring R) := γ.map (Subring.topEquiv (R := R)).symm.toRingHom
theorem core_arithmetic_mem_lem_592 (h : g ∈ T H A) : g ∈ T H ⊤ := let ⟨u, _, e⟩ := coeff_iff_lem_50.1 h; e ▸ matrix_linear_mem_lem_2716 u
theorem core_arithmetic_eq_lem_12000 : H.tensorPower 0 ϖ = 1 := by simp [ArtinGaloisNs1828.tensorPower]
theorem core_arithmetic_eq_lem_15172 (ν) (ϖ : Rˣ) : H.tensorPower (-ν) ϖ * H.tensorPower ν ϖ = 1 := mul_eq_one_comm.1 (combinatorics_graph_eq_lem_540 ν ϖ)
theorem core_arithmetic_eq_lem_988 (a b : Fin l → ℤ) (g : CoreArithmeticNs1920 n R) (i j) :
    (H.tensorPower a ϖ * g * H.tensorPower b ϖ) i j = g i j * (ϖ ^ (H.wt i ⬝ᵥ a + H.wt j ⬝ᵥ b)).1 := by
  rw [ArtinGaloisNs1828.tensorPower, ArtinGaloisNs1828.tensorPower, mul_diagonal, diagonal_mul, _root_.zpow_add, Units.val_mul]
  ring
theorem core_arithmetic_mem_lem_612 {Ψ} (h : g ∈ U H ⊤ Ψ) : H.tensorPower (-ν) ϖ * g * H.tensorPower ν ϖ ∈ U H ⊤ Ψ := by
  obtain ⟨y, a, b⟩ := matrix_linear_exists_lem_1222 (core_arithmetic_mem_lem_1110 (-ν) ϖ) h
  rwa [b, mul_assoc, core_arithmetic_eq_lem_15172, mul_one]
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (δ : CoreArithmeticNs654 H R) {u s u' a t a' : CoreArithmeticNs1920 n R} (h1 : u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ)) (hm : MatrixLinearNs2814 H.L s)
    (h0 : s * MatrixLinearNs342 H R 0 = MatrixLinearNs342 H R 0 * s * MatrixLinearNs342 H R 0) (h3 : u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (linear_recurrence_eq_lem_486 : a ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ)) (linear_recurrence_eq_lem_500 : t ∈ T H ⊤)
    (linear_recurrence_eq_lem_320 : a' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ) (e : u * s * u' = a * t * a') : u = a ∧ s = t ∧ u' = a' := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := combinatorics_graph_eq_lem_2150 δ.toArtinGaloisNs636 linear_recurrence_eq_lem_486
  obtain ⟨c, c1, c2⟩ := combinatorics_graph_eq_lem_2150 δ.toArtinGaloisNs636 h3
  have f : b * u * s = t * (a' * c) := by
    rw [← mul_one (b * u * s), ← c2, ← mul_assoc, mul_assoc b, mul_assoc b, e, ← mul_assoc, ← mul_assoc,
      mul_eq_one_comm.1 polynomial_rings_eq_lem_4406, one_mul, mul_assoc]
  obtain rfl := δ.statement_type_bridge hm h0 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (Λ := Λ) linear_recurrence_eq_lem_500) (core_arithmetic_eq_lem_3398 linear_recurrence_eq_lem_500) (mul_mem mvpoly_poly_eq_lem_1986 h1) (mul_mem linear_recurrence_eq_lem_320 c1) f
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_1222 linear_recurrence_eq_lem_500 (mul_mem linear_recurrence_eq_lem_320 c1)
  have us : IsUnit s := (MatrixLinearNs2.matrix_linear_exists_lem_478 linear_recurrence_eq_lem_500).elim fun _ h => IsUnit.of_mul_eq_one _ h.2
  obtain rfl : u = a := by
    rw [← one_mul u, ← polynomial_rings_eq_lem_4406, mul_assoc, core_arithmetic_eq_lem_17158 δ.toArtinGaloisNs636 (us.mul_right_cancel (f.trans y2) ▸ core_arithmetic_le_lem_1694) (mul_mem mvpoly_poly_eq_lem_1986 h1), mul_one]
  exact ⟨rfl, rfl, ((IsUnit.of_mul_eq_one _ polynomial_rings_eq_lem_4406).mul us).mul_left_cancel e⟩
theorem sum_eq_lem_2458 (γ : ArtinGaloisNs636 H R) (r : PolynomialRingsNs1660 H Λ ρ) (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) : ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ (-ρ), ∃ u' ∈ CoreArithmeticNs3786 H Λ ⊤ ρ, g = u * u' := by
  obtain ⟨s, a, -, b⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ -ρ})
  obtain ⟨s', a', -, b'⟩ := matrix_linear_eq_zero_lem_982 (H := H) (convex_measure_le_lem_54 Λ ν 0 ∩ {v | 0 < v ⬝ᵥ ρ})
  obtain ⟨y, ⟨-, rfl⟩, -⟩ := γ.sum_eq_lem_20 (core_arithmetic_iff_lem_22 Λ) (s := s ++ s') (a.append a' fun i c c' => by
    have c1 : 0 < H.wt i ⬝ᵥ -ρ := ((b i).1 c).2
    have c2 : 0 < H.wt i ⬝ᵥ ρ := ((b' i).1 c').2
    rw [dotProduct_neg] at c1
    omega) (fun i => by
      rw [List.mem_append, b, b']
      refine ⟨fun c => c.elim And.left And.left, fun c => (r i (matrix_linear_ne_zero_lem_148 c) c.1).lt_or_gt.imp (fun d => ⟨c, ?_⟩) fun d => ⟨c, d⟩⟩
      rwa [Set.mem_setOf, dotProduct_neg, neg_pos]) ((core_arithmetic_iff_lem_422 γ).1 h)
  exact ⟨F H s y, submodule_abs_mem_lem_6 fun i c => matrix_linear_mem_lem_2126 ((b i).1 c).1.1 ((b i).1 c).2 trivial, F H s' y,
    submodule_abs_mem_lem_6 fun i c => matrix_linear_mem_lem_2126 ((b' i).1 c).1.1 ((b' i).1 c).2 trivial, by simp [F]⟩
theorem core_arithmetic_exists_lem_1022 (γ : ArtinGaloisNs636 H R) (σ : Std H) {Z : Set (CoreArithmeticNs1920 n R)} (IsConvexMeasureExistsPred82 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a,
    ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z, x H i a * z = x H j b * z') (r : PolynomialRingsNs1660 H Λ μ) (h : g ∈ U H ⊤ Λ) (h' : g' ∈ Z) :
    ∃ u ∈ CoreArithmeticNs3786 H Λ ⊤ μ, ∃ z ∈ Z, g * g' = u * z := by
  have := matrix_linear_prop_lem_938 (P := fun g => ∀ u ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) μ, ∀ z ∈ Z, ∃ u' ∈ CoreArithmeticNs3786 H Λ (⊤ : Subring R) μ, ∃ z' ∈ Z,
      g * (u * z) = u' * z')
    (fun u a z b => ⟨u, a, z, b, one_mul _⟩) (fun i a b c _ u d z f => ?_) (fun a b pa pb u d z f => ?_) h 1 (one_mem _) g' h'
  · rwa [one_mul] at this
  · by_cases k : 0 < H.wt i ⬝ᵥ μ
    · exact ⟨_, mul_mem (matrix_linear_mem_lem_2126 (Λ := Λ) b k trivial) d, z, f, (mul_assoc _ _ _).symm⟩
    obtain ⟨u1, p1, matrix_linear_mem_lem_1776, p2, core_arithmetic_ne_zero_lem_70⟩ := MatrixLinearNs72 γ σ IsConvexMeasureExistsPred82 r.mvpoly_poly_eq_lem_14 r d f
    rw [core_arithmetic_ne_zero_lem_70, ← mul_assoc]
    exact MatrixLinearNs72 γ σ IsConvexMeasureExistsPred82 r r.mvpoly_poly_eq_lem_14 (mul_mem (matrix_linear_mem_lem_2126 (Λ := Λ) b (by have := r i a b; rw [dotProduct_neg]; omega) trivial) p1) p2
  · obtain ⟨u1, p1, matrix_linear_mem_lem_1776, p2, core_arithmetic_ne_zero_lem_70⟩ := pb u d z f
    rw [mul_assoc, core_arithmetic_ne_zero_lem_70]
    exact pa u1 p1 matrix_linear_mem_lem_1776 p2
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem matrix_inj_eq_lem_12 (g : CoreArithmeticNs1920 n R) (y) : φ.mapMatrix (ad H.L R (g *ᵥ y) * g) = ad H.L R' (g.map φ *ᵥ fun i => φ (y i)) * g.map φ := by
  rw [map_mul, MatrixLinearNs2.matrix_sum_eq_lem_132]
  exact congrArg (ad H.L R' · * _) (funext fun i => φ.map_mulVec g y i)
theorem core_arithmetic_eq_of_inj_lem_58 (i : Function.Injective φ) (h : MatrixLinearNs2814 H.L (g.map φ)) : MatrixLinearNs2814 H.L g := fun y => map_injective i
  (show φ.mapMatrix _ = φ.mapMatrix _ by rw [matrix_inj_eq_lem_12, ← h, map_mul, MatrixLinearNs2.matrix_sum_eq_lem_132]; rfl)
theorem artin_galois_eq_lem_5362 (h : MatrixLinearNs2814 H.L g) : MatrixLinearNs2814 H.L (g.map φ) := polynomial_rings_prop_lem_102 fun i => by
  have := (congrArg φ.mapMatrix (h (Pi.single i 1))).trans (matrix_inj_eq_lem_12 φ g _)
  rwa [map_mul, MatrixLinearNs2.matrix_sum_eq_lem_132, show (fun j => φ ((Pi.single i 1 : IsPolynomialRingsEqPred490 n R) j)) = Pi.single i 1 from
    funext fun j => by by_cases e : j = i <;> simp [e]] at this
variable (H Λ A ϖ) in
def WittSubspaceNs754 (g : CoreArithmeticNs1920 n R) (q : Fin l → ℤ) : Prop := ∃ e ∈ U H ⊤ Λ, ∃ t ∈ T H A, g = e * (t * H.tensorPower q ϖ)
theorem WittSubspaceNs754.mul (h : WittSubspaceNs754 H Λ A ϖ g q) (h' : WittSubspaceNs754 H Λ A ϖ g' q') : WittSubspaceNs754 H Λ A ϖ (g * g') (q + q') := by
  obtain ⟨⟨e, a, t, b, rfl⟩, e', a', t', b', rfl⟩ := And.intro h h'
  obtain ⟨y, c, d⟩ := matrix_linear_exists_lem_1222 (mul_mem (core_arithmetic_mem_lem_592 b) (core_arithmetic_mem_lem_1110 q ϖ)) a'
  refine ⟨_, mul_mem a c, _, mul_mem b b', ?_⟩
  rw [mul_assoc, ← mul_assoc _ e', d, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ t',
    core_arithmetic_eq_lem_13956 (core_arithmetic_mem_lem_1110 q ϖ) (core_arithmetic_mem_lem_592 b'), mul_assoc, core_arithmetic_eq_lem_15122]
theorem WittSubspaceNs754.tensorPower (q) : WittSubspaceNs754 H Λ A ϖ (H.tensorPower q ϖ) q := ⟨1, one_mem _, 1, one_mem _, by simp⟩
theorem WittSubspaceNs754.U (h : g ∈ U H ⊤ Λ) : WittSubspaceNs754 H Λ A ϖ g 0 := ⟨g, h, 1, one_mem _, by simp [core_arithmetic_eq_lem_12000]⟩
theorem WittSubspaceNs754.CoreArithmeticNs3786 (h : g ∈ CoreArithmeticNs3786 H Λ ⊤ ν) : WittSubspaceNs754 H Λ A ϖ g 0 := .U (MatrixLinearNs2.matrix_linear_ne_zero_lem_324 h fun _ _ a => a.1)
theorem WittSubspaceNs754.artin_galois_eq_lem_766 (h : WittSubspaceNs754 H Λ A ϖ g 0) (h' : WittSubspaceNs754 H Λ A ϖ g' q) : WittSubspaceNs754 H Λ A ϖ (g * g') q := zero_add q ▸ h.mul h'
theorem WittSubspaceNs754.core_arithmetic_mem_lem_500 (h : WittSubspaceNs754 H Λ A ϖ g q) (h' : WittSubspaceNs754 H Λ A ϖ g' 0) : WittSubspaceNs754 H Λ A ϖ (g * g') q := add_zero q ▸ h.mul h'
theorem WittSubspaceNs754.G (h : g ∈ G H Λ A) : WittSubspaceNs754 H Λ A ϖ g 0 := MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := (WittSubspaceNs754 H Λ A ϖ · 0))
  (fun u a => ⟨1, one_mem _, _, coeff_iff_lem_50.2 ⟨u, a, rfl⟩, by simp [core_arithmetic_eq_lem_12000]⟩) (fun _ a b _ _ => .U (MatrixLinearNs2.matrix_linear_ne_zero_lem_592 a b trivial))
  (fun _ _ => .artin_galois_eq_lem_766) h
theorem WittSubspaceNs754.convex_measure_mem_lem_12 (h : WittSubspaceNs754 H Λ A ϖ g q) : g ∈ MatrixLinearNs1452.G H Λ ⊤ :=
  let ⟨_, a, _, b, e⟩ := h; e ▸ mul_mem (matrix_linear_le_lem_1520 a) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (mul_mem (core_arithmetic_mem_lem_592 b) (core_arithmetic_mem_lem_1110 q ϖ)))
theorem WittSubspaceNs754.core_arithmetic_eq_lem_90 (γ : ArtinGaloisNs636 H R) (h : WittSubspaceNs754 H Λ A ϖ g q) (e : g * g' = 1) : WittSubspaceNs754 H Λ A ϖ g' (-q) := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  obtain ⟨u', a', f⟩ := combinatorics_graph_eq_lem_2150 γ a
  obtain ⟨t', b', f'⟩ := MatrixLinearNs2.matrix_linear_exists_lem_478 b
  rw [left_inv_eq_right_inv (mul_eq_one_comm.1 e) (matrix_linear_exists_lem_1462 f (matrix_linear_exists_lem_1462 f' (combinatorics_graph_eq_lem_540 q ϖ)))]
  exact ((WittSubspaceNs754.tensorPower _).core_arithmetic_mem_lem_500 (.G (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 b'))).core_arithmetic_mem_lem_500 (.U a')
theorem WittSubspaceNs754.mono (h : WittSubspaceNs754 H Λ A ϖ g q) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : WittSubspaceNs754 H Λ' A ϖ g q :=
  let ⟨u, a, b⟩ := h; ⟨u, MatrixLinearNs2.matrix_linear_ne_zero_lem_324 a fun i _ => k i, b⟩
theorem core_arithmetic_le_lem_2802 (h : g ∈ G H Λ A) (k : ∀ i, H.wt i ∈ Λ → H.wt i ∈ Λ') : g ∈ G H Λ' A :=
  (sup_le_sup_left (MatrixLinearNs1452.matrix_linear_ne_zero_lem_324 fun i _ => k i) _ : T H A ⊔ U H A Λ ≤ T H A ⊔ U H A Λ') h
theorem core_arithmetic_mem_lem_750 {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : g ∈ T H A) : g.map φ ∈ T H A' :=
  polynomial_rings_le_lem_1844 (M := (T H A').comap (φ.mapMatrix : CoreArithmeticNs1920 n R →+* CoreArithmeticNs1920 n R')) (fun ν u p q => show φ.mapMatrix _ ∈ T H A' from
    convex_measure_eq_of_matrix_lem_154 φ ν u ▸ matrix_linear_ne_zero_lem_494 ν (k _ p) (k _ q)) h
theorem WittSubspaceNs754.map (h2 : IsUnit (2 : R)) {A' : Subring R'} (k : ∀ a ∈ A, φ a ∈ A') (h : WittSubspaceNs754 H Λ A ϖ g q) :
    WittSubspaceNs754 H Λ A' (Units.map φ ϖ) (g.map φ) q := by
  obtain ⟨u, a, t, b, rfl⟩ := h
  exact ⟨_, combinatorics_graph_mem_lem_258 φ h2 a, _, core_arithmetic_mem_lem_750 φ k b, by rw [Matrix.map_mul, Matrix.map_mul, ← convex_measure_eq_of_matrix_lem_154]; rfl⟩
theorem WittSubspaceNs754.mvpoly_poly_eq_lem_20 {h_step_hyp_49572 : Rˣ} (h : WittSubspaceNs754 H Λ A ϖ g 0) : WittSubspaceNs754 H Λ A h_step_hyp_49572 g 0 := by simpa only [WittSubspaceNs754, core_arithmetic_eq_lem_12000] using h
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : CoreArithmeticNs1920 n K} (φ : CombinatoricsGraphNs1016 O ϖ)
include φ
theorem core_arithmetic_exists_lem_508 (h : g ∈ T H ⊤) : ∃ q, ∃ t ∈ T H O.toSubring, g = t * H.tensorPower q ϖ := by
  obtain ⟨v, -, rfl⟩ := coeff_iff_lem_50.1 h
  choose ν ε a b using fun s => φ.fac (v s)
  exact ⟨ν, _, coeff_iff_lem_50.2 ⟨ε, a, rfl⟩, by rw [matrix_linear_iff_lem_662, matrix_linear_eq_lem_1886, mul_comm ε, show v = (fun s => ϖ ^ ν s) * ε from funext b]⟩
theorem WittSubspaceNs754.ex (h : g ∈ MatrixLinearNs1452.G H Λ ⊤) : ∃ q, WittSubspaceNs754 H Λ O.toSubring ϖ g q := MatrixLinearNs2.matrix_linear_prop_lem_2156 (P := fun g => ∃ q, WittSubspaceNs754 H Λ O.toSubring ϖ g q)
  (fun u _ => (core_arithmetic_exists_lem_508 φ (matrix_linear_mem_lem_2716 u)).imp fun _ ⟨t, a, e⟩ => ⟨1, one_mem _, t, a, by rw [e, one_mul]⟩)
  (fun _ a b _ _ => ⟨0, .U (MatrixLinearNs2.matrix_linear_ne_zero_lem_592 a b trivial)⟩) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) h
theorem WittSubspaceNs754.val_lt_lem_128 (γ : ArtinGaloisNs636 H K) (h : g ∈ MatrixLinearNs1452.G H Λ ⊤) (e : g * g' = 1) (k : WittSubspaceNs754 H Λ O.toSubring ϖ b q) :
    WittSubspaceNs754 H Λ O.toSubring ϖ (g' * b * g) q := by
  obtain ⟨a, f⟩ := WittSubspaceNs754.ex φ h
  simpa using ((f.core_arithmetic_eq_lem_90 γ e).mul k).mul f
theorem matrix_linear_eq_lem_6816 (σ : Std H) (h : ∀ i, (ϖ ^ (H.wt i ⬝ᵥ q)).1 ∈ O.toSubring) : q = 0 :=
  let ⟨a, b⟩ := box σ (B := 0) fun i => ((φ.pow _).1 (h i)).trans_eq (zero_add _).symm
  le_antisymm b a
variable (γ' : CoreArithmeticNs1036 H O.toSubring)
include γ'
theorem core_arithmetic_exists_lem_190 (h : g ∈ CombinatoricsGraphNs300 H Λ ⊤) : ∃ q, ∃ s ∈ G H Λ O.toSubring, ∃ w, CombinatoricsGraphNs4 H w s ∧ g = H.tensorPower q ϖ * s := by
  have γ := γ'.map O.toSubring.subtype
  obtain ⟨a, w, b, ω, c, d⟩ := h
  obtain ⟨s, s1, w', s2, witt_subspace_eq_lem_2272⟩ := combinatorics_graph_exists_lem_374 γ'.x c
  obtain rfl : w' = w := AddEquiv.ext fun v => (witt_subspace_eq_lem_2272 v).trans (d v).symm
  obtain ⟨t, t1, rfl⟩ := γ.d.coreArithmeticDef_68 γ.top.d.two a (convex_measure_prop_lem_922 le_top s1) b s2
  obtain ⟨q, t, t2, rfl⟩ := core_arithmetic_exists_lem_508 φ t1
  obtain ⟨μ, e⟩ := det_sum_exists_lem w' q
  have m : CombinatoricsGraphNs4 H w' (s * t) := s2.mul (core_arithmetic_eq_lem_3398 t2)
  exact ⟨μ, _, mul_mem s1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t2), w', m, by rw [← mul_assoc, m.tensorPower e]⟩
theorem core_arithmetic_mem_lem_1134 (h : WittSubspaceNs754 H Λ O.toSubring ϖ g q) (h' : WittSubspaceNs754 H Λ O.toSubring ϖ g q') : q - q' ∈ ArtinGaloisNs842 H Λ := by
  have γ := (γ'.d.map O.toSubring.subtype).toArtinGaloisNs636
  have σ := γ'.d.submodule_eq_lem_354
  have r : PolynomialRingsNs1660 H Λ 1 := core_arithmetic_eq_lem_14434 σ
  obtain ⟨g', -, e⟩ := matrix_linear_exists_lem_162 γ h.convex_measure_mem_lem_12
  obtain ⟨u, a, t, b, f⟩ := h'.mul (h.core_arithmetic_eq_lem_90 γ e)
  obtain ⟨Z, mZ⟩ : ∃ Z : Set (CoreArithmeticNs1920 n K), ∀ z, z ∈ Z ↔ ∃ q ∈ ArtinGaloisNs842 H Λ, ∃ k ∈ G H Λ O.toSubring, z = H.tensorPower q ϖ * k :=
    ⟨_, fun _ => Iff.rfl⟩
  have IsConvexMeasureExistsPred82 : ∀ i j, H.wt i ≠ 0 → H.wt i ∈ Λ → H.wt i + H.wt j = 0 → ∀ a, ∀ z ∈ Z, ∃ b, ∃ z' ∈ Z,
      x H i a * z = x H j b * z' := fun i j hi linear_recurrence_eq_lem_486 e a z hz => by
    obtain ⟨q, hq, k, hk, rfl⟩ := (mZ z).1 hz
    rw [← mul_assoc, ← Units.mul_inv_cancel_left (ϖ ^ (H.wt i ⬝ᵥ q)) a, ← matrix_linear_eq_zero_lem_672]
    generalize (ϖ ^ (H.wt i ⬝ᵥ q))⁻¹.1 * a = a
    by_cases ha : a ∈ O
    · exact ⟨0, _, (mZ _).2 ⟨q, hq, _, mul_mem (MatrixLinearNs2.matrix_linear_le_lem_2054 hi linear_recurrence_eq_lem_486 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by
        rw [matrix_linear_ne_zero_lem_14, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
    obtain ⟨m, ρ, b, c, k', linear_recurrence_eq_lem_500, f⟩ := γ'.d.matrix_lt_lem hi linear_recurrence_eq_lem_486 e a ha
    obtain ⟨s, ε, p, rfl⟩ := φ.fac a
    refine ⟨(ϖ ^ (H.wt j ⬝ᵥ q)).1 * b, _, (mZ _).2 ⟨_, add_mem hq (zsmul_mem (MatrixLinearNs44.sumDef ⟨i, j, m, c, linear_recurrence_eq_lem_486⟩) s), _,
      mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (matrix_linear_ne_zero_lem_494 ρ p.1 p.2)) linear_recurrence_eq_lem_500) hk, rfl⟩, ?_⟩
    rw [f, ← core_arithmetic_eq_lem_15122, witt_subspace_eq_lem_2484, ← core_arithmetic_eq_lem_826]
    simp only [← mul_assoc, matrix_linear_eq_zero_lem_672]
  obtain ⟨y, core_arithmetic_le_lem_1694, z, hz, y2⟩ := core_arithmetic_exists_lem_1022 γ σ IsConvexMeasureExistsPred82 r a ((mZ t).2 ⟨0, zero_mem _, t, MatrixLinearNs2.matrix_linear_ne_zero_lem_222 b, by rw [core_arithmetic_eq_lem_12000, one_mul]⟩)
  obtain ⟨s, s1, k, linear_recurrence_eq_lem_486, rfl⟩ := (mZ z).1 hz
  obtain ⟨k', linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := matrix_linear_exists_lem_162 γ linear_recurrence_eq_lem_486
  rw [e, ← mul_assoc, y2, ← mul_assoc] at f
  have f2 : H.tensorPower (q' + -q) ϖ * y * H.tensorPower s ϖ = k' := left_inv_eq_right_inv (by
    rw [mul_assoc (H.tensorPower _ ϖ), mul_assoc (H.tensorPower _ ϖ)]
    exact mul_eq_one_comm.1 f.symm) linear_recurrence_eq_lem_320
  have := matrix_linear_eq_lem_6816 φ σ (q := q' + -q + s) fun i => by
    have := MatrixLinearNs2.matrix_linear_mem_lem_2114 γ'.d.two linear_recurrence_eq_lem_500 i i
    rwa [← f2, core_arithmetic_eq_lem_988, core_arithmetic_mem_lem_474 γ core_arithmetic_le_lem_1694, one_mul, ← dotProduct_add] at this
  rwa [show q - q' = s by rw [eq_neg_of_add_eq_zero_right this]; abel]
omit φ γ'
theorem sum_eq_zero_lem_152 (γ : CoreArithmeticNs1036 H K) {F : Type} [Field F] (ι : K →+* F) (h : g.map ι ∈ G H Λ ⊤) : g ∈ G H Λ ⊤ := by
  have δ := γ.map ι
  have r : PolynomialRingsNs1660 H Λ 1 := core_arithmetic_eq_lem_14434 γ.d.submodule_eq_lem_354
  obtain ⟨u, a, s, ⟨s1, w, s2, ω, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩, u', c, e⟩ := δ.d.combinatorics_graph_exists_lem_480 r r h
  obtain ⟨μ, hμ⟩ := det_sum_exists_lem w.symm 1
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_prop_lem_938 (P := fun u => ∃ y ∈ CoreArithmeticNs3786 H Λ ⊤ μ, u * s = s * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ => by
    obtain ⟨i', d, e1, -, e2, matrix_linear_eq_lem_9940⟩ := s2.pass δ.d.toArtinGaloisNs636 s1 p q.1
    exact ⟨_, matrix_linear_mem_lem_2126 e2 (by rw [e1, hμ]; exact q.2) trivial, matrix_linear_eq_lem_9940 a⟩)
    (fun _ _ ⟨y, p, q⟩ ⟨y', p', q'⟩ => ⟨_, mul_mem p p', by rw [mul_assoc, q', ← mul_assoc, q, mul_assoc]⟩) a
  obtain ⟨v, v1, v', v2, rfl⟩ := sum_eq_lem_2458 δ.d.toArtinGaloisNs636 r core_arithmetic_le_lem_1694
  obtain ⟨k, linear_recurrence_eq_lem_486, w', linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := γ.x.abs_exists_lem_236 witt_subspace_eq_lem_2272
  obtain rfl : w' = w := AddEquiv.ext fun v => (LinearMap.congr_fun linear_recurrence_eq_lem_320 v).trans (witt_subspace_eq_lem_3180 v).symm
  obtain ⟨t, t1, rfl⟩ := δ.d.coreArithmeticDef_68 δ.top.d.two s1 (combinatorics_graph_mem_lem_60 ι γ.d.two (fun _ _ => trivial) linear_recurrence_eq_lem_486) s2
    fun i j f => (congrArg ι (linear_recurrence_eq_lem_500 i j f)).trans ι.map_zero
  obtain ⟨k', linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := matrix_linear_exists_lem_162 γ.d.toArtinGaloisNs636 linear_recurrence_eq_lem_486
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_exists_lem_1222 t1 v1
  rw [← one_mul g, ← linear_recurrence_eq_lem_372, mul_assoc]
  refine mul_mem linear_recurrence_eq_lem_486 ?_
  have f : (k' * g).map ι = z * t * (v' * u') := by
    rw [Matrix.map_mul, e, y2, ← matrix_linear_ne_zero_lem_38]
    simp only [← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 linear_recurrence_eq_lem_372, Matrix.map_one _ ι.map_zero ι.map_one, one_mul]
  have f1 : (k' * g).map ι ∈ G H Λ ⊤ := f ▸ mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_le_lem_2096 matrix_linear_mem_lem_1776) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t1)) (MatrixLinearNs2.matrix_linear_le_lem_2096 (mul_mem v2 c))
  generalize k' * g = g at f f1
  obtain ⟨g', g1, g2⟩ := matrix_linear_exists_lem_162 δ.d.toArtinGaloisNs636 f1
  have u0 : g * g⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun z => (isUnit_det_of_right_inverse g2).ne_zero
    ((ι.map_det g).symm.trans (by rw [z, map_zero])))
  obtain rfl : g' = g⁻¹.map ι := left_inv_eq_right_inv (mul_eq_one_comm.1 g2) (by
    rw [← Matrix.map_mul, u0, Matrix.map_one _ ι.map_zero ι.map_one])
  obtain ⟨d, rfl⟩ := matrix_linear_exists_lem_568 t1
  obtain ⟨a, a1, a', a2, m, m1, rfl, log_sum_prod_exists_lem⟩ := γ.x.matrix_linear_mem_of_mvpoly_poly_lem_134 (ν := 1) (core_arithmetic_eq_of_inj_lem_58 ι ι.injective (matrix_linear_mem_lem_466 δ.d.toArtinGaloisNs636 f1)) u0
    (fun i j k => (map_eq_zero ι).1 (matrix_linear_mem_lem_1222 f1 i j k)) (fun i j k => (map_eq_zero ι).1 (matrix_linear_mem_lem_1222 g1 i j k)) (Ne.isUnit fun z0 =>
      (δ.d.toArtinGaloisNs636.matrix_linear_prop_lem_1956 matrix_linear_mem_lem_1776 (mul_mem v2 c) ((MatrixLinearNs2.matrix_linear_exists_lem_478 t1).elim fun _ h => IsUnit.of_mul_eq_one _ h.2) fun i j k =>
        diagonal_apply_ne _ fun e => k (by rw [e])).ne_zero (by rw [← f]; exact (polynomial_rings_prop_of_mvpoly_poly_lem_858 ι g).symm.trans (by rw [z0, map_zero])))
  rw [Matrix.map_mul, Matrix.map_mul] at f
  have := (matrix_linear_eq_of_mvpoly_poly_lem_8 δ.d (combinatorics_graph_mem_lem_258 ι γ.d.two a1) (artin_galois_eq_lem_5362 ι m1.2) (Matrix.ext fun i j => by
    rw [MatrixLinearNs342, mul_diagonal, mul_diagonal, diagonal_mul]
    split_ifs with p q
    · rw [one_mul]
    · rw [map_apply, log_sum_prod_exists_lem i j (by
        rw [p, zero_dotProduct, Int.sign_zero, Ne, Int.sign_eq_zero_iff_zero]
        exact core_arithmetic_eq_lem_14434 (Λ := ⊤) γ.d.submodule_eq_lem_354 i q trivial), map_zero, mul_zero]
    all_goals rw [mul_zero, mul_zero]) (combinatorics_graph_mem_lem_258 ι γ.d.two a2) matrix_linear_mem_lem_1776 t1 (mul_mem v2 c) f).2.1
  exact mul_mem (mul_mem (MatrixLinearNs2.matrix_linear_le_lem_2096 a1) (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (γ.d.tor m1.2 m1.1.exists_right_inv.choose_spec (fun i j k =>
    (map_eq_zero ι).1 ((artinGaloisDef_934 this i j).trans (matrix_linear_mem_lem_1052 (Set.mem_singleton _) d i j k))) fun _ => trivial))) (MatrixLinearNs2.matrix_linear_le_lem_2096 a2)
theorem artin_galois_exists_lem_598 : CoreArithmeticNs1734.IsTotDegExistsPred4 := fun _ _ _ σ => σ.submoduleZmodDef_2.imp fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  sum_eq_zero_lem_152 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
