import Proofs.CoreArithmetic.PolynomialRingsNs882MonoEq66
import Proofs.MatrixLinear.TMatrixLinearEqPart5
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace MixedShimura.T
open Matrix PureShimura PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1610 PureShimura.MatrixLinearNs806.MatrixLinearNs812 CoreArithmeticNs3622 MixedShimuraBounds MixedShimuraBounds.PolynomialRingsNs882
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 PolynomialRingsNs410 ArtinGaloisNs818 MatrixLinearNs1734 MatrixLinearNs898)
open PureShimuraBounds.PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_le_of_abs_lem_8 polynomial_rings_le_lem_102)
open PureShimuraBounds.K (witt_subspace_le_lem_560 coreArithmeticDef_2880 polynomial_rings_le_of_abs_lem_2)
open MatrixLinearNs2372 (AbelianHeightsNs14)
open OptimalSubvarieties (zmodDef_96)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem matrix_linear_le_lem_2262 {D : PolynomialRingsNs280} (h : ArtinGaloisNs818 D Z) (l : Z ≤ Y) : ArtinGaloisNs818 D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => polynomial_rings_le_lem_1476 (h.2.2 i) l⟩
theorem matrix_linear_le_lem_362 {B : CoreArithmeticNs3622 g} (h : MatrixLinearNs2200 B Z) (l : Z ≤ Y) : MatrixLinearNs2200 B Y :=
  ⟨matrix_linear_le_lem_2262 h.1 l, matrix_linear_le_lem_2262 h.2.1 l, matrix_linear_le_lem_2262 h.2.2.1 l, fun i j k => polynomial_rings_le_lem_1476 (h.2.2.2 i j k) l⟩
theorem matrix_linear_iff_lem_1108 {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (tendstoDef_18 e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [core_arithmetic_eq_lem_24196]))
theorem matrix_sum_eq_lem_108 {n : ℕ} (b : Fin n → AbelianHeightsNs14 g ℤ) (a : IsPolynomialRingsEqPred490 n ℂ) (p q) : core_arithmetic_le_lem_14 ℂ b a p q = ∑ i, a i * b i p q := by
  simp [witt_subspace_eq_lem_3044, Matrix.sum_apply]
theorem matrix_linear_eq_lem_8934 {B : CoreArithmeticNs3622 g} {b} (e : B.ρ = core_arithmetic_le_lem_14 ℚ b) (h : MatrixLinearNs2200 B Z) (i p q) : PolynomialRingsNs410 Z (b i p q : ℂ) := by
  have := PureShimuraBounds.K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, matrix_linear_eq_lem_12418] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem matrix_linear_iff_of_submodule_lem_24 {D E : PolynomialRingsNs280} (ε : Fin D.n → Fin E.n) (z : ContainsSpecialLinear Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (matrix_linear_le_of_matrix_lem_2 : ∀ x y : IsPolynomialRingsEqPred490 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, MatrixLinearNs1734 Z α ∧ MatrixLinearNs898 E D α 0 ∧ ∀ y, submoduleMatrixMatrixDef_2 α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, submoduleMatrixMatrixDef_2 α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, submoduleMatrixMatrixDef_2, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ polynomial_rings_le_of_abs_lem_8 (by simpa using o) o, polynomial_rings_le_lem_102 o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, matrix_linear_le_of_matrix_lem_2]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(WittSubspaceNs26.submodule_eq_zero_lem_40 (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : CoreArithmeticNs3622 g} {B₂ : CoreArithmeticNs3622 (g + g)} {E₂ : PolynomialRingsNs280} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b' : Fin B'.CoreArithmeticNs3580.n → AbelianHeightsNs14 g ℤ} {b₂ : Fin B₂.CoreArithmeticNs3580.n → AbelianHeightsNs14 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem MatrixLinearNs2280.small (h : MatrixLinearNs2280 e e₂ b b' b₂ Λ) (ρ : B.ρ = core_arithmetic_le_lem_14 ℚ b) (ρ' : B'.ρ = core_arithmetic_le_lem_14 ℚ b') (ρ₂ : B₂.ρ = core_arithmetic_le_lem_14 ℚ b₂) (s : MatrixLinearNs2200 B Z) (s' : MatrixLinearNs2200 B' Z)
    (s₂ : MatrixLinearNs2200 B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => MixedShimuraBounds.core_arithmetic_le_lem_4240 (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := combinatorics_graph_eq_lem_462 (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, PolynomialRingsNs410 Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ polynomial_rings_le_of_abs_lem_8 (by simpa using o) o, polynomial_rings_le_lem_102 o]
  rw [w, matrix_linear_iff_lem_1108, matrix_linear_iff_lem_1108, matrix_linear_iff_lem_1108] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, PolynomialRingsNs410 (A 5 Z) (tendstoDef_18 B₂.e t (tendstoDef_18 e d d') j) := (matrix_linear_iff_lem_1108 _).2 ⟨fun j => mono_eq_lem_66 4 1 Z ▸ IsSubmoduleMatrixMatrixIffPred ((coreArithmeticDef_2880 z).abs_lt_lem_418 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => core_arithmetic_le_lem_14 ℂ b₂ t p.1 p.2) (fun p i => polynomial_rings_le_lem_1476 (matrix_linear_eq_lem_8934 ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, matrix_linear_eq_lem_5402, reindex_apply, submatrix_apply]
      generalize (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g).symm p.1 = p1
      generalize (OptimalSubvarieties.matrix_linear_eq_lem_9940 g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(matrix_sum_eq_lem_108 b a p1 p2).symm.subst (sum_eq_lem_42 z s.2.1.2.1.1 q.1.1 fun i => matrix_linear_eq_lem_8934 ρ s i _ _), polynomial_rings_le_lem_102 (o.trans (l 1)),
        polynomial_rings_le_lem_102 (o.trans (l 1)), (matrix_sum_eq_lem_108 b' a' p1 p2).symm.subst (sum_eq_lem_42 z s'.2.1.2.1.1 q.2.1 fun i => matrix_linear_eq_lem_8934 ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.lin_indep_inj_eq_lem_2 (Matrix.ext fun p p' => (matrix_sum_eq_lem_108 _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (matrix_sum_eq_lem_108 _ _ _ _).symm⟩) j,
    (matrix_linear_iff_lem_1108 _).2 ⟨fun j => polynomial_rings_le_lem_1476 (q.1.2 j) (l 5), fun j => polynomial_rings_le_lem_1476 (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem MatrixLinearNs2280.matrix_linear_exists_of_abs_lem_6 (h : MatrixLinearNs2280 e e₂ b b' b₂ Λ) (a₀ : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (s₂ : ArtinGaloisNs818 E₂ Z)
    (s : ArtinGaloisNs818 B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.ArtinGaloisNs1668 U y) (d : E₂.SchemesCurvesNs30 U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.SchemesCurvesNs30 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := matrix_linear_le_lem_2338 B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (matrix_linear_exists_lem_470 E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 x.lv x.complex_analytic_eq_lem_634 t o).1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((x.core_arithmetic_le_lem_6338 E₂ _ _ o').2.1 N).1 (WittSubspaceNs26.matrix_linear_eq_lem_7278 t d)
  have sp : MatrixLinearNs1724 _ (F (F Z) * N ^ 2) := MatrixLinearNs160.computable_le_lem_16 core_arithmetic_eq_lem_15176 o' fun i => Submodule.subset_span ⟨(core_arithmetic_eq_lem_15176.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (matrix_linear_exists_lem_470 E₂ _ (matrix_linear_le_lem_2262 s₂ (core_arithmetic_le_lem_4074 matrixLinearDef_1292 Z).le)).2.1 _ _ N v q o' core_arithmetic_eq_lem_15176 j i⟩
  obtain ⟨N', nb, deriv_norm_integral_le_lem_2⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (MatrixLinearNs1450.propIndicator sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ _).symm, fun i => MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (hA i) v⟩))).1 _
    (h.artin_galois_le_lem_2990.matrix_linear_prop_lem_2132 (fun w => by rw [matrix_iff_lem_74, h.matrix_linear_le_of_matrix_lem_2]) (h.matrix_linear_mem_lem_2454 a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.polynomial_rings_eq_lem_90 a₀.G.f.val_fld_574 a₀.G.f.val_fld_4024 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := core_arithmetic_le_lem_5572 matrixLinearDef_1292 (Nat.zero_le 4) Z
    have z : ContainsSpecialLinear (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (MixedShimuraBounds.core_arithmetic_le_lem_4240 u Z).trans (artin_galois_le_lem_1066 matrixLinearDef_1292 4 Z)
    have : PureShimuraBounds.K.CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : PureShimuraBounds.K.CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) N 0 := ⟨n.trans l⟩
    have : PureShimuraBounds.K.CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : PureShimuraBounds.K.CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : PureShimuraBounds.K.CoreArithmeticNs1070 (witt_subspace_le_lem_560 z) (F (F Z)) 0 := ⟨core_arithmetic_le_lem_5572 matrixLinearDef_1292 (m := 2) (by omega) Z⟩
    exact (polynomial_rings_le_of_abs_lem_2 z _).trans (((MixedShimuraBounds.core_arithmetic_le_lem_4240 (by omega) _).trans (matrixLinearDef_1292.le _)).trans (core_arithmetic_le_lem_6324 matrixLinearDef_1292 le_rfl))
  convert WittSubspaceNs26.matrix_linear_eq_lem_7278 i deriv_norm_integral_le_lem_2 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (submoduleDef_162 γ⁻¹), show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
theorem matrix_linear_exists_lem_1298 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (matrix_linear_le_lem_2338 : PureShimuraBounds.MatrixLinearNs1876.IsCoreArithmeticExistsPred210) (matrixLinearDef_1292 : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (p : MatrixLinearStruct24 e) (p₂ : MatrixLinearStruct24 e₂) (s : MatrixLinearNs2200 B Z) (s' : MatrixLinearNs2200 B' Z)
    (s₂ : MatrixLinearNs2200 B₂ Z) (t : ArtinGaloisNs818 E₂ Z) (G : MatrixLinearNs1520 E₂.n) : ∃ U : MatrixLinearNs1520 B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.ArtinGaloisNs1668 G y → E₂.SchemesCurvesNs30 G N → ∃ N' ≤ F^[5] Z, B₂.E.SchemesCurvesNs30 U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), ConvexMeasureNs1540 (B := B₂) (𝔥, U) (zmodDef_96 x.1 x'.1, card_abs_prod_le_lem e x.2 x'.2) ↔ CoreArithmeticNs6 B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := matrix_linear_exists_lem_520 B.sum_prod_eq_lem_184
  obtain ⟨b', ρ', m'⟩ := matrix_linear_exists_lem_520 B'.sum_prod_eq_lem_184
  obtain ⟨b₂, ρ₂, m₂⟩ := matrix_linear_exists_lem_520 B₂.sum_prod_eq_lem_184
  obtain ⟨Λ, h⟩ := matrix_linear_exists_lem_1076 p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.matrix_linear_exists_of_abs_lem_6 a x matrix_linear_le_lem_2338 matrixLinearDef_1292 matrix_linear_exists_lem_470 t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, log_sum_prod_exists_lem⟩ := (OptimalSubvarieties.LT.CoreArithmeticNs2556.matrix_linear_iff_lem_672 _ _).1 u.1
  refine and_congr ((matrix_linear_mem_lem_328 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (matrix_linear_mem_lem_328 B m1) (matrix_linear_mem_lem_328 B' log_sum_prod_exists_lem))).symm))
    (and_congr h.artin_galois_le_lem_2990.core_arithmetic_prop_lem_12 ?_)
  rw [h.IsMatrixLinearLePred a.l m1 log_sum_prod_exists_lem, ← matrix_iff_lem_74]
  exact h.artin_galois_le_lem_2990.convex_measure_mem_lem_12

end MixedShimura.T
