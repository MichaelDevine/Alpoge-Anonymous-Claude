import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.PolynomialRingsNs1764
open PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170 Matrix
open PureShimuraBounds (MatrixLinearNs898 ContainsSpecialLinear PolynomialRingsNs712 IsArtinGaloisEqPred1512)
variable {D D' E E' : PolynomialRingsNs280} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem matrix_linear_eq_lem_6606 (h : MatrixLinearStruct24 e) (x y : IsPolynomialRingsEqPred490 D.n ℚ) (x' y' : IsPolynomialRingsEqPred490 D'.n ℚ) :
    card_abs_prod_le_lem e x x' ⬝ᵥ matrix_linear_mem_lem_2370 E.L ℚ *ᵥ card_abs_prod_le_lem e y y' = x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ y + x' ⬝ᵥ matrix_linear_mem_lem_2370 D'.L ℚ *ᵥ y' := by
  rw [L.matrix_linear_eq_lem_12614, L.matrix_linear_eq_lem_12614, L.matrix_linear_eq_lem_12614, h.1, h.1, core_arithmetic_eq_of_matrix_lem_746, trace, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [diag_apply, matrix_linear_eq_lem_4802, fromBlocks_apply₁₁, fromBlocks_apply₂₂, trace]
theorem prod_eq_lem_8 {e' : Fin D.n ⊕ Fin E.n ≃ Fin E'.n} (h : MatrixLinearStruct24 e) (h' : MatrixLinearStruct24 e') :
    ∃ U : MatrixLinearNs1520 E'.n, E'.Sub U ∧ E'.SchemesCurvesNs30 U 2 ∧ ∀ a b c, card_abs_prod_le_lem e' a (card_abs_prod_le_lem e b c) ∈ matrixLinearDef_666 U ↔ a = b := by
  obtain ⟨U, m⟩ : ∃ U : MatrixLinearNs1520 E'.n, ∀ a b c, card_abs_prod_le_lem e' a (card_abs_prod_le_lem e b c) ∈ U ↔ a = b :=
    ⟨LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ fun i => e' (.inl i)) (LinearMap.funLeft ℚ ℚ fun i => e' (.inr (e (.inl i)))), fun a b c => by
      simp only [LinearMap.mem_eqLocus, funext_iff, LinearMap.funLeft_apply, CoreArithmeticNs170.matrix_linear_eq_lem_8066, CoreArithmeticNs170.matrix_linear_exists_lem_1056]⟩
  have o : ∀ {α : Type} (z : IsPolynomialRingsEqPred490 E'.n α), ∃ a b c, z = card_abs_prod_le_lem e' a (card_abs_prod_le_lem e b c) := fun z => by
    obtain ⟨a, y, rfl⟩ := abs_exists_lem_418 (e := e') z
    obtain ⟨b, c, rfl⟩ := abs_exists_lem_418 (e := e) y
    exact ⟨a, b, c, rfl⟩
  refine ⟨U, fun x p x' p' => ?_, ⟨two_pos, fun z => ?_⟩, fun a b c => ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := o x
    obtain ⟨a', b', c', rfl⟩ := o x'
    rw [h'.1, abs_eq_lem_874, h.1, abs_eq_lem_874, m, (m _ _ _).1 p, (m _ _ _).1 p']
  · obtain ⟨a, b, c, rfl⟩ := o z
    have k : ∀ a b c, submoduleDef_248 (card_abs_prod_le_lem e' a (card_abs_prod_le_lem e b c)) = card_abs_prod_le_lem e' (submoduleDef_248 a) (card_abs_prod_le_lem e (submoduleDef_248 b) (submoduleDef_248 c)) := fun a b c =>
      (matrix_linear_eq_lem_12088 Int.cast).trans (congrArg _ (matrix_linear_eq_lem_12088 Int.cast))
    refine ⟨card_abs_prod_le_lem e' (a + b) (card_abs_prod_le_lem e (a + b) (c + c)), by rw [k, m], fun x p => ?_⟩
    obtain ⟨a', b', c', rfl⟩ := o x
    rw [show _ - _ = card_abs_prod_le_lem e' (submoduleDef_248 a - submoduleDef_248 b) (card_abs_prod_le_lem e (submoduleDef_248 b - submoduleDef_248 a) 0) from funext fun i => by
      obtain ⟨j | j, rfl⟩ := e'.surjective i
      · simp [submoduleDef_248, CoreArithmeticNs170.matrix_linear_eq_lem_8066]; ring
      · obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp [submoduleDef_248, CoreArithmeticNs170.matrix_linear_eq_lem_8066, CoreArithmeticNs170.matrix_linear_exists_lem_1056] <;> ring, matrix_linear_eq_lem_6606 h', matrix_linear_eq_lem_6606 h, (m _ _ _).1 p]
    simp only [sub_dotProduct, zero_dotProduct]
    ring
  · simp only [L.matrix_linear_iff_lem_1258, matrix_linear_eq_lem_12088, m]
    exact ⟨fun k => funext fun i => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_sub]; exact sub_eq_zero.2 (congrFun (k φ) i)), fun k φ => by rw [k]⟩
theorem mvpoly_poly_nat_deg_iff_lem {α : Matrix (Fin D'.n) (Fin D.n) ℚ} (h : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) (k : ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + 0 ∈ D'.X) :
    MatrixLinearNs898 D D' α 0 := by
  refine ⟨h, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, k⟩
  have b : D'.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D'.submoduleDef_14 0 ≤ ⊥) u), mulVec_zero]
theorem matrix_linear_le_lem_110 {R : ℕ} (b : ContainsSpecialLinear R) (p : Prop) [Decidable p] : PureShimuraBounds.PolynomialRingsNs410 R (if p then 1 else 0 : ℚ) := by
  have : 1 ≤ R := le_trans (by decide) b
  split_ifs
  exacts [by simpa using PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (K := ℚ) (c := 1) (by simpa using this) this, PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_102 this]
theorem inf_place_exists_lem (y : IsPolynomialRingsEqPred490 D.n ℝ) : submoduleMatrixMatrixDef_2 (1 : CoreArithmeticNs1920 D.n ℚ) *ᵥ y + 0 = y := by simp [submoduleMatrixMatrixDef_2]
theorem matrix_eq_lem_924 (h : MatrixLinearStruct24 e) : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, MatrixLinearNs898 E D' α 0 ∧ (∀ R, ContainsSpecialLinear R → PureShimuraBounds.MatrixLinearNs1734 R α) ∧
    ∀ x x', submoduleMatrixMatrixDef_2 α *ᵥ card_abs_prod_le_lem e x x' + 0 = x' := by
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin D'.n) (Fin E.n) ℚ, ∀ i j, α i j = if e (.inr i) = j then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ x x', α *ᵥ card_abs_prod_le_lem e x x' = x' := fun x x' => funext fun i => by simp [a, mulVec, dotProduct, CoreArithmeticNs170.matrix_linear_exists_lem_1056]
  have k' : ∀ x x', submoduleMatrixMatrixDef_2 α *ᵥ card_abs_prod_le_lem e x x' + 0 = x' := fun x x' => funext fun i => by
    simp [a, submoduleMatrixMatrixDef_2, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ), CoreArithmeticNs170.matrix_linear_exists_lem_1056]
  refine ⟨α, mvpoly_poly_nat_deg_iff_lem (fun x => ext_iff_mulVec.2 fun z => ?_) fun y u => ?_, fun R b i j => a i j ▸ matrix_linear_le_lem_110 b _, k'⟩
  · obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 (e := e) x
    obtain ⟨z, z', rfl⟩ := abs_exists_lem_418 (e := e) z
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, abs_eq_lem_874, k, k, k]
  · obtain ⟨x, x', rfl⟩ := abs_exists_lem_418 (e := e) y
    rw [k']
    exact ((h.2.1 _ _).1 u).2
open PureShimuraBounds.K
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R : ℕ} (b : ContainsSpecialLinear R) {κ ι a c d : Type} [Fintype κ] [Fintype ι] [Fintype a] [Fintype c] [Fintype d]
include g b
theorem supp_prod_exists_of_card_lem (n1 : Fintype.card κ ≤ R) (polynomial_rings_not_lem_24 : Fintype.card ι ≤ R) (convexMeasureDef_106 : Fintype.card a ≤ R) (polynomial_rings_le_lem_1608 : Fintype.card c ≤ R) (polynomial_rings_le_lem_1756 : Fintype.card d ≤ R)
    (α : ι → κ →₀ ℕ) (n : ∀ i k, α i k ≤ R) {H : (κ × d → ℂ) → Prop} {G : (d → ℂ) × (a → ℂ) → Prop} {G' : (d → ℂ) × (c → ℂ) → Prop}
    (h : IsArtinGaloisEqPred1512 R H) (k : IsArtinGaloisEqPred1512 R G) (k' : IsArtinGaloisEqPred1512 R G') : IsArtinGaloisEqPred1512 (F^[40] R) fun z : (ι × a → ℂ) × (c → ℂ) => ∃ (u : κ → ℂ) (v : d → ℂ) (w : a → ℂ),
      H (fun i => u i.1 * v i.2) ∧ G (v, w) ∧ G' (v, z.2) ∧ ∀ i, z.1 i = (∏ k ∈ (α i.1).support, u k ^ α i.1 k) * w i.2 := by
  have := MatrixLinearNs502.coreArithmeticDef_1832 CoreArithmeticNs186.core_arithmetic_eq_lem_8224 g b
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card ι) 0 := ⟨polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card a) 0 := ⟨convexMeasureDef_106⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card c) 0 := ⟨polynomial_rings_le_lem_1608⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card d) 0 := ⟨polynomial_rings_le_lem_1756⟩
  have : ∀ i k, CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (α i k) 0 := fun i k => ⟨n i k⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) h).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) k).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) k').comp
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_1832 g b) 40
theorem matrix_linear_exists_of_card_lem_2 (n1 : Fintype.card κ ≤ R) (polynomial_rings_le_lem_1608 : Fintype.card c ≤ R) {G : (κ → ℂ) × (c → ℂ) → Prop} (k : IsArtinGaloisEqPred1512 R G) :
    IsArtinGaloisEqPred1512 (F^[9] R) fun x => ∃ y, G (x, y) := by
  have := MatrixLinearNs502.coreArithmeticDef_1832 CoreArithmeticNs186.core_arithmetic_eq_lem_8224 g b
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card κ) 0 := ⟨n1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_1832 g b) (Fintype.card c) 0 := ⟨polynomial_rings_le_lem_1608⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_1832 g b) k).comp
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_1832 g b) 9
end MixedShimuraBounds.PolynomialRingsNs1764
