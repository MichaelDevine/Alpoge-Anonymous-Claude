import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.PolynomialRings.PolynomialRingsNs16MatrixEq1402
import Proofs.MatrixLinear.MatrixLinearNs1292MvpolyPolySupp
import Proofs.PolynomialRings.ArtinGaloisNs2270SubmoduleEq242
import Proofs.MatrixLinear.MatrixLinearNs1868Le4
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces
namespace ProjectiveVarieties.MatrixLinearNs1868
variable {N n d a b e e' : ℕ} {L : Type} [Field L] {I I' : Ideal (CombinatoricsGraphNs8 N L)}

theorem polynomial_rings_eq_lem_5980 {k : Type} [Field k] (h : IsModel n d a b I) {φ : L →+* k} {x : Fin N → k} (o : ArtinGaloisNs2186 I φ x) {s : k} (z : s ≠ 0) : ArtinGaloisNs2186 I φ (s • x) := by
  refine ⟨smul_ne_zero z o.1, fun f hf => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 o.1
  obtain ⟨e, he⟩ := (h.cut f).1 hf l
  have : Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} ≤ RingHom.ker (eval₂Hom φ (s • x)) := Ideal.span_le.2 fun g q => by
    show eval₂ φ (s • x) g = 0
    rw [PolynomialRingsNs16.matrix_eq_lem_1402 φ s x q.2, o.2 g q.1, mul_zero]
  have q : eval₂ φ (s • x) (X l ^ e * f) = 0 := this he
  rw [eval₂_mul, eval₂_pow, eval₂_X] at q
  exact (mul_eq_zero.1 q).resolve_left (pow_ne_zero _ (mul_ne_zero z hl))

theorem fourCycleEndpoints (vb : IsLinIndepMatrixDetIffPred) {O : ValuationSubring L} {γ γ' : polynomialRingsDef_1168 N n a L} {D₁ D₂ c₀ : L} {M : Matrix (Fin N) (Fin N) O}
    (can : WittSubspaceNs614 n a b e I γ) (matrix_linear_eq_of_inj_lem_58 : WittSubspaceNs614 n a b e' I' γ') (finrankDef_12 : IsModel n d a b I') (hγ : ∀ l S α, (γ l S).coeff α ∈ O)
    (h1 : MatrixLinearExpansionNs n a b O D₁ I) (h2 : ∀ (L' : Type) [Field L'] (φ : L →+* L') (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → ArtinGaloisNs2186 I' φ x →
      (∀ i, x i ∈ O') → (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D₂) ≤ O'.valuation (eval₂ φ x (γ' l S)))
    (u : ∃ i j, IsUnit (M i j)) (r : PolynomialRingsNs958 e e' I I' γ γ' (RingHom.id L) (M.map O.subtype) c₀) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨i, j, u⟩ := u
  obtain ⟨k, _, φ, O', x, hO, o, hx, h1⟩ := h1.2 (fun j => M i j) (fun j => (M i j).2) ⟨j, (O.valuation_eq_one_iff _).1 u⟩
  have mem : ∀ z ∈ O, φ z ∈ O' := fun z h => ValuationSubring.mem_comap.1 (by rw [hO]; exact h)
  obtain ⟨w₀, _, li, sp, -⟩ := can.2 k φ x o.1 o.2
  obtain ⟨w, S, hS, hw⟩ := MatrixLinearNs1292.matrix_det_exists_of_lin_indep_lem_2 O' li
  obtain ⟨hS', h_eq_hyp_3382⟩ := MatrixLinearNs1292.lin_indep_matrix_eq_lem O'.subtype hS
  have fr : IsFrame I φ x fun i j => O'.subtype (w i j) := ⟨h_eq_hyp_3382, by rw [MatrixLinearNs1292.artin_galois_le_of_submodule_sum_lem h_eq_hyp_3382 hw]; exact sp⟩
  obtain ⟨c, -, v⟩ := ((vb N n a e L k γ φ x _).2.2 b I can).2 o fr
  replace r := r k φ x fun i j => O'.subtype (w i j)
  rw [RingHom.comp_id] at r
  obtain ⟨matrix_linear_le_lem_2040, -, v1⟩ := r o fr
  refine val_le_lem_4 hO ?_
  rw [map_mul φ, map_pow φ]
  refine low vb O' matrix_linear_eq_of_inj_lem_58 (v1 c v) (fun i j => ?_) (up vb O' can (fun l S α => mem _ (hγ l S α)) o.1 hx hS' v) matrix_linear_le_lem_2040.1 i h1
    fun s z => h2 k φ O' _ hO (polynomial_rings_eq_lem_5980 finrankDef_12 matrix_linear_le_lem_2040 z)
  show ∑ t, φ (M j t) * (w i t : k) ∈ O'
  exact sum_mem fun t _ => mul_mem (mem _ (M j t).2) (w i t).2

open ArtinGaloisNs2270 in
theorem ideal_exists_of_prime_lem (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) (st : IsIdealIffPred12) (mv : IsIdealMatrixIffPred) (polynomial_rings_eq_of_matrix_lem_166 : IsIdealExistsPred30) (vb : IsLinIndepMatrixDetIffPred) (mvpoly_poly_tot_deg_exists_lem_18 : IsIdealExistsPred32) : IsIdealExistsPred42 := by
  intro N n d a b L _ O D I g matrix_linear_eq_lem_4104 hD m' n' norm_sum_eq_lem_28
  rcases isEmpty_or_nonempty (Fin N) with _ | ⟨⟨l⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  obtain ⟨e, γ, can, hγ, lo⟩ := norm_sum_eq_lem_28.1
  obtain ⟨e', γ', matrix_linear_eq_of_inj_lem_58, hγ', lo'⟩ := n'.1
  obtain ⟨t, M, hM, IsArtinGaloisEventuallyPred10⟩ := deriv_val_exists_of_mvpoly_poly_lem O l g
  obtain ⟨t', M', hM', h_step_hyp_45524⟩ := deriv_val_exists_of_mvpoly_poly_lem O l g⁻¹
  have m : IsModel n d a b (move g I) := (polynomial_rings_eq_of_matrix_lem_166 N n a b L _ g).2 d m'
  obtain ⟨c₀, r⟩ := mvpoly_poly_tot_deg_exists_lem_18 N n d a b e e' L L (RingHom.id L) _ I γ γ' (submodule_eq_lem_242 t g) can matrix_linear_eq_of_inj_lem_58 (by rwa [matrix_linear_eq_lem_6424 st m])
    (by rw [matrix_linear_eq_lem_6424 st m, matrix_linear_eq_lem_6424 st m', polynomial_rings_eq_of_ideal_lem_28 artin_galois_le_lem_2234 mv m'])
  obtain ⟨c₁, r'⟩ := mvpoly_poly_tot_deg_exists_lem_18 N n d a b e' e L L (RingHom.id L) I _ γ' γ (submodule_eq_lem_242 t' g⁻¹) matrix_linear_eq_of_inj_lem_58 can (by rwa [matrix_linear_eq_lem_6424 st m']) (by
    rw [matrix_linear_eq_lem_6424 st m, matrix_linear_eq_lem_6424 st m', polynomial_rings_eq_of_ideal_lem_28 artin_galois_le_lem_2234 mv m, (mv N L _ g).2.2.1, mul_inv_cancel, (mv N L _ g).1])
  have h0 := fourCycleEndpoints vb can matrix_linear_eq_of_inj_lem_58 m' hγ norm_sum_eq_lem_28 lo' IsArtinGaloisEventuallyPred10 (hM ▸ r)
  have h1 := fourCycleEndpoints vb matrix_linear_eq_of_inj_lem_58 can m hγ' n' lo h_step_hyp_45524 (hM' ▸ r')
  have pr : (submodule_eq_lem_242 t' g⁻¹).val * (submodule_eq_lem_242 t g).val = ((t' : L) * t) • (1 : Matrix (Fin N) (Fin N) L) := by simp [submodule_eq_lem_242, smul_smul, mul_comm]
  have la : (t' : L) * t ∈ O := by
    have := congrFun (congrFun pr l) l
    rw [← hM, ← hM', ← Matrix.map_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this ▸ ((M' * M) l l).2
  obtain ⟨k, _, φ, x, o⟩ := core_arithmetic_nonempty_lem st m l
  obtain ⟨w, c, li, sp, c0, v⟩ := can.2 k _ x o.1 o.2
  replace r := r k φ
  replace r' := r' k φ
  rw [RingHom.comp_id] at r r'
  obtain ⟨matrix_linear_le_lem_2040, f1, v1⟩ := r x w o ⟨li, sp⟩
  obtain ⟨polynomial_rings_le_lem_1078, f2, v2⟩ := r' _ _ matrix_linear_le_lem_2040 f1
  have v3 := v2 _ (v1 c v)
  have sc : ∀ y : Fin N → k, ((submodule_eq_lem_242 t' g⁻¹).val.map φ).mulVec (((submodule_eq_lem_242 t g).val.map φ).mulVec y) = φ ((t' : L) * t) • y := fun y => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, pr, Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_one _ (map_zero φ) (map_one φ),
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have matrix_linear_le_lem_1238 := ((vb N n a e L k γ _ x w).2.2 b _ can).1 c (φ ((t' : L) * t)) v
  have q := (vb N n a e L k γ φ _ _).2.1 polynomial_rings_le_lem_1078.1 f2.1 _ (φ ((t' : L) * t) ^ b * c) v3 (by simpa only [sc] using matrix_linear_le_lem_1238)
  rw [← mul_assoc, mul_left_inj' c0, ← map_mul, ← map_pow] at q
  replace q := φ.injective q
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero matrix_linear_eq_lem_4104.ne'
  obtain ⟨z₀, h0⟩ := (O.valuation_le_iff _ _).1 h0
  obtain ⟨z₁, h1⟩ := (O.valuation_le_iff _ _).1 h1
  rw [one_mul] at h0
  rw [one_pow, mul_one] at h1
  refine ⟨t, fun i j => ?_⟩
  have e1 : (t : L) * g.val i j = M i j := (congrFun (congrFun hM i) j).symm
  have e2 : (t' : L) * (g⁻¹).val i j = M' i j := (congrFun (congrFun hM' i) j).symm
  have matrix_linear_eq_lem_9940 : D ^ (a * (n + 1) + b.succ + 1) * (t : L)⁻¹ = z₀ * z₁ * ((t' : L) * t) ^ b * t' := by
    rw [mul_inv_eq_iff_eq_mul₀ t.ne_zero, pow_succ, ← h0]
    rw [pow_succ] at q
    linear_combination (z₀ : L) * z₁ * q - (z₀ : L) * c₀ * h1
  rw [e1, matrix_linear_eq_lem_9940, mul_assoc, e2]
  exact ⟨(M i j).2, mul_mem (mul_mem (mul_mem z₀.2 z₁.2) (pow_mem la b)) (M' i j).2⟩

end ProjectiveVarieties.MatrixLinearNs1868

namespace ProjectiveVarieties

theorem polynomial_rings_eq_lem_7196 : CoreArithmeticNs14 → IsIdealExistsPred42 := fun o => MatrixLinearNs1868.ideal_exists_of_prime_lem o.subst o.sat o.move o.val_fld_2112 o.val_fld_4396 o.ratio

end ProjectiveVarieties
