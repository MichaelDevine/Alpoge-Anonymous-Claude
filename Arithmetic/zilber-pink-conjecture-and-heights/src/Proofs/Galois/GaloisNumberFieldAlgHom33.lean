module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Galois.GaloisNumberFieldAlgHomLe61
public import Proofs.Metric.DistLogNnreal11
public import Proofs.General.LogLt4
public import Proofs.Measure.MeasureLinIndepZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs34
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_list_lem_3 (w : AuxNs1686 L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (aux_sym_1797 → aux_sym_8728 w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [aux_sym_9332]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem of_alg_hom_nnreal_lem_29 (w : AuxNs1686 L) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3532 sc q a) : Eqv fun E => w.aux_sym_8035 J E := by
  unfold AuxNs1686.aux_sym_8035 aux_sym_4518
  exact of_list_lem_3 w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem eq_of_alg_hom_nnreal_lem_5 (w : AuxNs1686 L) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3532 sc q a) {X X' : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') {Γ : Type} (f : aux_sym_8728 w.D q → Γ) :
    aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W (f ∘ X)) = aux_sym_6129 (w.aux_sym_8035 J X') (aux_sym_9505 w.W (f ∘ X')) :=
  Eqv.aux_sym_4277 (x := fun E => w.aux_sym_8035 J E) (y := fun E : aux_sym_1797 → aux_sym_8728 w.D q => aux_sym_9505 w.W (f ∘ E)) (of_alg_hom_nnreal_lem_29 w J)
    (fun g E hE => aux_sym_7913 g (hE.1.comp f)) hX' hX

theorem alg_hom_card_le_of_nnreal_lem (w : AuxNs1686 L) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3532 sc q a) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    aux_sym_2804 (w.aux_sym_8035 J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold AuxNs1686.aux_sym_8035
  refine (GaloisNumberFieldNs129.le_of_finset_lem_146 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => AuxNs1686.AuxNs3805.aux_sym_9458 w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem alg_hom_card_le_of_nnreal_lem_2 (w : AuxNs1686 L) {sc sc' : AuxStruct286} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.AuxNs3532 sc q a) (J' : w.AuxNs3532 sc' q' a) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {X' : aux_sym_1797 → aux_sym_8728 w.D q'} (hX : AuxNs2909 X) (hX' : AuxNs2909 X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (aux_sym_7719 : 100 * sc'.e * sc'.T ≤ 1) :
    aux_sym_2804 (w.aux_sym_8035 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9320 : ∀ τ', aux_sym_2804 ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J τ') hX
    have h2 := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J' τ') hX'
    have h3 := AuxNs1686.AuxNs3805.aux_sym_9458 w (J τ') hX
    have h4 : aux_sym_2804 ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (aux_sym_6881 _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : aux_sym_2804 ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : integralNnrealFinsetDef sc'.n (a τ') (a τ') = integralNnrealFinsetDef sc.n (a τ') (a τ') := by rw [hn]
      have aux_sym_10106 := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold AuxNs1686.aux_sym_8035
  refine (GaloisNumberFieldNs129.le_of_finset_lem_146 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => aux_sym_9320 τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aux_le_lem_4853 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    aux_sym_9833.aux_sym_2300 x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_26069 : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (h_step_26069 ▸ hx)
  have hb := aux_sym_9833.aux_le_lem_1358 hx0 hx2
  have h_step_14262 : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold aux_sym_9833.aux_sym_2300
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs34
