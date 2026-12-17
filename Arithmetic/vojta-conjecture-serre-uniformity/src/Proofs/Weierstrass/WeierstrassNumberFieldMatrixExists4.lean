module
public import Proofs.NumberField.NumberFieldPlaceMatrixEq14
public import Proofs.NumberField.NumberFieldPlaceMatrixEq15
public import Proofs.NumberField.NumberFieldPlaceValuationEq7
public import Proofs.NumberField.NumberFieldMatrixFinrankMem3
public import Proofs.NumberField.NumberFieldValuationMatrixEq4
public import Proofs.Galois.GaloisIntermediateFieldNumberField34
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq22
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq24
public import Proofs.Weierstrass.WeierstrassGaloisNumberField22
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldLe7
public import Proofs.Weierstrass.WeierstrassGaloisNumberField21
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero8
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq11

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_22916

variable {p : ℕ} [Fact p.Prime]

lemma matrix_zmod_exists_of_alg_hom_lem {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (aux_sym_7719 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs2996 e σ X := by
  have hmem : ∀ v, ∃ u, e u =
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) := fun v => by
    refine AddMonoidHom.mem_range.mp (aux_sym_7719 _ ?_)
    have aux_sym_6589 : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [← map_nsmul, ← map_nsmul, aux_sym_6589, map_zero, map_zero]
  choose f hf using hmem
  have aux_sym_1264 : ∀ a b, f (a + b) = f a + f b := fun a b => he (by simp only [hf, map_add])
  let g : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' f aux_sym_1264
  refine ⟨LinearMap.toMatrix' (g.toZModLinearMap p), fun v => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact (hf v).symm

lemma zmod_ne_of_matrix_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

lemma iff_of_matrix_det_lem_4 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (k : ℕ) : X₁ ^ k = 1 ↔ X₂ ^ k = 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  have hk : ψ * X₁ ^ k = X₂ ^ k * ψ := (show SemiconjBy ψ X₁ X₂ from h).pow_right k
  constructor
  · intro h1
    apply hu.mul_right_cancel
    rw [← hk, h1, mul_one, one_mul]
  · intro h2
    apply hu.mul_left_cancel
    rw [hk, h2, one_mul, mul_one]

lemma zmod_ne_of_matrix_det_lem_3 {ψ X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hψ : ψ.det ≠ 0) (h : ψ * X₁ = X₂ * ψ) (h₂ : ∀ s : ZMod p, X₂ ≠ s • 1) :
    ∀ s : ZMod p, X₁ ≠ s • 1 := by
  have hu : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).mpr (isUnit_iff_ne_zero.mpr hψ)
  rintro s rfl
  apply h₂ s
  apply hu.mul_right_cancel
  rw [← h, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]

end h_step_22916

section AuxStruct289

lemma of_number_field_lem_90 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
    {w : HeightOneSpectrum (𝓞 L)} {g g' : ℝ} (h : auxDef_1645 p A N ρ j₁ j₂ w g) (hg : g' ≤ g) :
    auxDef_1645 p A N ρ j₁ j₂ w g' := by
  unfold auxDef_1645 at *
  have : (N : ℝ) * g' ≤ N * g := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)
  linarith

private lemma aux_le_lem_6837 {p : ℕ} (hp : 100 ≤ p) : 3 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = p := by
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  by_contra h
  rw [not_le] at h
  have hlt : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < 3 ^ 4 := pow_lt_pow_left₀ h hy (by norm_num)
  have hp' : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [h4] at hlt
  norm_num at hlt
  linarith

private lemma aux_le_lem_9375 {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ auxDef_7919 p := by
  unfold auxDef_7919
  have h3 := aux_le_lem_6837 hp
  have hl := Nat.lt_floor_add_one ((p : ℝ) ^ (1 / 4 : ℝ) / 3)
  have hf : 1 ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hf' : (1 : ℝ) ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ := by exact_mod_cast hf
  linarith

private lemma aux_le_lem_2699 {p : ℕ} (hp : 37 ≤ p) :
    (p : ℝ) ^ (1 / 4 : ℝ) / 18 ≤ auxDef_8261 p := by
  unfold auxDef_8261
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hle : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hy : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by positivity
  linarith

end AuxStruct289

theorem aux_lem_11177 (h_step_39162 : aux_sym_3910) (h_step_33728 : numberFieldFinrankIdealDef_25)
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_30556 : zmodComplexDef_7) (h_step_23143 : valuationMvpolyPolyDef_2)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    (h_step_35325 : matrixDetZmodDef_7) (h_step_9927 : matrixDetTraceDef_11) : auxDef_7678 := by
  intro h_step_51950 F _ _ W₁ W₂ p M hΔ₁ h_step_12010 h_step_10567 hpp h_step_7970 hM1 hMp h_step_4319
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
  obtain ⟨L, _, _, _, _, _, ι, ζ, W, e, τ, h_step_30850, aux_sym_6200, hζ, hι, -, hbasis, h_step_6662, hcyc, hlift⟩ :=
    h_step_39162 F W₁ W₂ σ₀ p hΔ₁ h_step_12010 hp
  subst h_step_30850 aux_sym_6200
  let P : ∀ i, aux_decl_720 F L (W i) p ι ζ := fun i =>
    { e := e i, aux_sym_8880 := (hbasis i).1, fld_1920 := (hbasis i).2, τ := τ i,
      lattice := h_step_6662 i, cyclotomic := fun σ X hX => hcyc σ i X hX }
  obtain ⟨ψ, h_step_43690, hψ⟩ := matrix_det_ne_zero_of_weierstrass_lem_6 (L := L) h_step_4319 (e 0) (e 1)
    (hbasis 0).1 (hbasis 1).1 (hbasis 0).2 (hbasis 1).2
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := h_step_51950 p ψ.det hp h_step_43690
  obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n m R hR ψ rfl
  obtain ⟨Λ₀, h_step_46987, h_step_13602, -⟩ := h_step_6662 0
  obtain ⟨Λ₁, h_step_23900, hτ₁, -⟩ := h_step_6662 1
  rw [hι] at h_step_46987 h_step_23900
  have h_step_12408 : R ψ (τ 0) (τ 1) ≠ 0 := ne_zero_of_matrix_det_lem_9 hR ψ rfl (τ 0) (τ 1)
    (of_weierstrass_matrix_lem_5 (W 0) (W 1) σ₀ h_step_10567 Λ₀ Λ₁ h_step_46987 h_step_23900 (τ 0) (τ 1) h_step_13602 hτ₁)
  have h_step_22640 : ρ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hρ
    exact h_step_12408 hρ.symm
  have h_step_47478 : ∀ i (σ : L ≃ₐ[F] L), ∃ X, AuxNs2996 (P i).e σ X := fun i σ =>
    matrix_zmod_exists_of_alg_hom_lem (e i) (hbasis i).1 (hbasis i).2 σ
  have h_step_11242 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_step_9445 : ∀ (w : HeightOneSpectrum (𝓞 L)), ∀ v ∈ numberFieldDef_56 M p (aux_sym_4971 (W 0)) (aux_sym_4971 (W 1)),
      algHomComapDef_4 w v → auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 (W 0)))
        (algebraMap F L (aux_sym_4971 (W 1))) w ((p : ℝ) ^ (1 / 4 : ℝ) / 18 * auxDef_3039 (F := F) w) := by
    intro w v aux_sym_6589 hwv
    obtain ⟨h_step_35262, h_step_26711, h_step_25063, hspec⟩ := aux_sym_6589
    rcases lt_or_ge (aux_sym_7900 v (aux_sym_4971 (W 0))) 0 with h₁ | h₁ <;>
      rcases lt_or_ge (aux_sym_7900 v (aux_sym_4971 (W 1))) 0 with h₂ | h₂
    · obtain ⟨σ, X₁, hσ, hX₁, h_step_26621⟩ := matrix_alg_hom_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722
        h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ₁ hp hζ (P 0) hwv h_step_35262 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_step_47478 1 σ
      refine of_number_field_lem_90 (alg_hom_of_weierstrass_matrix_lem_2 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
        h_step_8187 h_step_22712 h_step_21208 hΔ₁ h_step_12010 hp hζ (P 0) (P 1) hR ψ rfl h_step_43690 ρ hρ h_step_22640 hwv h_step_35262 M hMp
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨σ, X₁, X₂, hσ, hX₁, hX₂, zmod_ne_of_matrix_lem h_step_26621,
          Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (aux_le_lem_2699 hp) (Nat.cast_nonneg _)
    · obtain ⟨σ, X₁, hσ, hX₁, h_step_26621⟩ := matrix_alg_hom_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722
        h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ₁ hp hζ (P 0) hwv h_step_35262 ⟨by omega, by omega⟩
      obtain ⟨X₂, hX₂⟩ := h_step_47478 1 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (iff_of_matrix_det_lem_4 h_step_43690
        (hψ σ X₁ X₂ hX₁ hX₂))).symm.trans h_step_26621) (ne_of_weierstrass_matrix_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352
        h_step_40867 aux_sym_5952 h_step_12010 hp hζ (P 1) hwv h_step_35262 h₂ σ X₂ hσ hX₂)
    · obtain ⟨σ, X₂, hσ, hX₂, h_step_26621⟩ := matrix_alg_hom_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722
        h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 h_step_12010 hp hζ (P 1) hwv h_step_35262 ⟨by omega, by omega⟩
      obtain ⟨X₁, hX₁⟩ := h_step_47478 0 σ
      exact absurd ((orderOf_eq_orderOf_iff.2 (iff_of_matrix_det_lem_4 h_step_43690
        (hψ σ X₁ X₂ hX₁ hX₂))).trans h_step_26621) (ne_of_weierstrass_matrix_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352
        h_step_40867 aux_sym_5952 hΔ₁ hp hζ (P 0) hwv h_step_35262 h₁ σ X₁ hσ hX₁)
    · have h_step_6623 : ∃ (σ : L ≃ₐ[F] L) (X₁ X₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w σ ∧
          AuxNs2996 (P 0).e σ X₁ ∧ AuxNs2996 (P 1).e σ X₂ ∧
          (∀ s : ZMod p, X₁ ≠ s • 1) ∧ matrixTraceZmodDef ψ X₁ X₂ := by
        rcases hspec with (hneg | hell) | (hneg | hell)
        · omega
        · obtain ⟨σ, X₁, hσ, hX₁, hns⟩ := matrix_alg_hom_ne_of_weierstrass_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722
            h_step_8352 h_step_40867 aux_sym_5952 hΔ₁ hp hζ (P 0) hwv h_step_35262 hell
          obtain ⟨X₂, hX₂⟩ := h_step_47478 1 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂, hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
        · omega
        · obtain ⟨σ, X₂, hσ, hX₂, hns⟩ := matrix_alg_hom_ne_of_weierstrass_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722
            h_step_8352 h_step_40867 aux_sym_5952 h_step_12010 hp hζ (P 1) hwv h_step_35262 hell
          obtain ⟨X₁, hX₁⟩ := h_step_47478 0 σ
          exact ⟨σ, X₁, X₂, hσ, hX₁, hX₂,
            zmod_ne_of_matrix_det_lem_3 h_step_43690 (hψ σ X₁ X₂ hX₁ hX₂) hns, Or.inl (hψ σ X₁ X₂ hX₁ hX₂)⟩
      refine of_number_field_lem_90 (alg_hom_of_weierstrass_matrix_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
        h_step_8187 h_step_22712 h_step_21208 h_step_35325 h_step_9927 hΔ₁ h_step_12010 h_step_7970 hζ (P 0) (P 1) hR ψ rfl h_step_43690 ρ hρ h_step_22640 hwv h_step_35262 h₁ h₂ hspec
        h_step_6623 (Or.inr fun σ X₁ X₂ hX₁ hX₂ => hψ σ X₁ X₂ hX₁ hX₂)) ?_
      rw [mul_comm ((p : ℝ) ^ (1 / 4 : ℝ) / 18)]
      exact mul_le_mul_of_nonneg_left (aux_le_lem_9375 h_step_7970) (Nat.cast_nonneg _)
  have hγ : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) / 18 := by positivity
  have h_step_50015 := h_step_33728 L ρ (algebraMap F L (aux_sym_4971 (W 0))) (algebraMap F L (aux_sym_4971 (W 1))) p N A
    (fun w => if (True ∧ ∃ v ∈ numberFieldDef_56 M p (aux_sym_4971 (W 0)) (aux_sym_4971 (W 1)), algHomComapDef_4 w v)
      then (p : ℝ) ^ (1 / 4 : ℝ) / 18 * auxDef_3039 (F := F) w else 0)
    hpp hR.pos.1 hR.pole h_step_22640
    (fun w => by split_ifs <;> positivity)
    (fun w => by
      split_ifs with hw
      · obtain ⟨-, v, aux_sym_6589, hwv⟩ := hw
        exact h_step_9445 w v aux_sym_6589 hwv
      · unfold auxDef_1645
        rw [mul_zero, add_zero]
        exact hbase w)
    (fun σ => by
      obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_step_18050⟩ := hconj σ
      rw [h_step_18050, ← hj₁, ← hj₂]
      exact hR.size ψ' τ₁ τ₂ hψ')
  rw [alg_hom_eq_of_number_field_lem_3, alg_hom_eq_of_number_field_lem_3] at h_step_50015
  have hcov := finrank_ideal_le_lem_3 (L := L) (numberFieldDef_56 M p (aux_sym_4971 (W 0)) (aux_sym_4971 (W 1)))
    (aux_lem_14604 M p _ _) 1 ((p : ℝ) ^ (1 / 4 : ℝ) / 18)
    (2 * 10 ^ 30 * (ht (aux_sym_4971 (W 0)) + ht (aux_sym_4971 (W 1)) + log p ^ 3)) hγ (fun _ _ => True)
    (fun _ _ _ _ => ⟨0, trivial⟩) (fun _ => by convert h_step_50015)
  rw [← finrank_ideal_mem_lem_2, Nat.cast_one, one_mul] at hcov
  have aux_sym_5417 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hX : 0 ≤ ht (aux_sym_4971 (W 0)) + ht (aux_sym_4971 (W 1)) + log p ^ 3 := by
    have h₁ : 0 ≤ ht (aux_sym_4971 (W 0)) := by unfold ht; positivity
    have h₂ : 0 ≤ ht (aux_sym_4971 (W 1)) := by unfold ht; positivity
    have h₃ : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg aux_sym_5417 3
    linarith
  have h_step_48463 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_step_48463]
  generalize numberFieldFinrankIdealDef_24 M p (aux_sym_4971 (W 0)) (aux_sym_4971 (W 1)) = Q at hcov ⊢
  generalize ht (aux_sym_4971 (W 0)) + ht (aux_sym_4971 (W 1)) + log p ^ 3 = X at hcov hX ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * X := mul_nonneg hK.le hX
  nlinarith

end AuxNs3019
