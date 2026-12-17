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
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq12
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq5
public import Proofs.NumberField.NumberFieldMatrixTrace5
public import Proofs.Matrix.MatrixDetTraceNeZero6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section h_step_22916

variable {p : ℕ} [Fact p.Prime]

private lemma matrix_zmod_exists_of_alg_hom_lem {F L : Type} [Field F] [Field L] [Algebra F L]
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

private lemma of_weierstrass_matrix_lem_4 {F L : Type} [Field F] [Field L] [Algebra F L]
    {W : WeierstrassCurve F} (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) {σ : L ≃ₐ[F] L} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hX : AuxNs2996 e σ X) : IsUnit X := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply he
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [hX, hX, huv]

private lemma zmod_ne_of_matrix_lem {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : orderOf X = p) :
    ∀ s : ZMod p, X ≠ s • 1 := by
  rintro s rfl
  have h1 := pow_orderOf_eq_one (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)))
  rw [h, smul_pow, one_pow, ZMod.pow_card] at h1
  rw [h1, orderOf_one] at h
  exact (Fact.out : p.Prime).one_lt.ne h

private lemma ne_zero_of_zmod_lem_13 (hp : 37 ≤ p) {a : ZMod p} (ha : a = 1 ∨ a = 2) : a ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases ha with rfl | rfl
  · exact one_ne_zero
  · exact h2

end h_step_22916

section AuxStruct289

private lemma of_number_field_lem_90 {L : Type} [Field L] [NumberField L] {p A N : ℕ} {ρ j₁ j₂ : L}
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

private lemma aux_iff_lem_295 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) : 1 < v.valuation F x ↔ aux_sym_7900 v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  · rw [aux_sym_7900, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma le_of_number_field_lem_113 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {j : F} (h : 0 < aux_sym_7900 v (j - 1728)) : 0 ≤ aux_sym_7900 v j := by
  by_contra hneg
  rw [not_le, ← aux_iff_lem_295] at hneg
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    simpa only [map_ofNat] using v.valuation_le_one (K := F) (1728 : 𝓞 F)
  have heq : v.valuation F (j - 1728) = v.valuation F j :=
    Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt h1728 hneg)
  have hlt : aux_sym_7900 v (j - 1728) < 0 := by
    rw [← aux_iff_lem_295, heq]
    exact hneg
  omega

end AuxStruct289

theorem aux_lem_14051 (h_step_39162 : aux_sym_3910) (h_step_33728 : numberFieldFinrankIdealDef_25) (h_step_20135 : matrixTraceSubgroupDef)
    (h_step_39657 : weierstrassNumberFieldZmodDef)
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_30556 : zmodComplexDef_7) (h_step_23143 : valuationMvpolyPolyDef_2)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    (h_step_35325 : matrixDetZmodDef_7) (h_step_9927 : matrixDetTraceDef_11) : auxDef_3275 := by
  intro h_step_51950 F _ _ W σ p M hΔ h_step_35553 hpp h_step_7970 hM1 hMp h_step_11312
  have hp : 37 ≤ p := by omega
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨L, _, _, _, _, _, ι, ζ, aux_sym_7879, e, τ, h_step_30850, -, hζ, hι, hdiag, hbasis, h_step_6662, hcyc, hlift⟩ :=
    h_step_39162 F W W σ p hΔ hΔ hp
  obtain ⟨h_step_35642, -⟩ := hdiag rfl
  subst h_step_30850
  let P : aux_decl_720 F L (aux_sym_7879 0) p ι ζ :=
    { e := e 0, aux_sym_8880 := (hbasis 0).1, fld_1920 := (hbasis 0).2, τ := τ 0,
      lattice := h_step_6662 0, cyclotomic := fun g X hX => hcyc g 0 X hX }
  have hG := zmod_mem_of_weierstrass_prime_lem h_step_39657 hΔ (by omega : 3 ≤ p) P.e P.aux_sym_8880 P.fld_1920 h_step_11312
  obtain ⟨m, a, J, h_step_8623, h_step_28526, h_step_19888⟩ := matrix_det_ne_zero_of_subgroup_lem h_step_20135 (by omega) (weierstrassMatrixAlgHomDef P.e) hG
  have h_step_6688 : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X (τ 0) (τ 0) → ∃ k : ℤ, X = k • 1 := by
    obtain ⟨Λ, hΛ, h_step_25667, -⟩ := h_step_6662 0
    rw [hι] at hΛ
    exact eq_of_weierstrass_matrix_lem_2 (aux_sym_7879 0) σ h_step_35553 Λ hΛ (τ 0) h_step_25667
  set S := auxDef_7332 M p (aux_sym_4971 (aux_sym_7879 0)) with hS
  have h_step_14585 : (M : ℤ) ≤ p := by exact_mod_cast le_trans (Nat.le_self_pow two_ne_zero M) hMp
  have h_step_19762 : ∀ w v, v ∈ S → algHomComapDef_4 w v →
      ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w g ∧
        AuxNs2996 P.e g X ∧ ∀ s : ZMod p, X ≠ s • 1 := by
    rintro w v ⟨h_step_35262, h_step_52772 | hell⟩ hwv
    · obtain ⟨g, X, hg, hX, h_step_26621⟩ := matrix_alg_hom_eq_of_weierstrass_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722
        h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ hp hζ P hwv h_step_35262 ⟨h_step_52772.1, by omega⟩
      exact ⟨g, X, hg, hX, zmod_ne_of_matrix_lem h_step_26621⟩
    · exact matrix_alg_hom_ne_of_weierstrass_lem h_step_8035 h_step_25124 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 aux_sym_5952 hΔ hp hζ P hwv
        h_step_35262 hell
  let good : Fin m → HeightOneSpectrum (𝓞 L) → Prop := fun k w =>
    ∃ (g : L ≃ₐ[F] L) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), AuxNs3302 w g ∧
      AuxNs2996 P.e g X ∧ (∀ s : ZMod p, X ≠ s • 1) ∧ X * J k = c • (J k * X)
  have hcover : ∀ w v, v ∈ S → algHomComapDef_4 w v → ∃ k, good k w := by
    intro w v aux_sym_6589 hwv
    obtain ⟨g, X, hg, hX, hns⟩ := h_step_19762 w v aux_sym_6589 hwv
    have hu := of_weierstrass_matrix_lem_4 P.e P.aux_sym_8880 hX
    have hmem : hu.unit ∈ weierstrassMatrixAlgHomDef P.e :=
      Subgroup.subset_closure ⟨g, by rw [hu.unit_spec]; exact hX⟩
    obtain ⟨k, c, hc⟩ := h_step_19888 hu.unit hmem (by rw [hu.unit_spec]; exact hns)
    rw [hu.unit_spec] at hc
    exact ⟨k, g, X, c, hg, hX, hns, hc⟩
  set γ : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) / 18 with h_step_12806
  have hγ : 0 ≤ γ := by positivity
  have h_step_51110 : ∀ k, (∑ᶠ w : HeightOneSpectrum (𝓞 L), (if good k w ∧ ∃ v ∈ S, algHomComapDef_4 w v
      then γ * auxDef_3039 (F := F) w else 0) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      2 * 10 ^ 30 * (ht (aux_sym_4971 (aux_sym_7879 0)) + ht (aux_sym_4971 (aux_sym_7879 0)) + log p ^ 3) := by
    intro k
    obtain ⟨h_step_35628, h_step_55578, ha, hdet'⟩ := h_step_28526 k
    obtain ⟨ψ, h_step_40154⟩ : ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ = a k • 1 + J k := ⟨_, rfl⟩
    have aux_sym_6395 : ψ.det ≠ 0 := h_step_40154 ▸ hdet'
    have ha0 := ne_zero_of_zmod_lem_13 hp ha
    have h2 := ne_zero_of_zmod_lem_13 (p := p) hp (Or.inr rfl)
    have h_step_14718 : ψ.trace = a k * 2 := by
      rw [h_step_40154, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, h_step_55578]
      simp
    have h_step_25773 : ∀ s : ZMod p, ψ ≠ s • 1 := by
      intro s hs
      rw [h_step_40154] at hs
      have hJs : J k = (s - a k) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hs]
        abel
      have h_step_38177 : (s - a k) * 2 = 0 := by
        have := congrArg Matrix.trace hJs
        rw [h_step_55578, Matrix.trace_smul, Matrix.trace_one] at this
        simpa using this.symm
      rcases mul_eq_zero.1 h_step_38177 with h | h
      · exact h_step_35628 (by rw [hJs, h, zero_smul])
      · exact h2 h
    have hcomp : ∀ (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), X * J k = c • (J k * X) →
        matrixTraceZmodDef ψ X X := by
      intro X c hc
      refine Or.inr ⟨rfl, c, ?_⟩
      have h_step_36780 : (2 : ZMod p) • ψ - ψ.trace • 1 = (2 : ZMod p) • J k := by
        rw [h_step_14718, h_step_40154]
        module
      rw [h_step_36780, Matrix.mul_smul, hc, Matrix.smul_mul, smul_comm]
    obtain ⟨N, A, r, b, β, n, mm, R, hR⟩ := h_step_51950 p ψ.det hp aux_sym_6395
    obtain ⟨ρ, hρ, hbase, hconj⟩ := hlift ψ.det N A r b β n mm R hR ψ rfl
    rw [← h_step_35642] at hρ
    have h_step_12408 : R ψ (τ 0) (τ 0) ≠ 0 :=
      ne_zero_of_matrix_det_lem_7 hR ψ rfl (by rw [h_step_14718]; exact mul_ne_zero ha0 h2) h_step_25773 (τ 0) h_step_6688
    have h_step_22640 : ρ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hρ
      exact h_step_12408 hρ.symm
    have h_step_9445 : ∀ w, good k w → ∀ v ∈ S, algHomComapDef_4 w v →
        auxDef_1645 p A N ρ (algebraMap F L (aux_sym_4971 (aux_sym_7879 0))) (algebraMap F L (aux_sym_4971 (aux_sym_7879 0))) w
          (γ * auxDef_3039 (F := F) w) := by
      intro w h_step_52168 v aux_sym_6589 hwv
      obtain ⟨g, X, c, hg, hX, hns, hc⟩ := h_step_52168
      have h_step_6623 : ∃ (g' : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
          AuxNs3302 w g' ∧ AuxNs2996 P.e g' M₁ ∧ AuxNs2996 P.e g' M₂ ∧
          (∀ s : ZMod p, M₁ ≠ s • 1) ∧ matrixTraceZmodDef ψ M₁ M₂ :=
        ⟨g, X, X, hg, hX, hX, hns, hcomp X c hc⟩
      obtain ⟨h_step_35262, h_step_52772 | hell⟩ := aux_sym_6589
      · refine of_number_field_lem_90 (alg_hom_of_weierstrass_matrix_lem_2 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
          h_step_8187 h_step_22712 h_step_21208 hΔ hΔ hp hζ P P hR ψ rfl aux_sym_6395 ρ hρ h_step_22640 hwv h_step_35262 M hMp h_step_52772 h_step_52772 h_step_6623) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (aux_le_lem_2699 hp) (Nat.cast_nonneg _)
      · have h₁ : 0 ≤ aux_sym_7900 v (aux_sym_4971 (aux_sym_7879 0)) := by
          rcases hell with h | h
          · exact h.1.le
          · exact le_of_number_field_lem_113 h.1
        have hspec : numberFieldDef_110 v (aux_sym_4971 (aux_sym_7879 0)) := Or.inr hell
        refine of_number_field_lem_90 (alg_hom_of_weierstrass_matrix_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_23143
          h_step_8187 h_step_22712 h_step_21208 h_step_35325 h_step_9927 hΔ hΔ h_step_7970 hζ P P hR ψ rfl aux_sym_6395 ρ hρ h_step_22640 hwv h_step_35262 h₁ h₁
          (Or.inl hspec) h_step_6623 (Or.inl rfl)) ?_
        rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (aux_le_lem_9375 h_step_7970) (Nat.cast_nonneg _)
    have h_step_50015 := h_step_33728 L ρ (algebraMap F L (aux_sym_4971 (aux_sym_7879 0))) (algebraMap F L (aux_sym_4971 (aux_sym_7879 0))) p N A
      (fun w => if good k w ∧ ∃ v ∈ S, algHomComapDef_4 w v
        then γ * auxDef_3039 (F := F) w else 0)
      hpp hR.pos.1 hR.pole h_step_22640
      (fun w => by split_ifs <;> positivity)
      (fun w => by
        split_ifs with hw
        · obtain ⟨h_step_52168, v, aux_sym_6589, hwv⟩ := hw
          exact h_step_9445 w h_step_52168 v aux_sym_6589 hwv
        · unfold auxDef_1645
          rw [mul_zero, add_zero]
          exact hbase w)
      (fun σ' => by
        obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_step_18050⟩ := hconj σ'
        have hsize := hR.size ψ' τ₁ τ₂ hψ'
        rw [hj₁, hj₂] at hsize
        rw [h_step_18050]
        exact hsize)
    rw [alg_hom_eq_of_number_field_lem_3] at h_step_50015
    exact h_step_50015
  have hcov := finrank_ideal_le_lem_3 (L := L) S (aux_lem_24435 M p _) m γ
    (2 * 10 ^ 30 * (ht (aux_sym_4971 (aux_sym_7879 0)) + ht (aux_sym_4971 (aux_sym_7879 0)) + log p ^ 3)) hγ good hcover (fun k => by convert h_step_51110 k)
  rw [← finrank_ideal_eq_lem_6] at hcov
  have aux_sym_5417 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hl : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg aux_sym_5417 3
  have hh : 0 ≤ ht (aux_sym_4971 (aux_sym_7879 0)) := by unfold ht; positivity
  have hm : (m : ℝ) ≤ 60 := by exact_mod_cast h_step_8623
  have h_step_48463 : (10 : ℝ) ^ 36 = 10 ^ 30 * 10 ^ 6 := by norm_num
  have hK : 0 < (10 : ℝ) ^ 30 := by positivity
  rw [h_step_48463]
  rw [h_step_12806] at hcov
  generalize numberFieldFinrankIdealDef_28 M p (aux_sym_4971 (aux_sym_7879 0)) = Q at hcov ⊢
  generalize ht (aux_sym_4971 (aux_sym_7879 0)) = h at hcov hh ⊢
  generalize log (p : ℝ) ^ 3 = l at hcov hl ⊢
  generalize (p : ℝ) ^ (1 / 4 : ℝ) = y at hcov ⊢
  generalize (10 : ℝ) ^ 30 = K at hcov hK ⊢
  have hKX : 0 ≤ K * (h + h + l) := mul_nonneg hK.le (by linarith)
  have h_step_50450 : (m : ℝ) * (2 * K * (h + h + l)) ≤ 60 * (2 * K * (h + h + l)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have h_step_2991 : 0 ≤ K * l := mul_nonneg hK.le hl
  have h_step_29070 : 0 ≤ K * h := mul_nonneg hK.le hh
  nlinarith

end AuxNs3019
