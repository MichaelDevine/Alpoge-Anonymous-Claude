module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Galois.GaloisIntermediateFieldNumberField34
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq17

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem aux_eq_lem_13931 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_7900 w (x * y) = aux_sym_7900 w x + aux_sym_7900 w y := by
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem aux_eq_lem_13647 (x : L) (k : ℤ) : aux_sym_7900 w (x ^ k) = k * aux_sym_7900 w x := by
  unfold aux_sym_7900
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem aux_eq_lem_12585 (x : L) : aux_sym_7900 w x⁻¹ = -aux_sym_7900 w x := by
  simpa using aux_eq_lem_13647 w x (-1)

private theorem aux_iff_lem_1759 {x : L} (hx : x ≠ 0) : 0 ≤ aux_sym_7900 w x ↔ w.valuation L x ≤ 1 := by
  unfold aux_sym_7900
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem sum_prod_eq_of_finset_lem_10 (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    aux_sym_7900 w (∏ x ∈ s, x) = ∑ x ∈ s, aux_sym_7900 w x := by
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_7900]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      aux_eq_lem_13931 w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem AuxNs3302.aux_lem_765 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : AuxNs3302 w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem AuxNs3302.aux_lt_lem_578 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : AuxNs3302 w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem AuxNs3302.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : AuxNs3302 w σ) (hτ : AuxNs3302 w τ) : AuxNs3302 w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.aux_lt_lem_578 (hτ x hx)) (hσ x hx)

private theorem alg_hom_lem_201 (w : HeightOneSpectrum (𝓞 L)) : AuxNs3302 w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def aux_sym_1321 [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | AuxNs3302 w σ}
  one_mem' := alg_hom_lem_201 w
  mul_mem' hσ hτ := AuxNs3302.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have aux_sym_5406 : ∀ n : ℕ, AuxNs3302 w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact alg_hom_lem_201 w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show AuxNs3302 w σ⁻¹
    rw [← h]
    exact aux_sym_5406 _

private theorem eq_of_alg_hom_lem_129 {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : aux_sym_7900 w ϖ = 1) {x : L} (hx : x ≠ 0) : aux_sym_7900 w (τ x) = aux_sym_7900 w x * aux_sym_7900 w (τ ϖ) := by
  have h_step_47700 : ϖ ≠ 0 := by
    rintro rfl
    simp [aux_sym_7900] at hϖ
  have aux_sym_6142 : ϖ ^ aux_sym_7900 w x ≠ 0 := zpow_ne_zero _ h_step_47700
  set u := x * (ϖ ^ aux_sym_7900 w x)⁻¹ with h_step_24134
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero aux_sym_6142)
  have h_step_52085 : τ u ≠ 0 := by simpa using hu0
  have hu : aux_sym_7900 w u = 0 := by
    rw [aux_eq_lem_13931 w hx (inv_ne_zero aux_sym_6142), aux_eq_lem_12585, aux_eq_lem_13647, hϖ]
    ring
  have h_step_11749 : aux_sym_7900 w (τ u) = 0 := by
    have h1 : 0 ≤ aux_sym_7900 w (τ u) :=
      (aux_iff_lem_1759 w h_step_52085).2 (hτ u ((aux_iff_lem_1759 w hu0).1 hu.ge))
    have hu' : aux_sym_7900 w u⁻¹ = 0 := by rw [aux_eq_lem_12585, hu, neg_zero]
    have h2 : 0 ≤ aux_sym_7900 w (τ u⁻¹) :=
      (aux_iff_lem_1759 w (by simpa using hu0)).2
        (hτ _ ((aux_iff_lem_1759 w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, aux_eq_lem_12585] at h2
    omega
  have hx' : x = u * ϖ ^ aux_sym_7900 w x := by
    rw [h_step_24134, mul_assoc, inv_mul_cancel₀ aux_sym_6142, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, aux_eq_lem_13931 w h_step_52085 (zpow_ne_zero _ (by simpa using h_step_47700)), h_step_11749,
    aux_eq_lem_13647]
  ring

private theorem eq_of_alg_hom_lem_40 [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ aux_sym_1321 w) (x : L) : aux_sym_7900 w (σ x) = aux_sym_7900 w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, h_step_25484⟩ := w.valuation_exists_uniformizer L
  have hϖ : aux_sym_7900 w ϖ = 1 := by simp [aux_sym_7900, h_step_25484]
  have h_step_47700 : ϖ ≠ 0 := by
    rintro rfl
    simp [aux_sym_7900] at hϖ
  have hσ' : AuxNs3302 w σ⁻¹ := (aux_sym_1321 w).inv_mem hσ
  have hc : aux_sym_7900 w (σ ϖ) * aux_sym_7900 w (σ⁻¹ ϖ) = 1 := by
    have h := eq_of_alg_hom_lem_129 (τ := σ⁻¹) (fun y hy => hσ'.aux_lem_765 hy) hϖ
      (x := σ ϖ) (by simpa using h_step_47700)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ aux_sym_7900 w (σ ϖ) :=
    (aux_iff_lem_1759 w (by simpa using h_step_47700)).2
      ((show AuxNs3302 w σ from hσ).aux_lem_765 ((aux_iff_lem_1759 w h_step_47700).1 (by omega)))
  have hc1 : aux_sym_7900 w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [eq_of_alg_hom_lem_129 (fun y hy => (show AuxNs3302 w σ from hσ).aux_lem_765 hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem AuxNs2996.eq_of_matrix_alg_hom_lem_5
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : AuxNs2996 e σ M)
    (h' : AuxNs2996 e σ M') : M = M' := by
  have aux_sym_6589 : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (aux_sym_6589 (Pi.single j 1)) i

private theorem of_zmod_lem_234 (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    AuxNs2996 e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem AuxNs2996.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : AuxNs2996 e σ M)
    (hτ : AuxNs2996 e τ N) : AuxNs2996 e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem matrix_zmod_exists_of_alg_hom_lem [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (aux_sym_7719 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs2996 e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine aux_sym_7719 _ ?_
    have aux_sym_6589 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, aux_sym_6589, map_zero, map_zero]
  choose g hg using hmem
  have aux_sym_1264 : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := aux_sym_1264 }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def matrixAlgHomZmodDef_4 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (aux_sym_7719 : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 σ).choose
      map_one' := (matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 1).choose_spec.eq_of_matrix_alg_hom_lem_5 he
        (of_zmod_lem_234 e)
      map_mul' := fun σ τ => (matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 (σ * τ)).choose_spec.eq_of_matrix_alg_hom_lem_5 he
        ((matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 σ).choose_spec.mul
          (matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 τ).choose_spec) }

private theorem matrix_zmod_of_alg_hom_lem [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (aux_sym_7719 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    AuxNs2996 e σ (matrixAlgHomZmodDef_4 he aux_sym_7719 σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (matrix_zmod_exists_of_alg_hom_lem he aux_sym_7719 σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem matrix_alg_hom_eq_of_weierstrass_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_30556 : zmodComplexDef_7) (h_step_23143 : valuationMvpolyPolyDef_2)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W) ∧ -aux_sym_7900 v (aux_sym_4971 W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), AuxNs3302 w σ ∧
      AuxNs2996 P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, h_step_2463, m, hm, h_step_50446⟩ := alg_hom_ne_zero_of_weierstrass_ring_hom_lem h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403
    h_step_19722 h_step_8352 h_step_40867 h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ hp hζ P hwv h_step_35262 aux_sym_6589
  by_contra aux_sym_8036
  set I := aux_sym_1321 (F := F) w with hI
  set ρ := (matrixAlgHomZmodDef_4 P.aux_sym_8880 P.fld_1920).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have h_step_26621 : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact aux_sym_8036 ⟨σ, _, σ.2, matrix_zmod_of_alg_hom_lem P.aux_sym_8880 P.fld_1920 (σ : L ≃ₐ[F] L),
      h_step_26621⟩
  have aux_sym_5181 : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (matrixAlgHomZmodDef_4 P.aux_sym_8880 P.fld_1920 (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := matrix_zmod_of_alg_hom_lem P.aux_sym_8880 P.fld_1920 (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact h_step_2463 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le aux_sym_5181))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with h_step_18713
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ aux_sym_7900 w x = aux_sym_7900 w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, eq_of_alg_hom_lem_40 g.2 y⟩
  have h_step_29976 : aux_sym_7900 w (∏ x ∈ s, x) = s.card * aux_sym_7900 w y := by
    rw [sum_prod_eq_of_finset_lem_10 w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < auxDef_3039 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_step_22107 : ¬ (auxDef_3039 (F := F) w : ℤ) ∣ aux_sym_7900 w (∏ x ∈ s, x) := by
    rw [h_step_29976]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (auxDef_3039 (F := F) w : ℤ) * (s.card * m) =
        auxDef_3039 (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * h_step_50446 + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, h_step_22632⟩ := alg_hom_ne_of_galois_lem hwv _ h_step_22107
  exact h_step_22632 (hfix σ hσ)

end AuxNs3019
