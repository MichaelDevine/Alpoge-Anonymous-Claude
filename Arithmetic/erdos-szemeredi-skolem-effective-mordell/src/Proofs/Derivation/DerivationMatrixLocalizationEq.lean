module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

private theorem eq_of_derivation_lem_191 {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem aux_lem_11889 {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : AuxNs4083 R K g} [CommRing B] [Algebra B K] (a : F.fld_219) :
    F.scale ((auxDef_6989 B F.aux_sym_9665 F.origin a : aux_sym_2624 B F.coord) : K) =
      2 ^ (0 : ℤ) * ((auxDef_6989 B F.aux_sym_9665 F.origin a : aux_sym_2624 B F.coord) : K) := by
  simp [auxDef_6989, F.fld_817]

private theorem aux_eq_lem_5357 {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : AuxNs4083 R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : auxDef_1866) {π : AuxNs4935 F B}
    {𝒟 : auxDef_12311 F B T} (hs : π.AuxNs1447 𝒟) (i : Fin g) {d : ℤ} {v : aux_sym_2624 B F.coord}
    (aux_sym_6589 : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.derivation_fld i v : K) = 2 ^ (d + auxDef_13243 F i) * (𝒟.derivation_fld i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.aux_sym_257 i)) * F.scale (𝒟.derivation_fld i v : K) =
      2 ^ (((F.fld_1433 + (g - 1) * F.fld_2171 : ℕ) : ℤ) + d) *
        (algebraMap B K (π.aux_sym_257 i) * 𝒟.derivation_fld i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, aux_sym_6589, eq_of_derivation_lem_191, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.aux_sym_257 i = 1 := by simp [AuxNs4935.aux_sym_257, auxDef_9852, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [auxDef_13243, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.aux_sym_257 i = π.fld_1200.minor π.base := by simp [AuxNs4935.aux_sym_257, auxDef_9852, h0]
    have aux_sym_8036 : algebraMap B K (π.aux_sym_257 i) ≠ 0 := hw ▸ (π.fld_1266.map _).ne_zero
    have hw' : algebraMap B K (π.aux_sym_257 i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.aux_sym_4906, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at aux_sym_8036
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.fld_1433 + g * F.fld_2171) two_ne_zero) aux_sym_8036) ?_
    have e : ((F.fld_1433 + (g - 1) * F.fld_2171 :          ℕ) : ℤ) + d =
        ((F.fld_1433 + g * F.fld_2171 : ℕ) : ℤ) + (d        + auxDef_13243 F i) := by
      simp only [auxDef_13243, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem aux_lem_32858 : auxDef_12714 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] aux_sym_2624 B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : aux_sym_2624 B F.coord) (aux_sym_6589 : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 aux_sym_6589), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_step_6623 : ((algebraMap T (T ⊗[B] aux_sym_2624 B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (aux_sym_2624 B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (aux_sym_2624 B F.coord) (algebraMap R B (c d)) : aux_sym_2624 B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := aux_sym_2624 B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (aux_sym_2624 B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun h_step_6623 b
  have aux_sym_3318 (d : ℤ) (r : T) (v : aux_sym_2624 B F.coord) (aux_sym_6589 : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v aux_sym_6589, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] aux_sym_2624 B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.fld_219) : Units.map ψ.toMonoidHom (auxDef_3034 F B T a) = auxDef_3034 F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (auxDef_6989 B F.aux_sym_9665 F.origin a : aux_sym_2624 B F.coord)) = 1 ⊗ₜ[B] _
      rw [aux_sym_3318 0 1 _ (aux_lem_11889 a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using aux_sym_3318 0 r 1 (by simp)
  have h_step_16375 (i : Fin g) (s : T) (v : aux_sym_2624 B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.derivation_fld i v := by
    have e (w : aux_sym_2624 B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.fld_181, ← e]
  refine ⟨{ aux_sym_9295 := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-auxDef_13243 F i) : Tˣ) : T)
            alg_hom_fld_15 := halg
            fld_2804 := fun c z hz => ?_
            fld_1696 := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            sum_fld_2 := fun i z => ?_ }, rfl, aux_sym_3318, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have aux_sym_6589 : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.i_union_fld ▸ trivial
      induction aux_sym_6589 using AddSubgroup.closure_induction with
      | mem v aux_sym_6589 =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 aux_sym_6589
        have hd' := (hΓ.2 d v).1 hd
        rw [aux_sym_3318 d r v hd', h_step_16375, h_step_16375, aux_sym_3318 _ r _ (aux_eq_lem_5357 hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ aux_sym_6589 hw => simp only [tmul_add, map_add, smul_add, aux_sym_6589, hw]
      | neg v _ aux_sym_6589 => simp only [tmul_neg, map_neg, smul_neg, aux_sym_6589]

end aux_sym_5167.aux_sym_6953.AuxNs1443
