import Proofs.Matrix.MatrixDetIdealLe7
import Proofs.MvPolynomial.MvpolyMatrixDetDefs12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_3159
open Matrix aux_sym_6424
open aux_sym_7836 (AuxNs4060)

section AuxNs6111
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : aux_sym_10920 n W} {μ η : (aux_sym_10920 n K)ˣ}
variable (n K) in
def AuxNs891 : Subgroup (aux_sym_10920 n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem aux_sym_6182 (x) (h : x ∈ AuxNs891 K n) : aux_sym_2578 σ x ∈ AuxNs891 K n := let ⟨_, a⟩ := h; ⟨_, by rw [eq_of_ring_hom_lem_162, a, diagonal_map (map_zero σ)]⟩
theorem aux_decl_54 (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem aux_eq_lem_5293 {h x : (aux_sym_10920 n K)ˣ} {b : aux_sym_10920 n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (aux_sym_2578 σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← eq_of_ring_hom_lem_162, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem aux_iff_lem_958 (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (aux_sym_10920 n K)ˣ) (g : (aux_sym_10920 n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * aux_sym_2578 σ h = (aux_sym_2578 ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← eq_of_ring_hom_lem_162, ← eq_of_ring_hom_lem_162, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem aux_lem_31359 (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (aux_sym_10920 n W)ˣ} (E : η⁻¹ * ((aux_sym_2578 ι g)⁻¹ * μ) * aux_sym_2578 σ η = (aux_sym_2578 ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← aux_decl_370 hσ, hμ, hγ, aux_eq_lem_15678, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (aux_sym_10920 n K)ˣ => π • z • x.1) (show μ⁻¹ * aux_sym_2578 ι g' * η⁻¹ = aux_sym_2578 σ η⁻¹ * (μ⁻¹ * aux_sym_2578 ι g) by
      rw [← inv_inv (aux_sym_2578 ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem eq_of_ring_hom_lem_142 (τ : K ≃+* K) (x : (aux_sym_10920 n K)ˣ) : aux_sym_2578 τ.toRingHom (aux_sym_2578 τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end AuxNs6111

variable {n l p N : ℕ} {H : AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem aux_sym_5801 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : aux_sym_5046 n R} (hg : g ∈ aux_sym_5566.G H Λ A) : g.map φ ∈ aux_sym_5566.G H Λ A' :=
  (sup_le (aux_sym_5566.aux_sym_10381 fun ν u a b => Submonoid.mem_comap.2 (by
      rw [aux_sym_5566.aux_sym_10593]; exact aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν (h _ a) (h _ b))))
    (aux_sym_5566.aux_sym_2393 fun i a b c d => Submonoid.mem_comap.2 (by rw [aux_sym_5566.aux_sym_1708 φ h2]; exact aux_sym_5566.aux_mem_lem_2281 a b (h _ d))) :
      _ ≤ (aux_sym_5566.G H Λ A').comap φ.mapMatrix) hg
theorem aux_lem_22736 (γ : aux_sym_5566.AuxStruct77 H R) {g : aux_sym_5046 n R} (hg : g ∈ aux_sym_5566.G H Λ A) : auxDef_3608 H Λ g :=
  ⟨γ.aux_lem_22736 hg, fun i j e => by_contra fun z => e ((γ.aux_le_lem_5300 hg).2 i j z)⟩
theorem aux_eq_lem_7060 {φ : R →+* R'} (hφ : Function.Injective φ) (γ : aux_sym_5566.AuxStruct77 H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (aux_sym_5046 n R')ˣ}
    (hg : g.1 ∈ aux_sym_5566.G H Λ A') : ∃ k : (aux_sym_5046 n R)ˣ, auxDef_3608 H Λ k.1 ∧ aux_sym_2578 φ k = g := by
  have : aux_sym_5566.G H Λ A' ≤ (aux_sym_5566.G H Λ ⊤).map φ.mapMatrix := sup_le (aux_sym_5566.aux_sym_10381 fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.aux_sym_9569 ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), aux_sym_5566.aux_lem_7219 (aux_sym_5566.aux_mem_lem_1549 ν trivial trivial),
      (aux_sym_5566.aux_sym_10593 φ ν _).trans (congrArg _ (Units.ext hx))⟩) (aux_sym_5566.aux_sym_2393 fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, aux_sym_5566.aux_mem_lem_2281 a b trivial, aux_sym_5566.aux_sym_1708 φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.aux_lem_22736 a).1
  exact ⟨k, aux_lem_22736 γ a, Units.ext e⟩
variable (Λ A) in
def aux_sym_1121 (γ : aux_sym_5566.AuxStruct77 H R) : Subgroup (aux_sym_5046 n R)ˣ where
  carrier := {g | g.1 ∈ aux_sym_5566.G H Λ A}
  one_mem' := (aux_sym_5566.G H Λ A).one_mem
  mul_mem' := (aux_sym_5566.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.aux_lem_3476 h; Eq.mpr (congrArg (· ∈ aux_sym_5566.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def aux_sym_9199 (ν : Fin l → ℤ) (u : Rˣ) : (aux_sym_5046 n R)ˣ :=
  ⟨H.aux_sym_9569 ν u, H.aux_sym_9569 (-ν) u, by rw [aux_sym_5566.aux_lem_19528]; simp [AuxNs4060.aux_sym_9569], by rw [aux_sym_5566.aux_lem_19528]; simp [AuxNs4060.aux_sym_9569]⟩
theorem aux_eq_lem_13139 (ν μ) (u : Rˣ) : aux_sym_9199 H (ν + μ) u = aux_sym_9199 H ν u * aux_sym_9199 H μ u := Units.ext (aux_sym_5566.aux_lem_19528 ν μ u).symm
theorem eq_of_ring_hom_lem_343 (φ : R →+* R') (ν) (u : Rˣ) : aux_sym_2578 φ (aux_sym_9199 H ν u) = aux_sym_9199 H ν (Units.map φ u) := Units.ext (aux_sym_5566.aux_sym_10593 φ ν u)
theorem aux_lem_30840 {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (aux_sym_9261 H.L R).det) {η : (aux_sym_5046 n R')ˣ} (a : auxDef_3608 H Λ η.1) {γ' : aux_sym_5046 n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : aux_sym_5046 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ aux_sym_10408 p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : aux_sym_5046 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(aux_sym_9261 H.L R)⁻¹ * (γ'ᵀ * aux_sym_9261 H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', aux_eq_lem_6327, transpose_smul, smul_mul_assoc, aux_eq_lem_12949 a, mul_smul_comm, ← mul_assoc,
      ← aux_eq_lem_6327 φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := aux_lem_28887 a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [aux_eq_lem_15678, Matrix.map_mul, ← aux_eq_lem_10227, ← aux_eq_lem_1058, e, smul_mulVec, L.aux_sym_8511, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [aux_eq_lem_15678, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem aux_sym_8799 (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.aux_sym_3482 _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.aux_sym_3482 _).symm)
theorem aux_eq_lem_6482 (e : Loc p) : (aux_sym_2935 p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (aux_sym_9199 e.H e.μ e.ϖ)⁻¹.1 := by
  rw [eq_of_ring_hom_lem_222, aux_sym_2935, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [aux_decl_54 _ (aux_sym_9586 e.toAuxStruct242 i), ← dotProduct_neg]; rfl
theorem aux_eq_lem_7254 (e : Loc p) (ν) : aux_sym_2578 e.σ.toRingHom (aux_sym_9199 e.H ν e.ϖ) = aux_sym_9199 e.H ν e.ϖ :=
  (eq_of_ring_hom_lem_343 _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end aux_sym_6671.aux_sym_4504.aux_sym_3159
