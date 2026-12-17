import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixFinrankLinearMap

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}
section aux_sym_9507
variable {W : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {T : W →ₗ[ℚ] W}

def linearMapSumDef_9 (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) {κ : Type} [Fintype κ] (e f : κ → W) (w : W) : W :=
  w - (∑ i, β w (f i) • e i - ∑ i, β w (e i) • f i)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {s : Matrix κ κ ℤ}
end aux_sym_9507

theorem det_ne_zero_of_matrix_complex_lem_3 {E : Matrix (Fin g) (Fin g) ℂ} (h : H.PosDef) {c : ℝ} (hc : 0 < c)
    (aux_sym_5926 : ∀ i j, ((Nᴴ * H * N) i j).im = 0) (aux_sym_2758 : ∀ i j, ((Eᴴ * H * E) i j).im = 0)
    (aux_sym_2110 : ∀ i j, ((Nᴴ * H * E) i j).im = if i = j then c else 0) :
    N.det ≠ 0 ∧ aux_sym_4990 (N⁻¹ * E) := by
  have real : ∀ {A : Matrix (Fin g) (Fin g) ℂ}, (∀ i j, (A i j).im = 0) → A.map star = A :=
    fun hA => Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hA i j)
  have aux_sym_4629 : ∀ (A : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      star (A *ᵥ z) = A.map star *ᵥ star z := fun A z => by
    ext i; simp [mulVec, dotProduct]
  have mm : ∀ A B : Matrix (Fin g) (Fin g) ℂ, (A * B).map star = A.map star * B.map star :=
    fun A B => by ext i j; simp [mul_apply]
  have aux_sym_1771 : ∀ A : Matrix (Fin g) (Fin g) ℂ, Aᴴ = (A.map star)ᵀ := fun A => rfl
  have c0 : (2 * Complex.I * c : ℂ) ≠ 0 := by simp [hc.ne']
  have aux_sym_1133 : Nᴴ * H * E - (Nᴴ * H * E).map star = (2 * Complex.I * c : ℂ) • 1 := by
    ext i j
    have := aux_sym_2110 i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, this, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
    ring
  have inj : ∀ z, N *ᵥ z = 0 → z = 0 := fun z hz => by
    have h1 : (Nᴴ * H * N) *ᵥ star z = 0 := by
      rw [← real aux_sym_5926, ← aux_sym_4629, ← mulVec_mulVec, hz, mulVec_zero, star_zero]
    have h2 : N *ᵥ star z = 0 := by
      by_contra hn
      have := h.dotProduct_mulVec_pos hn
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h1] at this
      simp at this
    have h3 : ∀ y, N *ᵥ y = 0 → (Nᴴ * H * E)ᴴ *ᵥ y = 0 := fun y hy => by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec,
        ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
    have h4 := congrArg star (h3 _ h2)
    rw [aux_sym_4629, star_star, star_zero] at h4
    have h5 : (Nᴴ * H * E)ᴴ.map star = (Nᴴ * H * E)ᵀ := Matrix.ext fun _ _ => star_star _
    have aux_sym_10106 := congrArg (fun A => Aᵀ *ᵥ z) aux_sym_1133
    simp only [transpose_sub, sub_mulVec] at aux_sym_10106
    rw [← h5, h4, ← aux_sym_1771, h3 z hz, transpose_smul, transpose_one, smul_mulVec, one_mulVec,
      sub_zero] at aux_sym_10106
    exact (smul_eq_zero.1 aux_sym_10106.symm).resolve_left c0
  have inj' : Function.Injective N.mulVec :=
    (injective_iff_map_eq_zero N.mulVecLin).2 inj
  have d0 : N.det ≠ 0 := fun h0 => by
    obtain ⟨v, v0, aux_sym_6589⟩ := exists_mulVec_eq_zero_iff.2 h0
    exact v0 (inj v aux_sym_6589)
  have hG := h.conjTranspose_mul_mul_same inj'
  obtain ⟨Ω, rfl⟩ : ∃ Ω, E = N * Ω := ⟨N⁻¹ * E, by rw [mul_nonsing_inv_cancel_left _ _ d0.isUnit]⟩
  rw [nonsing_inv_mul_cancel_left _ _ d0.isUnit]
  refine ⟨d0, ?_⟩
  have e1 : Nᴴ * H * (N * Ω) = Nᴴ * H * N * Ω := by simp only [Matrix.mul_assoc]
  have e2 : (N * Ω)ᴴ * H * (N * Ω) = Ωᴴ * (Nᴴ * H * N * Ω) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1] at aux_sym_1133
  rw [e2] at aux_sym_2758
  have aux_sym_8744 := real aux_sym_5926
  generalize Nᴴ * H * N = G at *
  have aux_sym_7356 : Gᵀ = G := by rw [← aux_sym_8744, ← aux_sym_1771, hG.1.eq, aux_sym_8744]
  rw [mm, aux_sym_8744] at aux_sym_1133
  have aux_sym_5336 : G * Ω.map star = G * Ω - (2 * Complex.I * c : ℂ) • 1 := by rw [← aux_sym_1133]; abel
  have aux_sym_5555 : Ωᴴ * G = Ωᵀ * G - (2 * Complex.I * c : ℂ) • 1 := by
    have := congrArg transpose aux_sym_5336
    rwa [transpose_mul, transpose_sub, transpose_mul, aux_sym_7356, transpose_smul, transpose_one] at this
  have aux_sym_3657 := real aux_sym_2758
  have aux_sym_9236 : Ωᴴ.map star = Ωᵀ := by ext; simp
  rw [mm, mm, aux_sym_8744, aux_sym_9236, aux_sym_5336, ← Matrix.mul_assoc Ωᴴ, aux_sym_5555, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, sub_right_inj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at aux_sym_3657
  have aux_sym_4960 : Ωᵀ = Ω := smul_right_injective _ c0 aux_sym_3657
  refine ⟨aux_sym_4960, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin g) (Fin g) ℂ, Y = (Ω.map Complex.im).map (↑) := ⟨_, rfl⟩
  have aux_sym_2778 : Ω - Ω.map star = (2 * Complex.I : ℂ) • Y := by
    ext i j
    rw [Matrix.sub_apply, map_apply, Complex.star_def, Complex.sub_conj, hY]
    simp
    ring
  have y2 : G * Y = (c : ℂ) • 1 := by
    rw [← Matrix.mul_sub, aux_sym_2778, Matrix.mul_smul, mul_smul _ (c : ℂ)] at aux_sym_1133
    exact smul_right_injective _ (by simp) aux_sym_1133
  have h_step_28263 : Y = (c : ℂ) • G⁻¹ := by
    have := congrArg (G⁻¹ * ·) y2
    simpa only [nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hG.isUnit),
      Matrix.mul_smul, Matrix.mul_one] using this
  have aux_sym_9215 : Y.PosDef := h_step_28263 ▸ hG.inv.smul (by exact_mod_cast hc)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    simpa using congrArg Complex.im (congrFun (congrFun aux_sym_4960 i) j)
  · have := aux_sym_9215.dotProduct_mulVec_pos (x := aux_sym_822 x) fun h0 => hx (funext fun i => by
      simpa [aux_sym_822] using congrFun h0 i)
    have e : star (aux_sym_822 x) ⬝ᵥ Y *ᵥ aux_sym_822 x = ((star x ⬝ᵥ Ω.map Complex.im *ᵥ x : ℝ) : ℂ) := by
      simp [hY, aux_sym_822, dotProduct, mulVec]
    rw [e] at this
    exact_mod_cast this

theorem aux_eq_lem_3945 (h : aux_sym_4990 Ω) {a b : V (Fin g)} (e : aux_sym_5201 Ω a = aux_sym_5201 Ω b) : a = b := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  exact P.injective (by rwa [hP])

end aux_sym_2950.T
