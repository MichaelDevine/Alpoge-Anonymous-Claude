import Proofs.Convex.ConvexMatrixDetDefs2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.AuxNs4028
open Matrix Complex aux_sym_6671 AuxNs1671
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_1179)
open aux_sym_2832 (aux_sym_7858 low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : aux_sym_6975 (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem aux_sym_3138 (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem aux_sym_5835 (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem aux_sym_7965 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem aux_eq_lem_14477 (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem aux_sym_7273 (i : aux_sym_6975 g) : ω g r (aux_sym_7858 g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [aux_sym_3138 i, neg_eq_zero.2 (aux_sym_3138 i)]
theorem aux_sym_5193 (j : Fin r) : ω g r (aux_sym_7858 g r (.inr (.inl j))) = 1 := aux_sym_5835 j
theorem aux_sym_4703 (j : Fin r) : ω g r (aux_sym_7858 g r (.inr (.inr j))) = -1 := congrArg Neg.neg (aux_sym_5835 j)
theorem aux_lem_5110 : -aux_sym_2832.aux_sym_237 g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (aux_sym_7858 g r).surjective a
  obtain ⟨b, rfl⟩ := (aux_sym_7858 g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [aux_sym_2832.aux_sym_237, aux_sym_2832.aux_sym_241, aux_sym_2832.aux_sym_7739, aux_sym_7273, aux_sym_5193, aux_sym_4703, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def aux_sym_260 (t : K) : AuxNs196 (g + r) K := diagonal fun a => t ^ ω g r a
theorem aux_lem_29506 (h : s * t = 1) : (aux_sym_260 s : AuxNs196 (g + r) K) * aux_sym_260 t = 1 := by
  simp only [aux_sym_260, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def aux_sym_4629 (t : K) : AuxNs196 (g + r) K →ₗ[K] AuxNs196 (g + r) K := LinearMap.mulLeftRight K (aux_sym_260 t, aux_sym_260 t⁻¹)
theorem aux_lem_11961 (A : AuxNs196 (g + r) K) : aux_sym_4629 t A = aux_sym_260 t * A * aux_sym_260 t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem aux_sym_5952 : (aux_sym_260 t : AuxNs196 (g + r) K) * J _ K = J _ K * aux_sym_260 t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [aux_sym_260, J, aux_sym_7965, aux_eq_lem_14477, one_apply, e]
theorem aux_sym_8976 (j : Fin r) : aux_sym_260 t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [aux_sym_260, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, aux_sym_7965, aux_sym_5835, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem aux_eq_lem_15606 (A : AuxNs196 (g + r) K) (a b) : aux_sym_4629 t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [aux_lem_11961, aux_sym_260, aux_sym_260, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem aux_lem_9933 (A C : AuxNs196 (g + r) K) : aux_sym_4629 t (A * C) = aux_sym_4629 t A * aux_sym_4629 t C := by
  simp only [aux_lem_11961, mul_assoc]
  rw [← mul_assoc (aux_sym_260 t⁻¹) (aux_sym_260 t), aux_lem_29506 (inv_mul_cancel₀ h), one_mul]
theorem aux_eq_lem_9440 (A : AuxNs196 (g + r) K) : aux_sym_4629 t⁻¹ (aux_sym_4629 t A) = A := Matrix.ext fun a b => by
  rw [aux_eq_lem_15606 (inv_ne_zero h), aux_eq_lem_15606 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem aux_sym_187 {t : ℚ} (h : t ≠ 0) {A : AuxNs196 (g + r) ℚ} (p : aux_sym_2832.auxDef_2505 A) : aux_sym_2832.auxDef_2505 (aux_sym_4629 t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (aux_sym_260 s : AuxNs196 (g + r) ℚ)ᵀ = aux_sym_260 s := fun s => diagonal_transpose _
    have v := aux_sym_5952 (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => aux_sym_260 t⁻¹ * X * aux_sym_260 t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [aux_sym_2941, aux_lem_11961, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, aux_sym_5952, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [aux_lem_11961, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_8976, mulVec_smul, b, mulVec_smul, mulVec_smul, aux_sym_8976, smul_comm c, inv_smul_smul₀ h]
theorem aux_eq_lem_11232 {t : ℚ} (h : t ≠ 0) (A : AuxNs196 (g + r) ℚ) : aux_sym_2832.toC (aux_sym_4629 t A) = aux_sym_4629 (t : ℂ) (aux_sym_2832.toC A) := Matrix.ext fun a b => by
  rw [aux_eq_lem_15606 (Rat.cast_ne_zero.2 h), aux_sym_2832.toC, aux_sym_2832.toC, map_apply, map_apply, aux_eq_lem_15606 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : aux_sym_3628 (g + r)}
def aux_sym_43 (t : ℂ) (T : aux_sym_3628 (g + r)) : aux_sym_3628 (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem aux_sym_10883 (h : s * t = 1) : aux_sym_43 s (aux_sym_43 t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [aux_sym_43, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem aux_sym_4646 (m : T ∈ aux_sym_2832.aux_sym_10858 g r) : aux_sym_43 t T ∈ aux_sym_2832.aux_sym_10858 g r := ⟨Matrix.ext fun i j => by
  simp only [aux_sym_43, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (aux_sym_43 t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [aux_sym_43, aux_sym_3138]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem aux_sym_165 (a j) : aux_sym_1179 (aux_sym_43 t T) a j = t ^ ω g r a * aux_sym_1179 T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [aux_sym_1179, aux_eq_lem_14477, one_apply, e, zpow_ne_zero _ h]
theorem aux_eq_lem_2872 (u : star t = t) : aux_sym_2832.aux_sym_8744 (aux_sym_43 t T) = aux_sym_4629 t (aux_sym_2832.aux_sym_8744 T) := by
  have f : aux_sym_2832.aux_sym_7649 (aux_sym_43 t T) = aux_sym_260 t * aux_sym_2832.aux_sym_7649 T * aux_sym_260 t := by
    ext a (j | j)
    · rw [aux_sym_260, mul_diagonal, diagonal_mul]
      exact aux_sym_165 h a j
    · rw [aux_sym_260, mul_diagonal, diagonal_mul, aux_eq_lem_14477]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [aux_sym_2832.aux_sym_7649, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [aux_sym_165 h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, aux_sym_3138, neg_zero]
      · have := congrFun (aux_sym_8976 (g := g) (t := t) j) a
        rw [aux_sym_260, mulVec_diagonal] at this
        simp only [aux_sym_2832.aux_sym_7649, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, aux_sym_5835, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (aux_sym_260 t : AuxNs196 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * aux_sym_260 t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [aux_sym_260, one_apply, e, mul_comm]
  have i := aux_lem_29506 (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [aux_sym_2832.aux_sym_8744, aux_sym_2832.aux_sym_8744, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, aux_lem_11961, mul_assoc _ (aux_sym_260 t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (aux_sym_260 t) (aux_sym_260 t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem aux_sym_3824 {k : ℕ} {x : aux_sym_3583 n ℚ} (m : x ∈ aux_sym_8744 D.L D.w ℚ k) : aux_sym_4629 t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.aux_sym_1028 D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, aux_lem_5110] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [aux_eq_lem_15606 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def aux_decl_721 (i : t⁻¹.den = 1) : AuxNs79 D μ₀ r B 𝔲 where
  ρ := aux_sym_4629 t ∘ₗ e.ρ
  α := e.α
  σ μ := (aux_sym_43 t (e.σ μ).1, (e.σ μ).2)
  aux_sym_4960 := ⟨e.aux_sym_4960.1, fun A => (e.aux_sym_4960.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((aux_sym_3824 e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (aux_sym_3824 e h (D.low m))⟩⟩⟩
  aux_sym_1028 x := ⟨aux_sym_187 h (e.aux_sym_1028 x).1, (e.aux_sym_1028 x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.aux_sym_1028 x).2.2, map_sub, aux_lem_9933 h, aux_lem_9933 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← aux_eq_lem_9440 h (e.ρ x), show aux_sym_4629 t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, aux_lem_5110]
    ext a b
    rw [aux_eq_lem_15606 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : aux_sym_4629 (t : ℂ) ((2 * I) • ∑ i, μ i • aux_sym_2832.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • aux_sym_2832.toC ((aux_sym_4629 t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, aux_eq_lem_11232 h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨aux_sym_4646 a.1, a.2⟩, b, (aux_eq_lem_2872 h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (aux_sym_43 (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨aux_sym_4646 a.1, a.2⟩, b,
        (aux_eq_lem_2872 (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, aux_eq_lem_9440 h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (aux_sym_10883 (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := aux_sym_6975 g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, aux_eq_lem_15606 h, aux_sym_7273, aux_sym_4703, Finset.mul_sum]
    simp
  aux_sym_5846 s m p j := by
    have := e.aux_sym_5846 (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => aux_sym_3824 e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end AuxNs5875.Q.AuxNs4028
