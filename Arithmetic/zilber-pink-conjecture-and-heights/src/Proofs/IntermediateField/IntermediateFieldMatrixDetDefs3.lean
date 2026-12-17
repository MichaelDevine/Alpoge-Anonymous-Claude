import Proofs.Matrix.MatrixDetFinrankEqZero5
import Proofs.MvPolynomial.MvpolyMatrixRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
class aux_sym_9700 where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : aux_sym_9700] {g : ℕ} {τ : aux_sym_3628 g} {s x y : ℂ} {B B' : ℝ}
def aux_sym_1830 (B : ℝ) (x : ℂ) : Prop := W.aux_sym_1830 B x ∧ x ∈ κ.K
theorem mono (h : aux_sym_1830 B x) (l : B ≤ B') : aux_sym_1830 B' x := ⟨W.aux_sym_3091.mono h.1 l, h.2⟩
theorem aux_sym_256 : aux_sym_1830 B 0 := ⟨W.aux_sym_3091.aux_sym_256, zero_mem _⟩
theorem mul (h : aux_sym_1830 B x) (h' : aux_sym_1830 B' y) : aux_sym_1830 (B + B') (x * y) := ⟨W.aux_sym_3091.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : aux_sym_1830 B x) (n : ℕ) : aux_sym_1830 (n * B) (x ^ n) := ⟨W.aux_sym_3091.pow h.1 n, pow_mem h.2 n⟩
theorem sum_of_complex_lem_25 {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, aux_sym_1830 B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    aux_sym_1830 (B' + B) (∑ i, f i) := ⟨T.sum_of_complex_lem_25 f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem of_exp_lem_5 (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : aux_sym_1830 B n := ⟨T.of_exp_lem_5 n h, intCast_mem _ n⟩
theorem aux_lem_11084 (R k : ℕ) : aux_sym_1830 (k * R) ((R : ℂ) ^ k) := ⟨T.aux_lem_11084 R k, pow_mem (natCast_mem _ R) k⟩
theorem aux_lem_31490 {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : aux_sym_1830 0 z :=
  ⟨T.aux_lem_31490 hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem eq_of_complex_lem_274 {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← eq_of_complex_lem_256, Int.cast_natCast, h, aux_lem_5761]
theorem aux_lem_16600 (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : aux_sym_1830 0 (ex q) := ⟨T.aux_lem_16600 q, κ.un _ (eq_of_complex_lem_274 n (by exact_mod_cast h))⟩
def AuxNs366 (s : ℂ) (B : ℝ) (τ : aux_sym_3628 g) : Prop := ∀ (y : aux_sym_6975 g → ℚ) (n : aux_sym_6975 g → ℤ), (∀ i, κ.Q * y i = n i) → aux_sym_1830 B (s * aux_sym_9078.aux_sym_5344 τ y)
theorem aux_sym_5201 (hτ : τ ∈ aux_sym_5808 g) (h : AuxNs366 s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, aux_sym_1830 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    aux_sym_1830 (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → aux_sym_6975 g → ℚ := fun k => Sum.elim (fun j => (aux_sym_8275 k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - aux_sym_8275 p.2 j) * aux_sym_8275 p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ))) =
      ∑ p, F (aux_sym_8275 p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, aux_decl_324 hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← aux_lem_32162, ← aux_lem_32162]
    congr 2
    change _ = _ + ((AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [aux_eq_lem_4516]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((norm_of_complex_lem_19 hτ _).of_norm.mul_left _).mul_left _]
  refine sum_of_complex_lem_25 _ (fun p => ?_) (by convert aux_le_lem_9885 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [aux_eq_lem_7111, auxDef_12410] using mul (mul (hF (aux_sym_8275 p.2)) (aux_lem_16600 (q p) (∑ j, (n j - 2 * R * aux_sym_8275 p.2 j) * aux_sym_8275 p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (aux_sym_8275 p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem aux_sym_9805 (hτ : τ ∈ aux_sym_5808 g) (h : AuxNs366 s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : aux_sym_3628 g} (h' : τ' ∈ aux_sym_5808 g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((AuxNs6879.aux_sym_9701 X)ᵀ * τ * AuxNs6879.aux_sym_9701 X + AuxNs6879.aux_sym_9701 S)) (c : aux_sym_6119 g M) :
    aux_sym_1830 (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * aux_sym_9136 M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [aux_sym_9136, aux_eq_lem_7111, auxDef_12410, split hN (norm_of_complex_lem_19 h' _).of_norm, Finset.mul_sum]
  refine sum_of_complex_lem_25 _ (fun r => ?_) (by simpa using aux_le_lem_9885 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (aux_sym_8275 r + (N : ℤ) • m) - aux_sym_8275 (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ aux_sym_8275 (c ∘ .inl)) +
    N ^ 2 * (aux_sym_8275 (c ∘ .inr) ⬝ᵥ aux_sym_8275 (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_step_33492 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine eq_of_complex_lem_13 (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ aux_sym_8275 (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert aux_sym_5201 hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : AuxNs6879.aux_sym_7755 (aux_sym_8275 r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • AuxNs6879.aux_sym_7755 (u m) := by
      ext j; simp [u, aux_eq_lem_4516, aux_sym_8275]; field_simp
    have e2 : ∀ f : Fin g → aux_sym_6975 g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • AuxNs6879.aux_sym_7755 (aux_sym_8275 (c ∘ f)) := fun f => by
      ext j; simp [aux_eq_lem_4516, aux_sym_8275]; field_simp
    have aux_sym_7858 : (AuxNs6879.aux_sym_7755 (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • AuxNs6879.aux_sym_9701 X *ᵥ AuxNs6879.aux_sym_7755 (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [eq_of_matrix_lem_315, this, mulVec_add, mulVec_smul]
      ext j; simp [aux_eq_lem_4516]; field_simp; ring
    rw [inj.extend_apply, E, aux_sym_7858, term, e1, e2, e2, ← aux_lem_32162, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (AuxNs6879.aux_sym_9701 X)ᵀ, vecMul_transpose, eq_of_matrix_lem_315 S, aux_eq_lem_15892]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact aux_lem_16600 _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact aux_sym_256
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_step_33492]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem aux_sym_138 {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ aux_sym_5808 g) (s0 : s ≠ 0) (h : AuxNs366 s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : AuxNs196 g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      aux_sym_1830 (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => aux_sym_9136 M (complexDef_601 α τ) i ^ 2)
        (fun i => ((aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂).det * aux_sym_9136 M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : aux_sym_345 A = _⟩ := clear hd
  have sp : ∀ (α : AuxNs196 g ℚ) (A : AuxNs196 g ℤ), α ∈ symplecticGroup (Fin g) ℚ → aux_sym_345 A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => aux_sym_5009 (by
    rw [aux_sym_2869, aux_sym_2869, aux_eq_lem_7955, aux_eq_lem_8133, aux_sym_9508, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := aux_sym_9907 A (by positivity) (sp α A hα hA)
  obtain ⟨l1, aux_sym_1247, -, aux_sym_2187⟩ := aux_lem_15994 g
  have hp := mul_mem (aux_sym_1247 γ).1 hα
  have hP : aux_sym_345 (γ.1 * A) = (N : ℚ) • (aux_sym_345 γ.1 * α) := by rw [aux_sym_2869, hA, mul_smul_comm]
  have ha : α = aux_sym_345 γ⁻¹.1 * (aux_sym_345 γ.1 * α) := by
    rw [← mul_assoc, ← aux_sym_2869, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [aux_sym_345]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, aux_sym_345 γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have aux_sym_7403 : ((N : ℂ)⁻¹ • (AuxNs6879.aux_sym_9701 a)ᵀ) * ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 d) = 1 := by
    rw [smul_mul_smul_comm, ← eq_of_matrix_lem_410, ← map_mul, ad, AuxNs6879.complex_eq_of_matrix_lem_94, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : aux_sym_9701 p = fromBlocks ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 a) ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 b') 0 ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 d) := by
    have := congrArg aux_sym_9701 hP
    rw [complex_eq_of_matrix_lem_94, aux_eq_lem_5979, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [AuxNs6879.eq_of_matrix_lem_860]
  have ap : complexDef_601 p τ = ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 a * τ + (N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 b') * ((N : ℂ)⁻¹ • (AuxNs6879.aux_sym_9701 a)ᵀ) := by
    change ((aux_sym_9701 p).toBlocks₁₁ * τ + (aux_sym_9701 p).toBlocks₁₂) * ((aux_sym_9701 p).toBlocks₂₁ * τ + (aux_sym_9701 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv aux_sym_7403]
    simp
  obtain ⟨p1, -, p2⟩ := (aux_sym_2187 p hp).2 τ hτ
  have aux_sym_9054 : (aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂ = den δ.1 (complexDef_601 p τ) * ((N : ℂ)⁻¹ • AuxNs6879.aux_sym_9701 d) := by
    rw [ha, aux_eq_lem_11993, aux_eq_lem_5979, ← fromBlocks_toBlocks (AuxNs6879.aux_sym_9701 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_7403, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := aux_sym_9805 hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, eq_of_matrix_lem_410, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_619⟩ := b.mono δ
  obtain ⟨t, t2, aux_sym_9222⟩ := aux_sym_619 _ p1
  have d0 := ((aux_sym_1247 δ).2 _ p1).1
  have aux_sym_1323 : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : aux_sym_6119 g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have aux_sym_7579 : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [aux_sym_9054, ha, p2 _ (aux_sym_1247 δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (complexDef_601 p τ)).det = Δ at *
  have aux_sym_6736 : (R : ℂ) ≠ 0 := by exact_mod_cast aux_sym_7579.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [aux_sym_6736, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (aux_lem_11084 N g) (aux_lem_31490 (z := t ^ 2 / Δ * ζ i ^ 2) aux_sym_1323 (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, aux_sym_9222]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), aux_sym_7014, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have aux_sym_4684 : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (aux_le_lem_9885 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (aux_lem_11084 R (2 * g)) (of_exp_lem_5 _ aux_sym_4684)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (AuxNs6879.aux_sym_9701 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, aux_sym_9136, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (aux_sym_9284 : 0 < κ.Q) (h : T.AuxNs366 s B τ) (m : ∀ i, s * aux_sym_9136 κ.Q τ i ∈ κ.K) : AuxNs366 s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9284.ne'
  have aux_sym_1323 : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9284.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt aux_sym_9284.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), aux_lem_30812, mul_left_comm]
  refine mul_mem (κ.un _ (eq_of_complex_lem_274 (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end aux_sym_6671.aux_sym_10278.T.K
