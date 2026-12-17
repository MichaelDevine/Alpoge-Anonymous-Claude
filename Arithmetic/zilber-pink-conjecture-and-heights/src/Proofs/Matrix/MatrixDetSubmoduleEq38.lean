import Proofs.Matrix.MatrixDetTraceEq35
import Proofs.MvPolynomial.MvpolyMatrixDet236

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31
open Matrix Complex aux_sym_6671
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_5458 aux_sym_345 aux_sym_9036 aux_sym_1179 aux_sym_2941 aux_sym_47 den)
open aux_sym_2832 (aux_sym_10858 aux_sym_9323 aux_sym_358 low aux_sym_241 aux_sym_161 finrankComplexIInfDef)
open aux_sym_2832.aux_sym_220
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_9078.aux_sym_6119 g M))}

theorem det_norm_eq_lem_3 (H : AuxNs165) {γ : aux_sym_5458 (g + r)} (a : aux_sym_2832.AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (t : T ∈ aux_sym_10858 g r) :
    aux_sym_154 T = ‖(den γ.1 T).det‖ ^ 2 * aux_sym_154 (aux_sym_47 γ.1 T) := by
  refine det_norm_eq_of_complex_lem_3 t.1 (H.aux_sym_7798 a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (complex_eq_of_det_lem_2 (H.aux_sym_8781 a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem norm_le_of_complex_lem_84 (H : AuxNs165) (G : aux_sym_2832.aux_sym_8606 g M c 𝒯) {f : aux_sym_3628 (g + r) → ℂ} {m : aux_sym_2832.AuxNs4330 r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ aux_sym_10858 g r, ‖f T‖ ^ 2 * aux_sym_154 T ^ e ≤ K * ‖aux_sym_6144 m (aux_sym_9323 T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ aux_sym_10858 g r, ‖f T‖ ≤ C * ‖aux_sym_9078.aux_sym_9136 M (aux_sym_358 T)‖ ^ (2 * e) * ‖aux_sym_6144 m (aux_sym_9323 T)‖ := by
  have c0 := G.red.1
  refine aux_le_lem_9239 H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.aux_sym_7798 a t.1)
  rw [trace_norm_eq_lem, H.aux_lem_16850 a t.1, ← trace_norm_eq_lem] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ aux_sym_154 T ^ e := pow_le_pow_left₀ (by positivity) (det_le_lem_11 c0 t.2.1) e
  rw [det_norm_eq_lem_3 H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (aux_sym_47 γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * aux_sym_154 (aux_sym_47 γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (aux_sym_47 γ.1 T)‖ ^ 2 * aux_sym_154 (aux_sym_47 γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem aux_sym_173 (H : AuxNs165) (aux_sym_8362 : finrankComplexIInfDef) (st : aux_sym_9078.mvpolySubgroupComplexDef_13) (aux_sym_8407 : aux_sym_2832.aux_sym_10729) (hb : aux_sym_2832.aux_sym_7922) (aux_sym_10622 : aux_sym_2832.complexDef_390) (aux_sym_10091 : aux_sym_8415) (tr : auxDef_13247) (fr : auxDef_12162) : AuxNs335 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have aux_sym_9404 := hb g r M c 𝒯 G
  obtain ⟨-, B, t, h_step_10505, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : aux_sym_5046 n ℂ) T', aux_sym_6738 ρ T μ → aux_sym_7833 ρ ℂ p a → aux_sym_6738 ρ T' (a *ᵥ μ) → ∃ (d : aux_sym_3628 (g + r)) (z : ℂ),
      p * aux_sym_1179 T = aux_sym_1179 T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, aux_sym_5663, aux_sym_6133⟩ := (hB T μ h).2.2 p a T' A h'
    have aux_sym_3129 : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← aux_sym_5663, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], aux_sym_5663, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero aux_sym_3129)
    rw [← aux_sym_6133, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit aux_sym_3129), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ aux_sym_3129, one_pow, mul_one]
  have aux_sym_8840 : ∀ χ ∈ s, ∃ m, aux_sym_4396 M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.aux_sym_204 aux_sym_10091 H.m1 χ
    have aux_sym_9982 : ∀ T ∈ aux_sym_10858 g r, ∀ S : aux_sym_3628 r, S.IsSymm → f χ (B (T + aux_sym_161 g S)) = aux_sym_6144 m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.aux_lem_30891 aux_sym_8362 u
      obtain ⟨v, v2, q⟩ := P.aux_sym_1440 aux_sym_10091 y
      obtain ⟨A, w⟩ := P.aux_sym_3150 aux_sym_10091 H.m1 H.aux_sym_9946 H.aux_sym_3185 y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [eq_of_complex_lem_1095 d1, aux_eq_lem_12262, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, aux_sym_6144, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ aux_sym_154 T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp h_step_10505.differentiableOn fun T u => (P.aux_lem_30891 aux_sym_8362 u).imp fun μ h => (hB _ μ h).1,
      aux_sym_9982, norm_le_of_complex_lem_84 H G (K := C ^ 2 * aux_sym_154 T₀ ^ ((g + r + 1) * k) * ‖aux_sym_6144 m (-aux_sym_9323 T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (aux_sym_9323 T₀ - aux_sym_9323 T).IsSymm := ((H.aux_sym_9946 g r).1 _ h₀.1).2.1.sub ((H.aux_sym_9946 g r).1 _ u).2.1
    obtain ⟨u1, aux_sym_8753, aux_sym_10939, -⟩ := H.aux_sym_3150 u y
    obtain ⟨μ, h⟩ := P.aux_lem_30891 aux_sym_8362 u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [aux_sym_10939, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have aux_sym_1323 := det_norm_eq_of_complex_lem_3 u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [aux_sym_154, aux_sym_8753, ← aux_sym_154] at aux_sym_1323
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = aux_sym_6144 m (-aux_sym_9323 T₀) * aux_sym_6144 m (aux_sym_9323 T) * f χ (B (T + aux_sym_161 g (aux_sym_9323 T₀ - aux_sym_9323 T))) := by
      rw [aux_sym_9982 T u _ y, ← mul_assoc, ← aux_eq_lem_6301, ← aux_eq_lem_6301, show -aux_sym_9323 T₀ + aux_sym_9323 T + (aux_sym_9323 T₀ - aux_sym_9323 T) = 0 by abel, aux_eq_lem_15726, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, aux_sym_1323, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ aux_sym_154 T₀ ^ ((g + r + 1) * k) * ‖aux_sym_6144 m (-aux_sym_9323 T₀)‖ ^ 2 *
      ‖aux_sym_6144 m (aux_sym_9323 T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, aux_sym_6602⟩ := wt H st G.aux_sym_5190 (θ := aux_sym_2832.co (g := g) (r := r) M) fun T u x => aux_eq_lem_8891 aux_sym_8407 u x
  have w := aux_mem_lem_1417 aux_lem_17794 (d := 0) (Submodule.sum_mem (aux_sym_10315 g M _ Set.univ) fun χ x =>
    (aux_sym_8840 χ x).elim fun m h => h.aux_sym_179 trivial) (2 * e)
  have := eq_zero_of_complex_lem_152 aux_sym_8407 aux_sym_10622 G aux_sym_9404 w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := aux_sym_9404.sep T u T' u' ⟨z, fun o => ((aux_sym_9404.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (aux_sym_9404.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.aux_lem_30891 aux_sym_8362 u
    obtain ⟨A', h'⟩ := h.aux_sym_47 H.aux_sym_1247 H.aux_sym_3185 A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := eq_of_complex_lem_1095 d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, aux_sym_6602 δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (aux_sym_2832.aux_sym_223 _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.aux_lem_30891 aux_sym_8362 u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end AuxNs1671.AuxNs31
