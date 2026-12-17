import Proofs.Matrix.MatrixDetLinearMapEq11
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq6
import Proofs.Scheme.SchemeNumberFieldMatrixEq2

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs

variable {K : AuxStruct297} [NumberField K] {A B : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g q k m m' : ℕ} {F : AuxNs4899 A e g}
  {F' : AuxNs4899 B e g} {Y : AuxNs852 g q m (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))}
  {Y' : AuxNs852 g q m' (aux_sym_3628 B (e.comp (algebraMap K aux_sym_4014))) (aux_sym_34 (e '' K))}

omit [NumberField K] in
private theorem AuxNs4899.AuxNs3886.aux_eq_lem_11567 (h : F.AuxNs3886 Y) {σ : SchemeGaloisNs.aux_sym_34 (e '' K)} {s : AuxNs181 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : AuxStruct92 A) : Y.action σ (aux_sym_3628.map A e rfl P) = aux_sym_3628.map A e rfl (s • P) := by
  refine aux_sym_3628.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 e) P.aux_decl_92) =
    CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 e) (CategoryTheory.CategoryStruct.comp (schemeRingHomDef_27 (s.1 : aux_sym_4014 →+* aux_sym_4014)) P.aux_decl_92)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : aux_sym_4014 →+* aux_sym_4014) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (hs z).symm]

private theorem aux_eq_lem_6041 {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem AuxNs4899.AuxNs3886.aux_lem_19266 (h : F.AuxNs3886 Y) (h' : F'.AuxNs3886 Y') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}
    (u : Y.AuxNs6401 Y' U) (u' : Y'.AuxNs6401 Y U.symm) : AuxNs6453 A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.aux_sym_5808.aux_lem_29120
  obtain ⟨P', hP'⟩ := Y'.cover.aux_sym_5808.aux_lem_29120
  obtain ⟨T, hT⟩ := u.linear
  have aux_sym_1139 (z) : ∃ a, N *ᵥ aux_sym_5201 Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) : toLin' (N' * T * N⁻¹) (N *ᵥ aux_sym_5201 Y.cover.Ω a) = N' *ᵥ aux_sym_5201 Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, aux_eq_lem_6041 hN, ← mulVec_mulVec, ← hT, LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨b, rfl⟩ := aux_sym_1139 w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, aux_eq_lem_6041 hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine aux_lem_28313.aux_lem_19266 F F' (.ofInjectiveEndo _ inj) (fun z => ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := aux_sym_1139 z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := aux_sym_1139 z
    obtain ⟨b, rfl⟩ := aux_sym_1139 w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := aux_sym_2950.T.aux_lem_5192 e s.1
    let τ : SchemeGaloisNs.aux_sym_34 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.aux_eq_lem_11567 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.aux_eq_lem_11567 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (AuxNs257 g → ℝ) ≃ₗ[ℝ] V (Fin g)} {E E' a : Matrix (AuxNs257 g) (AuxNs257 g) ℤ}
  {U : V (Fin g) →ₗ[ℝ] V (Fin g)}

omit [NumberField K] in
private theorem AuxNs4899.AuxNs2025.aux_lem_18656 (form : F.AuxNs2025 Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ aux_sym_5201 Y.cover.Ω x)) {x : AuxNs257 g → ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : AuxNs257 g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.fld_501.2.1 (by simpa using hc)⟩

theorem AuxNs4899.AuxNs3886.of_det_exp_lem (h : F.AuxNs3886 Y) (h' : F'.AuxNs3886 Y') (hN : N.det ≠ 0) (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ aux_sym_5201 Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ aux_sym_5201 Y'.cover.Ω x)) (form : F.AuxNs2025 Y.cover.Ω N T E)
    (aux_sym_7140 : F'.AuxNs2025 Y'.cover.Ω N' T' E') (linear : AuxNs246 F.complex F'.complex a)
    (conjugate : ∀ s, AuxNs2408 (F.law s) (F'.law s) a a) (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.AuxNs6401 Y' U := by
  have kernel (v) (aux_sym_6589 : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.aux_lem_18656 map aux_sym_6589
    rw [hU, map', aux_sym_7140.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ aux_sym_6589 hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (matrix_complex_iff_lem F.fld_501 F'.fld_501).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM, ← aux_eq_lem_6041 hN' (aux_sym_5201 _ _), hU,
      aux_sym_7140.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.exists_of_number_field_lem_3 F' linear
  have point (c : AuxNs257 g → ℚ) : Y.cover.map (T fun i => c i) = aux_sym_3628.map A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : AuxNs257 g → ℚ) : Y'.cover.map (U (T fun i => c i)) = aux_sym_3628.map B e rfl (φ (F.torsion c)) := by
    rw [hU, map', aux_sym_7140.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_83 e σ.1
  let s : AuxNs181 K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at aux_sym_6589
  obtain ⟨c, hc⟩ := form.aux_lem_18656 map aux_sym_6589
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i => (c i : ZMod n)) i)
  have law := (F.fld_491 s n c c').2 (funext hc').symm
  rw [point, h.aux_eq_lem_11567 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.aux_eq_lem_11567 hs, (AuxNs4899.aux_iff_lem_2012 hφ hφ s).1 (conjugate s) n c, law, ← point', this]

omit [NumberField K] in
theorem AuxNs852.AuxNs6401.exists_of_det_exp_lem (u : Y.AuxNs6401 Y' U) (hN : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ aux_sym_5201 Y.cover.Ω x)) (form : F.AuxNs2025 Y.cover.Ω N T E)
    (aux_sym_7140 : F'.AuxNs2025 Y'.cover.Ω N' T' E') (hE : AuxNs1974 F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.auxDef_8468 Y' (4 ^ H) (Y.aux_sym_38 Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, h_step_54887, hM, second⟩ := F.det_ne_zero_of_matrix_lem_21 (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt, transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by norm_num))))).add_posSemidef small)
  refine u.exists_of_matrix_linear_map_lem (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) h_step_54887 (fun v => ?_) (fun v aux_sym_6589 => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, aux_eq_lem_6041 hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.aux_lem_18656 map aux_sym_6589
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, aux_sym_7140.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose, smul_eq_mul]
    ring

end AuxNs4304
