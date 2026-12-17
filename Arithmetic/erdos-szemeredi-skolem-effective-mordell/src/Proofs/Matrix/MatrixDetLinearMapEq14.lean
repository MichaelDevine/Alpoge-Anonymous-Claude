import Proofs.Matrix.MatrixDetComplex45
import Proofs.Matrix.MatrixComplexExists
import Proofs.Matrix.MatrixDetComplexEq14

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem AuxNs393.aux_eq_lem_14220 (T : AuxNs393 (Fin g)) : ∃ γ : AuxNs4456 (Fin g),
    (∀ a, γ.map a = T.map a + aux_decl_185 2 T.aux_sym_8482) ∧ ∀ a, γ.phase a = ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (aux_decl_185 n l) = aux_decl_185 n l' := fun n l =>
    (T.fld_401 l).imp fun l' e => by rw [aux_decl_185, aux_decl_185, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (aux_decl_185 2 T.aux_sym_8482)),
    fun a => ex (sym (aux_decl_185 2 T.aux_sym_8482) (T.map a)), fun n a a' => ?_, ⟨T.aux_sym_8482, by simp⟩,
    fun a => norm_eq_lem_93 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [AuxNs56, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.fld_43 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, aux_decl_185, aux_decl_185, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, aux_decl_185, aux_decl_185, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_9227, aux_sym_6445.aux_eq_lem_5543, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1)]
    generalize T.aux_sym_8482.1 ⬝ᵥ l'.2 - T.aux_sym_8482.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem aux_eq_lem_13626 {b b' : aux_sym_6119 (Fin g) M} (h : AuxNs56 1 (aux_sym_283 b) (aux_sym_283 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [aux_sym_283, aux_decl_185, aux_sym_5846] using congrFun (congrArg Prod.snd hl) i))

theorem aux_lem_30497 (hM : M ≠ 0) (b : aux_sym_6119 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (aux_sym_283 b) (aux_sym_5846 l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [aux_sym_6445.aux_sym_10726, aux_sym_6445.aux_eq_lem_6377, aux_sym_6445.aux_eq_lem_5543]
  generalize (aux_sym_6445.up b).1 ⬝ᵥ l.2 - (aux_sym_6445.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem AuxNs393.aux_exists_lem_242 (T : AuxNs393 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : AuxNs312 g M, ∀ Ω W κ, aux_sym_4990 Ω → aux_sym_4990 W → T.AuxNs4634 Ω W κ → s.aux_sym_9908 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.aux_eq_lem_14220
  have h₁ (b : aux_sym_6119 (Fin g) M) : ∃ (b' : aux_sym_6119 (Fin g) M) (l : _), γ.map (aux_sym_283 b) = aux_sym_283 b' + aux_sym_5846 l := by
    obtain ⟨b', l, e⟩ := (((γ.fld_2461 M _ _).2 (aux_lem_13716 hM dvd_rfl b)).trans
      (γ.map_zero.aux_lem_32055 h₂ hM)).aux_lem_27891 hM
    exact ⟨b', l, by simpa [aux_decl_185, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : AuxNs56 1 (γ.map (aux_sym_283 b)) (aux_sym_283 (σ b)) := ⟨l b, by simp [hσ, aux_decl_185]⟩
  have h₄ (b : aux_sym_6119 (Fin g) M) : complexDef_561 b ≠ 0 := aux_sym_6445.aux_ne_zero_lem_866 _
  refine ⟨⟨σ, fun b => complexDef_561 b * γ.phase (aux_sym_283 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (aux_sym_283 (σ b)) (aux_sym_5846 (l b))) /
    complexDef_561 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ h_step_54887 hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.aux_exists_lem_553 hM h₂ (aux_lem_13716 hM dvd_rfl b)
    exact ⟨b', aux_eq_lem_13626 ((h₃ b').symm.trans e)⟩
  · have k (b : aux_sym_6119 (Fin g) M) : complexDef_561 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, aux_eq_lem_14490, one_pow]
    have k' : γ.phase (aux_sym_283 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, aux_sym_6445.aux_sym_10726, ← aux_decl_185, γ.aux_sym_757 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, aux_lem_30497 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.fld_2461 4 _ _).1 (hq.trans (γ.map_zero.aux_lem_32055 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.aux_sym_339 two_ne_zero (one_dvd 2)).trans ((γ.fld_2461 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_84 h_step_54887 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, AuxNs312.null, aux_eq_lem_6215 h_step_54887.1, aux_eq_lem_6215 hW.1,
      h.2.2, aux_sym_79, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← aux_eq_lem_4925 hW.1, eq_of_option_lem_80, aux_eq_lem_4925 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => matrixComplexOptionDef_13 Ω (aux_sym_283 (f i)) j) = of (fun i j => (κ * (γ.phase (aux_sym_283 (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (aux_sym_283 (σ (f i))) (aux_sym_5846 (l (f i)))))) *
          ((of fun i j => matrixComplexOptionDef_13 W (aux_sym_283 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, eq_of_option_lem_80,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, complexDef_561 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, AuxNs312.aux_sym_198, aux_eq_lem_4962 h_step_54887, aux_eq_lem_4962 hW, matrixDetComplexDef_22, e, det_mul_column,
      det_mul, matrixDetComplexDef_22, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, card_eq_lem_173, Function.comp_apply, auxDef_4242]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem AuxNs312.aux_lem_9833 : ∃ s : AuxNs312 g M, s.AuxNs90 ∧ ∀ Ω, s.null Ω = matrixComplexDef_138 M Ω ∧
    s.aux_sym_198 Ω = fun f => auxDef_8630 M Ω f ^ 4 := by
  let s : AuxNs312 g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = matrixComplexDef_138 M Ω ∧ s.aux_sym_198 Ω = fun f => auxDef_8630 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [AuxNs312.aux_sym_198, s]⟩
  have k (Ω) : s.aux_sym_9908 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω h_step_54887 => ⟨Ω, h_step_54887, k Ω⟩, fun Ω h_step_54887 => ⟨Ω, h_step_54887, k Ω⟩⟩, h⟩

theorem AuxNs312.aux_exists_lem_533 (r s : AuxNs312 g M) :
    ∃ u : AuxNs312 g M, ∀ Ω W Z, r.aux_sym_9908 Ω W → s.aux_sym_9908 W Z → u.aux_sym_9908 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.aux_sym_757, s.aux_sym_757, one_mul], fun χ h => s.aux_sym_6206 _ (r.aux_sym_6206 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, AuxNs312.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, AuxNs312.aux_sym_198, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem AuxNs57.matrix_complex_eq_lem_49 {W : Matrix (Fin g) (Fin g) ℂ} (s : AuxNs57 Ω W) :
    ∃ (T : AuxNs393 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, aux_sym_4990 Z → aux_sym_4990 (f Z) ∧ (∃ Y, aux_sym_4990 Y ∧ f Y = Z) ∧ ∃ κ, T.AuxNs4634 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨of_matrix_lem_150 k hS, matrix_complex_eq_lem_41 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨of_matrix_det_lem_65 k hU, matrix_complex_eq_of_det_lem k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, matrixComplexDef_99 i, rfl, fun Z k =>
      ⟨aux_lem_24135 k i, aux_eq_lem_11573 k i, _, complex_lem_171 k i⟩⟩

theorem aux_exists_lem_242 (hM : M ≠ 0) (h₂ : Even M) (h : aux_sym_4990 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen AuxNs57 Ω W) : ∃ s : AuxNs312 g M, s.AuxNs90 ∧ s.aux_sym_9908 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := AuxNs312.aux_lem_9833 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.matrix_complex_eq_lem_49
    obtain ⟨s, hs⟩ := T.aux_exists_lem_242 hM h₂
    have k (Z) (aux_sym_5944 : aux_sym_4990 Z) : s.aux_sym_9908 Z (f Z) := (hf Z aux_sym_5944).2.2.elim fun κ => hs _ _ κ aux_sym_5944 (hf Z aux_sym_5944).1
    obtain ⟨u, hu⟩ := r.aux_exists_lem_533 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z aux_sym_5944 => ?_⟩, hu _ _ _ r₂ (k _ (aux_lem_30932 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z aux_sym_5944).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end AuxNs4304
