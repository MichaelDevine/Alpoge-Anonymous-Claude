import Proofs.Matrix.MatrixTraceFinrank2
import Proofs.Matrix.MatrixDetTraceIff
import Proofs.Matrix.MatrixTraceSubmodule8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem aux_sym_5360 (aux_sym_10256 : aux_sym_3740) {𝔩 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_5787 𝔩 τ) : aux_sym_2859.matrixTraceDef_3 (aux_sym_212 𝔩) := fun x hx H =>
  aux_sym_2859.aux_lem_5426 (((aux_sym_10256 g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z aux_sym_5944 =>
    (aux_sym_2859.matrix_lem_138 𝔩.toSubmodule Z).1 aux_sym_5944 x H).trans aux_sym_2859.aux_sym_8297.map_zero.symm)

theorem aux_sym_4651 (aux_sym_10256 : aux_sym_3740) (aux_sym_7881 : auxDef_1901) (aux_sym_7014 : aux_sym_2859.aux_sym_10725) : aux_sym_2197 := by
  intro g c c0
  obtain ⟨C, aux_sym_7881⟩ := aux_sym_7881 g c c0
  obtain ⟨a, aux_sym_7014⟩ := aux_sym_7014 (aux_sym_6975 g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X aux_sym_2679 hs => ?_⟩⟩
  · obtain ⟨v, aux_sym_6589, aux_sym_2167⟩ := aux_sym_7881 𝔩 τ N hr h hd
    have aux_sym_3759 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • aux_sym_2859.AuxNs283 (aux_sym_2859.aux_sym_3395 v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [aux_sym_2859.AuxNs283, aux_sym_2859.aux_sym_5049, aux_sym_2859.aux_sym_3395, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, aux_sym_3759,
        -Fintype.sum_sum_type]
    refine aux_sym_2859.aux_lem_2887 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [aux_sym_2859.aux_sym_441]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← aux_sym_2859.aux_eq_lem_4315, ← aux_sym_2859.eq_of_matrix_lem_607]
      exact (aux_sym_2167 _).1
    · obtain ⟨e, z, e0, hz⟩ := aux_sym_2859.aux_lem_18546 x
      have : (N : ℚ) • aux_sym_2859.aux_sym_3395 z = aux_sym_2859.aux_sym_3395 (aux_sym_2859.AuxNs283 v z) := sub_eq_zero.1 (aux_sym_5360 aux_sym_10256 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (aux_sym_2167 z).1) (aux_sym_2167 z).2)
      rw [aux_sym_2859.eq_of_matrix_lem_607, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ aux_sym_3759]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (aux_sym_6589 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (aux_sym_2859.aux_le_lem_4037 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (aux_sym_7014 𝔩.toSubmodule X aux_sym_2679 hs).2 (aux_sym_5360 aux_sym_10256 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem aux_lem_30912 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem aux_lem_5273 {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast aux_lem_30912 (n := 8 * M ^ 2) (by positivity)

theorem aux_lem_14276 {M : ℕ} (h : 0 < M) {k : AuxStruct297} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (aux_lem_5273 h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem aux_eq_lem_1545 (γ : aux_sym_5458 g) (Y : AuxNs196 g ℚ) : ∃ A, aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹ = Y := by
  have aux_sym_1850 : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (aux_eq_lem_16242 γ)
  exact ⟨aux_sym_345 γ⁻¹.1 * Y * aux_sym_345 γ.1, by
    rw [inv_eq_right_inv aux_sym_1850, ← mul_assoc, ← mul_assoc, aux_sym_1850, one_mul, mul_assoc, aux_sym_1850, mul_one]⟩

theorem aux_lem_9933 (γ : aux_sym_5458 g) (A B : AuxNs196 g ℚ) : aux_sym_345 γ.1 * A * (aux_sym_345 γ.1)⁻¹ * (aux_sym_345 γ.1 * B * (aux_sym_345 γ.1)⁻¹) =
    aux_sym_345 γ.1 * (A * B) * (aux_sym_345 γ.1)⁻¹ := by
  rw [inv_eq_left_inv (aux_eq_lem_16242 γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (aux_sym_345 γ⁻¹.1), aux_eq_lem_16242, one_mul]

theorem aux_sym_10718 (aux_sym_1247 : AuxNs459) (aux_sym_6849 : aux_sym_11004) : aux_sym_2249 := by
  intro g γ τ
  have sp := ((aux_sym_1247 g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, aux_sym_1028⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, aux_sym_7858⟩ := aux_sym_6849 g _ sp
    obtain ⟨h_step_36266, aux_sym_4629⟩ := e1 𝔥
    rw [(aux_sym_1247 g).1]
    refine ⟨h_step_36266, ⟨((aux_sym_7858 _ _ aux_sym_4629).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (aux_sym_7858 _ _ aux_sym_4629).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := aux_eq_lem_1545 γ A
    obtain ⟨B, rfl⟩ := aux_eq_lem_1545 γ B
    rw [aux_lem_9933, aux_lem_9933, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (aux_sym_1028 A ((aux_sym_4629 A).2 hA) B ((aux_sym_4629 B).2 hB))
  obtain ⟨π, ζ, aux_sym_7014, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((aux_sym_1247 g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have aux_sym_10749 := fun i => aux_lem_14276 hM hk.2.2.1 (aux_sym_7014 i)
  refine ⟨⟨(aux_sym_1247 g).1 _ _ ▸ (((aux_sym_1247 g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨aux_sym_5940, t, t0, ht⟩ => ⟨aux_sym_5940, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [aux_sym_177, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (aux_sym_10749 j) (aux_sym_10749 i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * aux_sym_9136 M τ i) = ζ i * (t * aux_sym_9136 M τ i) by field_simp]
    refine ⟨mul_mem (aux_sym_10749 i) (ht i).1, (IsIntegral.of_pow (by positivity) (aux_sym_7014 i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, aux_sym_7014, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem aux_sym_1654 (aux_sym_9858 : aux_sym_448) (f2 : aux_sym_2859.aux_sym_4354) : aux_sym_6404 := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, aux_sym_9858⟩ := aux_sym_9858 g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨aux_sym_5940, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, aux_sym_8380⟩ := B.aux_sym_4076 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖aux_sym_9136 M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 aux_sym_8380 i hi)) aux_sym_5940 (hs i).2.1 (hs i).2.2
    have b : ‖s * aux_sym_9136 M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖aux_sym_9136 M τ l‖ * (‖s‖ * ‖aux_sym_9136 M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖aux_sym_9136 M τ i‖ * (‖s‖ * ‖aux_sym_9136 M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have aux_sym_3129 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |aux_sym_209 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg aux_sym_3129) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum aux_sym_3129 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((aux_sym_9858 τ hr).2 i j)
  have h5 := abs_sub (aux_sym_822 τ i j + aux_sym_209 (τ.map im) i j) (aux_sym_209 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem aux_sym_712 : AuxNs1892 := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, aux_sym_5214, hL⟩ => ⟨Module.finrank_pos.trans_le aux_sym_5214, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : AuxStruct297 := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := aux_lem_5273 hM
    have aux_sym_2279 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional aux_sym_2279
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ aux_sym_5214))⟩
    rw [adjoin.finrank aux_sym_2279, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | aux_sym_3759 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast aux_sym_3759
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, aux_sym_2778, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have aux_sym_7933 := Real.log_nonneg aux_sym_2778
  have l1 := Real.log_le_self (zero_le_one.trans aux_sym_2778)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := aux_sym_2859.aux_le_lem_4037 p2 (2 * (a + 1))
  have aux_sym_1112 : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at aux_sym_1112
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans aux_sym_1112)), one_le_mul_of_one_le_of_one_le aux_sym_1112 aux_sym_2778]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans aux_sym_1112) aux_sym_7933)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (aux_le_lem_1669 (by positivity) h2 2))

end aux_sym_9078.aux_sym_7320
