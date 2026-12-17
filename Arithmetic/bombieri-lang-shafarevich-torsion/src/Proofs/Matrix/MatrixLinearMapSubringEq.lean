import Proofs.Matrix.MatrixLinearMapSubringMem

namespace AuxNs4304

open AuxNs2092.K AuxNs2092.K.aux_sym_6445 aux_sym_1701 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem eq_of_complex_lem_771 (n : ℕ) (s : ℂ) : ex (n * s) = ex s ^ n := by
  rw [ex, mul_left_comm, Complex.exp_nat_mul, ex]

private theorem aux_eq_lem_15667 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) : aux_sym_5846 (k • m) = k • aux_sym_5846 m := by
  ext <;> simp [aux_sym_5846]

private theorem aux_eq_lem_12496 (c : ℚ) (a : aux_sym_9092 (Fin g)) : aux_sym_152 (c • a) = (c : ℝ) • aux_sym_152 a := by
  ext <;> simp [aux_sym_152]

private theorem aux_sym_8660 {d d' : ℝ} (hF : aux_sym_8435 W d F) (hG : aux_sym_8435 W d' G) : aux_sym_8435 W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, aux_lem_32162]
  ring

private theorem aux_lem_31749 (hF : aux_sym_8435 W 1 F) (n : ℕ) : aux_sym_8435 W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, eq_of_complex_lem_771, Complex.ofReal_one, one_mul]

private theorem of_complex_lem_63 (hW : aux_sym_4990 W) (κ : ℂ) (k : ℕ) (l) : aux_sym_8435 W 1 (complexDef_335 W κ k · l) :=
  (hW.aux_sym_5811.aux_sym_79 hW _).smul κ

private theorem aux_eq_lem_4046 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : aux_sym_4990 Ω) {d : ℝ} {H : V (Fin g) → ℂ} (hH : aux_sym_8435 Ω d H)
    {T : V (Fin h) → V (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a, aux_sym_5201 Ω (T a) = M *ᵥ aux_sym_5201 W a)
    (hB : ∀ a b, B a b = d * sym (T a) (T b)) : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = ex (v a ⬝ᵥ aux_sym_5201 W a) * f (aux_sym_5201 W a)) ∧
        ∀ a b, v a ⬝ᵥ aux_sym_5201 W b = v b ⬝ᵥ aux_sym_5201 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (aux_sym_822 (T a).1 ᵥ* M), fun z => f (M *ᵥ z), hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [aux_eq_lem_1677 h_step_54887.1 (T a), Complex.ofReal_mul, mul_add]

private theorem aux_lem_4516 (hW : aux_sym_4990 W) (k₀ : k ≠ 0) (z : V (Fin h)) (l m) :
    ex (sym (k • aux_sym_5846 m) z) * complexDef_335 W κ k (z + k • aux_sym_5846 m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * complexDef_335 W κ k z l := by
  have e₁ : ex ((2 * sym (aux_decl_185 k l) (aux_sym_5846 (k • m)) : ℝ) : ℂ) = 1 := by
    rw [aux_decl_185, aux_eq_lem_15667, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_6377, aux_eq_lem_9227,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), aux_eq_lem_5543, ← aux_eq_lem_6007 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]
  have e₃ : ex (sym (aux_sym_5846 (k • m)) z) * ex (-(sym (aux_sym_5846 (k • m)) z : ℝ)) = 1 := by rw [← aux_lem_32162, add_neg_cancel, aux_eq_lem_5043]
  rw [← aux_eq_lem_15667, complexDef_335, complexDef_335, complex_eq_lem_250 hW, e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * aux_sym_79 1 (aux_decl_185 k l) (aux_sym_4578 W) z) * e₃

private theorem AuxNs3271.aux_lem_145 (aux_sym_6589 : AuxNs3271 W v) (k₀ : k ≠ 0) (l) : IsRat (v (aux_decl_185 k l)) := by
  obtain ⟨m, hm⟩ := aux_sym_6589.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, aux_decl_185, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem AuxNs1135.mul (hF : AuxNs1135 W R r t B F) (hG : AuxNs1135 W R r t' B' G) :
    AuxNs1135 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.aux_sym_5811
  obtain ⟨v', f', hf', e', s'⟩ := hG.aux_sym_5811
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, aux_lem_32162, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, aux_lem_32162, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem AuxNs1135.pow (hF : AuxNs1135 W R r t B F) (n : ℕ) : AuxNs1135 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero => exact ⟨⟨0, 1, differentiable_const _, by simp [aux_eq_lem_5043], by simp⟩, by simp [aux_eq_lem_5043], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem AuxNs1135.aux_lem_16439 (hF : AuxNs1135 W R r t B F) (hW : aux_sym_4990 W) (hB : ∀ a b, B a b = n * sym a b) : aux_sym_8435 W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.aux_sym_5811
  obtain ⟨P, hP⟩ := hW.aux_lem_29120
  let u : V (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • aux_sym_822 a.1
  have symm (a b) : u a ⬝ᵥ aux_sym_5201 W b = u b ⬝ᵥ aux_sym_5201 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, aux_eq_lem_1677 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (aux_sym_5201 W a) = u a ⬝ᵥ aux_sym_5201 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (c z) * f z, (complex_deriv_lem_148.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← aux_lem_32162, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.ofReal_natCast,
      add_sub_cancel]

theorem AuxNs3271.aux_lem_25265 (aux_sym_6589 : AuxNs3271 W v) (hW : aux_sym_4990 W) (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : AuxNs1135 W R r (r * n) (fun a c => sym (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => complexDef_335 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  let u : V (Fin h) →ₗ[ℝ] V (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (aux_sym_5846 m) = aux_sym_5846 m') : u (aux_sym_5846 m) = aux_sym_5846 (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [aux_sym_5846]
  have hu : AuxNs3271 W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (aux_sym_6589.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, aux_eq_lem_8190, aux_eq_lem_3862, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_304, complex_eq_lem_304, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change AuxNs1135 W R r (r * n) (fun a c => sym (u a) (u c)) fun a => complexDef_335 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨aux_eq_lem_4046 hW (of_complex_lem_63 hW κ _ l) hM' fun a c => (one_mul _).symm, fun m x => ?_,
    fun i m => b.aux_mem_lem_2458 (pow_ne_zero 2 r₀) (hu.aux_lem_145 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := aux_sym_6589.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, aux_lem_4516 hW (pow_ne_zero 2 r₀), ← zpow_natCast, ← _root_.zpow_mul,
    ← aux_lem_5761, ← aux_lem_5761]
  congr 1
  refine eq_of_complex_lem_13 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n * (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem AuxNs3271.aux_lem_24818 (aux_sym_6589 : AuxNs3271 W v) (hW : aux_sym_4990 W) (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (l) :
    AuxNs1135 W R r 0 (fun a c => 2 * sym (v a) (v c)) fun a => complexDef_335 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  refine ⟨aux_eq_lem_4046 hW (aux_lem_31749 (of_complex_lem_63 hW κ _ l) 2) hM fun a c => by norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.aux_mem_lem_2458 (pow_ne_zero 2 r₀) (aux_sym_6589.aux_lem_145 (pow_ne_zero i r₀) m) l) 2⟩
  obtain ⟨m', e⟩ := aux_sym_6589.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ), eq_of_complex_lem_771, ← mul_pow,
    aux_lem_4516 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem AuxNs3983.AuxNs2878.of_complex_lem_306 (e : X.AuxNs2878 W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ} {F : V (Fin g) → ℂ}
    (hF : AuxNs3529 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.AuxNs5239 r R F) :
    AuxNs1135 W R r 0 (fun a c => d * sym (N (Q a)) (N (Q c))) fun a => F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.aux_sym_1762.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨aux_eq_lem_4046 X.aux_sym_5808 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a => ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [complex_eq_lem_304, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, aux_eq_lem_6377, aux_eq_lem_9227]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.aux_sym_1139 m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), aux_sym_79, e.pullback, map_add, map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)), aux_eq_lem_6377,
      aux_eq_lem_9227]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.aux_sym_1139 m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [aux_eq_lem_12496, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv, mul_smul] at this
    rwa [aux_decl_185, map_smul]

theorem AuxNs3983.AuxNs2878.aux_sym_2660 (e : X.AuxNs2878 W N Q' Q q n) (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : V (Fin g) → ℂ} (hF : F = fun a =>
      complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a)) l * complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a)) l' ^ d) :
    AuxNs3529 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.AuxNs5239 r R F := by
  obtain ⟨M, hM⟩ := e.aux_sym_1762.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) : sym (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * sym a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_6377, aux_eq_lem_9227, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := aux_sym_8435.aux_decl_100 (k := (r ^ 4 * q * (d + 1) : ℕ)) X.aux_sym_5808 (α := Unit) (fun _ => e.aux_sym_5808)
      (fun _ => aux_sym_8660 (of_complex_lem_63 e.aux_sym_5808 κ (r ^ 2) l) (aux_lem_31749 (of_complex_lem_63 e.aux_sym_5808 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_304, hM, Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply, map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.aux_sym_10976 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (sym (aux_sym_152 m) a : ℂ) =
        sym (r ^ 2 • aux_sym_5846 u) (N (r ^ 2 • a)) + d * sym (r ^ 2 • aux_sym_5846 u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [aux_sym_79, s, aux_lem_32162, eq_of_complex_lem_771, smul_add, map_add, map_nsmul N _ (aux_sym_152 m), hu, mul_mul_mul_comm, ← mul_pow,
      aux_lem_4516 e.aux_sym_5808 k₀, aux_lem_4516 e.aux_sym_5808 k₀, mul_pow, mul_mul_mul_comm, ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.aux_sym_10976 _ ha
    have rat : IsRat (N (r ^ 2 • aux_sym_152 a)) := ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [aux_eq_lem_15667, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, aux_eq_lem_12496, Rat.cast_natCast, map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.aux_mem_lem_2458 k₀ rat l) (R.pow_mem (b.aux_mem_lem_2458 k₀ rat l') d)

end AuxNs4304
