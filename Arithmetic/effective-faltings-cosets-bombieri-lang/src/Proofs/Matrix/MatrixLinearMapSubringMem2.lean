import Proofs.Matrix.MatrixSubmoduleSubgroupEq4
import Proofs.Matrix.MatrixSubmoduleSubringEq2
import Proofs.Matrix.MatrixLinearMapRingHom15

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : auxDef_5114 (Fin h)}
  {B B' : auxDef_5114 (Fin h) → auxDef_5114 (Fin h) → ℝ} {F G : auxDef_5114 (Fin h) →
    ℂ} {v w : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h)}

namespace AuxNs154

theorem mono {R' : Subring ℂ} (b : AuxNs154 r W κ R) (le : R ≤ R') : AuxNs154 r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem aux_mem_lem_2297 (b : AuxNs154 r W κ R) (hx : auxDef_3480 x)
    (hz : auxDef_3480 z) (t : ℤ) : complexExpDef_7 (t * auxDef_850 x z) ∈ R := by
  obtain ⟨q, e⟩ := complex_eq_lem_332 hx hz
  simpa [e] using b.2.1 (t * q)

theorem aux_sym_1144 (b : AuxNs154 r W κ R) (hx : auxDef_3480 x) : κ * matrixComplexDef_110 W x ∈ R := by
  obtain ⟨a, rfl⟩ := aux_eq_lem_14071 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - auxDef_8180 c)).2.1 c

theorem aux_lem_47 (b : AuxNs154 r W κ R) (hx : auxDef_3480 x) :
    ∃ l, ∃ u ∈ R, u * (κ * matrixComplexDef_110 W (x + aux_decl_185 r l)) = 1 := by
  obtain ⟨a, rfl⟩ := aux_eq_lem_14071 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨auxDef_12637 c, _, h₁, ?_⟩
  rw [aux_decl_185, ← aux_eq_lem_14743, ← aux_eq_lem_7785,
    ← aux_eq_lem_8864]
  exact div_mul_cancel₀ _ h₀

theorem aux_mem_lem_2458 (b : AuxNs154 r W κ R) (k₀ : k ≠ 0) (hx : auxDef_3480 x) (l) :
    complexDef_335 W κ k x l ∈ R := by
  have u : auxDef_3480 (aux_decl_185 k l) := aux_lem_30127 (aux_lem_18651 l) k₀
  rw [complexDef_335, aux_decl_655, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.aux_mem_lem_2297 u hx 1) (b.aux_sym_1144 (aux_lem_28545 hx u))

theorem aux_lem_569 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : auxDef_246 (Fin h) k,
    ∀ z, complexDef_335 W κ k z l = u * complexDef_335 W κ k z (auxDef_12637 c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := aux_eq_lem_2996 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show auxDef_12637 (0 : auxDef_246 (Fin h) k) = 0 by
    ext <;> simp [auxDef_12637], zero_add, zero_add] at hm
  have e₁ : aux_decl_185 k l = auxDef_9866 c + aux_sym_1429 m := by
    rw [aux_decl_185, hm, aux_eq_lem_5877, aux_eq_lem_14980, smul_add,
      aux_eq_lem_14743, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := eq_of_complex_lem_118 1 (auxDef_9866 c) (aux_sym_1429 m) (matrixComplexDef_110 W)
  rw [hW.complex_eq_lem_72, eq_of_complex_lem_14, ← aux_eq_lem_11303,
    ← inv_smul_eq_iff₀ (ne_zero_of_complex_lem_14 _)] at e₂
  refine ⟨_, R.mul_mem (b.aux_mem_lem_2297 (aux_lem_18651 m)
    (aux_lem_28649 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [complexDef_335, complexDef_335, e₁, ← e₂, aux_decl_185,
    ← aux_eq_lem_14743]
  simp only [Pi.smul_apply, smul_eq_mul, complexExpDef_7, ← Complex.exp_neg]
  push_cast
  ring_nf

end AuxNs154

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : auxDef_5114 (Fin h)}
  {B B' : auxDef_5114 (Fin h) → auxDef_5114 (Fin h) → ℝ} {F G : auxDef_5114 (Fin h) →
    ℂ} {v w : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {N Q' : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114
    (Fin h)} {Q : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin g)}
  {q : ℕ}

private theorem eq_of_complex_lem_170 (n : ℕ) (s : ℂ) : complexExpDef_7 (n * s) = complexExpDef_7 s ^ n := by
  rw [complexExpDef_7, mul_left_comm, Complex.exp_nat_mul, complexExpDef_7]

private theorem aux_eq_lem_1800 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    aux_sym_1429 (k • m) = k • aux_sym_1429 m := by
  ext <;> simp [aux_sym_1429]

private theorem aux_sym_8660 {d d' : ℝ} (hF : AuxNs4011 W d F)
    (hG : AuxNs4011 W d' G) : AuxNs4011 W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, eq_of_complex_lem_1045]
  ring

private theorem aux_lem_31749 (hF : AuxNs4011 W 1 F) (n : ℕ) :
    AuxNs4011 W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, eq_of_complex_lem_170,
    Complex.ofReal_one, one_mul]

private theorem of_complex_lem_63 (hW : AuxNs628 W) (κ : ℂ) (k : ℕ) (l) :
    AuxNs4011 W 1 (complexDef_335 W κ k · l) :=
  (hW.aux_lem_17611.aux_decl_655 hW _).smul κ

private theorem aux_eq_lem_4046 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_54887 : AuxNs628 Ω) {d : ℝ}
    {H : auxDef_5114 (Fin g) → ℂ} (hH : AuxNs4011 Ω d H)
    {T : auxDef_5114 (Fin h) → auxDef_5114 (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      matrixComplexDef_131 Ω (T a) = M *ᵥ matrixComplexDef_131 W a)
    (hB : ∀ a b, B a b = d * auxDef_850 (T a) (T b)) :
      ∃ (v : auxDef_5114 (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = complexExpDef_7 (v a ⬝ᵥ matrixComplexDef_131 W a) * f (matrixComplexDef_131 W a)) ∧
        ∀ a b, v a ⬝ᵥ matrixComplexDef_131 W b = v b ⬝ᵥ matrixComplexDef_131 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (complexDef_592 (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [aux_eq_lem_1375 h_step_54887.1 (T a), Complex.ofReal_mul, mul_add]

private theorem aux_lem_4516 (hW : AuxNs628 W) (k₀ : k ≠ 0) (z : auxDef_5114 (Fin h))
    (l m) :
    complexExpDef_7 (auxDef_850 (k • aux_sym_1429 m) z) * complexDef_335 W κ k
      (z + k • aux_sym_1429 m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * complexDef_335 W κ k z l := by
  have e₁ : complexExpDef_7 ((2 * auxDef_850 (aux_decl_185 k l) (aux_sym_1429 (k • m)) : ℝ) : ℂ) = 1 := by
    rw [aux_decl_185, aux_eq_lem_1800, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181,
      aux_eq_lem_14144,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), aux_eq_lem_11825,
        ← aux_eq_lem_8318 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : complexExpDef_7 (auxDef_850 (aux_sym_1429 (k • m)) z) * complexExpDef_7
    (-(auxDef_850 (aux_sym_1429 (k • m)) z : ℝ)) = 1 := by
      rw [← eq_of_complex_lem_1045, add_neg_cancel, aux_eq_lem_15405]
  rw [← aux_eq_lem_1800, complexDef_335, complexDef_335, complex_eq_lem_66 hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * aux_decl_655 1 (aux_decl_185 k l)
    (matrixComplexDef_110 W) z) * e₃

private theorem AuxNs3271.aux_lem_145 (aux_sym_6589 : AuxNs3271 W v) (k₀ : k ≠ 0) (l) :
    auxDef_3480 (v (aux_decl_185 k l)) := by
  obtain ⟨m, hm⟩ := aux_sym_6589.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, aux_decl_185, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem AuxNs1135.mul (hF : AuxNs1135 W R r t B F) (hG : AuxNs1135 W R r t' B' G) :
    AuxNs1135 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.aux_sym_5811
  obtain ⟨v', f', hf', e', s'⟩ := hG.aux_sym_5811
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, eq_of_complex_lem_1045, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, eq_of_complex_lem_1045, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem AuxNs1135.pow (hF : AuxNs1135 W R r t B F) (n : ℕ) : AuxNs1135 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [aux_eq_lem_15405], by simp⟩, by
      simp [aux_eq_lem_15405], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem AuxNs1135.aux_lem_16439 (hF : AuxNs1135 W R r t B F) (hW : AuxNs628 W) (hB : ∀ a b,
    B a b = n * auxDef_850 a b) : AuxNs4011 W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.aux_sym_5811
  obtain ⟨P, hP⟩ := hW.complex_eq_lem_496
  let u : auxDef_5114 (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • complexDef_592 a.1
  have symm (a b) : u a ⬝ᵥ matrixComplexDef_131 W b = u b ⬝ᵥ matrixComplexDef_131 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, aux_eq_lem_1375 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (matrixComplexDef_131 W a) = u a ⬝ᵥ matrixComplexDef_131 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complexExpDef_7 (c z) * f z, (complex_deriv_lem_52.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← eq_of_complex_lem_1045, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem AuxNs3271.aux_lem_25265 (aux_sym_6589 : AuxNs3271 W v) (hW : AuxNs628 W)
    (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : AuxNs1135 W R r (r * n) (fun a c => auxDef_850 (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => complexDef_335 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  let u : auxDef_5114 (Fin h) →ₗ[ℝ] auxDef_5114 (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (aux_sym_1429 m) = aux_sym_1429 m') :
    u (aux_sym_1429 m) = aux_sym_1429 (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [aux_sym_1429]
  have hu : AuxNs3271 W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (aux_sym_6589.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, aux_eq_lem_8354, aux_eq_lem_2546, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_556, complex_eq_lem_556, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change AuxNs1135 W R r (r * n) (fun a c => auxDef_850 (u a) (u c)) fun a =>
    complexDef_335 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨aux_eq_lem_4046 hW (of_complex_lem_63 hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.aux_mem_lem_2458 (pow_ne_zero 2 r₀) (hu.aux_lem_145 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := aux_sym_6589.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, aux_lem_4516 hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← aux_eq_lem_11303, ← aux_eq_lem_11303]
  congr 1
  refine eq_of_complex_lem_233 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem AuxNs3271.aux_lem_24818 (aux_sym_6589 : AuxNs3271 W v) (hW : AuxNs628 W)
    (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (l) :
    AuxNs1135 W R r 0 (fun a c => 2 * auxDef_850 (v a) (v c)) fun a =>
      complexDef_335 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := aux_sym_6589.complex
  refine ⟨aux_eq_lem_4046 hW (aux_lem_31749 (of_complex_lem_63 hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.aux_mem_lem_2458 (pow_ne_zero 2 r₀) (aux_sym_6589.aux_lem_145 (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := aux_sym_6589.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    eq_of_complex_lem_170, ← mul_pow,
    aux_lem_4516 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem AuxNs3983.AuxNs2878.of_complex_lem_306 (e : X.AuxNs2878 W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : auxDef_5114 (Fin g) → ℂ}
    (hF : AuxNs3529 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.AuxNs5239 r R F) :
    AuxNs1135 W R r 0 (fun a c => d * auxDef_850 (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.aux_sym_1762.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨aux_eq_lem_4046 X.aux_sym_5808 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [complex_eq_lem_556, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, aux_eq_lem_8181, aux_eq_lem_14144]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.aux_sym_1139 m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), aux_decl_655, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        aux_eq_lem_8181,
      aux_eq_lem_14144]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.aux_sym_1139 m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [aux_eq_lem_10400, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [aux_decl_185, map_smul]

theorem AuxNs3983.AuxNs2878.aux_sym_2660 (e : X.AuxNs2878 W N Q' Q q n) (b : AuxNs154 r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : auxDef_5114 (Fin g) → ℂ} (hF : F = fun a =>
      complexDef_335 W κ (r ^ 2) (N (r ^ 2 • a)) l * complexDef_335 W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    AuxNs3529 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.AuxNs5239 r R F := by
  obtain ⟨M, hM⟩ := e.aux_sym_1762.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    auxDef_850 (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * auxDef_850 a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181,
      aux_eq_lem_14144, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := AuxNs4011.aux_decl_100 (k := (r ^ 4 * q * (d + 1) : ℕ)) X.aux_sym_5808 (α := Unit)
      (fun _ => e.aux_sym_5808)
      (fun _ => aux_sym_8660 (of_complex_lem_63 e.aux_sym_5808 κ (r ^ 2) l)
        (aux_lem_31749 (of_complex_lem_63 e.aux_sym_5808 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, complex_eq_lem_556, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.aux_sym_10976 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (auxDef_850 (aux_sym_10426 m) a : ℂ) =
        auxDef_850 (r ^ 2 • aux_sym_1429 u) (N (r ^ 2 • a)) + d * auxDef_850
          (r ^ 2 • aux_sym_1429 u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [aux_decl_655, s, eq_of_complex_lem_1045, eq_of_complex_lem_170, smul_add, map_add,
      map_nsmul N _ (aux_sym_10426 m), hu, mul_mul_mul_comm, ← mul_pow,
      aux_lem_4516 e.aux_sym_5808 k₀, aux_lem_4516 e.aux_sym_5808 k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.aux_sym_10976 _ ha
    have rat : auxDef_3480 (N (r ^ 2 • aux_sym_10426 a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [aux_eq_lem_1800, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, aux_eq_lem_10400, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.aux_mem_lem_2458 k₀ rat l) (R.pow_mem (b.aux_mem_lem_2458 k₀ rat l') d)

end AuxNs4304

end
