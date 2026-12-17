import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq14
import Proofs.Matrix.MatrixLinearMapSubringMem2
import Proofs.LocalRing.LocalRingSubringNormEq2

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {h k r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ : ℂ} {R : Subring ℂ} {z : auxDef_5114 (Fin h)}

theorem complex_card_eq_lem_6 (hW : AuxNs628 W) (r₀ : r ≠ 0) :
    ∃ c : auxDef_246 (Fin h) r → ℚ, ∀ (J : Type) [Fintype J],
    Fintype.card J = 2 * r → ∀ (A β : J → auxDef_5114 (Fin h)) B δ, ∑ j, A j = r • B → ∑ j,
      β j = r • δ →
      (r : ℂ) ^ h * ∏ j, aux_decl_655 1 (β j) (matrixComplexDef_110 W) (A j) =
        ∑ b, complexExpDef_7 (c b) * complexExpDef_7 ((-r : ℤ) * auxDef_850 (auxDef_9866 b) δ) * ∏ j,
          aux_decl_655 1 (β j - δ + auxDef_9866 b) (matrixComplexDef_110 W) (A j - B) := by
  obtain ⟨c, hc⟩ := (aux_lem_9821 hW r₀).aux_sym_9317
  have dense : DenseRange (aux_sym_10426 : auxDef_12653 (Fin h) → auxDef_5114 (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ =>
      Rat.denseRange_cast)
  have cont := hW.aux_lem_17611.continuous_lem_6
  have real (a : Fin (2 * r) → auxDef_5114 (Fin h)) :
    (r : ℂ) ^ h * ∏ i, matrixComplexDef_110 W (a i - (r : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, complexExpDef_7 (c b + auxDef_850 (auxDef_9866 b) (∑ j, a j)) * ∏ i,
        matrixComplexDef_110 W (a i + auxDef_9866 b) := by
    refine (DenseRange.piMap fun _ => dense).induction_on a (isClosed_eq (by fun_prop) (by
      unfold complexExpDef_7 auxDef_850
      fun_prop)) fun a => ?_
    let ρ := AddMonoidHom.mk' (aux_sym_10426 : auxDef_12653 (Fin h) → auxDef_5114 (Fin h)) aux_eq_lem_8864
    have sum : aux_sym_10426 (∑ j, a j) = ∑ j, aux_sym_10426 (a j) := map_sum ρ _ _
    have sub (u v) : aux_sym_10426 (u - v) = aux_sym_10426 u - aux_sym_10426 v := map_sub ρ u v
    have form (u v : auxDef_12653 (Fin h)) :
      ((auxDef_2073 u v : ℚ) : ℂ) = auxDef_850 (aux_sym_10426 u) (aux_sym_10426 v) := by
        rw [aux_eq_lem_6804, Complex.ofReal_ratCast]
    simpa only [Fintype.card_fin, sub, aux_eq_lem_10400, sum, aux_eq_lem_8864, aux_eq_lem_7785,
      Rat.cast_add, form, Rat.cast_inv,
      Rat.cast_natCast, Pi.map_apply] using hc a
  refine ⟨c, fun J _ aux_sym_5952 A β B δ hA hδ => ?_⟩
  let q := (Fintype.equivFinOfCardEq aux_sym_5952).symm
  have s₁ (A : J → auxDef_5114 (Fin h)) (B) (h : ∑ j, A j = r • B) : ∑ j, (A j - B) = -(r • B) := by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    module
  have s₂ : ∑ j, (A j - B + (β j - δ)) = (r : ℝ) • -(B + δ) := by
    rw [Finset.sum_add_distrib, s₁ A B hA, s₁ β δ hδ]
    module
  have e := real fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s₂, inv_smul_smul₀ (Nat.cast_ne_zero.2 r₀),
    q.prod_comp fun j => matrixComplexDef_110 W (A j - B + (β j - δ) - -(B + δ))] at e
  simp only [fun b => q.prod_comp fun j =>
    matrixComplexDef_110 W (A j - B + (β j - δ) + auxDef_9866 (m := r) b),
    show ∀ j, A j - B + (β j - δ) - -(B + δ) = A j + β j from fun j => by abel] at e
  simp only [aux_decl_655, Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem_13, ← add_assoc]
  rw [mul_left_comm, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
  congr 2
  let σ := LinearMap.mk₂ ℝ (auxDef_850 : auxDef_5114 (Fin h) → _) aux_eq_lem_10640
    (fun t a b => aux_eq_lem_8181 a b t) aux_eq_lem_11614
    fun t a b => aux_eq_lem_14144 a b t
  have : ∑ j, σ (β j) (A j) + σ (auxDef_9866 b) ((r : ℝ) • -(B + δ)) = -r * σ
    (auxDef_9866 b) δ + ∑ j, σ (β j - δ + auxDef_9866 b) (A j - B) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ, map_neg, map_nsmul,
        map_smul,
      LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, aux_sym_5952]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  replace := congrArg Complex.ofReal this
  simp only [σ, LinearMap.mk₂_apply] at this
  push_cast at this ⊢
  simp only [one_mul]
  linear_combination this

noncomputable def auxDef_4896 (h k : ℕ) : (Fin h → ℤ) × (Fin h → ℤ) →+ auxDef_5114 (Fin h) :=
  .mk' (aux_decl_185 k) fun a b => by rw [aux_decl_185, aux_eq_lem_5877, smul_add, aux_decl_185, aux_decl_185]

theorem aux_eq_lem_7079 (k₀ : k ≠ 0) (l : (Fin h → ℤ) × (Fin h → ℤ)) :
    aux_decl_185 (r * k) (k • l) = aux_decl_185 r l := by
  rw [aux_decl_185, ← natCast_zsmul, aux_eq_lem_14980, smul_smul, Nat.cast_mul, mul_inv,
    Int.cast_natCast,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 k₀), aux_decl_185]

theorem aux_eq_lem_8282 (l) : complexDef_335 W κ k (-z) l = complexDef_335 W κ k z (-l) := by
  rw [complexDef_335, complexDef_335, show aux_decl_185 k (-l) = -aux_decl_185 k l from map_neg
    (auxDef_4896 h k) l, aux_decl_655, aux_decl_655,
    ← aux_eq_lem_2197, neg_add, neg_neg, aux_eq_lem_15463, aux_eq_lem_11572,
      aux_eq_lem_11572, neg_neg, aux_eq_lem_15463]

namespace AuxNs154

theorem aux_eq_lem_7 (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) (k₀ : k ≠ 0) (l) :
    ∃ p, ∃ u ∈ R, u * complexDef_335 W κ (r * k) 0 (l + k • p) = 1 := by
  obtain ⟨p, u, hu, e⟩ :=
    b.aux_lem_47 (x := aux_decl_185 (r * k) l) (aux_lem_30127 (aux_lem_18651 l)
    (mul_ne_zero r₀ k₀))
  refine ⟨p, u, hu, ?_⟩
  rw [complexDef_335, show aux_decl_185 _ (l + k • p) = aux_decl_185 _ l + aux_decl_185 _ (k • p) from map_add
    (auxDef_4896 h _) _ _,
    aux_eq_lem_7079 k₀, aux_decl_655, aux_eq_zero_lem_1142, zero_add]
  simpa [aux_eq_lem_15405] using e

theorem complex_sum_mem_lem (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (r₀ : r ≠ 0)
    (k₀ : k ≠ 0) {n : ℕ} (m : Fin n → ℕ)
    (A : Fin n → auxDef_5114 (Fin h)) (l : Fin n → _) (B d) (hm : ∑ i, m i = 2 * r) (hA : ∑ i,
      m i • A i = r • B)
    (hl : ∑ i, m i • l i = r • d) : ∃ u : auxDef_246 (Fin h) r → ℂ, (∀ c, u c ∈ R) ∧
      ∏ i, complexDef_335 W κ (r * k) (A i) (l i) ^ m i =
        ∑ c, u c * ∏ i,
          complexDef_335 W κ (r * k) (A i - B) (l i - d + k • auxDef_12637 c) ^ m i := by
  obtain ⟨c, hc⟩ := complex_card_eq_lem_6 hW r₀
  let t := auxDef_4896 h (r * k)
  have e := hc (Σ i, Fin (m i)) (by simpa using hm) (A ·.1) (fun j => t (l j.1)) B (t d)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] using hA)
    (by simpa only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      map_sum, map_nsmul]
      using congrArg t hl)
  have point (c : auxDef_246 (Fin h) r) (i) :
    aux_decl_185 (r * k) (l i - d + k • auxDef_12637 c) = t (l i) - t d + auxDef_9866 c := by
    rw [aux_eq_lem_14743, ← map_sub, ← aux_decl_185,
      ← show t (k • auxDef_12637 c) = _ from aux_eq_lem_7079 k₀ _, ← map_add]
    rfl
  refine ⟨_, fun a =>
    mul_mem (pow_mem b.1 h) (mul_mem (b.2.1 (c a)) (b.aux_mem_lem_2297
      (aux_lem_28649 a)
    (aux_lem_30127 (aux_lem_18651 d) (mul_ne_zero r₀ k₀)) (-r))), ?_⟩
  simp only [Fintype.prod_sigma, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  simp only [complexDef_335, mul_pow, Finset.prod_mul_distrib, point, mul_left_comm _ (∏ i,
    κ ^ m i),
    mul_assoc (_⁻¹ ^ h), ← Finset.mul_sum]
  rw [inv_pow]
  exact congrArg _ ((eq_inv_mul_iff_mul_eq₀ (pow_ne_zero h (Nat.cast_ne_zero.2 r₀))).2 e)

end AuxNs154

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : auxDef_5114 (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem AuxNs48.aux_mem_lem_1135 (h : AuxNs48 R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem AuxNs48.congr (h : AuxNs48 R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R)
    (h₂ : ν' / ν ∈ R) : AuxNs48 R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem mem_of_sum_lem_8 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) :
    ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace AuxNs154

theorem aux_lem_18754 (b : AuxNs154 r W κ R) (r₀ : r ≠ 0) :
    AuxNs48 R (complexDef_335 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.aux_eq_lem_7 r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by
    simpa using b.aux_mem_lem_2458 (pow_ne_zero 2 r₀)
      (aux_eq_zero_lem_1519 ▸ aux_lem_18651 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem aux_mem_lem_2773 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (hr : 2 ≤ r)
    (hx : AuxNs48 R (complexDef_335 W κ (r ^ 2) x) ν) (hz : ∀ l,
      complexDef_335 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    complexDef_335 W κ (r ^ 2) (x + z) l * complexDef_335 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.aux_lem_18754 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨h_step_20693, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.aux_eq_lem_7 r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.aux_eq_lem_7 r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.complex_sum_mem_lem hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p,
      0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by
      simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left,
    sub_self, zero_sub,
    aux_eq_lem_8282] at sum
  have := mul_mem
    (mul_mem (mul_mem (mem_of_sum_lem_8 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _))
      (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem aux_eq_lem_1121 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (hr : 2 ≤ r)
    (hx : AuxNs48 R (complexDef_335 W κ (r ^ 2) x) ν)
      (hz : AuxNs48 R (complexDef_335 W κ (r ^ 2) z) ν') :
    ∃ ξ aux_sym_444, AuxNs48 R (complexDef_335 W κ (r ^ 2) (x + z)) ξ ∧
      AuxNs48 R (complexDef_335 W κ (r ^ 2) (x - z)) aux_sym_444 ∧
      ξ * aux_sym_444 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.aux_mem_lem_2773 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ :
    ∃ l l', complexDef_335 W κ (r ^ 2) (x + z) l * complexDef_335 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (complexDef_335 W κ (r ^ 2) (x + z) l * complexDef_335 W κ (r ^ 2)
        (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.aux_lem_18754 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨h_step_20693, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.aux_eq_lem_7 r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.complex_sum_mem_lem hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by
        simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel,
      add_comm z,
      neg_add_eq_sub z, aux_eq_lem_8282, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ :=
      aux_ne_zero_lem_20 (fun a =>
      mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by
        simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', h_step_20693, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩,
    ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem aux_lem_9881 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (hr : 2 ≤ r)
    (hz : AuxNs48 R (complexDef_335 W κ (r ^ 2) z) ν) (n : ℕ) :
    AuxNs48 R (complexDef_335 W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.aux_lem_18754 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, aux_sym_444, g, g', e⟩ := b.aux_eq_lem_1121 hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have h_step_20693 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / aux_sym_444 := by
      rw [div_eq_div_iff h_step_20693 g'.1, e]
      ring
    exact g.congr h_step_20693 (this ▸ h₀.aux_mem_lem_1135 g'.2.1) (by
      rw [← inv_div, this, inv_div]; exact g'.aux_mem_lem_1135 h₀.2.1)

theorem aux_mem_lem_1825 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (hr : 2 ≤ r)
    (hz : AuxNs48 R (complexDef_335 W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    complexDef_335 W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.aux_lem_9881 hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.aux_eq_lem_7 s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.aux_eq_lem_7 s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ :=
      b.complex_sum_mem_lem hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y
        (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by
        simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') :
      complexDef_335 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        complexDef_335 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, complexDef_335, mul_comm (s + 1), aux_eq_lem_7079 s.add_one_ne_zero,
        complexDef_335]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by
      module] at sum
    have := mul_mem (mul_mem (mem_of_sum_lem_8 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 *
      (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • auxDef_12637 a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (auxDef_12637 a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (auxDef_12637 a + p') - (p + (2 * s) • p'))) (by
          module), aux_eq_lem_8282, aux_eq_lem_8282]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu)
        (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have h_step_20693 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem aux_ne_zero_lem_11 (b : AuxNs154 r W κ R) (hW : AuxNs628 W) (hr : 2 ≤ r) (z) :
    ∃ l, complexDef_335 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ :=
    Function.ne_iff.1 (hW.aux_lem_17611.aux_ne_zero_lem_26 hW
    (hW.aux_lem_17611.aux_decl_655 hW z) hW.aux_ne_zero_lem_116 fun e =>
    hW.aux_ne_zero_lem_116 (funext fun y =>
    by simpa [aux_decl_655, ne_zero_of_complex_lem_14] using congrFun e (y - z)))
  have aux_sym_6518 : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : matrixComplexDef_110 W y ≠ 0) : AuxNs48 ⊤ (complexDef_335 W κ (r ^ 2) y) 1 :=
    ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero aux_sym_6518 (by rwa [aux_decl_185, aux_eq_zero_lem_1519, smul_zero, eq_of_complex_lem_1005]),
      trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).aux_eq_lem_1121 hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end AuxNs154

end AuxNs4304

end
