import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.MvPolynomial.MvpolyMatrixComplex62
import Proofs.Analytic.ComplexAnalyticDerivEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.aux_sym_3254
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.aux_sym_4730.aux_sym_5800 Matrix Complex Filter Topology Metric Asymptotics
open aux_sym_4729.K (Sc aux_sym_2733 aux_sym_5 aux_sym_4813 aux_le_lem_3231 aux_le_lem_1210)
open aux_sym_6671.L (aux_sym_7426 aux_sym_10576)
open aux_sym_6671.N (AuxNs120)
open aux_sym_9078.aux_sym_5475 (AuxNs14 complexDerivNormDef_19)
variable {n : ℕ}

theorem aux_decl_456 {γ : aux_sym_5046 n ℤ} (h : aux_sym_2711 3 γ 1) (k : ℕ) : ∃ W : aux_sym_5046 n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem aux_lem_7641 {γ M : aux_sym_5046 n ℤ} (h : aux_sym_2711 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := aux_decl_456 h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def aux_sym_3956 (f : ℕ → aux_sym_5046 n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem aux_sym_3956.aux_sym_60 {f g : ℕ → aux_sym_5046 n ℤ} (h : aux_sym_3956 f) (h' : aux_sym_3956 g) : aux_sym_3956 fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem aux_sym_8728 {P : aux_sym_5046 n ℤ → Prop} (q : ∀ a, P a → aux_sym_2711 3 a 1 ∧ aux_sym_3956 fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : aux_sym_5046 n ℤ} (ha : P a) (hb : P b) (hc : P c) (aux_sym_1303 : Commute a b) (ac : Commute a c) (aux_sym_10091 : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.aux_sym_60 (q _ (m ha hb)).2).aux_sym_60 ((q _ (m ha hc)).2.aux_sym_60 (q _ ha).2)).aux_sym_60
    (((q _ (m hb hc)).2.aux_sym_60 (q _ hb).2).aux_sym_60 ((q _ hc).2.aux_sym_60 (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left aux_sym_10091).mul_pow, aux_sym_1303.mul_pow, ac.mul_pow, aux_sym_10091.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := aux_decl_456 (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := aux_decl_456 (q _ hb).1 k
    obtain ⟨_, -, aux_sym_2616⟩ := aux_decl_456 (q _ hc).1 k
    rw [f1, f2, aux_sym_2616, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : aux_sym_5046 n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := aux_lem_7641 (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm aux_sym_1303).left_comm] at e2
  have aux_sym_7858 := aux_lem_7641 (q _ hb).1 e2
  rw [(cm ac).eq, (cm aux_sym_10091).left_comm] at aux_sym_7858
  exact aux_lem_7641 (q _ hc).1 aux_sym_7858

theorem aux_sym_6360 {L : MatrixSumStruct n} {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) {U : aux_sym_5046 n ℚ} (a : aux_sym_10576 L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := aux_sym_6671.L.eq_of_matrix_lem_467 h fun x => by
  have st : ∀ s t : ℚ, aux_sym_10576 L (1 + s • U + t • (U * U)) → aux_sym_10576 L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : aux_sym_10576 L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have aux_sym_7858 := st _ _ (st _ _ h1) x
  have aux_sym_755 := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 aux_sym_7858 aux_sym_755 ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, aux_sym_6671.L.aux_sym_5935, aux_sym_6671.L.aux_sym_6328, aux_sym_6671.L.aux_sym_8511, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 aux_sym_7858 aux_sym_755 ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • aux_sym_7858 + (1 / 4 : ℚ) • aux_sym_755

variable {D : AuxStruct54}
theorem aux_sym_9696 (aux_sym_3657 : complexDerivNormDef_19) {β : ℂ → aux_sym_3583 D.n ℝ} (m : Set.MapsTo β AuxNs14 D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) AuxNs14) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ AuxNs14, ‖β u + D.y₀‖ ≤ C * aux_sym_9078.aux_sym_5475.aux_sym_10288 u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → aux_sym_3583 D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ AuxNs14, b u ∈ L.aux_sym_3452 D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.aux_lem_2630 D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.aux_eq_lem_4620 D.mem hc]; exact L.aux_eq_lem_8471 _ _
    rw [this, mulVec_add, (L.aux_iff_lem_883 hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := aux_sym_298.aux_sym_3719.norm_le_lem_68 (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.aux_sym_9137 D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have aux_sym_5270 : 0 < aux_sym_9078.aux_sym_5475.aux_sym_10288 u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.aux_sym_9137 D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.aux_sym_9137 D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.aux_sym_9137 D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.aux_eq_lem_10312, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (aux_sym_3657 _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ aux_sym_5270, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (aux_le_lem_5930 (norm_le_pi_norm v) (norm_le_pi_norm (L.aux_sym_9137 D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d aux_sym_5270.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : aux_sym_5046 n K}
def AuxStruct50 (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.aux_sym_326 j : K)
def aux_sym_1872 (s : Sc) (j : ℕ) (P : aux_sym_5046 n K) : Prop := ∀ p q, AuxStruct50 s j (P p q)
theorem AuxStruct50.aux_decl_157 (m : ℕ) [aux_sym_2733 s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : AuxStruct50 s j x := h.trans (Nat.cast_le.2 (aux_sym_5 s m j l))
theorem AuxStruct50.up (h : AuxStruct50 s i x) (l : i ≤ j := by omega) : AuxStruct50 s j x := .aux_decl_157 (s.aux_sym_326 i) h l
theorem aux_sym_1872.up (h : aux_sym_1872 s i P) (l : i ≤ j := by omega) : aux_sym_1872 s j P := fun p q => (h p q).up l
theorem AuxStruct50.mul (h : AuxStruct50 s j x) (h' : AuxStruct50 s j x') : AuxStruct50 s (j + 1) (x * x') := .aux_decl_157 (s.aux_sym_326 j * s.aux_sym_326 j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem AuxStruct50.add (h : AuxStruct50 s j x) (h' : AuxStruct50 s j x') : AuxStruct50 s (j + 1) (x + x') := .aux_decl_157 (s.aux_sym_326 j + s.aux_sym_326 j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem AuxStruct50.aux_sym_191 (h : AuxStruct50 s j x) : AuxStruct50 s j (-x) := (abs_neg x).trans_le h
theorem AuxStruct50.aux_sym_60 (h : AuxStruct50 s j x) (h' : AuxStruct50 s j x') : AuxStruct50 s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.aux_sym_191
theorem AuxStruct50.aux_decl_221 {z : ℤ} (h : AuxStruct50 s j z) : AuxStruct50 s j (z : K) := by unfold AuxStruct50 at *; exact_mod_cast h
theorem aux_sym_1872.aux_sym_62 : aux_sym_1872 s j (1 : aux_sym_5046 n K) := fun p q => .aux_decl_157 1 (by rw [one_apply]; split_ifs <;> simp)
theorem AuxStruct50.aux_sym_249 {R : ℕ} {b : aux_sym_6058 R} (h : AuxStruct50 (aux_sym_4813 b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (aux_le_lem_1210 b j l))
variable [aux_sym_2733 s n 0]
theorem AuxStruct50.aux_sym_39 {f : Fin n → K} (h : ∀ k, AuxStruct50 s j (f k)) : AuxStruct50 s (j + 1) (∑ k, f k) := .aux_decl_157 (n * s.aux_sym_326 j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem AuxStruct50.aux_decl_262 {u v : Fin n → K} (h : ∀ k, AuxStruct50 s j (u k)) (h' : ∀ k, AuxStruct50 s j (v k)) : AuxStruct50 s (j + 2) (u ⬝ᵥ v) := .aux_sym_39 fun k => (h k).mul (h' k)
theorem aux_sym_1872.mul (h : aux_sym_1872 s j P) (h' : aux_sym_1872 s j P') : aux_sym_1872 s (j + 2) (P * P') := fun p q => AuxStruct50.aux_decl_262 (h p) fun k => h' k q
theorem aux_sym_1872.det (h : aux_sym_1872 s j P) : AuxStruct50 s (j + 2) P.det := .aux_decl_157 (n.factorial * s.aux_sym_326 j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem aux_sym_1872.aux_decl_76 (h : aux_sym_1872 s j P) : aux_sym_1872 s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ aux_sym_1872.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.aux_decl_157 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem aux_lem_24476 {P : aux_sym_5046 n ℝ} (h : P.PosDef) (x : aux_sym_3583 n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem aux_sym_5284 : (aux_sym_9261 D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_7 (R := ℝ) D.mem))
section
variable {s : Sc} [aux_sym_2733 s D.n 0] (hc : ∀ i, aux_sym_1872 s 0 (D.L.c i)) {y y' : aux_sym_3583 D.n ℝ}
include hc
theorem aux_sym_8706 : aux_sym_1872 s 3 (aux_sym_9261 D.L ℤ) := fun p q => AuxStruct50.aux_sym_39 fun k => (hc p).mul (hc q) k k
theorem aux_sym_4182 (m : y ∈ aux_sym_8060 D.L) (q : ‖y‖ ≤ s.aux_sym_326 0) : aux_sym_1872 s 8 (D.aux_sym_6532 y) ∧ aux_sym_1872 s 8 (D.aux_sym_6532 y)⁻¹ := by
  have aux_sym_6806 : aux_sym_1872 s 3 (aux_sym_9261 D.L ℝ) := fun p q => (aux_sym_8706 hc p q).aux_decl_221
  have d : AuxStruct50 s 5 (aux_sym_9261 D.L ℝ).det⁻¹ := .aux_decl_157 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((aux_sym_9261 D.L ℤ).det : ℝ) = (aux_sym_9261 D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs aux_sym_5284))
  have aux_sym_5736 : aux_sym_1872 s 6 (aux_sym_9261 D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (aux_sym_6806.aux_decl_76 p q)
  have a : aux_sym_1872 s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact AuxStruct50.aux_sym_39 fun k => AuxStruct50.mul ((norm_le_pi_norm y k).trans q) (hc k p r).aux_decl_221
  have t : aux_sym_1872 s 6 (L.aux_sym_2332 D.L y) := fun p q => by
    rw [L.aux_sym_2332, sq]; exact (aux_sym_1872.aux_sym_62 p q).add ((AuxStruct50.aux_decl_157 (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.aux_sym_6532 y)⁻¹ = -(L.aux_sym_2332 D.L y * (aux_sym_9261 D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(aux_sym_9261 D.L ℝ * L.aux_sym_2332 D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.aux_sym_2332 D.L y), L.aux_eq_lem_5418 m.1, one_mul, mul_nonsing_inv _ (L.det_ne_zero_lem_7 D.mem).isUnit])
  exact ⟨fun p q => (aux_sym_6806.up.mul t p q).aux_sym_191, e ▸ fun p q => (t.mul aux_sym_5736 p q).aux_sym_191⟩
theorem aux_decl_53 (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.aux_sym_326 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.aux_sym_326 12 * κ ∧
    ∀ a, AuxNs120 D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.aux_sym_326 12 * κ ∧ |a⁻¹ p r| ≤ s.aux_sym_326 12 * κ := by
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := aux_sym_4182 hc (L.aux_sym_10142 m) q
  have aux_sym_7933 : (0 : ℝ) ≤ s.aux_sym_326 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.aux_sym_6532 y *ᵥ x ≤ κ * w → AuxStruct50 s 12 w → ∀ i, |x i| ≤ s.aux_sym_326 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((aux_lem_24476 (aux_decl_266 m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((aux_sym_4350 i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((aux_sym_4426 m x).trans h) (by linarith))
        (by positivity))) (aux_sym_4426 m x) aux_sym_7933).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.aux_sym_6532 y *ᵥ y = D.y₀ ⬝ᵥ D.aux_sym_6532 D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := aux_sym_79 m
    rw [aux_eq_lem_6306 hb.1, (aux_eq_lem_111 hb.1 _).1]
  have hy : ∀ k, AuxStruct50 s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have aux_sym_2758 : ∀ r, AuxStruct50 s 12 (Pi.single r 1 ⬝ᵥ D.aux_sym_6532 y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (aux_sym_7167 r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact AuxStruct50.aux_decl_262 (fun k => (hy k).up) fun k => AuxStruct50.aux_decl_262 (aux_sym_7167 k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, aux_eq_lem_6306 h, (aux_eq_lem_111 h _).1]; exact aux_sym_2758 r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← aux_eq_lem_6306 h, f]; exact (e _).1) (aux_sym_2758 r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → aux_sym_3583 D.n ℝ} {T : Fin a → aux_sym_5527 D.n} {z : V a}
theorem aux_sym_10449 (g : AuxStruct92 D R) (p : AuxStruct325 M y T) {t : ℝ} (hz : z ∈ aux_sym_2849 (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (aux_sym_2849 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.aux_sym_5608 _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem aux_decl_19 : aux_sym_2849 (3 / 4) a ⊆ aux_sym_2849 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem aux_decl_63 : (0 : V a) ∈ aux_sym_2849 (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem norm_lem_27 (g : AuxStruct92 D R) (p : AuxStruct325 M y T) (hz : z ∈ aux_sym_2849 (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine aux_sym_3812 (p.2.1 (aux_decl_19 aux_decl_63)) (p.2.1 (aux_decl_19 hz)) ?_ (aux_lem_5444 (by positivity) (by positivity)
    (aux_lem_7241 (aux_sym_10449 g p aux_decl_63 (by rw [norm_zero]; nlinarith))) (aux_sym_10449 g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem aux_sym_10135 (p : AuxStruct325 M y T) {γ : aux_sym_5527 D.n} (l : γ ∈ D.aux_sym_5807 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ aux_sym_2849 1 a, y (z + m) = aux_sym_47 γ (y z)) : aux_sym_3956 fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) AuxNs14 (aux_sym_2849 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := aux_sym_9696 aux_sym_9078.aux_sym_5475.aux_lem_10218 (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := aux_sym_6188 D
  have hc : ∀ k : ℕ, I + k ∈ AuxNs14 := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, aux_sym_7426 ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact aux_sym_324 _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact aux_sym_10662 _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (aux_lem_31510 (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have aux_sym_5336 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have aux_sym_5555 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : aux_sym_9078.aux_sym_5475.aux_sym_10288 (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [aux_sym_9078.aux_sym_5475.aux_sym_10288, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans aux_sym_5555), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5555 (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem aux_sym_178 (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem aux_sym_10939 (p : AuxStruct325 M y T) (aux_sym_9222 : ∀ j, T j ∈ D.aux_sym_5807 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have aux_sym_5665 := fun j => (⟨T j, aux_sym_9222 j, rfl, _, aux_sym_178 j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.aux_sym_5807 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ aux_sym_2849 1 a, y (z + m) = aux_sym_47 γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine aux_sym_8728 (P := fun A => ∃ γ ∈ D.aux_sym_5807 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ aux_sym_2849 1 a, y (z + m) = aux_sym_47 γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, aux_sym_324]⟩ ?_ (aux_sym_5665 i) (aux_sym_5665 j) (aux_sym_5665 k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.aux_lem_8125 D 3).1 γ).1 l).2, aux_sym_10135 p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, aux_sym_10662]
theorem aux_sym_299 (b : aux_sym_6058 R) [aux_sym_2733 (aux_sym_4813 b) D.n 0] (hc : ∀ i, aux_sym_1872 (aux_sym_4813 b) 0 (D.L.c i)) (aux_sym_6895 : a ≤ R) (aux_sym_1524 : ∀ j, auxDef_4889 D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (aux_sym_1120 : ∀ j, aux_sym_1872 (aux_sym_4813 b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, auxDef_2385 (A 1 R) N ∧ ∀ j, aux_sym_10665.aux_sym_364 D (T j) = D.e2 (aux_sym_135 (aux_sym_8218 (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → aux_sym_5046 D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have aux_sym_1952 : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = aux_sym_7426 ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => aux_sym_6360 D.mem (U := U j) (by rw [e1]; exact L.aux_eq_lem_13218 (aux_sym_1524 j)) (aux_sym_1952 j j j)
  refine ⟨N, ⟨aux_sym_6895.trans (aux_le_lem_3231 b R), fun j i => ?_, fun i j k => ⟨L.aux_eq_zero_lem_300 D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : aux_sym_1872 (aux_sym_4813 b) 14 u := by rw [hu]; exact fun i k => (aux_sym_1120 j i k).aux_sym_60 (aux_sym_1872.aux_sym_62 i k)
    have aux_sym_2567 : aux_sym_1872 (aux_sym_4813 b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.aux_sym_60 (bu.mul bu i k)
    have f1 : aux_sym_9261 D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (aux_sym_9261 D.L ℚ *ᵥ (N j + N j)), L.trace_eq_lem_82, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.aux_sym_5935, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (aux_sym_9261 D.L ℤ).adjugate.map (Int.castRingHom ℚ) * aux_sym_9261 D.L ℚ = ((aux_sym_9261 D.L ℤ).det : ℚ) • (1 : aux_sym_5046 D.n ℚ) := by
      rw [show (aux_sym_9261 D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (aux_sym_9261 D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (aux_sym_9261 D.L ℤ),
        adjugate_mul, show ((aux_sym_9261 D.L ℤ).det : ℚ) = (aux_sym_9261 D.L ℚ).det from Int.cast_det _]
    have aux_sym_2616 := (Int.castRingHom ℚ).map_mulVec (aux_sym_9261 D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at aux_sym_2616
    refine K.aux_sym_6256.aux_lem_11460 (add_self_eq_zero.not.2 (aux_sym_5284 (D := D))) ((aux_sym_8706 hc).det.add (aux_sym_8706 hc).det).aux_sym_249 (AuxStruct50.aux_decl_262 (j := 20) 
      ((aux_sym_8706 hc).aux_decl_76.up (by omega) i) fun l => AuxStruct50.aux_sym_39 fun k => (hc l).up.mul aux_sym_2567 k k).aux_sym_191.aux_sym_249 ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) aux_sym_2616.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.aux_eq_lem_5927, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, aux_sym_1952, mul_zero, smul_zero, sub_zero]
  · have f : aux_sym_7426 ℚ (T j) + aux_sym_7426 ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, aux_sym_1952, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [AuxStruct54.e2, sq, show aux_sym_10665.aux_sym_364 D (T j) = (Rat.castHom ℂ).mapMatrix (aux_sym_7426 ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (aux_sym_135 (aux_sym_8218 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, aux_sym_135, aux_sym_8218, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem aux_sym_3790 : auxDef_6783 := fun D M R a y T g aux_sym_6895 p q => by
  have b := g.aux_sym_10448.1
  have : aux_sym_2733 (aux_sym_4813 b) D.n 0 := ⟨g.aux_sym_10448.2.1⟩
  have hc : ∀ i, aux_sym_1872 (aux_sym_4813 b) 0 (D.L.c i) := g.aux_sym_10448.2.2
  have lv : ∀ {M γ}, γ ∈ D.aux_sym_5807 M ↔ auxDef_4889 D.L D.y₀ γ ∧ aux_sym_2711 M γ.1 1 := (L.aux_lem_8125 D _).1 _
  have aux_sym_9222 : ∀ j, T j ∈ D.aux_sym_5807 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ aux_sym_2849 (3 / 4) a) => aux_decl_53 hc (p.2.1 (aux_decl_19 aux_decl_63)) (p.2.1 (aux_decl_19 hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (norm_lem_27 g p hz)
  have aux_sym_1120 : ∀ j i k, AuxStruct50 (aux_sym_4813 b) 13 ((T j).1 i k) ∧ AuxStruct50 (aux_sym_4813 b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (aux_decl_63 l).trans_eq (aux_sym_178 j l).1.symm).2 _ (aux_lem_31510 (aux_sym_9222 j)).1
      (((p.2.2.2 j).2.2 0 (aux_decl_19 aux_decl_63)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.aux_eq_lem_10532 (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.aux_decl_157 ((aux_sym_4813 b).aux_sym_326 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .aux_decl_157 ((aux_sym_4813 b).aux_sym_326 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := aux_sym_299 b hc aux_sym_6895 (fun j => (lv.1 (aux_sym_9222 j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (aux_sym_1120 j i k).1) (aux_sym_10939 p aux_sym_9222)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(aux_sym_1120 j i k).1.aux_sym_249, (aux_sym_1120 j i k).2.aux_sym_249⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast aux_le_lem_3231 b ((aux_sym_4813 b).aux_sym_326 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (aux_le_lem_3231 b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end aux_sym_4729.AuxNs475.aux_sym_3254
