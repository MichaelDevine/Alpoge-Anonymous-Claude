import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section

namespace aux_sym_5167.AuxNs899

open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField Module

namespace AuxNs1404

section Helpers


def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_ne_zero_lem_324 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem aux_lem_581 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem aux_lem_19054 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem aux_sym_10709 {γ : Γ} (h : γ ≠ 0) : γ = mk (aux_sym_6360 γ) (-aux_sym_9748 γ) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, aux_sym_6360, aux_sym_9748]

theorem aux_decl_245 {p : ℕ} {F : Type} [Field F] (w : Valuation F Γ) (δ δ' : F → F)
    (h : aux_sym_49 p w δ') (hd : ∀ g, w (δ g - δ' g) ≤ w p * w g)
    (hp : w (δ p - p) ≤ w p * w p) : aux_sym_49 p w δ where
  add g h' := by
    have e : δ (g + h') - δ g - δ h' = (δ' (g + h') - δ' g - δ' h')
        + (δ (g + h') - δ' (g + h')) - (δ g - δ' g) - (δ h' - δ' h') := by ring
    rw [e]
    have hm : w (g + h') ≤ max (w g) (w h') := w.map_add g h'
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.add g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (mul_le_mul_right hm _)
    · exact (hd g).trans (mul_le_mul_right (le_max_left _ _) _)
    · exact (hd h').trans (mul_le_mul_right (le_max_right _ _) _)
  mul g h' := by
    have e : δ (g * h') - g * δ h' - h' * δ g = (δ' (g * h') - g * δ' h' - h' * δ' g)
        + (δ (g * h') - δ' (g * h')) - g * (δ h' - δ' h') - h' * (δ g - δ' g) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (h.mul g h') ?_)) ?_)) ?_)
    · exact (hd _).trans (le_of_eq (by rw [w.map_mul]))
    · rw [w.map_mul]
      calc w g * w (δ h' - δ' h') ≤ w g * (w p * w h') := mul_le_mul_right (hd h') _
        _ = w p * (w g * w h') := mul_left_comm _ _ _
    · rw [w.map_mul]
      calc w h' * w (δ g - δ' g) ≤ w h' * (w p * w g) := mul_le_mul_right (hd g) _
        _ = w p * (w g * w h') := by rw [mul_left_comm, mul_comm (w h') (w g)]
  prime := hp


variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

theorem alg_hom_lem_109 (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : t ≠ 0) : v (algebraMap _ F t) = mk (Real.log ‖t‖) 0 := by
  have h0 : v (algebraMap _ F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht
  rw [aux_sym_10709 h0, hn, hr, neg_zero]

theorem aux_sym_2040 (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (x t : PadicAlgCl p)
    (h : ‖x‖ ≤ ‖((p : ℕ) : PadicAlgCl p)‖ * ‖t‖) :
    v (algebraMap _ F x) ≤ v (p : F) * v (algebraMap _ F t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp0 : ((p : ℕ) : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    exact hx h
  have h_step_38071 : (p : F) = algebraMap _ F ((p : ℕ) : PadicAlgCl p) := (map_natCast _ p).symm
  rw [h_step_38071, alg_hom_lem_109 v hr hn hx, alg_hom_lem_109 v hr hn hp0, alg_hom_lem_109 v hr hn ht, aux_lem_581, aux_lem_19054]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : Real.log ‖x‖ ≤ Real.log ‖((p : ℕ) : PadicAlgCl p)‖ + Real.log ‖t‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr hp0) (norm_ne_zero_iff.mpr ht)]
    exact Real.log_le_log hxpos h
  rcases hle.lt_or_eq with hl | hl
  · exact Or.inl hl
  · exact Or.inr ⟨hl, le_rfl⟩

end Helpers

section aux_sym_1204

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]

structure aux_sym_1204 (K : Type) [NormedField K] [Algebra K F] (w : Valuation F Γ) (π : Γ) (e : F → F) :
    Prop where
  add : ∀ g h, w (e (g + h) - e g - e h) ≤ π * max (w g) (w h)
  mul : ∀ g h, w (e (g * h) - g * e h - h * e g) ≤ π * (w g * w h)
  aux_sym_2745 : ∀ t : K, e (algebraMap K F t) = 0

variable {w : Valuation F Γ} {π : Γ} {e : F → F}

theorem aux_sym_1204.aux_sym_256 (h : aux_sym_1204 K w π e) : e 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem aux_sym_1204.aux_sym_39 (h : aux_sym_1204 K w π e) {ι : Type} (s : Finset ι) (f : ι → F) (r : Γ)
    (h1 : ∀ i ∈ s, w (f i) ≤ r) (h2 : ∀ i ∈ s, w (e (f i)) ≤ π * r) :
    w (e (∑ i ∈ s, f i)) ≤ π * r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.aux_sym_256, Valuation.map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ r :=
      w.map_sum_le (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have e1 := h.add (f a) (∑ i ∈ s, f i)
    have aux_sym_8526 : e (f a + ∑ i ∈ s, f i) = (e (f a + ∑ i ∈ s, f i) - e (f a) - e (∑ i ∈ s, f i))
        + e (f a) + e (∑ i ∈ s, f i) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le (w.map_add_le (e1.trans ?_) (h2 a (Finset.mem_insert_self a s)))
      (ih (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h2 i (Finset.mem_insert_of_mem hi)))
    exact mul_le_mul_right (max_le (h1 a (Finset.mem_insert_self a s)) hs) π

theorem aux_sym_1204.pow (h : aux_sym_1204 K w π e) {z : F} (hz : w z ≤ 1) (h_step_7548 : e z = 0) (n : ℕ) :
    w (e (z ^ n)) ≤ π := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap K F), h.aux_sym_2745, Valuation.map_zero]; exact zero_le
  | succ n ih =>
    have e1 := h.mul (z ^ n) z
    rw [h_step_7548, mul_zero, sub_zero] at e1
    have aux_sym_8526 : e (z ^ (n + 1)) = (e (z ^ n * z) - z * e (z ^ n)) + z * e (z ^ n) := by
      rw [pow_succ]; ring
    rw [aux_sym_8526]
    refine w.map_add_le (e1.trans ?_) ?_
    · calc π * (w (z ^ n) * w z) ≤ π * 1 :=
            mul_le_mul_right (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz n) hz) π
        _ = π := mul_one π
    · rw [map_mul]
      calc w z * w (e (z ^ n)) ≤ 1 * π := mul_le_mul' hz ih
        _ = π := one_mul π

theorem aux_sym_1204.aux_decl_80 (h : aux_sym_1204 K w π e) {z : F} (hz : w z ≤ 1) (h_step_7548 : e z = 0) (P : K[X]) :
    w (e (aeval z P)) ≤ π * P.support.sup fun n => w (algebraMap K F (P.coeff n)) := by
  set r := P.support.sup fun n => w (algebraMap K F (P.coeff n)) with hr
  have hle : ∀ i ∈ P.support, w (algebraMap K F (P.coeff i)) ≤ r := fun i hi =>
    Finset.le_sup (f := fun n => w (algebraMap K F (P.coeff n))) hi
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
  refine h.aux_sym_39 _ _ r (fun i hi => ?_) (fun i hi => ?_)
  · rw [map_mul, map_pow]
    calc w (algebraMap K F (P.coeff i)) * w z ^ i ≤ r * 1 :=
          mul_le_mul' (hle i hi) (pow_le_one' hz i)
      _ = r := mul_one r
  · have e1 := h.mul (algebraMap K F (P.coeff i)) (z ^ i)
    rw [h.aux_sym_2745, mul_zero, sub_zero] at e1
    have aux_sym_8526 : e (algebraMap K F (P.coeff i) * z ^ i) =
        (e (algebraMap K F (P.coeff i) * z ^ i) - algebraMap K F (P.coeff i) * e (z ^ i)) +
          algebraMap K F (P.coeff i) * e (z ^ i) := by ring
    rw [aux_sym_8526]
    refine w.map_add_le (e1.trans ?_) ?_
    · refine mul_le_mul_right ?_ π
      calc w (algebraMap K F (P.coeff i)) * w (z ^ i) ≤ r * 1 :=
            mul_le_mul' (hle i hi) (by rw [map_pow]; exact pow_le_one' hz i)
        _ = r := mul_one r
    · rw [map_mul, mul_comm]
      exact mul_le_mul' (h.pow hz h_step_7548 i) (hle i hi)

theorem aux_sym_1204.aux_decl_448 (h : aux_sym_1204 K w π e) {g k : F} (hk : k ≠ 0) (hg : w (e g) ≤ π * w g)
    (hk' : w (e k) ≤ π * w k) : w (e (g / k)) ≤ π * w (g / k) := by
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g hk).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have hwk : w k ≠ 0 := (Valuation.ne_zero_iff w).2 hk
  have key : w (k * e (g / k)) ≤ w k * (π * w (g / k)) := by
    have aux_sym_8526 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
    rw [aux_sym_8526]
    refine w.map_sub_le (w.map_sub_le ?_ ?_) ?_
    · calc w (e g) ≤ π * w g := hg
        _ = w k * (π * w (g / k)) := by rw [hgq, map_mul, mul_left_comm, ← hgq]
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ w (g / k) * (π * w k) := mul_le_mul_right hk' _
        _ = w k * (π * w (g / k)) := by ac_rfl
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ = w k * (π * w (g / k)) := mul_left_comm _ _ _
  rw [map_mul] at key
  calc w (e (g / k)) = (w k)⁻¹ * (w k * w (e (g / k))) := (inv_mul_cancel_left₀ hwk _).symm
    _ ≤ (w k)⁻¹ * (w k * (π * w (g / k))) := mul_le_mul_right key _
    _ = π * w (g / k) := inv_mul_cancel_left₀ hwk _


end aux_sym_1204

section Defs

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

def E (l : PadicAlgCl p → PadicAlgCl p) (t : PadicAlgCl p) : PadicAlgCl p := t * l t

def ev (z : F) (c : PadicAlgCl p) (η : F) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A

def aux_sym_9405 (l : PadicAlgCl p → PadicAlgCl p) (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) :
    (PadicAlgCl p)[X] :=
  ∑ n ∈ (P.comp (X + C a)).support, C (E l ((P.comp (X + C a)).coeff n)) * (X - C a) ^ n

def aux_decl_934 (l : PadicAlgCl p → PadicAlgCl p) (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
    MvPolynomial.C (E l ((MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      A).coeff m)) * ∏ i : Fin 3, (MvPolynomial.X i - MvPolynomial.C (q i)) ^ m i

def aux_sym_5955 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F)
    (a : PadicAlgCl p) : PadicAlgCl p :=
  if h : AuxStruct101 c a ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧ H.u a (η - algebraMap (PadicAlgCl p) F t) < 1
  then Classical.choose h.2 else 0

def aux_sym_283 {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F)
    (a : PadicAlgCl p) : Fin 3 → PadicAlgCl p :=
  ![a, c / a, aux_sym_5955 H η a]

def aux_decl_150 (l : PadicAlgCl p → PadicAlgCl p) (z : F) (c a : PadicAlgCl p) : F :=
  algebraMap (PadicAlgCl p) F c / z *
      (algebraMap (PadicAlgCl p) F (l c) - algebraMap (PadicAlgCl p) F (E l a) / z) -
    algebraMap (PadicAlgCl p) F (E l (c / a))

def e2 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) : F :=
  (ev z c η (aux_decl_934 l (aux_sym_283 H η a) Φ) - ev z c η (aux_decl_934 l (aux_sym_283 H η a) (MvPolynomial.X 2)) +
      ev z c η (MvPolynomial.pderiv 1 Φ) * aux_decl_150 l z c a) /
    (1 - ev z c η (MvPolynomial.pderiv 2 Φ))

def aux_decl_316 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : F :=
  ev z c η (aux_decl_934 l (aux_sym_283 H η a) A) + ev z c η (MvPolynomial.pderiv 1 A) * aux_decl_150 l z c a +
    ev z c η (MvPolynomial.pderiv 2 A) * e2 l H η Φ a

end Defs

structure aux_sym_96 (p : ℕ) [Fact p.Prime] where
  P : (PadicAlgCl p)[X]
  Q : (PadicAlgCl p)[X]
  A : MvPolynomial (Fin 3) (PadicAlgCl p)
  B : MvPolynomial (Fin 3) (PadicAlgCl p)

section h_step_23689

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

structure aux_sym_96.aux_sym_8606 (R : aux_sym_96 p) (z : F) (c : PadicAlgCl p) (η g : F) : Prop where
  aux_sym_1175 : IsCoprime R.P R.Q
  P0 : R.P ≠ 0
  aux_sym_9284 : R.Q ≠ 0
  norm_coeff_fld : ∀ m, ‖R.A.coeff m‖ ≤ 1
  aux_sym_4027 : ∀ m, ‖R.B.coeff m‖ ≤ 1
  aux_sym_9577 : ‖R.B.coeff 0‖ = 1
  eq : g * aeval z R.Q / aeval z R.P = ev z c η R.A / ev z c η R.B
  inv : aeval z R.P / (g * aeval z R.Q) ∈ aux_decl_367 z c η

def aux_sym_357 (z : F) (c : PadicAlgCl p) (η g : F) : aux_sym_96 p :=
  if h : ∃ R : aux_sym_96 p, R.aux_sym_8606 z c η g then Classical.choose h else ⟨1, 1, 1, 1⟩

def aux_decl_102 (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a : PadicAlgCl p) (g : F) : F :=
  if h : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t then
    algebraMap (PadicAlgCl p) F (E l (Classical.choose h))
  else
    ev z c η (aux_sym_357 z c η g).A / ev z c η (aux_sym_357 z c η g).B *
        (aeval z (aux_sym_9405 l a (aux_sym_357 z c η g).P) * aeval z (aux_sym_357 z c η g).Q -
          aeval z (aux_sym_357 z c η g).P * aeval z (aux_sym_9405 l a (aux_sym_357 z c η g).Q)) /
        aeval z (aux_sym_357 z c η g).Q ^ 2 +
      aeval z (aux_sym_357 z c η g).P / aeval z (aux_sym_357 z c η g).Q *
        (aux_decl_316 l H η Φ a (aux_sym_357 z c η g).A * ev z c η (aux_sym_357 z c η g).B -
          ev z c η (aux_sym_357 z c η g).A * aux_decl_316 l H η Φ a (aux_sym_357 z c η g).B) /
        ev z c η (aux_sym_357 z c η g).B ^ 2

theorem aux_sym_3478 {z : F} {c : PadicAlgCl p} {η : F} (hP : AuxNs3358 z c η) {g : F} (hg : g ≠ 0) :
    ∃ R : aux_sym_96 p, R.aux_sym_8606 z c η g := by
  obtain ⟨P, Q, hcop, hP0, h_step_17208, ⟨A, B, hA, hB, hB0, heq⟩, hinv⟩ := hP g hg
  exact ⟨⟨P, Q, A, B⟩, hcop, hP0, h_step_17208, hA, hB, hB0, heq, hinv⟩

theorem aux_lem_18615 {z : F} {c : PadicAlgCl p} {η : F} (hP : AuxNs3358 z c η) {g : F} (hg : g ≠ 0) :
    (aux_sym_357 z c η g).aux_sym_8606 z c η g := by
  have h := aux_sym_3478 hP hg
  unfold aux_sym_357
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem alg_hom_eq_of_derivation_mvpoly_lem (l : PadicAlgCl p → PadicAlgCl p) {D : Derivation (PadicAlgCl p) F F} {z : F}
    {c : PadicAlgCl p} (H : AuxStruct28 D z c) (η : F) (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (a t : PadicAlgCl p) :
    aux_decl_102 l H η Φ a (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t) := by
  have h : ∃ s : PadicAlgCl p, algebraMap (PadicAlgCl p) F t = algebraMap (PadicAlgCl p) F s :=
    ⟨t, rfl⟩
  unfold aux_decl_102
  rw [dif_pos h]
  have hs := (algebraMap (PadicAlgCl p) F).injective (Classical.choose_spec h)
  rw [← hs]
  rfl

end h_step_23689

theorem norm_ne_zero_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) :
    E l 0 = 0 ∧
    (∀ x y : PadicAlgCl p, ‖E l (x + y) - E l x - E l y‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖x‖ ‖y‖) ∧
    (∀ x : PadicAlgCl p, ‖E l (-x) + E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x‖) ∧
    (∀ x y : PadicAlgCl p,
      ‖E l (x * y) - x * E l y - y * E l x‖ ≤ ‖(p : PadicAlgCl p)‖ * (‖x‖ * ‖y‖)) ∧
    (∀ x y : PadicAlgCl p, y ≠ 0 →
      ‖E l (x / y) - (E l x * y - x * E l y) / y ^ 2‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖x / y‖) ∧
    ‖E l 1‖ ≤ ‖(p : PadicAlgCl p)‖ ∧
    ‖E l (p : PadicAlgCl p) - (p : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hp0 : (0 : ℝ) ≤ ‖(p : PadicAlgCl p)‖ := norm_nonneg _
  refine ⟨by simp [E], fun x y => by simpa [E] using h2 x y, fun x => ?_, fun x y => ?_,
    fun x y hy => ?_, ?_, ?_⟩
  · have h := h2 x (-x)
    have e : (x + -x) * l (x + -x) - x * l x - -x * l (-x) = -(E l (-x) + E l x) := by
      simp only [E]; ring
    rw [e, norm_neg, norm_neg, max_self] at h
    exact h
  · by_cases hx : x = 0
    · subst hx; simp [E]
    by_cases hy : y = 0
    · subst hy; simp [E]
    have e : E l (x * y) - x * E l y - y * E l x = x * y * (l (x * y) - l x - l y) := by
      simp only [E]; ring
    rw [e, norm_mul, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 x y hx hy) (by positivity)
  · by_cases hx : x = 0
    · subst hx; simp [E]
    have hxy : x / y ≠ 0 := div_ne_zero hx hy
    have e : E l (x / y) - (E l x * y - x * E l y) / y ^ 2
        = -(x / y * (l (x / y * y) - l (x / y) - l y)) := by
      rw [div_mul_cancel₀ x hy]
      simp only [E]; field_simp; ring
    rw [e, norm_neg, norm_mul, mul_comm ‖(p : PadicAlgCl p)‖]
    exact mul_le_mul_of_nonneg_left (h1 (x / y) y hxy hy) (norm_nonneg _)
  · have h := h1 1 1 one_ne_zero one_ne_zero
    have e : l (1 * 1) - l 1 - l 1 = -E l 1 := by
      simp only [E, mul_one]; ring
    rw [e, norm_neg] at h
    exact h
  · have e : E l (p : PadicAlgCl p) - (p : PadicAlgCl p) = (p : PadicAlgCl p) * (l p - 1) := by
      simp only [E]; ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left h3 hp0

theorem alg_hom_lt_of_valuation_prime_lem_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {s t : PadicAlgCl p}
    (h : ‖s‖ < ‖t‖) : v (algebraMap _ F s) < v (algebraMap _ F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, Valuation.map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      ((map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr ht))
  rw [alg_hom_lem_109 v hr hn hs, alg_hom_lem_109 v hr hn ht, ← not_le, aux_lem_19054]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, _⟩) <;> linarith

theorem alg_hom_lt_of_valuation_prime_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ < 1) : v (algebraMap _ F t) < 1 := by
  have := alg_hom_lt_of_valuation_prime_lem_9 v hr hn (s := t) (t := 1) (by rwa [norm_one])
  rwa [map_one, Valuation.map_one] at this

theorem alg_hom_eq_of_valuation_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ = 1) : v (algebraMap _ F t) = 1 := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact zero_ne_one h
  have h1 : (1 : PadicAlgCl p) ≠ 0 := one_ne_zero
  have e1 := alg_hom_lem_109 v hr hn h1
  rw [map_one, Valuation.map_one] at e1
  rw [alg_hom_lem_109 v hr hn ht, h, e1, norm_one]

theorem alg_hom_le_of_valuation_prime_lem_14 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (h : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (alg_hom_lt_of_valuation_prime_lem_4 v hr hn h).le
  · exact (alg_hom_eq_of_valuation_prime_lem_6 v hr hn h).le

theorem prod_ne_zero_of_valuation_lem {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (m : Fin 3 →₀ ℕ) :
    v (∏ i, x i ^ m i) ≤ 1 ∧ (m ≠ 0 → v (∏ i, x i ^ m i) < 1) := by
  rw [map_prod]
  simp only [map_pow]
  refine ⟨Finset.prod_le_one fun i _ => pow_le_one' (hx i).le _, fun hm => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    exact hm (Finsupp.ext fun j => by simpa using not_exists.mp h j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_lt_one_of_lt_of_le (pow_lt_one' (hx i) hi)
    (Finset.prod_le_one fun j _ => pow_le_one' (hx j).le _)

theorem mvpoly_aeval_le_of_valuation_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) : v (MvPolynomial.aeval x A) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_le fun m _ => ?_
  rw [map_mul]
  exact mul_le_one' (alg_hom_le_of_valuation_prime_lem_14 v hr hn (hA m)) (prod_ne_zero_of_valuation_lem v x hx m).1

theorem mvpoly_aeval_lt_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) (x : Fin 3 → F)
    (hx : ∀ i, v (x i) < 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (h0 : ‖A.coeff 0‖ < 1) : v (MvPolynomial.aeval x A) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine v.map_sum_lt one_ne_zero fun m _ => ?_
  rw [map_mul]
  by_cases hm : m = 0
  · subst hm
    exact mul_lt_one_of_lt_of_le (alg_hom_lt_of_valuation_prime_lem_4 v hr hn h0) (prod_ne_zero_of_valuation_lem v x hx 0).1
  · exact Right.mul_lt_one_of_le_of_lt (alg_hom_le_of_valuation_prime_lem_14 v hr hn (hA m))
      ((prod_ne_zero_of_valuation_lem v x hx m).2 hm)

theorem alg_hom_coeff_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (P : (PadicAlgCl p)[X]) (s : Finset ℕ) (hs : P.support ⊆ s) :
    (P.support.sup fun n => v (algebraMap _ F (P.coeff n))) =
      s.sup fun n => v (algebraMap _ F (P.coeff n)) := by
  refine le_antisymm (Finset.sup_mono hs) (Finset.sup_le fun n _ => ?_)
  by_cases h : P.coeff n = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  · exact Finset.le_sup (f := fun n => v (algebraMap _ F (P.coeff n)))
      (Polynomial.mem_support_iff.mpr h)

theorem mvpoly_alg_hom_le_of_derivation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) :
    H.v a ρ (z - algebraMap (PadicAlgCl p) F a) = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) ∧
    H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a)) (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) ∧
    H.v a ρ z < 1 ∧ H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 ∧
    (∀ i, ‖aux_sym_283 H η a i‖ < 1) ∧
    (∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a i)) < 1) ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1) ∧
    (∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) → ‖B.coeff 0‖ = 1 →
      H.v a ρ (ev z c η B) = 1) ∧
    H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 ∧
    (∀ g ∈ aux_decl_367 z c η, H.v a ρ g ≤ 1) := by
  have hr := H.real a ρ
  have hn := H.norm a ρ
  have ha' := ha
  obtain ⟨hIn, h_step_22640, h_step_36804, hc⟩ := ha'
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr h_step_22640
  have aux_sym_4153 : ‖a‖ < 1 := by
    rcases hIn with h | h
    · exact h.1
    · rw [h, norm_zero]
      exact one_pos
  have hca : ‖c / a‖ < 1 := by
    rcases hIn with ⟨_, h | h⟩ | h
    · rw [h, zero_div, norm_zero]
      exact one_pos
    · rw [norm_div, div_lt_one ((norm_nonneg c).trans_lt h)]
      exact h
    · rw [h, div_zero, norm_zero]
      exact one_pos
  have htv : ‖aux_sym_5955 H η a‖ < 1 := by
    unfold aux_sym_5955
    split_ifs with h
    · exact (Classical.choose_spec h.2).1
    · rw [norm_zero]
      exact one_pos
  have h1 : H.v a ρ (z - algebraMap (PadicAlgCl p) F a) =
      H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have g1 := H.aux_sym_3533 a ρ ha X
    rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at g1
    have e : z - algebraMap (PadicAlgCl p) F a =
        (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ *
          algebraMap (PadicAlgCl p) F ρ := (div_mul_cancel₀ _ h_step_5537).symm
    rw [e, map_mul, g1, one_mul]
  have h2 : H.v a ρ z = max (H.v a ρ (algebraMap (PadicAlgCl p) F a))
      (H.v a ρ (algebraMap (PadicAlgCl p) F ρ)) := by
    have g2 := H.aux_sym_3533 a ρ ha (C ρ * X + C a)
    have hs : (C ρ * X + C a).support ⊆ {0, 1} := by
      intro n hn'
      rw [Polynomial.mem_support_iff] at hn'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      obtain ⟨h0, h1⟩ := not_or.mp h
      apply hn'
      simp [coeff_X, coeff_C, h0, Ne.symm h1]
    rw [alg_hom_coeff_of_valuation_lem _ _ _ hs, Finset.sup_insert, Finset.sup_singleton] at g2
    have e : aeval ((z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ)
        (C ρ * X + C a) = z := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      field_simp
      ring
    rw [e] at g2
    rw [g2]
    simp
  have hva : H.v a ρ (algebraMap (PadicAlgCl p) F a) < 1 := alg_hom_lt_of_valuation_prime_lem_4 _ hr hn aux_sym_4153
  have h_step_25268 : H.v a ρ (algebraMap (PadicAlgCl p) F ρ) < 1 := alg_hom_lt_of_valuation_prime_lem_4 _ hr hn h_step_36804
  have h3 : H.v a ρ z < 1 := by
    rw [h2]
    exact max_lt hva h_step_25268
  have h4 : H.v a ρ (algebraMap (PadicAlgCl p) F c / z) < 1 := by
    have h_step_18726 : 0 < H.v a ρ z := by
      rw [h2]
      exact lt_max_of_lt_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_step_5537))
    rw [Valuation.map_div, div_lt_one₀ h_step_18726, h2]
    rcases lt_max_iff.mp hc with h | h
    · exact lt_max_of_lt_left (alg_hom_lt_of_valuation_prime_lem_9 _ hr hn h)
    · exact lt_max_of_lt_right (alg_hom_lt_of_valuation_prime_lem_9 _ hr hn h)
  have hx : ∀ i, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] i) < 1 := by
    intro i
    fin_cases i
    · exact h3
    · exact h4
    · exact hF.small a ρ ha
  have h7 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (ev z c η A) ≤ 1 := fun A hA => mvpoly_aeval_le_of_valuation_lem_6 _ hr hn _ hx A hA
  have h_step_21241 : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → H.v a ρ (ev z c η B) = 1 := by
    intro B hB hB0
    have hb := alg_hom_eq_of_valuation_prime_lem_6 _ hr hn hB0
    have hsub : H.v a ρ (ev z c η B - algebraMap (PadicAlgCl p) F (B.coeff 0)) <
        H.v a ρ (algebraMap (PadicAlgCl p) F (B.coeff 0)) := by
      rw [hb]
      have hs := mvpoly_aeval_lt_of_valuation_lem _ hr hn _ hx (B - MvPolynomial.C (B.coeff 0)) (fun m => ?_)
        (by simp)
      · simpa [ev] using hs
      · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
        split_ifs with h
        · subst h
          simp
        · simpa using hB m
    rw [Valuation.map_eq_of_sub_lt _ hsub, hb]
  have h_step_256 : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have hd : H.v a ρ (ev z c η (MvPolynomial.pderiv 2 Φ)) < 1 := by
      refine mvpoly_aeval_lt_of_valuation_lem _ hr hn _ hx _ (fun m => ?_) ?_
      · rw [MvPolynomial.coeff_pderiv, norm_mul]
        have hm := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
        push_cast at hm
        exact (mul_le_mul (hE.int _) hm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [MvPolynomial.coeff_pderiv]
        simpa using hE.one
    have e := Valuation.map_eq_of_sub_lt (H.v a ρ) (x := 1)
      (y := 1 - ev z c η (MvPolynomial.pderiv 2 Φ))
      (by rw [sub_sub_cancel_left, Valuation.map_neg, Valuation.map_one]; exact hd)
    rwa [Valuation.map_one] at e
  refine ⟨h1, h2, h3, h4, fun i => ?_, fun i => ?_, h7, h_step_21241, h_step_256, ?_⟩
  · fin_cases i
    · exact aux_sym_4153
    · exact hca
    · exact htv
  · fin_cases i
    · show H.v a ρ (z - algebraMap (PadicAlgCl p) F a) < 1
      rw [h1]
      exact h_step_25268
    · show H.v a ρ (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt h4 (alg_hom_lt_of_valuation_prime_lem_4 _ hr hn hca))
    · show H.v a ρ (η - algebraMap (PadicAlgCl p) F (aux_sym_5955 H η a)) < 1
      exact (Valuation.map_sub _ _ _).trans_lt
        (max_lt (hF.small a ρ ha) (alg_hom_lt_of_valuation_prime_lem_4 _ hr hn htv))
  · rintro g ⟨A, B, hA, hB, hB0, rfl⟩
    show H.v a ρ (ev z c η A / ev z c η B) ≤ 1
    rw [Valuation.map_div, h_step_21241 B hB hB0, div_one]
    exact h7 A hA

theorem eq_zero_of_valuation_lem_26 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 p w δ) : δ 0 = 0 := by
  have h0 := h.add 0 0
  rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
    mul_zero] at h0
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

theorem le_of_valuation_lem_321 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 p w δ) : w (δ 1) ≤ w p := by
  have h1 := h.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h1
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h1

theorem le_of_valuation_lem_267 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : aux_sym_49 p w δ) {y : F} (hy : δ y = 0) (n : ℕ) : w (δ (y ^ n)) ≤ w p * w y ^ n := by
  induction n with
  | zero => simp only [pow_zero, mul_one]; exact le_of_valuation_lem_321 h
  | succ n ih =>
    have e1 := h.mul (y ^ n) y
    rw [hy, mul_zero, sub_zero] at e1
    have aux_sym_8526 : δ (y ^ (n + 1)) = (δ (y ^ n * y) - y * δ (y ^ n)) + y * δ (y ^ n) := by
      rw [pow_succ]; ring
    rw [aux_sym_8526]
    refine w.map_add_le (e1.trans (le_of_eq ?_)) ?_
    · rw [map_pow, pow_succ]
    · rw [map_mul, pow_succ]
      calc w y * w (δ (y ^ n)) ≤ w y * (w p * w y ^ n) := mul_le_mul_right ih _
        _ = w p * (w y ^ n * w y) := by ac_rfl

theorem alg_hom_le_of_valuation_prime_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : aux_sym_49 p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (n : ℕ) :
    w (algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n)) ≤
      w p * w (algebraMap (PadicAlgCl p) F b * y ^ n) := by
  have e1 := h.mul (algebraMap (PadicAlgCl p) F b) (y ^ n)
  rw [hc] at e1
  have aux_sym_8526 : algebraMap (PadicAlgCl p) F (E l b) * y ^ n -
      δ (algebraMap (PadicAlgCl p) F b * y ^ n) =
      -(δ (algebraMap (PadicAlgCl p) F b * y ^ n) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) -
        y ^ n * algebraMap (PadicAlgCl p) F (b * l b)) -
        algebraMap (PadicAlgCl p) F b * δ (y ^ n) := by
    unfold E; ring
  rw [aux_sym_8526, map_mul w (algebraMap (PadicAlgCl p) F b) (y ^ n)]
  refine w.map_sub_le (by rw [Valuation.map_neg]; exact e1) ?_
  rw [map_mul]
  calc w (algebraMap (PadicAlgCl p) F b) * w (δ (y ^ n))
      ≤ w (algebraMap (PadicAlgCl p) F b) * (w p * w y ^ n) :=
        mul_le_mul_right (le_of_valuation_lem_267 h hy n) _
    _ = w p * (w (algebraMap (PadicAlgCl p) F b) * w (y ^ n)) := by rw [map_pow]; ac_rfl

theorem alg_hom_sum_le_of_valuation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) {w : Valuation F Γ}
    {δ : F → F} (h : aux_sym_49 p w δ) {y : F} (hy : δ y = 0)
    (hc : ∀ t, δ (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : ℕ → PadicAlgCl p) (r : Γ) (s : Finset ℕ)
    (hr : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r) :
    w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
      δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) ≤ w p * r := by
  induction s using Finset.induction_on with
  | empty => simp [eq_zero_of_valuation_lem_26 h]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm]
    have hs : ∀ n ∈ s, w (algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r :=
      fun n hn => hr n (Finset.mem_insert_of_mem hn)
    have hm' := hr m (Finset.mem_insert_self m s)
    have hR : w (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) ≤ r := w.map_sum_le hs
    have e1 := h.add (algebraMap (PadicAlgCl p) F (b m) * y ^ m)
      (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)
    have aux_sym_8526 : algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m +
        ∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
        δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) =
        (algebraMap (PadicAlgCl p) F (E l (b m)) * y ^ m -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m)) +
        (∑ n ∈ s, algebraMap (PadicAlgCl p) F (E l (b n)) * y ^ n -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) -
        (δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m +
          ∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n) -
          δ (algebraMap (PadicAlgCl p) F (b m) * y ^ m) -
          δ (∑ n ∈ s, algebraMap (PadicAlgCl p) F (b n) * y ^ n)) := by ring
    rw [aux_sym_8526]
    refine w.map_sub_le (w.map_add_le ?_ (ih hs)) (e1.trans (mul_le_mul_right (max_le hm' hR) _))
    exact (alg_hom_le_of_valuation_prime_lem_10 l h hy hc (b m) m).trans (mul_le_mul_right hm' _)

theorem alg_hom_coeff_le_of_derivation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (Q : (PadicAlgCl p)[X]) (n : ℕ) :
    H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) *
      (z - algebraMap (PadicAlgCl p) F a) ^ n) ≤
      H.v a ρ (aeval (z - algebraMap (PadicAlgCl p) F a) Q) := by
  have hρ : ρ ≠ 0 := ha.2.1
  have h_step_26213 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  have hX := H.aux_sym_3533 a ρ ha X
  rw [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
    Valuation.map_one] at hX
  have hvy : H.v a ρ y = H.v a ρ (algebraMap (PadicAlgCl p) F ρ) := by
    have e : y = y / algebraMap (PadicAlgCl p) F ρ * algebraMap (PadicAlgCl p) F ρ :=
      (div_mul_cancel₀ y h_step_26213).symm
    rw [e, map_mul, hX, one_mul]
  have hG := H.aux_sym_3533 a ρ ha (Q.comp (C ρ * X))
  rw [aeval_comp, map_mul, aeval_C, aeval_X, mul_div_cancel₀ y h_step_26213] at hG
  by_cases hq : Q.coeff n = 0
  · rw [hq, map_zero, zero_mul, Valuation.map_zero]; exact zero_le
  rw [hG, map_mul, map_pow, hvy, ← map_pow, ← map_mul, ← map_pow, ← map_mul,
    ← comp_C_mul_X_coeff]
  refine Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl p) F
    ((Q.comp (C ρ * X)).coeff n))) ?_
  rw [Polynomial.mem_support_iff, comp_C_mul_X_coeff]
  exact mul_ne_zero hq (pow_ne_zero n hρ)

theorem aeval_le_of_derivation_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) (H : AuxStruct28 D z c)
    (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ' : F → F) (hδ : aux_sym_49 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (P : (PadicAlgCl p)[X]) :
    H.v a ρ (aeval z (aux_sym_9405 l a P) - δ' (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
  set y := z - algebraMap (PadicAlgCl p) F a with hy
  set Q := P.comp (X + C a) with hQ
  have hPQ : P = Q.comp (X - C a) := by
    rw [hQ, comp_assoc]; simp
  have hP : aeval z P = ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n := by
    conv_lhs => rw [hPQ, aeval_comp]
    rw [map_sub, aeval_X, aeval_C, ← hy, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hT : aeval z (aux_sym_9405 l a P) =
      ∑ n ∈ Q.support, algebraMap (PadicAlgCl p) F (E l (Q.coeff n)) * y ^ n := by
    simp only [aux_sym_9405, ← hQ, map_sum, map_mul, aeval_C, map_pow, map_sub, aeval_X, ← hy]
  have hr : ∀ n ∈ Q.support,
      H.v a ρ (algebraMap (PadicAlgCl p) F (Q.coeff n) * y ^ n) ≤ H.v a ρ (aeval z P) := by
    intro n _
    have hz : aeval z P = aeval y Q := by
      rw [hPQ, aeval_comp, map_sub, aeval_X, aeval_C]
    rw [hz]
    exact alg_hom_coeff_le_of_derivation_lem_2 H a ρ ha Q n
  rw [hT, hP]
  rw [hP] at hr
  exact alg_hom_sum_le_of_valuation_lem l hδ h0 hc (fun n => Q.coeff n) _ Q.support hr

theorem valuation_norm_iff_of_prime_lem {p : ℕ} [Fact p.Prime] (b : PadicAlgCl p) :
    b ∈ (Valued.v : Valuation (PadicAlgCl p) NNReal).integer ↔ ‖b‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

theorem mvpoly_norm_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ ≤ 1) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m‖ ≤ 1 := by
  obtain ⟨aux_sym_2105, rfl⟩ : A ∈ Set.range (MvPolynomial.map
      (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hb
    exact ⟨⟨_, (valuation_norm_iff_of_prime_lem _).2 (hA n)⟩, rfl⟩
  have key : MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i))
      (MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype aux_sym_2105) =
      MvPolynomial.map (Valued.v : Valuation (PadicAlgCl p) NNReal).integer.subtype
        (MvPolynomial.aeval (fun i => MvPolynomial.X i +
          MvPolynomial.C (⟨q i, (valuation_norm_iff_of_prime_lem _).2 (hq i)⟩ :
            (Valued.v : Valuation (PadicAlgCl p) NNReal).integer)) aux_sym_2105) := by
    clear hA
    induction aux_sym_2105 using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f n hf =>
      simp only [map_mul, hf, MvPolynomial.map_X, MvPolynomial.aeval_X, map_add,
        MvPolynomial.map_C]
      rfl
  rw [key, MvPolynomial.coeff_map]
  exact (valuation_norm_iff_of_prime_lem _).1 (SetLike.coe_mem _)

theorem mvpoly_aeval_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) = A := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i))
      (MvPolynomial.X i + MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
      MvPolynomial.X := by
    funext i
    simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      sub_add_cancel]
  rw [h, MvPolynomial.aeval_X_left_apply]

theorem mvpoly_aeval_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p) (i : Fin 3)
    (B : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.pderiv i (MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j)) B)
      = MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i B) := by
  induction B using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n hf =>
    have hx : MvPolynomial.aeval (fun j => MvPolynomial.X j - MvPolynomial.C (q j))
        (MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        MvPolynomial.pderiv i (MvPolynomial.X n : MvPolynomial (Fin 3) (PadicAlgCl p)) := by
      rcases eq_or_ne n i with rfl | h
      · simp only [MvPolynomial.pderiv_X_self, map_one]
      · simp only [MvPolynomial.pderiv_X_of_ne h, map_zero]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hf, hx, MvPolynomial.aeval_X,
      map_sub, MvPolynomial.pderiv_C, sub_zero]

theorem alg_hom_le_of_valuation_prime_lem_23 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (b : PadicAlgCl p) (hb : ‖b‖ ≤ 1) : w (algebraMap (PadicAlgCl p) F b) ≤ 1 := by
  by_cases h : b = 0
  · rw [h, map_zero, Valuation.map_zero]
    exact zero_le
  rw [alg_hom_lem_109 w hr hn h]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, aux_lem_19054]
  rcases (Real.log_nonpos (norm_nonneg b) hb).lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_rfl⟩

theorem le_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (a b aux_sym_572 aux_sym_3338 : F) (ha : w a ≤ 1) (hb : w b ≤ 1) (h1 : w (δ' a - aux_sym_572) ≤ w (p : F))
    (h2 : w (δ' b - aux_sym_3338) ≤ w (p : F)) : w (δ' (a * b) - (a * aux_sym_3338 + b * aux_sym_572)) ≤ w (p : F) := by
  have e : δ' (a * b) - (a * aux_sym_3338 + b * aux_sym_572) =
      (δ' (a * b) - a * δ' b - b * δ' a) + a * (δ' b - aux_sym_3338) + b * (δ' a - aux_sym_572) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le ((hδ.mul a b).trans ?_) ?_) ?_
  · calc w (p : F) * (w a * w b) ≤ w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' ha hb)
      _ = w (p : F) := mul_one _
  · rw [Valuation.map_mul]
    calc w a * w (δ' b - aux_sym_3338) ≤ 1 * w (p : F) := mul_le_mul' ha h2
      _ = w (p : F) := one_mul _
  · rw [Valuation.map_mul]
    calc w b * w (δ' a - aux_sym_572) ≤ 1 * w (p : F) := mul_le_mul' hb h1
      _ = w (p : F) := one_mul _

theorem mvpoly_aeval_le_of_valuation_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (Y : Fin 3 → F) (M N : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (hN : w (MvPolynomial.aeval Y N) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y N) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (M * N)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (M * N)) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i)) ≤ w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  obtain ⟨hN1, hN2⟩ := hN
  have hsum : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (M * N)) * δ' (Y i) =
      MvPolynomial.aeval Y M * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i N) * δ' (Y i) +
      MvPolynomial.aeval Y N * ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, ?_⟩
  · rw [map_mul, Valuation.map_mul]
    exact mul_le_one' hM1 hN1
  · rw [hsum, map_mul]
    exact le_of_valuation_prime_lem_2 w δ' hδ _ _ _ _ hM1 hN1 hM2 hN2

theorem mvpoly_aeval_le_of_valuation_lem_26 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (Y : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM1 : M = 1) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst hM1
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one] at h
  rw [sub_self, zero_sub, Valuation.map_neg] at h
  simp only [map_one, MvPolynomial.pderiv_one, map_zero, zero_mul,
    Finset.sum_const_zero, sub_zero]
  exact ⟨le_rfl, h⟩

theorem mvpoly_aeval_le_of_valuation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F)
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (j : Fin 3)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (aux_sym_8470 : M = MvPolynomial.X j) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst aux_sym_8470
  refine ⟨by rw [MvPolynomial.aeval_X]; exact hY j, ?_⟩
  rw [Finset.sum_eq_single j (fun i _ hi => by
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ j) h)]
  rw [MvPolynomial.pderiv_X_self, map_one, one_mul, MvPolynomial.aeval_X, sub_self,
    Valuation.map_zero]
  exact zero_le

theorem mvpoly_aeval_le_of_valuation_lem_28 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (m : Fin 3 →₀ ℕ)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (h_step_24035 : M = ∏ i, MvPolynomial.X i ^ m i) :
    w (MvPolynomial.aeval Y M) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y M) -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F) := by
  subst h_step_24035
  refine Finset.prod_induction _ (fun M => w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F))
    (fun a b ha hb => mvpoly_aeval_le_of_valuation_lem_10 w δ' hδ Y a b ha hb)
    (mvpoly_aeval_le_of_valuation_lem_26 w δ' hδ Y 1 rfl) (fun i _ => ?_)
  induction m i with
  | zero => rw [pow_zero]; exact mvpoly_aeval_le_of_valuation_lem_26 w δ' hδ Y 1 rfl
  | succ k ih =>
    rw [pow_succ]
    exact mvpoly_aeval_le_of_valuation_lem_10 w δ' hδ Y _ _ ih (mvpoly_aeval_le_of_valuation_lem_7 w δ' Y hY i _ rfl)

theorem mvpoly_alg_hom_le_of_valuation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (Y : Fin 3 → F) (l : PadicAlgCl p → PadicAlgCl p)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (b : PadicAlgCl p) (hb : w (algebraMap (PadicAlgCl p) F b) ≤ 1)
    (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : w (MvPolynomial.aeval Y M) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y M) -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) ≤ w (p : F)) :
    w (MvPolynomial.aeval Y (MvPolynomial.C b * M)) ≤ 1 ∧
    w (δ' (MvPolynomial.aeval Y (MvPolynomial.C b * M)) -
      algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i)) ≤
      w (p : F) := by
  obtain ⟨hM1, hM2⟩ := hM
  have hs : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C b * M)) * δ' (Y i) =
      algebraMap (PadicAlgCl p) F b *
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) := by
    simp only [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, Finset.mul_sum, mul_assoc]
  rw [hs, map_mul, MvPolynomial.aeval_C]
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_mul]
    exact mul_le_one' hb hM1
  · have e : δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
        algebraMap (PadicAlgCl p) F (E l b) * MvPolynomial.aeval Y M -
        algebraMap (PadicAlgCl p) F b *
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i) =
        (δ' (algebraMap (PadicAlgCl p) F b * MvPolynomial.aeval Y M) -
          algebraMap (PadicAlgCl p) F b * δ' (MvPolynomial.aeval Y M) -
          MvPolynomial.aeval Y M * δ' (algebraMap (PadicAlgCl p) F b)) +
        algebraMap (PadicAlgCl p) F b * (δ' (MvPolynomial.aeval Y M) -
          ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i M) * δ' (Y i)) := by
      rw [hc]
      unfold E
      ring
    rw [e]
    refine w.map_add_le ((hδ.mul _ _).trans ?_) ?_
    · calc w (p : F) * (w (algebraMap (PadicAlgCl p) F b) * w (MvPolynomial.aeval Y M)) ≤
            w (p : F) * 1 := mul_le_mul' le_rfl (mul_le_one' hb hM1)
        _ = w (p : F) := mul_one _
    · rw [Valuation.map_mul]
      calc _ ≤ 1 * w (p : F) := mul_le_mul' hb hM2
        _ = w (p : F) := one_mul _

theorem sum_le_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] (w : Valuation F Γ)
    (δ' : F → F) (hδ : aux_sym_49 p w δ') {α : Type} (s : Finset α) (f : α → F)
    (hf : ∀ i ∈ s, w (f i) ≤ 1) : w (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) ≤ w (p : F) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hδ.add 0 0
    rw [add_zero, sub_self, zero_sub, Valuation.map_neg, Valuation.map_zero, max_self,
      mul_zero] at h0
    rw [Finset.sum_empty, Finset.sum_empty, sub_zero]
    exact h0.trans zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : w (∑ i ∈ s, f i) ≤ 1 := w.map_sum_le (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have e : δ' (f a + ∑ i ∈ s, f i) - (δ' (f a) + ∑ i ∈ s, δ' (f i)) =
        (δ' (f a + ∑ i ∈ s, f i) - δ' (f a) - δ' (∑ i ∈ s, f i)) +
          (δ' (∑ i ∈ s, f i) - ∑ i ∈ s, δ' (f i)) := by ring
    rw [e]
    refine w.map_add_le ((hδ.add _ _).trans ?_)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc w (p : F) * max (w (f a)) (w (∑ i ∈ s, f i)) ≤ w (p : F) * 1 :=
          mul_le_mul' le_rfl (max_le (hf a (Finset.mem_insert_self a s)) hs)
      _ = w (p : F) := mul_one _

theorem mvpoly_alg_hom_le_of_valuation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (l : PadicAlgCl p → PadicAlgCl p) (w : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (w g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : aux_sym_49 p w δ')
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (Y : Fin 3 → F) (hY : ∀ i, w (Y i) ≤ 1) (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval Y B) -
      ∑ m ∈ B.support, algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
      ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i)) ≤ w (p : F) := by
  have hT : B = ∑ m ∈ B.support, MvPolynomial.C (B.coeff m) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i := by
    conv_lhs => rw [B.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have hmono : ∀ m : Fin 3 →₀ ℕ, MvPolynomial.aeval Y
      (∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) = ∏ i, Y i ^ m i :=
    fun m => by simp only [map_prod, map_pow, MvPolynomial.aeval_X]
  have h_step_12338 : ∀ m : Fin 3 →₀ ℕ,
      w (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) ≤ 1 ∧
      w (δ' (MvPolynomial.aeval Y (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) -
        algebraMap (PadicAlgCl p) F (E l (B.coeff m)) * ∏ i, Y i ^ m i -
        ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i)) ≤
        w (p : F) := by
    intro m
    have h := mvpoly_alg_hom_le_of_valuation_lem_5 w δ' hδ Y l hc (B.coeff m)
      (alg_hom_le_of_valuation_prime_lem_23 w hr hn _ (hB m)) _ (mvpoly_aeval_le_of_valuation_lem_28 w δ' hδ Y hY m _ rfl)
    rwa [hmono] at h
  have e1 : MvPolynomial.aeval Y B = ∑ m ∈ B.support, MvPolynomial.aeval Y
      (MvPolynomial.C (B.coeff m) *
        ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i) := by
    conv_lhs => rw [hT]
    rw [map_sum]
  have e2 : ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i B) * δ' (Y i) =
      ∑ m ∈ B.support, ∑ i, MvPolynomial.aeval Y (MvPolynomial.pderiv i
        (MvPolynomial.C (B.coeff m) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin 3) (PadicAlgCl p)) ^ m i)) * δ' (Y i) := by
    conv_lhs => rw [hT]
    simp only [map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  rw [e1, e2]
  have e : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f g : (Fin 3 →₀ ℕ) → F) (h : (Fin 3 →₀ ℕ) → F),
      δ' (∑ m ∈ s, f m) - ∑ m ∈ s, g m - ∑ m ∈ s, h m =
        (δ' (∑ m ∈ s, f m) - ∑ m ∈ s, δ' (f m)) + ∑ m ∈ s, (δ' (f m) - g m - h m) := by
    intro s f g h
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact w.map_add_le (sum_le_of_valuation_prime_lem_2 w δ' hδ _ _ fun m _ => (h_step_12338 m).1)
    (w.map_sum_le fun m _ => (h_step_12338 m).2)

theorem mvpoly_alg_hom_le_of_valuation_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) (w : Valuation F Γ)
    (hr : ∀ g, aux_sym_9748 (w g) = 0) (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (δ' : F → F) (hδ : aux_sym_49 p w δ') (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (x : Fin 3 → F) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1)
    (hx : ∀ i, w (x i - algebraMap (PadicAlgCl p) F (q i)) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (δ' (MvPolynomial.aeval x A) - MvPolynomial.aeval x (aux_decl_934 l q A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * δ' (x i - algebraMap (PadicAlgCl p) F (q i))) ≤ w (p : F) := by
  have hB := mvpoly_norm_le_of_prime_lem_8 q hq A hA
  have aux_sym_398 : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), MvPolynomial.aeval x
      (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (q i)) P) =
      MvPolynomial.aeval (fun i => x i - algebraMap (PadicAlgCl p) F (q i)) P := by
    intro P
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => MvPolynomial.aeval x
        (MvPolynomial.X i - MvPolynomial.C (q i) : MvPolynomial (Fin 3) (PadicAlgCl p))) =
        fun i => x i - algebraMap (PadicAlgCl p) F (q i) := by
      funext i
      simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [hf]
  have h1 : MvPolynomial.aeval x A = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A) := by
    rw [← aux_sym_398, mvpoly_aeval_eq_of_prime_lem_6]
  have h2 : ∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) = MvPolynomial.aeval
      (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
      (MvPolynomial.pderiv i (MvPolynomial.aeval
        (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A)) := by
    intro i
    rw [← aux_sym_398, ← mvpoly_aeval_eq_of_prime_lem_3, mvpoly_aeval_eq_of_prime_lem_6]
  have h3 : MvPolynomial.aeval x (aux_decl_934 l q A) =
      ∑ m ∈ (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support,
        algebraMap (PadicAlgCl p) F (E l ((MvPolynomial.aeval
          (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff m)) *
        ∏ i, (x i - algebraMap (PadicAlgCl p) F (q i)) ^ m i := by
    unfold aux_decl_934
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow, map_sub,
      MvPolynomial.aeval_X]
  rw [h1, h3]
  simp only [h2]
  exact mvpoly_alg_hom_le_of_valuation_lem_2 l w hr hn δ' hδ hc (fun i => x i - algebraMap (PadicAlgCl p) F (q i))
    hx _ hB

theorem mvpoly_norm_le_of_prime_lem_15 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h1 : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
    simpa using this
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h1 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem mvpoly_norm_le_of_prime_lem_11 {p : ℕ} [Fact p.Prime] (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p)).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem alg_hom_le_of_valuation_prime_lem_19 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (v : Valuation F Γ) (hr : ∀ g, aux_sym_9748 (v g) = 0)
    (hn : ∀ t : PadicAlgCl p, aux_sym_6360 (v (algebraMap _ F t)) = Real.log ‖t‖) {t : PadicAlgCl p}
    (ht : ‖t‖ ≤ 1) : v (algebraMap _ F t) ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  rw [alg_hom_lem_109 v hr hn h0]
  have h1 : (1 : Γ) = mk 0 0 := rfl
  rw [h1, aux_lem_19054]
  rcases (Real.log_nonpos (norm_nonneg t) ht).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem alg_hom_le_of_derivation_mvpoly_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ' : F → F)
    (hδ : aux_sym_49 p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (aux_decl_150 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a))) ≤
      H.v a ρ (p : F) := by
  obtain ⟨hza, h_step_9658, -, hcz, aux_sym_2202, -⟩ := mvpoly_alg_hom_le_of_derivation_lem_5 hE H hF a ρ ha
  obtain ⟨-, -, hneg, -, -, aux_sym_4735, -⟩ := norm_ne_zero_of_prime_lem_6 l hl
  have h_step_18726 : z ≠ 0 := hE.free.ne_zero
  have hzw : z * z⁻¹ = 1 := mul_inv_cancel₀ h_step_18726
  have h_step_13575 : H.v a ρ z * H.v a ρ z⁻¹ = 1 := by rw [← map_mul (H.v a ρ), hzw, map_one]
  have hca : ‖c / a‖ < 1 := aux_sym_2202 1
  have hX : H.v a ρ (algebraMap _ F c * z⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv]; exact hcz.le
  have hY : H.v a ρ (algebraMap _ F (-(c / a))) ≤ 1 :=
    alg_hom_le_of_valuation_prime_lem_19 _ (H.real a ρ) (H.norm a ρ) (by rw [norm_neg]; exact hca.le)
  have h_step_14882 : H.v a ρ (algebraMap _ F (c / a)) ≤ 1 :=
    alg_hom_le_of_valuation_prime_lem_19 _ (H.real a ρ) (H.norm a ρ) hca.le
  have aux_sym_1538 : H.v a ρ (δ' 1) ≤ H.v a ρ (p : F) := by
    have e : δ' 1 = algebraMap _ F (E l 1) := by
      have h := hc 1
      rw [map_one] at h
      exact h
    rw [e]
    have h := aux_sym_2040 (H.v a ρ) (H.real a ρ) (H.norm a ρ) (E l 1) 1
      (by rw [norm_one, mul_one]; exact aux_sym_4735)
    rwa [map_one, map_one, mul_one] at h
  have h_step_24935 : H.v a ρ (δ' z - algebraMap _ F (a * l a)) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have e : δ' z - algebraMap _ F (a * l a) = δ' ((z - algebraMap _ F a) + algebraMap _ F a) -
        δ' (z - algebraMap _ F a) - δ' (algebraMap _ F a) := by
      rw [h0, hc, sub_add_cancel, sub_zero]
    rw [e]
    refine (hδ.add _ _).trans (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [hza, h_step_9658]; exact le_max_right _ _
    · rw [h_step_9658]; exact le_max_left _ _
  have hS : H.v a ρ (z * δ' z⁻¹ + z⁻¹ * δ' z) ≤ H.v a ρ (p : F) := by
    have hm := hδ.mul z z⁻¹
    rw [hzw, h_step_13575, mul_one] at hm
    have e : z * δ' z⁻¹ + z⁻¹ * δ' z = δ' 1 - (δ' 1 - z * δ' z⁻¹ - z⁻¹ * δ' z) := by ring
    rw [e]
    exact Valuation.map_sub_le _ aux_sym_1538 hm
  have aux_sym_7858 : algebraMap _ F c / z - algebraMap _ F (c / a) =
      algebraMap _ F c * z⁻¹ + algebraMap (PadicAlgCl p) F (-(c / a)) := by
    rw [map_neg, div_eq_mul_inv, ← sub_eq_add_neg]
  have key : aux_decl_150 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (c / a)) =
      -(δ' (algebraMap _ F c * z⁻¹ + algebraMap _ F (-(c / a))) -
        δ' (algebraMap _ F c * z⁻¹) - δ' (algebraMap _ F (-(c / a)))) -
      (δ' (algebraMap _ F c * z⁻¹) - algebraMap _ F c * δ' z⁻¹ -
        z⁻¹ * δ' (algebraMap _ F c)) -
      algebraMap _ F c * z⁻¹ * (z * δ' z⁻¹ + z⁻¹ * δ' z) +
      algebraMap _ F c * z⁻¹ * z⁻¹ * (δ' z - algebraMap _ F (a * l a)) -
      algebraMap _ F (-(c / a) * l (-(c / a)) + c / a * l (c / a)) := by
    rw [aux_sym_7858, hc (-(c / a)), hc c]
    simp only [aux_decl_150, E, map_add, map_mul, map_neg]
    linear_combination (algebraMap (PadicAlgCl p) F c * δ' z⁻¹) * hzw
  rw [key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg]
    refine (hδ.add _ _).trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl (max_le hX hY)
      _ = _ := mul_one _
  · refine (hδ.mul _ _).trans ?_
    rw [← map_mul (H.v a ρ)]
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl hX
      _ = _ := mul_one _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' hX hS
      _ = _ := one_mul _
  · rw [map_mul, map_mul]
    calc _ ≤ 1 * H.v a ρ z⁻¹ * (H.v a ρ (p : F) * H.v a ρ z) :=
          mul_le_mul' (mul_le_mul' hX le_rfl) h_step_24935
      _ = H.v a ρ (p : F) * (H.v a ρ z * H.v a ρ z⁻¹) := by rw [one_mul]; ac_rfl
      _ = _ := by rw [h_step_13575, mul_one]
  · have h := aux_sym_2040 (H.v a ρ) (H.real a ρ) (H.norm a ρ) _ (c / a) (hneg (c / a))
    refine h.trans ?_
    calc _ ≤ H.v a ρ (p : F) * 1 := mul_le_mul' le_rfl h_step_14882
      _ = _ := mul_one _

theorem alg_hom_le_of_derivation_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l)
    (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ' : F → F) (hδ : aux_sym_49 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) :
    H.v a ρ (aux_decl_150 l z c a - δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 1))) ≤ H.v a ρ (p : F) ∧
    H.v a ρ (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 2))) ≤ H.v a ρ (p : F) := by
  have h1 : H.v a ρ (aux_decl_150 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (aux_sym_283 H η a 1))) ≤
      H.v a ρ (p : F) := alg_hom_le_of_derivation_mvpoly_lem l hl hE H hF a ρ ha δ' hδ h0 hc
  refine ⟨h1, ?_⟩
  obtain ⟨-, -, -, -, aux_sym_2202, hx, hint, -, hs1, -⟩ := mvpoly_alg_hom_le_of_derivation_lem_5 hE H hF a ρ ha
  have hq : ∀ i, ‖aux_sym_283 H η a i‖ ≤ 1 := fun i => (aux_sym_2202 i).le
  have hxq : ∀ i, H.v a ρ (![z, algebraMap _ F c / z, η] i - algebraMap _ F (aux_sym_283 H η a i)) ≤ 1 :=
    fun i => (hx i).le
  have h_step_32580 := mvpoly_alg_hom_le_of_valuation_lem_7 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (aux_sym_283 H η a) hq hxq Φ hE.int
  have hDX := mvpoly_alg_hom_le_of_valuation_lem_7 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap _ F c / z, η] (aux_sym_283 H η a) hq hxq (MvPolynomial.X 2) mvpoly_norm_le_of_prime_lem_11
  have h_step_21080 : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η] (MvPolynomial.pderiv i Φ) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (aux_sym_283 H η a i))) =
      ev z c η (MvPolynomial.pderiv 1 Φ) *
        δ' (algebraMap _ F c / z - algebraMap _ F (aux_sym_283 H η a 1)) +
      ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (aux_sym_283 H η a 2)) := by
    rw [Fin.sum_univ_three]
    show _ * δ' (z - algebraMap _ F a) + _ + _ = _
    rw [h0, mul_zero, zero_add]
    rfl
  have aux_sym_7779 : (∑ i, MvPolynomial.aeval ![z, algebraMap _ F c / z, η]
      (MvPolynomial.pderiv i (MvPolynomial.X 2 : MvPolynomial (Fin 3) (PadicAlgCl p))) *
      δ' (![z, algebraMap _ F c / z, η] i - algebraMap _ F (aux_sym_283 H η a i))) =
      δ' (η - algebraMap _ F (aux_sym_283 H η a 2)) := by
    rw [Fin.sum_univ_three, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), MvPolynomial.pderiv_X_self,
      map_zero, map_one]
    simp only [zero_mul, zero_add, one_mul]
    try rfl
  rw [h_step_21080, ← hE.root] at h_step_32580
  rw [aux_sym_7779, MvPolynomial.aeval_X] at hDX
  change H.v a ρ (δ' η - _ - _) ≤ _ at hDX
  have hs : H.v a ρ (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := hs1
  have hs0 : 1 - ev z c η (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h; rw [h, map_zero] at hs; exact zero_ne_one hs
  have aux_sym_1538 : H.v a ρ (ev z c η (MvPolynomial.pderiv 1 Φ)) ≤ 1 :=
    hint _ (mvpoly_norm_le_of_prime_lem_15 Φ hE.int 1)
  have key : e2 l H η Φ a - δ' (η - algebraMap _ F (aux_sym_283 H η a 2)) =
      ((δ' η - ev z c η (aux_decl_934 l (aux_sym_283 H η a) (MvPolynomial.X 2)) -
          δ' (η - algebraMap _ F (aux_sym_283 H η a 2))) -
        (δ' η - ev z c η (aux_decl_934 l (aux_sym_283 H η a) Φ) -
          (ev z c η (MvPolynomial.pderiv 1 Φ) *
              δ' (algebraMap _ F c / z - algebraMap _ F (aux_sym_283 H η a 1)) +
            ev z c η (MvPolynomial.pderiv 2 Φ) * δ' (η - algebraMap _ F (aux_sym_283 H η a 2)))) +
        ev z c η (MvPolynomial.pderiv 1 Φ) *
          (aux_decl_150 l z c a - δ' (algebraMap _ F c / z - algebraMap _ F (aux_sym_283 H η a 1)))) /
      (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) := by
    unfold e2
    rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0]
    ring
  rw [key, map_div₀, hs, div_one]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ hDX h_step_32580) ?_
  rw [map_mul]
  calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' aux_sym_1538 h1
    _ = _ := one_mul _

theorem mvpoly_norm_le_of_prime_lem_14 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h : ‖((m i : PadicAlgCl p) + 1)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  calc _ ≤ 1 * 1 := mul_le_mul (hA _) h (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem le_of_valuation_lem_184 {p : ℕ} {F : Type} [Field F] {w : Valuation F Γ} {δ' : F → F}
    (hδ : aux_sym_49 p w δ') {x y aux_sym_3501 aux_sym_8322 : F} (hy : y ≠ 0) (hx : w (aux_sym_3501 - δ' x) ≤ w p * w x)
    (hy' : w (aux_sym_8322 - δ' y) ≤ w p * w y) :
    w ((aux_sym_3501 * y - x * aux_sym_8322) / y ^ 2 - δ' (x / y)) ≤ w p * w (x / y) := by
  obtain ⟨q, rfl⟩ : ∃ q, x = q * y := ⟨x / y, (div_mul_cancel₀ x hy).symm⟩
  rw [mul_div_cancel_right₀ q hy]
  have hwy : w y ≠ 0 := (Valuation.ne_zero_iff w).2 hy
  have e : (aux_sym_3501 * y - q * y * aux_sym_8322) / y ^ 2 - δ' q =
      ((aux_sym_3501 - δ' (q * y)) - q * (aux_sym_8322 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) * y⁻¹ := by
    field_simp
    ring
  have hnum : w ((aux_sym_3501 - δ' (q * y)) - q * (aux_sym_8322 - δ' y) + (δ' (q * y) - q * δ' y - y * δ' q)) ≤
      w p * w q * w y := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · rw [map_mul, ← mul_assoc] at hx
      exact hx
    · rw [map_mul]
      calc w q * w (aux_sym_8322 - δ' y) ≤ w q * (w p * w y) := mul_le_mul' le_rfl hy'
        _ = w p * w q * w y := by ac_rfl
    · exact (hδ.mul q y).trans (le_of_eq (mul_assoc _ _ _).symm)
  rw [e, map_mul, map_inv₀]
  calc _ ≤ w p * w q * w y * (w y)⁻¹ := mul_le_mul' hnum le_rfl
    _ = w p * w q := mul_inv_cancel_right₀ hwy _

theorem le_of_derivation_mvpoly_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z η : F}
    {c : PadicAlgCl p} {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)}
    (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ' : F → F)
    (hδ : aux_sym_49 p (H.v a ρ) δ') (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0)
    (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t))
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    H.v a ρ (aux_decl_316 l H η Φ a A - δ' (ev z c η A)) ≤ H.v a ρ (p : F) := by
  obtain ⟨-, -, -, -, aux_sym_2202, hxq, hint, -, -, -⟩ := mvpoly_alg_hom_le_of_derivation_lem_5 hE H hF a ρ ha
  obtain ⟨h1, h2⟩ := alg_hom_le_of_derivation_mvpoly_lem_2 l hl hE H hF a ρ ha δ' hδ h0 hc
  have hD := mvpoly_alg_hom_le_of_valuation_lem_7 l hl (H.v a ρ) (H.real a ρ) (H.norm a ρ) δ' hδ hc
    ![z, algebraMap (PadicAlgCl p) F c / z, η] (aux_sym_283 H η a) (fun i => (aux_sym_2202 i).le)
    (fun i => (hxq i).le) A hA
  rw [Fin.sum_univ_three] at hD
  have hD' : H.v a ρ (δ' (ev z c η A) - ev z c η (aux_decl_934 l (aux_sym_283 H η a) A) -
      (ev z c η (MvPolynomial.pderiv 0 A) *
          δ' (z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 0)) +
        ev z c η (MvPolynomial.pderiv 1 A) *
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 1)) +
        ev z c η (MvPolynomial.pderiv 2 A) *
          δ' (η - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 2)))) ≤ H.v a ρ (p : F) := hD
  have h_step_51736 : δ' (z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 0)) = 0 := h0
  have hpd : ∀ i, H.v a ρ (ev z c η (MvPolynomial.pderiv i A)) ≤ 1 :=
    fun i => hint _ (mvpoly_norm_le_of_prime_lem_14 A hA i)
  rw [h_step_51736, mul_zero, zero_add] at hD'
  have key : aux_decl_316 l H η Φ a A - δ' (ev z c η A) =
      -(δ' (ev z c η A) - ev z c η (aux_decl_934 l (aux_sym_283 H η a) A) -
        (ev z c η (MvPolynomial.pderiv 1 A) *
            δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 1)) +
          ev z c η (MvPolynomial.pderiv 2 A) *
            δ' (η - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 2)))) +
      ev z c η (MvPolynomial.pderiv 1 A) *
        (aux_decl_150 l z c a -
          δ' (algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 1))) +
      ev z c η (MvPolynomial.pderiv 2 A) *
        (e2 l H η Φ a - δ' (η - algebraMap (PadicAlgCl p) F (aux_sym_283 H η a 2))) := by
    unfold aux_decl_316
    ring
  rw [key]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]
    exact hD'
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 1) h1
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * H.v a ρ (p : F) := mul_le_mul' (hpd 2) h2
      _ = _ := one_mul _

theorem le_of_derivation_mvpoly_lem_8 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l)
    (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) (hP : AuxNs3358 z c η)
    (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ' : F → F) (hδ : aux_sym_49 p (H.v a ρ) δ')
    (h0 : δ' (z - algebraMap (PadicAlgCl p) F a) = 0) (hc : ∀ t, δ' (algebraMap (PadicAlgCl p) F t) = algebraMap (PadicAlgCl p) F (t * l t)) (g : F) :
    H.v a ρ (aux_decl_102 l H η Φ a g - δ' g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  by_cases hg : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hg
    rw [alg_hom_eq_of_derivation_mvpoly_lem, hc, sub_self, Valuation.map_zero]
    exact zero_le
  have hg0 : g ≠ 0 := fun h => hg ⟨0, by rw [h, map_zero]⟩
  have hR := aux_lem_18615 hP hg0
  unfold aux_decl_102
  rw [dif_neg hg]
  generalize aux_sym_357 z c η g = R at hR ⊢
  obtain ⟨-, -, -, -, -, -, -, hunit, -, hloc⟩ := mvpoly_alg_hom_le_of_derivation_lem_5 hE H hF a ρ ha
  have h_step_31574 : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 :=
    fun P hP h => hE.free ⟨P, hP, h⟩
  have hP0 := h_step_31574 _ hR.P0
  have h_step_17208 := h_step_31574 _ hR.aux_sym_9284
  have hwB : H.v a ρ (ev z c η R.B) = 1 := hunit R.B hR.aux_sym_4027 hR.aux_sym_9577
  have hB0 : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hwB
    exact zero_ne_one hwB
  have hPQ := le_of_valuation_lem_184 hδ h_step_17208
    (aeval_le_of_derivation_mvpoly_lem_2 (η := η) (Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.P)
    (aeval_le_of_derivation_mvpoly_lem_2 (η := η) (Φ := Φ) l hl H a ρ ha δ' hδ h0 hc R.Q)
  have h_step_28353 : ev z c η R.A / ev z c η R.B ∈ aux_decl_367 z c η :=
    ⟨R.A, R.B, hR.norm_coeff_fld, hR.aux_sym_4027, hR.aux_sym_9577, rfl⟩
  have hu : ev z c η R.A / ev z c η R.B = g * aeval z R.Q / aeval z R.P := hR.eq.symm
  have hinv : (ev z c η R.A / ev z c η R.B)⁻¹ ∈ aux_decl_367 z c η := by
    rw [hu, inv_div]
    exact hR.inv
  have h_step_31969 : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [hu]
    field_simp
  set u := ev z c η R.A / ev z c η R.B with h_step_37092
  set r := aeval z R.P / aeval z R.Q with h_step_19755
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero (mul_ne_zero hg0 h_step_17208) hP0
  have hwu : H.v a ρ u = 1 := by
    refine le_antisymm (hloc _ h_step_28353) ?_
    calc (1 : Γ) = H.v a ρ (u * u⁻¹) := by rw [mul_inv_cancel₀ hu0, map_one]
      _ = H.v a ρ u * H.v a ρ u⁻¹ := map_mul _ _ _
      _ ≤ H.v a ρ u * 1 := mul_le_mul' le_rfl (hloc _ hinv)
      _ = H.v a ρ u := mul_one _
  have h_step_3140 : H.v a ρ (ev z c η R.A) = 1 := by
    rw [← div_mul_cancel₀ (ev z c η R.A) hB0, map_mul, ← h_step_37092, hwu, hwB, one_mul]
  have hAB := le_of_valuation_lem_184 hδ hB0
    ((le_of_derivation_mvpoly_lem_5 l hl hE H hF a ρ ha δ' hδ h0 hc R.A hR.norm_coeff_fld).trans
      (le_of_eq (by rw [h_step_3140, mul_one])))
    ((le_of_derivation_mvpoly_lem_5 l hl hE H hF a ρ ha δ' hδ h0 hc R.B hR.aux_sym_4027).trans
      (le_of_eq (by rw [hwB, mul_one])))
  rw [← h_step_37092, hwu, mul_one] at hAB
  have h_step_17737 : H.v a ρ g = H.v a ρ r := by
    rw [h_step_31969, map_mul, hwu, one_mul]
  have hm := hδ.mul u r
  rw [← h_step_31969, hwu, one_mul] at hm
  have key : ∀ aux_sym_10678 N2 : F, u * aux_sym_10678 / aeval z R.Q ^ 2 + r * N2 / ev z c η R.B ^ 2 - δ' g =
      u * (aux_sym_10678 / aeval z R.Q ^ 2 - δ' r) + r * (N2 / ev z c η R.B ^ 2 - δ' u) -
        (δ' g - u * δ' r - r * δ' u) := by
    intro aux_sym_10678 N2
    ring
  rw [h_step_17737, key]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) hm
  · rw [map_mul, hwu, one_mul]
    exact hPQ
  · rw [map_mul]
    calc _ ≤ H.v a ρ r * H.v a ρ (p : F) := mul_le_mul' le_rfl hAB
      _ = _ := mul_comm _ _

theorem mvpoly_aeval_le_of_valuation_lem_17 {K F : Type} [NormedField K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (π : Γ) (e : F → F) (h : aux_sym_1204 K w π e)
    (hK : ∀ k : K, ‖k‖ ≤ 1 → w (algebraMap K F k) ≤ 1) (x : Fin 3 → F) (hxw : ∀ n, w (x n) ≤ 1)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w (e (MvPolynomial.aeval x A) -
      ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i A) * e (x i)) ≤ π := by
  have key : ∀ B : MvPolynomial (Fin 3) K, (∀ m, ‖B.coeff m‖ ≤ 1) →
      w (MvPolynomial.aeval x B) ≤ 1 ∧
      w (e (MvPolynomial.aeval x B) -
        ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i B) * e (x i)) ≤ π := by
    intro B
    induction B using MvPolynomial.induction_on'' with
    | C k =>
      intro hB
      have hk : ‖k‖ ≤ 1 := by
        have := hB 0
        rwa [MvPolynomial.coeff_C, if_pos rfl] at this
      refine ⟨by rw [MvPolynomial.aeval_C]; exact hK k hk, ?_⟩
      simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
        Finset.sum_const_zero, sub_zero, h.aux_sym_2745]
      exact zero_le
    | monomial_add a b f ha _ hf hm =>
      intro hB
      have aux_sym_8343 : f.coeff a = 0 := Finsupp.notMem_support_iff.mp ha
      have hf' : ∀ m, ‖f.coeff m‖ ≤ 1 := by
        intro m
        by_cases aux_sym_10627 : a = m
        · subst aux_sym_10627
          rw [aux_sym_8343, norm_zero]
          exact zero_le_one
        · have := hB m
          rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg aux_sym_10627, zero_add] at this
      have hm' : ∀ m, ‖(MvPolynomial.monomial a b).coeff m‖ ≤ 1 := by
        intro m
        rw [MvPolynomial.coeff_monomial]
        split_ifs with aux_sym_10627
        · subst aux_sym_10627
          have := hB a
          rwa [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_pos rfl, aux_sym_8343,
            add_zero] at this
        · rw [norm_zero]
          exact zero_le_one
      obtain ⟨h1, h2⟩ := hm hm'
      obtain ⟨h3, h4⟩ := hf hf'
      set aux_sym_3479 := MvPolynomial.aeval x (MvPolynomial.monomial a b)
      set aux_sym_4045 := MvPolynomial.aeval x f
      refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le h1 h3), ?_⟩
      have aux_sym_7858 : e (MvPolynomial.aeval x (MvPolynomial.monomial a b + f)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (MvPolynomial.monomial a b + f)) *
            e (x i) =
          (e (aux_sym_3479 + aux_sym_4045) - e aux_sym_3479 - e aux_sym_4045) +
            (e aux_sym_3479 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i
              (MvPolynomial.monomial a b)) * e (x i)) +
            (e aux_sym_4045 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * e (x i)) := by
        simp only [aux_sym_3479, aux_sym_4045, map_add, add_mul, Finset.sum_add_distrib]
        ring
      rw [aux_sym_7858]
      refine w.map_add_le (w.map_add_le ((h.add aux_sym_3479 aux_sym_4045).trans ?_) h2) h4
      calc π * max (w aux_sym_3479) (w aux_sym_4045) ≤ π * 1 := mul_le_mul_right (max_le h1 h3) π
        _ = π := mul_one π
    | mul_X Q n hQ =>
      intro hB
      have hQ' : ∀ m, ‖Q.coeff m‖ ≤ 1 := fun m => by
        have := hB (m + Finsupp.single n 1)
        rwa [MvPolynomial.coeff_mul_X] at this
      obtain ⟨h1, h2⟩ := hQ hQ'
      set aux_sym_883 := MvPolynomial.aeval x Q
      have hX : MvPolynomial.aeval x (MvPolynomial.X n : MvPolynomial (Fin 3) K) = x n :=
        MvPolynomial.aeval_X x n
      refine ⟨by rw [map_mul, hX, map_mul]; exact mul_le_one' h1 (hxw n), ?_⟩
      have hs : ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) *
            e (x i) =
          x n * ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i) +
            aux_sym_883 * e (x n) := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
          hX, Fin.sum_univ_three, aux_sym_883]
        fin_cases n <;> simp <;> ring
      have aux_sym_7858 : e (MvPolynomial.aeval x (Q * MvPolynomial.X n)) -
          ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (Q * MvPolynomial.X n)) * e (x i) =
          (e (aux_sym_883 * x n) - aux_sym_883 * e (x n) - x n * e aux_sym_883) +
            x n * (e aux_sym_883 - ∑ i, MvPolynomial.aeval x (MvPolynomial.pderiv i Q) * e (x i)) := by
        rw [hs, map_mul, hX]
        ring
      rw [aux_sym_7858]
      refine w.map_add_le ((h.mul aux_sym_883 (x n)).trans ?_) ?_
      · calc π * (w aux_sym_883 * w (x n)) ≤ π * 1 := mul_le_mul_right (mul_le_one' h1 (hxw n)) π
          _ = π := mul_one π
      · rw [map_mul]
        calc w (x n) * w _ ≤ 1 * π := mul_le_mul' (hxw n) h2
          _ = π := one_mul π
  exact (key A hA).2

theorem le_of_valuation_norm_lem_2 {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : aux_sym_1204 K w π e) {g k : F} (hk : w k = 1)
    (hq : w (g / k) ≤ 1) (hg : w (e g) ≤ π) (hk' : w (e k) ≤ π) : w (e (g / k)) ≤ π := by
  have aux_sym_6142 : k ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hk
    exact zero_ne_one hk
  have hgq : g = k * (g / k) := (mul_div_cancel₀ g aux_sym_6142).symm
  have e1 := h.mul k (g / k)
  rw [← hgq] at e1
  have aux_sym_8526 : k * e (g / k) = e g - g / k * e k - (e g - k * e (g / k) - g / k * e k) := by ring
  have key : w (k * e (g / k)) ≤ π := by
    rw [aux_sym_8526]
    refine w.map_sub_le (w.map_sub_le hg ?_) ?_
    · rw [map_mul]
      calc w (g / k) * w (e k) ≤ 1 * π := mul_le_mul' hq hk'
        _ = π := one_mul π
    · calc _ ≤ π * (w k * w (g / k)) := e1
        _ ≤ π * (1 * 1) := mul_le_mul' le_rfl (mul_le_mul' hk.le hq)
        _ = π := by rw [mul_one, mul_one]
  rwa [map_mul, hk, one_mul] at key

theorem le_of_valuation_norm_lem {K F : Type} [NormedField K] [Field F] [Algebra K F]
    {w : Valuation F Γ} {π : Γ} {e : F → F} (h : aux_sym_1204 K w π e) {u R : F} (hu : w u = 1)
    (hu' : w (e u) ≤ π) (hR : w (e R) ≤ π * w R) : w (e (u * R)) ≤ π * w (u * R) := by
  have e1 := h.mul u R
  rw [hu, one_mul] at e1
  have hw : w (u * R) = w R := by rw [map_mul, hu, one_mul]
  have aux_sym_8526 : e (u * R) = (e (u * R) - u * e R - R * e u) + u * e R + R * e u := by ring
  rw [hw, aux_sym_8526]
  refine w.map_add_le (w.map_add_le e1 ?_) ?_
  · rw [map_mul, hu, one_mul]
    exact hR
  · rw [map_mul, mul_comm]
    exact mul_le_mul' hu' le_rfl

theorem le_of_derivation_mvpoly_lem_10 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) (hP : AuxNs3358 z c η)
    (hDz : D z ≠ 0) (a ρ : PadicAlgCl p) (ha : aux_sym_7570 c a ρ) (δ δ' : F → F)
    (hδ : aux_sym_49 p (H.v a ρ) δ) (aux_sym_5513 : aux_sym_49 p (H.v a ρ) δ')
    (hc : ∀ t : PadicAlgCl p, δ (algebraMap (PadicAlgCl p) F t) = δ' (algebraMap (PadicAlgCl p) F t)) :
    ∃ φ : F, ∀ g, H.v a ρ (δ' g - δ g - φ * D g) ≤ H.v a ρ (p : F) * H.v a ρ g := by
  obtain ⟨-, -, hz, hcz, -, -, h_step_51209, hBi, hΦ, hloc⟩ := mvpoly_alg_hom_le_of_derivation_lem_5 hE H hF a ρ ha
  have hρ : ρ ≠ 0 := ha.2.1
  have h_step_5537 : algebraMap (PadicAlgCl p) F ρ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).mpr hρ
  obtain ⟨y, hy⟩ : ∃ y : F,
      y = (z - algebraMap (PadicAlgCl p) F a) / algebraMap (PadicAlgCl p) F ρ := ⟨_, rfl⟩
  have h_step_12033 : D y ≠ 0 := by
    have hy' : y = algebraMap (PadicAlgCl p) F ρ⁻¹ * (z - algebraMap (PadicAlgCl p) F a) := by
      rw [hy, map_inv₀, div_eq_inv_mul]
    rw [hy', Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, map_sub,
      Derivation.map_algebraMap, sub_zero, smul_eq_mul]
    exact mul_ne_zero (by rw [map_inv₀]; exact inv_ne_zero h_step_5537) hDz
  obtain ⟨φ, hφ⟩ : ∃ φ : F, φ = (δ' y - δ y) / D y := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : F → F, e = fun g => δ' g - δ g - φ * D g := ⟨_, rfl⟩
  suffices key : ∀ g, H.v a ρ (e g) ≤ H.v a ρ (p : F) * H.v a ρ g by
    refine ⟨φ, fun g => ?_⟩
    have := key g
    rwa [he] at this
  have h_step_38681 : aux_sym_1204 (PadicAlgCl p) (H.v a ρ) (H.v a ρ (p : F)) e := by
    refine ⟨fun g h => ?_, fun g h => ?_, fun t => ?_⟩
    · have aux_sym_8526 : e (g + h) - e g - e h =
          (δ' (g + h) - δ' g - δ' h) - (δ (g + h) - δ g - δ h) := by
        simp only [he, map_add]
        ring
      rw [aux_sym_8526]
      exact (H.v a ρ).map_sub_le (aux_sym_5513.add g h) (hδ.add g h)
    · have aux_sym_8526 : e (g * h) - g * e h - h * e g =
          (δ' (g * h) - g * δ' h - h * δ' g) - (δ (g * h) - g * δ h - h * δ g) := by
        simp only [he, Derivation.leibniz, smul_eq_mul]
        ring
      rw [aux_sym_8526]
      exact (H.v a ρ).map_sub_le (aux_sym_5513.mul g h) (hδ.mul g h)
    · simp only [he, hc, Derivation.map_algebraMap, mul_zero, sub_self]
  have h_step_38403 : e y = 0 := by
    simp only [he]
    rw [hφ, div_mul_cancel₀ _ h_step_12033, sub_self]
  have hy1 : H.v a ρ y ≤ 1 := by
    have h1 := H.aux_sym_3533 a ρ ha X
    rw [← hy, aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one,
      Valuation.map_one] at h1
    exact h1.le
  have hpy : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval y P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval y P) := by
    intro P
    have h1 := h_step_38681.aux_decl_80 hy1 h_step_38403 P
    have h2 := H.aux_sym_3533 a ρ ha P
    rw [← hy] at h2
    rw [h2]
    exact h1
  have hyz : aeval y (C a + C ρ * X) = z := by
    rw [hy]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    field_simp
    ring
  have hpz : ∀ P : (PadicAlgCl p)[X],
      H.v a ρ (e (aeval z P)) ≤ H.v a ρ (p : F) * H.v a ρ (aeval z P) := by
    intro P
    have h1 := hpy (P.comp (C a + C ρ * X))
    rwa [aeval_comp, hyz] at h1
  have h_step_18726 : z ≠ 0 := fun h0 => hE.free ⟨X, X_ne_zero, by rw [aeval_X, h0]⟩
  have h_step_13238 : H.v a ρ (e z) ≤ H.v a ρ (p : F) * H.v a ρ z := by
    have h1 := hpz X
    rwa [aeval_X] at h1
  have h_step_7548 : H.v a ρ (e z) ≤ H.v a ρ (p : F) := h_step_13238.trans (mul_le_of_le_one_right' hz.le)
  have h_step_8068 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤ H.v a ρ (p : F) := by
    have h1 : H.v a ρ (e (algebraMap (PadicAlgCl p) F c / z)) ≤
        H.v a ρ (p : F) * H.v a ρ (algebraMap (PadicAlgCl p) F c / z) :=
      h_step_38681.aux_decl_448 h_step_18726 (by rw [h_step_38681.aux_sym_2745, Valuation.map_zero]; exact zero_le) h_step_13238
    exact h1.trans (mul_le_of_le_one_right' hcz.le)
  have hK : ∀ k : PadicAlgCl p, ‖k‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F k) ≤ 1 := by
    intro k hk
    have h1 := h_step_51209 (MvPolynomial.C k) (fun m => by
      rw [MvPolynomial.coeff_C]
      split_ifs <;> simp [hk])
    simpa [ev] using h1
  have hxw : ∀ n, H.v a ρ (![z, algebraMap (PadicAlgCl p) F c / z, η] n) ≤ 1 := by
    intro n
    fin_cases n
    exacts [hz.le, hcz.le, (hF.small a ρ ha).le]
  have hint : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      ∀ i m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
    intro A hA i m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have h1 : ((m i : PadicAlgCl p) + 1) = ((m i + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [h1]
    calc _ ≤ 1 * 1 :=
          mul_le_mul (hA _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hm : ∀ s t : F, H.v a ρ s ≤ 1 → H.v a ρ t ≤ H.v a ρ (p : F) →
      H.v a ρ (s * t) ≤ H.v a ρ (p : F) := by
    intro s t hs ht
    rw [map_mul]
    exact (mul_le_mul' hs ht).trans (one_mul _).le
  have h_step_6934 : H.v a ρ (e η) ≤ H.v a ρ (p : F) := by
    have hG := mvpoly_aeval_le_of_valuation_lem_17 (H.v a ρ) (H.v a ρ (p : F)) e h_step_38681 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw Φ hE.int
    rw [← hE.root, Fin.sum_univ_three] at hG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hG
    have hd : ∀ i, H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i Φ)) ≤ 1 := fun i => h_step_51209 _ (hint Φ hE.int i)
    have aux_sym_8526 : e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) =
        (e η - (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) +
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 2 Φ) * e η)) +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 0 Φ) * e z +
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
            (MvPolynomial.pderiv 1 Φ) * e (algebraMap (PadicAlgCl p) F c / z) := by
      simp only [ev]
      ring
    calc H.v a ρ (e η) = H.v a ρ (e η * (1 - ev z c η (MvPolynomial.pderiv 2 Φ))) := by
          rw [map_mul, hΦ, mul_one]
      _ ≤ H.v a ρ (p : F) := by
          rw [aux_sym_8526]
          exact (H.v a ρ).map_add_le ((H.v a ρ).map_add_le hG (hm _ _ (hd 0) h_step_7548))
            (hm _ _ (hd 1) h_step_8068)
  have hex : ∀ i, H.v a ρ (e (![z, algebraMap (PadicAlgCl p) F c / z, η] i)) ≤
      H.v a ρ (p : F) := by
    intro i
    fin_cases i
    exacts [h_step_7548, h_step_8068, h_step_6934]
  have h_step_22370 : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖A.coeff m‖ ≤ 1) →
      H.v a ρ (e (ev z c η A)) ≤ H.v a ρ (p : F) := by
    intro A hA
    have hG := mvpoly_aeval_le_of_valuation_lem_17 (H.v a ρ) (H.v a ρ (p : F)) e h_step_38681 hK
      ![z, algebraMap (PadicAlgCl p) F c / z, η] hxw A hA
    have hS := (H.v a ρ).map_sum_le (s := Finset.univ)
      (f := fun i => MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η]
        (MvPolynomial.pderiv i A) * e (![z, algebraMap (PadicAlgCl p) F c / z, η] i))
      (fun i _ => hm _ _ (h_step_51209 _ (hint A hA i)) (hex i))
    have h1 := (H.v a ρ).map_add_le hG hS
    rwa [sub_add_cancel] at h1
  intro g
  by_cases hg : g = 0
  · rw [hg, h_step_38681.aux_sym_256, Valuation.map_zero]
    exact zero_le
  obtain ⟨P, Q, -, hP0, h_step_17208, hmem, h_step_25680⟩ := hP g hg
  have hPz : aeval z P ≠ 0 := fun h0 => hE.free ⟨P, hP0, h0⟩
  have hQz : aeval z Q ≠ 0 := fun h0 => hE.free ⟨Q, h_step_17208, h0⟩
  have h1 := hloc _ hmem
  have h2 := hloc _ h_step_25680
  have hvu : H.v a ρ (g * aeval z Q / aeval z P) = 1 := by
    have h3 : H.v a ρ (g * aeval z Q / aeval z P) * H.v a ρ (aeval z P / (g * aeval z Q)) = 1 := by
      rw [← map_mul, show g * aeval z Q / aeval z P * (aeval z P / (g * aeval z Q)) = 1 by
        field_simp, Valuation.map_one]
    refine le_antisymm h1 ?_
    calc (1 : Γ) = _ := h3.symm
      _ ≤ H.v a ρ (g * aeval z Q / aeval z P) * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hmem
  have h_step_8547 : H.v a ρ (e (g * aeval z Q / aeval z P)) ≤ H.v a ρ (p : F) := by
    rw [hu]
    have hq : H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤ 1 := by
      rw [← hu]
      exact h1
    exact le_of_valuation_norm_lem_2 h_step_38681 (hBi B hB hB0) hq (h_step_22370 A hA) (h_step_22370 B hB)
  have h_step_31969 : g = g * aeval z Q / aeval z P * (aeval z P / aeval z Q) := by
    field_simp
  rw [h_step_31969]
  exact le_of_valuation_norm_lem h_step_38681 hvu h_step_8547 (h_step_38681.aux_decl_448 hQz (hpz P) (hpz Q))

theorem aux_eq_lem_4779 : mk 0 0 = 1 := rfl

theorem alg_hom_eq_of_valuation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {t : K} (ht : t ≠ 0) : u (algebraMap K F t) = 1 := by
  have h0 : u (algebraMap K F t) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr ht
  rw [aux_sym_10709 h0, hu.1, hu.2, neg_zero, aux_eq_lem_4779]

theorem alg_hom_le_of_valuation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) (t : K) : u (algebraMap K F t) ≤ 1 := by
  by_cases ht : t = 0
  · rw [ht, map_zero, Valuation.map_zero]
    exact zero_le
  · exact (alg_hom_eq_of_valuation_lem_7 hu ht).le

theorem le_of_valuation_alg_hom_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {f : F} {s : K} (h : u (f - algebraMap K F s) < 1) : u f ≤ 1 := by
  rw [← sub_add_cancel f (algebraMap K F s)]
  exact (u.map_add _ _).trans (max_le h.le (alg_hom_le_of_valuation_lem_12 hu s))

theorem alg_hom_lt_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1) (hg : u (g - algebraMap K F r) < 1) :
    u (f + g - algebraMap K F (s + r)) < 1 := by
  have e : f + g - algebraMap K F (s + r) =
      (f - algebraMap K F s) + (g - algebraMap K F r) := by
    rw [map_add]; ring
  rw [e]
  exact u.map_add_lt hf hg

theorem alg_hom_lt_of_valuation_lem_8 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {f g : F} {s r : K} (hf : u (f - algebraMap K F s) < 1)
    (hg : u (g - algebraMap K F r) < 1) : u (f * g - algebraMap K F (s * r)) < 1 := by
  have e : f * g - algebraMap K F (s * r) =
      f * (g - algebraMap K F r) + algebraMap K F r * (f - algebraMap K F s) := by
    rw [map_mul]; ring
  rw [e]
  refine u.map_add_lt ?_ ?_
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (le_of_valuation_alg_hom_lem_2 hu hf) le_rfl) ?_
    rw [one_mul]
    exact hg
  · rw [u.map_mul]
    refine lt_of_le_of_lt (mul_le_mul' (alg_hom_le_of_valuation_lem_12 hu r) le_rfl) ?_
    rw [one_mul]
    exact hf

theorem alg_hom_lt_of_valuation_lem_7 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {f : F} {s : K} (hs : s ≠ 0) (h : u (f - algebraMap K F s) < 1) :
    u (f⁻¹ - algebraMap K F s⁻¹) < 1 := by
  have h1 : u (algebraMap K F s) = 1 := alg_hom_eq_of_valuation_lem_7 hu hs
  have hf : u f = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt u (by rw [h1]; exact h)
  have aux_sym_706 : f ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hf
    exact zero_ne_one hf
  have hs0 : algebraMap K F s ≠ 0 := (map_ne_zero_iff _ (algebraMap K F).injective).mpr hs
  rw [map_inv₀, inv_sub_inv aux_sym_706 hs0, map_div₀, u.map_mul, hf, h1, mul_one, div_one,
    Valuation.map_sub_swap]
  exact h

theorem eq_of_valuation_alg_hom_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) {s r : K} (h : u (algebraMap K F s - algebraMap K F r) < 1) : s = r := by
  by_contra aux_sym_8036
  rw [← map_sub, alg_hom_eq_of_valuation_lem_7 hu (sub_ne_zero.mpr aux_sym_8036)] at h
  exact lt_irrefl _ h

theorem mvpoly_alg_hom_lt_of_valuation_lem_6 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (x : Fin 3 → F) (q : Fin 3 → K)
    (hx : ∀ i, u (x i - algebraMap K F (q i)) < 1) (A : MvPolynomial (Fin 3) K) :
    u (MvPolynomial.aeval x A - algebraMap K F (MvPolynomial.eval q A)) < 1 := by
  induction A using MvPolynomial.induction_on with
  | C t =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add A B hA hB =>
    rw [map_add, MvPolynomial.eval_add]
    exact alg_hom_lt_of_valuation_lem hA hB
  | mul_X A i hA =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact alg_hom_lt_of_valuation_lem_8 hu hA (hx i)

theorem alg_hom_aeval_lt_of_valuation_lem {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : aux_sym_9762 K u) (x : F) (b : K) (hx : u (x - algebraMap K F b) < 1) (P : K[X]) :
    u (aeval x P - algebraMap K F (P.eval b)) < 1 := by
  induction P using Polynomial.induction_on with
  | C t =>
    rw [aeval_C, eval_C, sub_self, Valuation.map_zero]
    exact zero_lt_one
  | add P Q hP hQ =>
    rw [map_add, eval_add]
    exact alg_hom_lt_of_valuation_lem hP hQ
  | monomial n t h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact alg_hom_lt_of_valuation_lem_8 hu h hx

theorem mvpoly_alg_hom_ne_zero_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (b : PadicAlgCl p) (hb : AuxStruct101 c b) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u b (algebraMap (PadicAlgCl p) F t) = 1) ∧
    (∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (g - algebraMap (PadicAlgCl p) F r) < 1 →
      H.u b (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧ H.u b (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1) ∧
    (∀ (f : F) (s : PadicAlgCl p), H.u b (f - algebraMap (PadicAlgCl p) F s) < 1 → H.u b f ≤ 1) ∧
    (∀ s r : PadicAlgCl p, H.u b (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r) < 1 → s = r) ∧
    (∀ i, ‖aux_sym_283 H η b i‖ < 1) ∧
    H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 ∧
    (∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      H.u b (ev z c η A - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (aux_sym_283 H η b) A)) < 1) ∧
    (∀ P : (PadicAlgCl p)[X], H.u b (aeval z P - algebraMap (PadicAlgCl p) F (P.eval b)) < 1) ∧
    MvPolynomial.eval (aux_sym_283 H η b) Φ = aux_sym_283 H η b 2 := by
  have hu : aux_sym_9762 (PadicAlgCl p) (H.u b) := (H.place b hb).1
  have aux_sym_1338 : aux_sym_9748 (H.u b (z - algebraMap (PadicAlgCl p) F b)) = 1 := (H.place b hb).2
  have h0 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have aux_sym_8036 : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h
      rw [h] at aux_sym_1338
      simp [aux_sym_9748] at aux_sym_1338
    rw [aux_sym_10709 aux_sym_8036, hu.1 _, aux_sym_1338, ← aux_eq_lem_4779]
    refine lt_of_le_of_ne (aux_lem_19054.mpr (Or.inr ⟨rfl, by norm_num⟩)) ?_
    intro h
    have := aux_lem_19054.mp h.symm.le
    norm_num at this
  have aux_sym_9715 : ‖b‖ < 1 := hb.1
  have hc1 : ‖c / b‖ < 1 := by
    rcases hb.2 with hc | hc
    · rw [hc, zero_div, norm_zero]
      exact zero_lt_one
    · have h_step_41952 : 0 < ‖b‖ := lt_of_le_of_lt (norm_nonneg c) hc
      rw [norm_div]
      exact (div_lt_one h_step_41952).mpr hc
  have h1 : H.u b (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / b)) < 1 := by
    by_cases hc : c = 0
    · have e : algebraMap (PadicAlgCl p) F c / z - algebraMap (PadicAlgCl p) F (c / b) = 0 := by
        rw [hc, zero_div, map_zero, zero_div, sub_zero]
      rw [e, Valuation.map_zero]
      exact zero_lt_one
    · have aux_sym_989 : b ≠ 0 := by
        rintro rfl
        rcases hb.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      rw [div_eq_mul_inv, div_eq_mul_inv]
      refine alg_hom_lt_of_valuation_lem_8 hu ?_ (alg_hom_lt_of_valuation_lem_7 hu aux_sym_989 h0)
      rw [sub_self, Valuation.map_zero]
      exact zero_lt_one
  have h_step_28198 : AuxStruct101 c b ∧ ∃ t : PadicAlgCl p, ‖t‖ < 1 ∧
      H.u b (η - algebraMap (PadicAlgCl p) F t) < 1 := ⟨hb, hF.value b hb⟩
  have htv : aux_sym_5955 H η b = Classical.choose h_step_28198.2 := by
    unfold aux_sym_5955
    rw [dif_pos h_step_28198]
  have hspec := Classical.choose_spec h_step_28198.2
  have h2 : H.u b (η - algebraMap (PadicAlgCl p) F (aux_sym_5955 H η b)) < 1 := by
    rw [htv]
    exact hspec.2
  have hx : ∀ i, H.u b (![z, algebraMap (PadicAlgCl p) F c / z, η] i -
      algebraMap (PadicAlgCl p) F (aux_sym_283 H η b i)) < 1 := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have h_step_27897 := mvpoly_alg_hom_lt_of_valuation_lem_6 hu ![z, algebraMap (PadicAlgCl p) F c / z, η] (aux_sym_283 H η b) hx
  refine ⟨fun t ht => alg_hom_eq_of_valuation_lem_7 hu ht,
    fun f g s r hf hg => ⟨alg_hom_lt_of_valuation_lem hf hg, alg_hom_lt_of_valuation_lem_8 hu hf hg⟩,
    fun f s hs h => alg_hom_lt_of_valuation_lem_7 hu hs h,
    fun f s h => le_of_valuation_alg_hom_lem_2 hu h,
    fun s r h => eq_of_valuation_alg_hom_lem_16 hu h, ?_, h0, fun A => h_step_27897 A,
    fun P => alg_hom_aeval_lt_of_valuation_lem hu z b h0 P, ?_⟩
  · intro i
    fin_cases i
    · exact aux_sym_9715
    · exact hc1
    · show ‖aux_sym_5955 H η b‖ < 1
      rw [htv]
      exact hspec.1
  · have hΦ := h_step_27897 Φ
    rw [← hE.root] at hΦ
    apply eq_of_valuation_alg_hom_lem_16 hu
    have e : algebraMap (PadicAlgCl p) F (MvPolynomial.eval (aux_sym_283 H η b) Φ) -
        algebraMap (PadicAlgCl p) F (aux_sym_283 H η b 2) =
        (η - algebraMap (PadicAlgCl p) F (aux_sym_283 H η b 2)) -
          (η - algebraMap (PadicAlgCl p) F (MvPolynomial.eval (aux_sym_283 H η b) Φ)) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hΦ)

theorem mvpoly_norm_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have hc : A.coeff 0 = ∑ m ∈ A.support, A.coeff m * (if m = 0 then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact MvPolynomial.notMem_support_iff.mp h
  rw [MvPolynomial.eval_eq', hc, ← Finset.sum_sub_distrib]
  obtain ⟨m, -, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le A.support
    (fun m => A.coeff m * ∏ i, q i ^ m i - A.coeff m * (if m = 0 then 1 else 0))
  refine hle.trans_lt ?_
  rw [← mul_sub, norm_mul]
  have hd : ‖∏ i, q i ^ m i - (if m = 0 then (1 : PadicAlgCl p) else 0)‖ < 1 := by
    by_cases h0 : m = 0
    · subst h0
      simp
    · simp only [h0, ↓reduceIte, sub_zero, norm_prod]
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by simpa using Finsupp.ne_iff.mp h0
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hlt : ‖q j ^ m j‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (hq j) hj
      have hle : ∏ k ∈ Finset.univ.erase j, ‖q k ^ m k‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          (fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hq k).le)
      exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans_lt hlt
  calc ‖A.coeff m‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hA m) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hd

theorem mvpoly_eval_ne_zero_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have he := mvpoly_norm_lt_of_prime_lem_2 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at he
  exact lt_irrefl _ he

theorem mvpoly_eval_ne_zero_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hint : ∀ m, ‖Φ.coeff m‖ ≤ 1) (aux_sym_3753 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    1 - MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hc : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have e : ((m 2 : PadicAlgCl p) + 1) = ((m 2 + 1 : ℕ) : PadicAlgCl p) := by push_cast; ring
    rw [e]
    exact (mul_le_mul (hint _) (IsUltrametricDist.norm_natCast_le_one _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have h0 : (MvPolynomial.pderiv 2 Φ).coeff 0 = Φ.coeff (Finsupp.single 2 1) := by
    rw [MvPolynomial.coeff_pderiv]
    simp
  have he := mvpoly_norm_lt_of_prime_lem_2 _ hc q hq
  rw [h0] at he
  intro h
  rw [← sub_eq_zero.mp h] at he
  have hm := IsUltrametricDist.norm_add_le_max (1 - Φ.coeff (Finsupp.single 2 1))
    (Φ.coeff (Finsupp.single 2 1))
  rw [sub_add_cancel, norm_one] at hm
  exact absurd hm (not_le.mpr (max_lt he aux_sym_3753))

theorem le_of_derivation_mvpoly_lem_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (hP : AuxNs3358 z c η) (a b : PadicAlgCl p) (g : F) (hb : AuxStruct101 c b)
    (hg : H.u b g ≤ 1) :
    H.u b (aux_decl_102 l H η Φ a g) ≤ 1 := by
  obtain ⟨-, hI2, aux_sym_6526, h_step_21489, -, h_step_22462, h_step_53048, h_step_6014, h_step_7544, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF b hb
  have rc : ∀ t : PadicAlgCl p,
      ∃ s : PadicAlgCl p, H.u b (algebraMap _ F t - algebraMap _ F s) < 1 :=
    fun t => ⟨t, by simp⟩
  have aux_sym_5744 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f + g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s + r, (hI2 f g s r hs hr).1⟩
  have aux_sym_4187 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f * g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s * r, (hI2 f g s r hs hr).2⟩
  have hsub : ∀ (f g : F) (s r : PadicAlgCl p), H.u b (f - algebraMap _ F s) < 1 →
      H.u b (g - algebraMap _ F r) < 1 → H.u b (f - g - algebraMap _ F (s - r)) < 1 := by
    intro f g s r hf hg
    have hn := (hI2 (algebraMap _ F (-1)) g (-1) r (by simp) hg).2
    have h := (hI2 f _ s _ hf hn).1
    have e : f + algebraMap _ F (-1) * g - algebraMap _ F (s + -1 * r) =
        f - g - algebraMap _ F (s - r) := by
      simp only [map_neg, map_one, map_add, map_mul, map_sub]
      ring
    rwa [e] at h
  have h_step_41857 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f - g - algebraMap _ F s) < 1 :=
    fun f g ⟨s, hs⟩ ⟨r, hr⟩ => ⟨s - r, hsub f g s r hs hr⟩
  have rpow : ∀ (f : F) (n : ℕ), (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f ^ n - algebraMap _ F s) < 1 := by
    intro f n hf
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact aux_sym_4187 _ _ ih hf
  have aux_sym_9775 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv]
    exact aux_sym_4187 _ _ hf hg
  have h_step_9105 : ∀ f g : F, (∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1) →
      (∃ s : PadicAlgCl p, H.u b (g⁻¹ - algebraMap _ F s) < 1) →
      ∃ s : PadicAlgCl p, H.u b (f / g ^ 2 - algebraMap _ F s) < 1 := by
    intro f g hf hg
    rw [div_eq_mul_inv, ← inv_pow]
    exact aux_sym_4187 _ _ hf (rpow _ 2 hg)
  have rev : ∀ A : MvPolynomial (Fin 3) (PadicAlgCl p),
      ∃ s : PadicAlgCl p, H.u b (ev z c η A - algebraMap _ F s) < 1 := fun A => ⟨_, h_step_6014 A⟩
  have h_step_6500 : ∀ P : (PadicAlgCl p)[X],
      ∃ s : PadicAlgCl p, H.u b (aeval z P - algebraMap _ F s) < 1 :=
    fun P => ⟨_, h_step_7544 P⟩
  have h_step_12341 : ∀ B : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖B.coeff m‖ ≤ 1) →
      ‖B.coeff 0‖ = 1 → ∃ s : PadicAlgCl p, H.u b ((ev z c η B)⁻¹ - algebraMap _ F s) < 1 :=
    fun B hB hB0 => ⟨_, aux_sym_6526 _ _ (mvpoly_eval_ne_zero_of_prime_lem_3 B hB hB0 _ h_step_22462) (h_step_6014 B)⟩
  have h_step_37987 : ∀ f ∈ aux_decl_367 z c η, ∃ s : PadicAlgCl p, H.u b (f - algebraMap _ F s) < 1 := by
    rintro f ⟨A, B, -, hB, hB0, rfl⟩
    exact aux_sym_9775 _ _ (rev A) (h_step_12341 B hB hB0)
  have aux_sym_1548 : ∃ s : PadicAlgCl p, H.u b (aux_decl_150 l z c a - algebraMap _ F s) < 1 := by
    unfold aux_decl_150
    by_cases hc0 : c = 0
    · subst hc0
      simp only [map_zero, zero_div, zero_mul, zero_sub]
      exact h_step_41857 _ _ (rc 0) (rc _) |>.imp fun s hs => by simpa using hs
    · have aux_sym_989 : b ≠ 0 := by
        rintro rfl
        rcases hb with ⟨-, h | h⟩
        · exact hc0 h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have aux_sym_8374 : ∃ s : PadicAlgCl p, H.u b (z⁻¹ - algebraMap _ F s) < 1 := ⟨_, aux_sym_6526 z b aux_sym_989 h_step_53048⟩
      exact h_step_41857 _ _ (aux_sym_4187 _ _ (aux_sym_9775 _ _ (rc _) aux_sym_8374) (h_step_41857 _ _ (rc _) (aux_sym_9775 _ _ (rc _) aux_sym_8374))) (rc _)
  have rden : ∃ s : PadicAlgCl p,
      H.u b ((1 - ev z c η (MvPolynomial.pderiv 2 Φ))⁻¹ - algebraMap _ F s) < 1 := by
    have h1 : H.u b ((1 : F) - algebraMap (PadicAlgCl p) F 1) < 1 := by simp
    exact ⟨_, aux_sym_6526 _ _ (mvpoly_eval_ne_zero_of_prime_lem_4 Φ hE.int hE.one _ h_step_22462)
      (hsub 1 _ 1 _ h1 (h_step_6014 (MvPolynomial.pderiv 2 Φ)))⟩
  have h_step_46607 : ∃ s : PadicAlgCl p, H.u b (e2 l H η Φ a - algebraMap _ F s) < 1 := by
    unfold e2
    exact aux_sym_9775 _ _ (aux_sym_5744 _ _ (h_step_41857 _ _ (rev _) (rev _)) (aux_sym_4187 _ _ (rev _) aux_sym_1548)) rden
  have h_step_5729 : ∀ A, ∃ s : PadicAlgCl p, H.u b (aux_decl_316 l H η Φ a A - algebraMap _ F s) < 1 := by
    intro A
    unfold aux_decl_316
    exact aux_sym_5744 _ _ (aux_sym_5744 _ _ (rev _) (aux_sym_4187 _ _ (rev _) aux_sym_1548)) (aux_sym_4187 _ _ (rev _) h_step_46607)
  suffices hs : ∃ s : PadicAlgCl p, H.u b (aux_decl_102 l H η Φ a g - algebraMap _ F s) < 1 by
    obtain ⟨s, hs⟩ := hs
    exact h_step_21489 _ s hs
  unfold aux_decl_102
  split_ifs with hcst
  · exact rc _
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := aux_lem_18615 hP hg0
  have hPz : aeval z (aux_sym_357 z c η g).P ≠ 0 := fun h => hE.free ⟨_, hR.P0, h⟩
  have hQz : aeval z (aux_sym_357 z c η g).Q ≠ 0 := fun h => hE.free ⟨_, hR.aux_sym_9284, h⟩
  have hPQ : H.u b (aeval z (aux_sym_357 z c η g).P / aeval z (aux_sym_357 z c η g).Q) ≤ 1 := by
    have e : aeval z (aux_sym_357 z c η g).P / aeval z (aux_sym_357 z c η g).Q =
        g * (aeval z (aux_sym_357 z c η g).P / (g * aeval z (aux_sym_357 z c η g).Q)) := by
      field_simp
    rw [e, map_mul]
    obtain ⟨s, hs⟩ := h_step_37987 _ hR.inv
    exact mul_le_one' hg (h_step_21489 _ s hs)
  have hQb : (aux_sym_357 z c η g).Q.eval b ≠ 0 := by
    intro hQ
    obtain ⟨a', c', hac⟩ := hR.aux_sym_1175
    have hPb : (aux_sym_357 z c η g).P.eval b ≠ 0 := by
      intro hP'
      have := congrArg (Polynomial.eval b) hac
      simp [hP', hQ] at this
    have hQs : H.u b (aeval z (aux_sym_357 z c η g).Q) < 1 := by
      simpa [hQ] using h_step_7544 (aux_sym_357 z c η g).Q
    have hPi : H.u b (aeval z (aux_sym_357 z c η g).P)⁻¹ ≤ 1 := h_step_21489 _ _ (aux_sym_6526 _ _ hPb (h_step_7544 _))
    have e : (1 : F) = aeval z (aux_sym_357 z c η g).Q * ((aeval z (aux_sym_357 z c η g).P)⁻¹ *
        (aeval z (aux_sym_357 z c η g).P / aeval z (aux_sym_357 z c η g).Q)) := by
      field_simp
    have h1 := congrArg (H.u b) e
    rw [map_one, map_mul, map_mul] at h1
    have hlt := mul_lt_one_of_lt_of_le hQs (mul_le_one' hPi hPQ)
    rw [← h1] at hlt
    exact lt_irrefl _ hlt
  have h_step_40969 : ∃ s : PadicAlgCl p, H.u b ((aeval z (aux_sym_357 z c η g).Q)⁻¹ - algebraMap _ F s) < 1 :=
    ⟨_, aux_sym_6526 _ _ hQb (h_step_7544 _)⟩
  have aux_sym_8628 := h_step_12341 _ hR.aux_sym_4027 hR.aux_sym_9577
  exact aux_sym_5744 _ _
    (h_step_9105 _ _ (aux_sym_4187 _ _ (aux_sym_9775 _ _ (rev _) aux_sym_8628)
      (h_step_41857 _ _ (aux_sym_4187 _ _ (h_step_6500 _) (h_step_6500 _)) (aux_sym_4187 _ _ (h_step_6500 _) (h_step_6500 _)))) h_step_40969)
    (h_step_9105 _ _ (aux_sym_4187 _ _ (aux_sym_9775 _ _ (h_step_6500 _) h_step_40969)
      (h_step_41857 _ _ (aux_sym_4187 _ _ (h_step_5729 _) (rev _)) (aux_sym_4187 _ _ (rev _) (h_step_5729 _)))) aux_sym_8628)

theorem norm_sum_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι)
    (f : ι → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact hle.trans_lt (h i hi)

theorem norm_prod_lt_of_prime_lem {p : ℕ} [Fact p.Prime] (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) (d : Fin 3 →₀ ℕ) (hd : d ≠ 0) : ‖∏ i ∈ d.support, q i ^ d i‖ < 1 := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext fun j => by simp [h j])
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finsupp.mem_support_iff.mpr hi)]
  have h1 : ‖q i ^ d i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ∏ j ∈ d.support.erase i, ‖q j ^ d j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hq j).le)
  exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans_lt h1

theorem mvpoly_norm_lt_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q B - B.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q B - B.coeff 0 =
      MvPolynomial.eval q (B - MvPolynomial.C (B.coeff 0)) := by simp
  rw [e, MvPolynomial.eval_eq]
  apply norm_sum_lt_of_prime_lem_8
  intro d hd
  have aux_sym_6653 : d ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff] at hd
    apply hd
    simp
  have hc : ‖(B - MvPolynomial.C (B.coeff 0)).coeff d‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm aux_sym_6653), sub_zero]
    exact hB d
  rw [norm_mul]
  calc _ ≤ 1 * ‖∏ i ∈ d.support, q i ^ d i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖∏ i ∈ d.support, q i ^ d i‖ := one_mul _
    _ < 1 := norm_prod_lt_of_prime_lem q hq d aux_sym_6653

theorem mvpoly_eval_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : MvPolynomial.eval q B ≠ 0 := by
  intro h
  have hs := mvpoly_norm_lt_of_prime_lem_3 B hB q hq
  rw [h, zero_sub, norm_neg, hB0] at hs
  exact lt_irrefl _ hs

theorem mvpoly_eval_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (Φ : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, ‖Φ.coeff m‖ ≤ 1) (h1 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1)
    (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    MvPolynomial.eval q (1 - MvPolynomial.pderiv 2 Φ) ≠ 0 := by
  have hint : ∀ m, ‖(MvPolynomial.pderiv 2 Φ).coeff m‖ ≤ 1 := by
    intro m
    rw [MvPolynomial.coeff_pderiv, norm_mul]
    have hn : ‖((m 2 : PadicAlgCl p) + 1)‖ ≤ 1 := by
      have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m 2 + 1)
      push_cast at h
      exact h
    calc _ ≤ 1 * 1 := mul_le_mul (hΦ _) hn (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
    rw [MvPolynomial.coeff_pderiv]
    simpa using h1
  have hs := mvpoly_norm_lt_of_prime_lem_3 _ hint q hq
  have hlt : ‖MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have e : MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval q (MvPolynomial.pderiv 2 Φ) - (MvPolynomial.pderiv 2 Φ).coeff 0) +
          (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hs h0)
  intro h
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← h, norm_one] at hlt
  exact lt_irrefl _ hlt

theorem alg_hom_le_of_valuation_prime_lem_22 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (t : PadicAlgCl p) : u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · exact (h1 t ht).le

theorem eq_of_valuation_alg_hom_lem_9 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (u : Valuation F Γ)
    (h1 : ∀ t : PadicAlgCl p, t ≠ 0 → u (algebraMap (PadicAlgCl p) F t) = 1)
    (f : F) (s : PadicAlgCl p) (hs : s ≠ 0)
    (h : u (f - algebraMap (PadicAlgCl p) F s) < 1) : u f = 1 := by
  have hlt : u (f - algebraMap (PadicAlgCl p) F s) < u (algebraMap (PadicAlgCl p) F s) := by
    rw [h1 s hs]
    exact h
  have e : f = (f - algebraMap (PadicAlgCl p) F s) + algebraMap (PadicAlgCl p) F s := by ring
  rw [e, u.map_add_eq_of_lt_right hlt, h1 s hs]

theorem le_of_valuation_lem_343 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : u x ≤ u y) : u (x / y) ≤ 1 := by
  have hy' : u y ≠ 0 := (Valuation.ne_zero_iff u).2 hy
  rw [u.map_div, div_eq_mul_inv]
  calc u x * (u y)⁻¹ ≤ u y * (u y)⁻¹ := mul_le_mul' h le_rfl
    _ = 1 := mul_inv_cancel₀ hy'

theorem aeval_le_of_derivation_mvpoly_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) (a : PadicAlgCl p) (ha : AuxStruct101 c a)
    (P : (PadicAlgCl p)[X]) : H.u a (aeval z (aux_sym_9405 l a P)) ≤ H.u a (aeval z P) := by
  obtain ⟨hI1, -, -, -, -, -, h_step_53048, -, h_step_7544, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  by_cases hP0 : P = 0
  · subst hP0
    simp [aux_sym_9405]
  obtain ⟨q, h_step_8840, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 a
  set k := P.rootMultiplicity a with hk
  have hqa : q.eval a ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  have h_step_39948 : H.u a (aeval z q) = 1 := eq_of_valuation_alg_hom_lem_9 _ hI1 _ _ hqa (h_step_7544 q)
  have hPz : H.u a (aeval z P) = H.u a (z - algebraMap (PadicAlgCl p) F a) ^ k := by
    conv_lhs => rw [h_step_8840]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, h_step_39948, mul_one]
  rw [hPz]
  unfold aux_sym_9405
  rw [map_sum]
  apply Valuation.map_sum_le
  intro n hn
  have aux_sym_11025 : k ≤ n := by
    rw [hk, Polynomial.rootMultiplicity_eq_natTrailingDegree]
    exact Polynomial.natTrailingDegree_le_of_mem_supp n hn
  have aux_sym_10234 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≤ 1 := h_step_53048.le
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  exact (mul_le_mul' (alg_hom_le_of_valuation_prime_lem_22 _ hI1 _) (pow_le_pow_right_of_le_one' aux_sym_10234 aux_sym_11025)).trans_eq
    (one_mul _)

theorem le_of_derivation_mvpoly_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) (a : PadicAlgCl p) (ha : AuxStruct101 c a)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) : H.u a (aux_decl_316 l H η Φ a A) ≤ 1 := by
  obtain ⟨hI1, -, aux_sym_6526, h_step_21489, -, h_step_22462, h_step_53048, h_step_6014, -, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  have aux_sym_398 : ∀ B, H.u a (ev z c η B) ≤ 1 := fun B => h_step_21489 _ _ (h_step_6014 B)
  have hcst := alg_hom_le_of_valuation_prime_lem_22 (H.u a) hI1
  have he1 : H.u a (aux_decl_150 l z c a) ≤ 1 := by
    by_cases hc : c = 0
    · simp [aux_decl_150, hc, E]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rcases ha.2 with h | h
        · exact hc h
        · rw [norm_zero] at h
          exact absurd h (not_lt.mpr (norm_nonneg c))
      have hzi : H.u a z⁻¹ ≤ 1 := h_step_21489 _ _ (aux_sym_6526 z a ha0 h_step_53048)
      unfold aux_decl_150
      simp only [div_eq_mul_inv]
      refine ((H.u a).map_sub _ _).trans (max_le ?_ (hcst _))
      rw [(H.u a).map_mul, (H.u a).map_mul]
      refine mul_le_one' (mul_le_one' (hcst _) hzi) (((H.u a).map_sub _ _).trans (max_le
        (hcst _) ?_))
      rw [(H.u a).map_mul]
      exact mul_le_one' (hcst _) hzi
  have hden : H.u a (1 - ev z c η (MvPolynomial.pderiv 2 Φ)) = 1 := by
    have aux_sym_8036 := mvpoly_eval_ne_zero_of_prime_lem Φ hE.int hE.one (aux_sym_283 H η a) h_step_22462
    have h1 := h_step_6014 (1 - MvPolynomial.pderiv 2 Φ)
    have h_step_2205 : ev z c η (1 - MvPolynomial.pderiv 2 Φ) = 1 - ev z c η (MvPolynomial.pderiv 2 Φ) :=
      by unfold ev; rw [map_sub, map_one]
    rw [h_step_2205] at h1
    exact eq_of_valuation_alg_hom_lem_9 _ hI1 _ _ aux_sym_8036 h1
  have aux_sym_5187 : H.u a (e2 l H η Φ a) ≤ 1 := by
    unfold e2
    rw [(H.u a).map_div, hden, div_one]
    refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_sub _ _).trans
      (max_le (aux_sym_398 _) (aux_sym_398 _))) ?_)
    rw [(H.u a).map_mul]
    exact mul_le_one' (aux_sym_398 _) he1
  unfold aux_decl_316
  refine ((H.u a).map_add _ _).trans (max_le (((H.u a).map_add _ _).trans
    (max_le (aux_sym_398 _) ?_)) ?_)
  · rw [(H.u a).map_mul]
    exact mul_le_one' (aux_sym_398 _) he1
  · rw [(H.u a).map_mul]
    exact mul_le_one' (aux_sym_398 _) aux_sym_5187

theorem le_of_derivation_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (hP : AuxNs3358 z c η) (a : PadicAlgCl p) (ha : AuxStruct101 c a) (g : F) :
    H.u a (aux_decl_102 l H η Φ a g) ≤ H.u a g := by
  obtain ⟨hI1, -, -, h_step_21489, -, h_step_22462, -, h_step_6014, -, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  by_cases hc : ∃ t : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F t
  · obtain ⟨t, rfl⟩ := hc
    rw [alg_hom_eq_of_derivation_mvpoly_lem]
    by_cases ht : t = 0
    · simp [ht]
    · rw [hI1 t ht]
      exact alg_hom_le_of_valuation_prime_lem_22 _ hI1 _
  have hg0 : g ≠ 0 := fun h => hc ⟨0, by rw [h, map_zero]⟩
  have h_step_52168 := aux_lem_18615 hP hg0
  unfold aux_decl_102
  rw [dif_neg hc]
  generalize aux_sym_357 z c η g = R at h_step_52168 ⊢
  obtain ⟨-, hP0, h_step_17208, hA, hB, hB0, heq, hinv⟩ := h_step_52168
  have hp : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hP0, h⟩
  have hq : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, h_step_17208, h⟩
  have h_step_53770 : H.u a (ev z c η R.B) = 1 :=
    eq_of_valuation_alg_hom_lem_9 _ hI1 _ _ (mvpoly_eval_ne_zero_of_prime_lem_2 R.B hB hB0 _ h_step_22462) (h_step_6014 R.B)
  have hB' : ev z c η R.B ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h_step_53770
    exact zero_ne_one h_step_53770
  have h_step_37854 : ev z c η R.A ≠ 0 := by
    intro h
    rw [h, zero_div] at heq
    exact div_ne_zero (mul_ne_zero hg0 hq) hp heq
  have h_step_1139 : H.u a (ev z c η R.A) = 1 := by
    obtain ⟨A', B', -, hB1, h_step_49132, aux_sym_7719⟩ := hinv
    have h_step_23736 : H.u a (ev z c η B') = 1 :=
      eq_of_valuation_alg_hom_lem_9 _ hI1 _ _ (mvpoly_eval_ne_zero_of_prime_lem_2 B' hB1 h_step_49132 _ h_step_22462) (h_step_6014 B')
    have hx : H.u a (aeval z R.P / (g * aeval z R.Q)) ≤ 1 := by
      rw [aux_sym_7719]
      change H.u a (ev z c η A' / ev z c η B') ≤ 1
      rw [(H.u a).map_div, h_step_23736, div_one]
      exact h_step_21489 _ _ (h_step_6014 A')
    have h_step_35643 : aeval z R.P / (g * aeval z R.Q) = (ev z c η R.A / ev z c η R.B)⁻¹ := by
      rw [← heq, inv_div]
    have hy : H.u a (ev z c η R.A / ev z c η R.B) ≤ 1 := by
      rw [(H.u a).map_div, h_step_53770, div_one]
      exact h_step_21489 _ _ (h_step_6014 _)
    have h_step_48803 : H.u a (ev z c η R.A / ev z c η R.B) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero h_step_37854 hB')
    rw [h_step_35643, (H.u a).map_inv] at hx
    have h1 : H.u a (ev z c η R.A / ev z c η R.B) = 1 := by
      refine le_antisymm hy ?_
      calc (1 : Γ) = H.u a (ev z c η R.A / ev z c η R.B) *
            (H.u a (ev z c η R.A / ev z c η R.B))⁻¹ := (mul_inv_cancel₀ h_step_48803).symm
        _ ≤ H.u a (ev z c η R.A / ev z c η R.B) * 1 := mul_le_mul' le_rfl hx
        _ = H.u a (ev z c η R.A / ev z c η R.B) := mul_one _
    rw [(H.u a).map_div, h_step_53770, div_one] at h1
    exact h1
  have hg : g = ev z c η R.A / ev z c η R.B * (aeval z R.P / aeval z R.Q) := by
    rw [← heq]
    field_simp
  have hW : H.u a (g * (aeval z (aux_sym_9405 l a R.P) / aeval z R.P - aeval z (aux_sym_9405 l a R.Q) / aeval z R.Q
      + aux_decl_316 l H η Φ a R.A / ev z c η R.A - aux_decl_316 l H η Φ a R.B / ev z c η R.B)) ≤ H.u a g := by
    rw [(H.u a).map_mul]
    refine (mul_le_mul' le_rfl ?_).trans_eq (mul_one _)
    refine ((H.u a).map_sub _ _).trans (max_le (((H.u a).map_add _ _).trans (max_le
      (((H.u a).map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · exact le_of_valuation_lem_343 _ hp (aeval_le_of_derivation_mvpoly_lem l hE H hF a ha R.P)
    · exact le_of_valuation_lem_343 _ hq (aeval_le_of_derivation_mvpoly_lem l hE H hF a ha R.Q)
    · exact le_of_valuation_lem_343 _ h_step_37854 ((le_of_derivation_mvpoly_lem_6 l hE H hF a ha R.A).trans_eq h_step_1139.symm)
    · exact le_of_valuation_lem_343 _ hB' ((le_of_derivation_mvpoly_lem_6 l hE H hF a ha R.B).trans_eq h_step_53770.symm)
  convert hW using 2
  rw [hg]
  field_simp
  ring

theorem norm_le_of_prime_lem_37 {p : ℕ} [Fact p.Prime] (x y : PadicAlgCl p) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_le_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (x1 aux_sym_9368 aux_sym_9616 aux_sym_647 : PadicAlgCl p) (C : ℝ)
    (h1 : ‖x1‖ ≤ C) (h2 : ‖aux_sym_9368‖ ≤ C) (h3 : ‖aux_sym_9616‖ ≤ C) (h4 : ‖aux_sym_647‖ ≤ C) :
    ‖x1 + aux_sym_9368 - aux_sym_9616 - aux_sym_647‖ ≤ C :=
  (norm_le_of_prime_lem_37 _ _).trans (max_le ((norm_le_of_prime_lem_37 _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) h4)

theorem norm_sum_lt_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → PadicAlgCl p) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem mvpoly_norm_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ ≤ 1) :
    ‖MvPolynomial.eval q A‖ ≤ 1 := by
  rw [MvPolynomial.eval_eq']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (hA m) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hq i)

theorem mvpoly_norm_lt_of_prime_lem_8 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (q : Fin 3 → PadicAlgCl p) (hq : ∀ i, ‖q i‖ < 1) :
    ‖MvPolynomial.eval q A - A.coeff 0‖ < 1 := by
  have e : MvPolynomial.eval q A - A.coeff 0 =
      MvPolynomial.eval q (A - MvPolynomial.C (A.coeff 0)) := by
    rw [map_sub, MvPolynomial.eval_C]
  rw [e, MvPolynomial.eval_eq']
  refine norm_sum_lt_of_prime_lem_2 _ _ fun m hm => ?_
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      if_pos rfl, sub_self] at hm
    exact hm rfl
  have hc : ‖(A - MvPolynomial.C (A.coeff 0)).coeff m‖ ≤ 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Ne.symm hm0), sub_zero]
    exact hA m
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm0 (Finsupp.ext h)
  rw [norm_mul, ← Finset.mul_prod_erase Finset.univ (fun j => q j ^ m j) (Finset.mem_univ i),
    norm_mul]
  have h1 : ‖q i ^ m i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hq i) hi
  have h2 : ‖∏ j ∈ Finset.univ.erase i, q j ^ m j‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hq j).le
  refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hc) ?_
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h1 h2

theorem mvpoly_norm_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (B : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) (q : Fin 3 → PadicAlgCl p)
    (hq : ∀ i, ‖q i‖ < 1) : ‖MvPolynomial.eval q B‖ = 1 := by
  have h := mvpoly_norm_lt_of_prime_lem_8 B hB q hq
  have e : MvPolynomial.eval q B = B.coeff 0 + (MvPolynomial.eval q B - B.coeff 0) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hB0]; exact h.ne'), hB0]
  exact max_eq_left h.le

theorem mvpoly_norm_le_of_prime_lem_13 {p : ℕ} [Fact p.Prime] (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (i : Fin 3) :
    ∀ m, ‖(MvPolynomial.pderiv i A).coeff m‖ ≤ 1 := by
  intro m
  rw [MvPolynomial.coeff_pderiv, norm_mul]
  have h := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (m i + 1)
  push_cast at h
  exact mul_le_one₀ (hA _) (norm_nonneg _) h

theorem eval_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (a : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : (aux_sym_9405 l a P).eval a = E l (P.eval a) := by
  have h0 : (P.comp (X + C a)).coeff 0 = P.eval a := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp
  unfold aux_sym_9405
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self]
  by_cases hs : 0 ∈ (P.comp (X + C a)).support
  · rw [Finset.sum_eq_single 0 (fun n _ hn => by rw [zero_pow hn, mul_zero])
      (fun h => absurd hs h), pow_zero, mul_one, h0]
  · rw [Finset.sum_eq_zero (fun n hn => by
      rw [zero_pow (fun h => hs (h ▸ hn)), mul_zero])]
    rw [Polynomial.notMem_support_iff.mp hs] at h0
    rw [← h0]
    simp [E]

theorem mvpoly_eval_eq_of_prime_lem_3 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (q : Fin 3 → PadicAlgCl p) (A : MvPolynomial (Fin 3) (PadicAlgCl p)) :
    MvPolynomial.eval q (aux_decl_934 l q A) = E l (MvPolynomial.eval q A) := by
  have hr : MvPolynomial.constantCoeff.comp (MvPolynomial.aeval
      (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) :
        MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p]
          MvPolynomial (Fin 3) (PadicAlgCl p)).toRingHom = MvPolynomial.eval q :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp)
  have h0 : (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).coeff 0 =
      MvPolynomial.eval q A := DFunLike.congr_fun hr A
  unfold aux_decl_934
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sub, MvPolynomial.eval_X,
    sub_self]
  by_cases hs : (0 : Fin 3 →₀ ℕ) ∈
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (q i)) A).support
  · rw [Finset.sum_eq_single 0 (fun m _ hm => ?_) (fun h => absurd hs h), h0]
    · simp
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hm (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  · rw [Finset.sum_eq_zero (fun m hm => ?_)]
    · rw [MvPolynomial.notMem_support_iff.mp hs] at h0
      rw [← h0]
      simp [E]
    · have hm0 : m ≠ 0 := fun h => hs (h ▸ hm)
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hm0 (Finsupp.ext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]

theorem alg_hom_lt_of_valuation_prime_lem_3 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 := by
  have e : f + g - algebraMap (PadicAlgCl p) F (s + r) =
      (f - algebraMap (PadicAlgCl p) F s) + (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hf hg)

theorem alg_hom_lt_of_valuation_prime_lem_6 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) {f g : F} {s r : PadicAlgCl p}
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f - g - algebraMap (PadicAlgCl p) F (s - r)) < 1 := by
  have e : f - g - algebraMap (PadicAlgCl p) F (s - r) =
      (f - algebraMap (PadicAlgCl p) F s) - (g - algebraMap (PadicAlgCl p) F r) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hf hg)

theorem alg_hom_lt_of_valuation_prime_lem_7 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ) (s : PadicAlgCl p) :
    w (algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F s) < 1 := by
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem alg_hom_lt_of_valuation_prime_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (w : Valuation F Γ)
    (hm : ∀ (f g : F) (s r : PadicAlgCl p), w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (g - algebraMap (PadicAlgCl p) F r) < 1 →
      w (f + g - algebraMap (PadicAlgCl p) F (s + r)) < 1 ∧
        w (f * g - algebraMap (PadicAlgCl p) F (s * r)) < 1)
    (hi : ∀ (f : F) (s : PadicAlgCl p), s ≠ 0 → w (f - algebraMap (PadicAlgCl p) F s) < 1 →
      w (f⁻¹ - algebraMap (PadicAlgCl p) F s⁻¹) < 1)
    {f g : F} {s r : PadicAlgCl p} (hr : r ≠ 0)
    (hf : w (f - algebraMap (PadicAlgCl p) F s) < 1)
    (hg : w (g - algebraMap (PadicAlgCl p) F r) < 1) :
    w (f / g - algebraMap (PadicAlgCl p) F (s / r)) < 1 := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (hm _ _ _ _ hf (hi _ _ hr hg)).2

theorem alg_hom_norm_le_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : normDef_18 p l) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (a : PadicAlgCl p) (ha : AuxStruct101 c a) :
    ∃ v : PadicAlgCl p, H.u a (aux_decl_150 l z c a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, aux_sym_4725, aux_sym_5959, -, -, -, aux_sym_8646, -, -, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  by_cases hc : c = 0
  · refine ⟨0, ?_, by simp⟩
    have e : aux_decl_150 l z c a = 0 := by simp [aux_decl_150, E, hc]
    rw [e, map_zero, sub_zero, map_zero]
    exact zero_lt_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rcases ha.2 with h | h
    · exact hc h
    · rw [norm_zero] at h
      exact absurd h (not_lt.mpr (norm_nonneg c))
  have hzi := aux_sym_5959 _ _ ha0 aux_sym_8646
  have hcz : H.u a (algebraMap (PadicAlgCl p) F c / z -
      algebraMap (PadicAlgCl p) F (c / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (aux_sym_4725 _ _ _ _ (alg_hom_lt_of_valuation_prime_lem_7 _ c) hzi).2
  have h_step_4522 : H.u a (algebraMap (PadicAlgCl p) F (E l a) / z -
      algebraMap (PadicAlgCl p) F (E l a / a)) < 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact (aux_sym_4725 _ _ _ _ (alg_hom_lt_of_valuation_prime_lem_7 _ _) hzi).2
  have aux_sym_7472 := alg_hom_lt_of_valuation_prime_lem_6 _ (alg_hom_lt_of_valuation_prime_lem_7 (H.u a) (l c)) h_step_4522
  have aux_sym_6589 := alg_hom_lt_of_valuation_prime_lem_6 _ (aux_sym_4725 _ _ _ _ hcz aux_sym_7472).2 (alg_hom_lt_of_valuation_prime_lem_7 (H.u a) (E l (c / a)))
  refine ⟨_, aux_sym_6589, ?_⟩
  have h_step_38690 : E l a / a = l a := by
    unfold E
    rw [mul_comm, mul_div_assoc, div_self ha0, mul_one]
  have hca : a * (c / a) = c := by field_simp
  have e : c / a * (l c - E l a / a) - E l (c / a) =
      c / a * (l (a * (c / a)) - l a - l (c / a)) := by
    rw [h_step_38690, hca]
    unfold E
    ring
  rw [e, norm_mul]
  have h1 : ‖c / a‖ ≤ 1 := by
    rw [norm_div]
    rcases ha.2 with h | h
    · exact absurd h hc
    · exact (div_le_one (norm_pos_iff.mpr ha0)).mpr h.le
  calc ‖c / a‖ * ‖l (a * (c / a)) - l a - l (c / a)‖ ≤ 1 * ‖(p : PadicAlgCl p)‖ :=
        mul_le_mul h1 (hl.1 a (c / a) ha0 (div_ne_zero hc ha0)) (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem alg_hom_norm_le_of_derivation_lem_5 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : normDef_18 p l) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (a : PadicAlgCl p) (ha : AuxStruct101 c a) :
    ∃ v : PadicAlgCl p, H.u a (e2 l H η Φ a - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, aux_sym_4725, aux_sym_5959, -, -, aux_sym_9517, -, aux_sym_8364, -, aux_sym_9909⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := alg_hom_norm_le_of_derivation_lem l hl hE H hF a ha
  have hT := aux_sym_8364 (aux_decl_934 l (aux_sym_283 H η a) Φ)
  rw [mvpoly_eval_eq_of_prime_lem_3] at hT
  have hX := aux_sym_8364 (aux_decl_934 l (aux_sym_283 H η a) (MvPolynomial.X 2))
  rw [mvpoly_eval_eq_of_prime_lem_3, MvPolynomial.eval_X] at hX
  have aux_sym_1538 := aux_sym_8364 (MvPolynomial.pderiv 1 Φ)
  have aux_sym_5488 := aux_sym_8364 (MvPolynomial.pderiv 2 Φ)
  have aux_sym_3753 : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have hden := alg_hom_lt_of_valuation_prime_lem_6 _ aux_sym_3753 aux_sym_5488
  have hnum := alg_hom_lt_of_valuation_prime_lem_3 _ (alg_hom_lt_of_valuation_prime_lem_6 _ hT hX) (aux_sym_4725 _ _ _ _ aux_sym_1538 h1).2
  have hn2 : ‖MvPolynomial.eval (aux_sym_283 H η a) (MvPolynomial.pderiv 2 Φ)‖ < 1 := by
    have h := mvpoly_norm_lt_of_prime_lem_8 _ (mvpoly_norm_le_of_prime_lem_13 Φ hE.int 2) (aux_sym_283 H η a) aux_sym_9517
    have h0 : ‖(MvPolynomial.pderiv 2 Φ).coeff 0‖ < 1 := by
      rw [MvPolynomial.coeff_pderiv]
      simpa using hE.one
    have e : MvPolynomial.eval (aux_sym_283 H η a) (MvPolynomial.pderiv 2 Φ) =
        (MvPolynomial.eval (aux_sym_283 H η a) (MvPolynomial.pderiv 2 Φ) -
          (MvPolynomial.pderiv 2 Φ).coeff 0) + (MvPolynomial.pderiv 2 Φ).coeff 0 := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h h0)
  have h_step_14859 : ‖1 - MvPolynomial.eval (aux_sym_283 H η a) (MvPolynomial.pderiv 2 Φ)‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, norm_neg,
      max_eq_left hn2.le]
    rw [norm_one, norm_neg]
    exact hn2.ne'
  have h_step_31994 : 1 - MvPolynomial.eval (aux_sym_283 H η a) (MvPolynomial.pderiv 2 Φ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_step_14859
    exact zero_ne_one h_step_14859
  unfold e2
  refine ⟨_, alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 h_step_31994 hnum hden, ?_⟩
  rw [aux_sym_9909, sub_self, zero_add, norm_div, h_step_14859, div_one, norm_mul]
  have hb := mvpoly_norm_le_of_prime_lem_10 _ (mvpoly_norm_le_of_prime_lem_13 Φ hE.int 1) (aux_sym_283 H η a)
    (fun i => (aux_sym_9517 i).le)
  calc _ ≤ 1 * ‖(p : PadicAlgCl p)‖ := mul_le_mul hb hv1 (norm_nonneg _) zero_le_one
    _ = ‖(p : PadicAlgCl p)‖ := one_mul _

theorem mvpoly_alg_hom_le_of_derivation_lem_4 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p)
    (hl : normDef_18 p l) (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η)
    (a : PadicAlgCl p) (ha : AuxStruct101 c a) (A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    ∃ v : PadicAlgCl p, H.u a (aux_decl_316 l H η Φ a A - algebraMap (PadicAlgCl p) F v) < 1 ∧
      ‖v - E l (MvPolynomial.eval (aux_sym_283 H η a) A)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨-, aux_sym_4725, -, -, -, aux_sym_9517, -, aux_sym_8364, -, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  obtain ⟨v1, h1, hv1⟩ := alg_hom_norm_le_of_derivation_lem l hl hE H hF a ha
  obtain ⟨v2, h2, aux_sym_3543⟩ := alg_hom_norm_le_of_derivation_lem_5 l hl hE H hF a ha
  have hT := aux_sym_8364 (aux_decl_934 l (aux_sym_283 H η a) A)
  rw [mvpoly_eval_eq_of_prime_lem_3] at hT
  have aux_sym_5336 := (aux_sym_4725 _ _ _ _ (aux_sym_8364 (MvPolynomial.pderiv 1 A)) h1).2
  have aux_sym_5555 := (aux_sym_4725 _ _ _ _ (aux_sym_8364 (MvPolynomial.pderiv 2 A)) h2).2
  unfold aux_decl_316
  refine ⟨_, alg_hom_lt_of_valuation_prime_lem_3 _ (alg_hom_lt_of_valuation_prime_lem_3 _ hT aux_sym_5336) aux_sym_5555, ?_⟩
  rw [add_assoc, add_sub_cancel_left]
  have aux_sym_8407 := mvpoly_norm_le_of_prime_lem_10 _ (mvpoly_norm_le_of_prime_lem_13 A hA 1) (aux_sym_283 H η a)
    (fun i => (aux_sym_9517 i).le)
  have aux_sym_6691 := mvpoly_norm_le_of_prime_lem_10 _ (mvpoly_norm_le_of_prime_lem_13 A hA 2) (aux_sym_283 H η a)
    (fun i => (aux_sym_9517 i).le)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_mul aux_sym_8407 hv1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul aux_sym_6691 aux_sym_3543 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem mvpoly_norm_ne_zero_of_derivation_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c)
    (hF : H.AuxNs1035 η) (a : PadicAlgCl p) (ha : AuxStruct101 c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) (R : aux_sym_96 p) (hR : R.aux_sym_8606 z c η g) :
    ‖MvPolynomial.eval (aux_sym_283 H η a) R.A‖ = 1 ∧ ‖MvPolynomial.eval (aux_sym_283 H η a) R.B‖ = 1 ∧
      R.Q.eval a ≠ 0 ∧ t = MvPolynomial.eval (aux_sym_283 H η a) R.A /
        MvPolynomial.eval (aux_sym_283 H η a) R.B * (R.P.eval a / R.Q.eval a) := by
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, -, aux_sym_8537, aux_sym_9517, -, aux_sym_8364, aux_sym_3762, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  have huniq : ∀ (f : F) (s r : PadicAlgCl p), H.u a (f - algebraMap (PadicAlgCl p) F s) < 1 →
      H.u a (f - algebraMap (PadicAlgCl p) F r) < 1 → s = r := by
    intro f s r hs hr
    apply aux_sym_8537
    have e : algebraMap (PadicAlgCl p) F s - algebraMap (PadicAlgCl p) F r =
        (f - algebraMap (PadicAlgCl p) F r) - (f - algebraMap (PadicAlgCl p) F s) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hr hs)
  have hβ : ‖MvPolynomial.eval (aux_sym_283 H η a) R.B‖ = 1 :=
    mvpoly_norm_eq_of_prime_lem _ hR.aux_sym_4027 hR.aux_sym_9577 _ aux_sym_9517
  have h_step_45916 : MvPolynomial.eval (aux_sym_283 H η a) R.B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have hx := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 h_step_45916 (aux_sym_8364 R.A) (aux_sym_8364 R.B)
  have hP0 : aeval z R.P ≠ 0 := fun h => hE.free ⟨R.P, hR.P0, h⟩
  have h_step_17208 : aeval z R.Q ≠ 0 := fun h => hE.free ⟨R.Q, hR.aux_sym_9284, h⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, aux_sym_7635 t ht] at hg
    exact lt_irrefl _ hg
  have heq : g * aeval z R.Q = ev z c η R.A / ev z c η R.B * aeval z R.P := by
    rw [← hR.eq, div_mul_cancel₀ _ hP0]
  have aux_sym_5336 := (aux_sym_4725 _ _ _ _ hg (aux_sym_3762 R.Q)).2
  have aux_sym_5555 := (aux_sym_4725 _ _ _ _ hx (aux_sym_3762 R.P)).2
  rw [heq] at aux_sym_5336
  have h_step_7688 := huniq _ _ _ aux_sym_5336 aux_sym_5555
  obtain ⟨A', B', hA', hB', h_step_35633, hy⟩ := hR.inv
  have hβ' : ‖MvPolynomial.eval (aux_sym_283 H η a) B'‖ = 1 := mvpoly_norm_eq_of_prime_lem _ hB' h_step_35633 _ aux_sym_9517
  have h_step_22237 : MvPolynomial.eval (aux_sym_283 H η a) B' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ'
    exact zero_ne_one hβ'
  have hy' := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 h_step_22237 (aux_sym_8364 A') (aux_sym_8364 B')
  have hy2 : ev z c η A' / ev z c η B' = aeval z R.P / (g * aeval z R.Q) := hy.symm
  have hxy : ev z c η R.A / ev z c η R.B * (ev z c η A' / ev z c η B') = 1 := by
    rw [hy2, ← hR.eq, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero hP0 (mul_ne_zero hg0 h_step_17208))]
    ring
  have aux_sym_3657 := (aux_sym_4725 _ _ _ _ hx hy').2
  rw [hxy] at aux_sym_3657
  have aux_sym_3753 : H.u a (1 - algebraMap (PadicAlgCl p) F 1) < 1 := by
    rw [map_one, sub_self, map_zero]
    exact zero_lt_one
  have h1 := huniq _ _ _ aux_sym_3657 aux_sym_3753
  have hα1 : ‖MvPolynomial.eval (aux_sym_283 H η a) R.A‖ ≤ 1 :=
    mvpoly_norm_le_of_prime_lem_10 _ hR.norm_coeff_fld _ (fun i => (aux_sym_9517 i).le)
  have h_step_24437 : ‖MvPolynomial.eval (aux_sym_283 H η a) A'‖ ≤ 1 :=
    mvpoly_norm_le_of_prime_lem_10 _ hA' _ (fun i => (aux_sym_9517 i).le)
  have hn := congrArg norm h1
  rw [norm_mul, norm_div, norm_div, hβ, hβ', div_one, div_one, norm_one] at hn
  have hα : ‖MvPolynomial.eval (aux_sym_283 H η a) R.A‖ = 1 := by
    refine le_antisymm hα1 ?_
    nlinarith [norm_nonneg (MvPolynomial.eval (aux_sym_283 H η a) R.A),
      norm_nonneg (MvPolynomial.eval (aux_sym_283 H η a) A')]
  have hα0 : MvPolynomial.eval (aux_sym_283 H η a) R.A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    exact zero_ne_one hα
  have hQa : R.Q.eval a ≠ 0 := by
    intro h
    rw [h, mul_zero] at h_step_7688
    have hPa : R.P.eval a = 0 :=
      (mul_eq_zero.mp h_step_7688.symm).resolve_left (div_ne_zero hα0 h_step_45916)
    obtain ⟨u, v, huv⟩ := hR.aux_sym_1175
    have := congrArg (Polynomial.eval a) huv
    simp [Polynomial.eval_add, Polynomial.eval_mul, hPa, h] at this
  refine ⟨hα, hβ, hQa, ?_⟩
  rw [← mul_div_assoc, eq_div_iff hQa, h_step_7688]

theorem norm_le_of_prime_lem_27 {p : ℕ} [Fact p.Prime] (l : PadicAlgCl p → PadicAlgCl p)
    (hl : normDef_18 p l) (α β aux_sym_6463 h_step_30217 dα h_step_27517 : PadicAlgCl p) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hQ : h_step_30217 ≠ 0) (h_step_48401 : ‖dα - E l α‖ ≤ ‖(p : PadicAlgCl p)‖)
    (h_step_44397 : ‖h_step_27517 - E l β‖ ≤ ‖(p : PadicAlgCl p)‖) :
    ‖α / β * (E l aux_sym_6463 * h_step_30217 - aux_sym_6463 * E l h_step_30217) / h_step_30217 ^ 2 + aux_sym_6463 / h_step_30217 * (dα * β - α * h_step_27517) / β ^ 2 -
      α / β * (aux_sym_6463 / h_step_30217) * l (α / β * (aux_sym_6463 / h_step_30217))‖ ≤
      ‖(p : PadicAlgCl p)‖ * ‖α / β * (aux_sym_6463 / h_step_30217)‖ := by
  obtain ⟨-, -, -, hm, hd, -, -⟩ := norm_ne_zero_of_prime_lem_6 l hl
  have h_step_45916 : β ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have aux_sym_5336 := hd aux_sym_6463 h_step_30217 hQ
  have aux_sym_5555 := hd α β h_step_45916
  have aux_sym_3657 := hm (α / β) (aux_sym_6463 / h_step_30217)
  have hsn : ‖α / β‖ = 1 := by rw [norm_div, hα, hβ, div_one]
  set s := α / β with hs
  set r := aux_sym_6463 / h_step_30217 with hr
  have e : s * (E l aux_sym_6463 * h_step_30217 - aux_sym_6463 * E l h_step_30217) / h_step_30217 ^ 2 + r * (dα * β - α * h_step_27517) / β ^ 2 -
      s * r * l (s * r) =
      s * ((E l aux_sym_6463 * h_step_30217 - aux_sym_6463 * E l h_step_30217) / h_step_30217 ^ 2 - E l r) +
        r * (((dα - E l α) * β - α * (h_step_27517 - E l β)) / β ^ 2) -
        r * (E l s - (E l α * β - α * E l β) / β ^ 2) -
        (E l (s * r) - s * E l r - r * E l s) := by
    simp only [E]
    ring
  have hsr : ‖s * r‖ = ‖r‖ := by rw [norm_mul, hsn, one_mul]
  rw [e, hsr]
  have hp := norm_nonneg ((p : ℕ) : PadicAlgCl p)
  refine norm_le_of_prime_lem_8 _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [norm_mul, hsn, one_mul, norm_sub_rev]
    exact aux_sym_5336
  · have hb2 : ∀ x : PadicAlgCl p, ‖x / β ^ 2‖ = ‖x‖ := fun x => by
      rw [norm_div, norm_pow, hβ, one_pow, div_one]
    rw [norm_mul, hb2, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_le_of_prime_lem_37 _ _).trans (max_le ?_ ?_))
      (norm_nonneg _)
    · rw [norm_mul, hβ, mul_one]
      exact h_step_48401
    · rw [norm_mul, hα, one_mul]
      exact h_step_44397
  · rw [norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (aux_sym_5555.trans ?_) (norm_nonneg _)
    rw [hsn, mul_one]
  · refine aux_sym_3657.trans (le_of_eq ?_)
    rw [hsn, one_mul]

theorem alg_hom_norm_le_of_derivation_lem_2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (l : PadicAlgCl p → PadicAlgCl p) (hl : normDef_18 p l)
    (hE : AuxNs454 z c η Φ) (H : AuxStruct28 D z c) (hF : H.AuxNs1035 η) (hP : AuxNs3358 z c η)
    (a : PadicAlgCl p) (ha : AuxStruct101 c a) (g : F) (t : PadicAlgCl p) (ht : t ≠ 0)
    (hg : H.u a (g - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ t' : PadicAlgCl p, H.u a (aux_decl_102 l H η Φ a g - algebraMap (PadicAlgCl p) F t') < 1 ∧
      ‖t' - t * l t‖ ≤ ‖(p : PadicAlgCl p)‖ * ‖t‖ := by
  obtain ⟨-, aux_sym_4725, aux_sym_5959, -, aux_sym_8537, -, -, aux_sym_8364, aux_sym_3762, -⟩ := mvpoly_alg_hom_ne_zero_of_derivation_lem hE H hF a ha
  by_cases hcst : ∃ s : PadicAlgCl p, g = algebraMap (PadicAlgCl p) F s
  · obtain ⟨s, rfl⟩ := hcst
    have hs : s = t := aux_sym_8537 _ _ hg
    refine ⟨t * l t, ?_, by rw [sub_self, norm_zero]; positivity⟩
    rw [alg_hom_eq_of_derivation_mvpoly_lem, hs, sub_self, map_zero]
    exact zero_lt_one
  have hg0 : g ≠ 0 := fun h => hcst ⟨0, by rw [h, map_zero]⟩
  have hR := aux_lem_18615 hP hg0
  obtain ⟨hα, hβ, hQa, aux_sym_8012⟩ := mvpoly_norm_ne_zero_of_derivation_lem hE H hF a ha g t ht hg _ hR
  obtain ⟨dα, h_step_48401, h_step_55039⟩ := mvpoly_alg_hom_le_of_derivation_lem_4 l hl hE H hF a ha _ hR.norm_coeff_fld
  obtain ⟨h_step_27517, h_step_44397, h_step_4313⟩ := mvpoly_alg_hom_le_of_derivation_lem_4 l hl hE H hF a ha _ hR.aux_sym_4027
  have h_step_45916 : MvPolynomial.eval (aux_sym_283 H η a) (aux_sym_357 z c η g).B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hβ
    exact zero_ne_one hβ
  have aux_sym_4330 := aux_sym_8364 (aux_sym_357 z c η g).A
  have aux_sym_8628 := aux_sym_8364 (aux_sym_357 z c η g).B
  have h_step_10668 := aux_sym_3762 (aux_sym_357 z c η g).P
  have aux_sym_6863 := aux_sym_3762 (aux_sym_357 z c η g).Q
  have h_step_48240 := aux_sym_3762 (aux_sym_9405 l a (aux_sym_357 z c η g).P)
  have h_step_53490 := aux_sym_3762 (aux_sym_9405 l a (aux_sym_357 z c η g).Q)
  rw [eval_eq_of_prime_lem_3] at h_step_48240 h_step_53490
  have x1 := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 h_step_45916 aux_sym_4330 aux_sym_8628
  have aux_sym_9368 := alg_hom_lt_of_valuation_prime_lem_6 _ (aux_sym_4725 _ _ _ _ h_step_48240 aux_sym_6863).2 (aux_sym_4725 _ _ _ _ h_step_10668 h_step_53490).2
  have xQ := (aux_sym_4725 _ _ _ _ aux_sym_6863 aux_sym_6863).2
  rw [← pow_two, ← pow_two] at xQ
  have aux_sym_647 := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 (pow_ne_zero 2 hQa) (aux_sym_4725 _ _ _ _ x1 aux_sym_9368).2 xQ
  have aux_sym_2778 := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 hQa h_step_10668 aux_sym_6863
  have y2 := alg_hom_lt_of_valuation_prime_lem_6 _ (aux_sym_4725 _ _ _ _ h_step_48401 aux_sym_8628).2 (aux_sym_4725 _ _ _ _ aux_sym_4330 h_step_44397).2
  have aux_sym_2552 := (aux_sym_4725 _ _ _ _ aux_sym_8628 aux_sym_8628).2
  rw [← pow_two, ← pow_two] at aux_sym_2552
  have aux_sym_9215 := alg_hom_lt_of_valuation_prime_lem_2 _ aux_sym_4725 aux_sym_5959 (pow_ne_zero 2 h_step_45916) (aux_sym_4725 _ _ _ _ aux_sym_2778 y2).2 aux_sym_2552
  unfold aux_decl_102
  rw [dif_neg hcst]
  refine ⟨_, alg_hom_lt_of_valuation_prime_lem_3 _ aux_sym_647 aux_sym_9215, ?_⟩
  subst aux_sym_8012
  exact norm_le_of_prime_lem_27 l hl _ _ _ _ _ _ hα hβ hQa h_step_55039 h_step_4313

end AuxNs1404

theorem AuxNs1404 : auxDef_11532 := by
  intro hS hW hX p _ F _ _ D l z c η Φ hl hE hDz
  obtain ⟨H, hF⟩ := hS p F D z c η Φ hE
  have hP : AuxNs3358 z c η := hW p F D z c η Φ hE H hF
  have hap : ∀ a ρ, aux_sym_7570 c a ρ → aux_sym_49 p (H.v a ρ) (AuxNs1404.aux_decl_102 l H η Φ a) := by
    intro a ρ ha
    obtain ⟨δ', aux_sym_5513, h0, hc⟩ := hX p F D l z c η Φ hl hE H hF a ρ ha
    have hd := AuxNs1404.le_of_derivation_mvpoly_lem_8 l hl hE H hF hP a ρ ha δ' aux_sym_5513 h0 hc
    refine AuxNs1404.aux_decl_245 (H.v a ρ) _ δ' aux_sym_5513 hd ?_
    have e : AuxNs1404.aux_decl_102 l H η Φ a (p : F) - (p : F) =
        (AuxNs1404.aux_decl_102 l H η Φ a (p : F) - δ' (p : F)) + (δ' (p : F) - (p : F)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (hd _) aux_sym_5513.prime)
  refine ⟨⟨H, AuxNs1404.aux_decl_102 l H η Φ, hap,
    fun a t => AuxNs1404.alg_hom_eq_of_derivation_mvpoly_lem l H η Φ a t,
    fun a b ρ ha hb hab => ?_,
    fun a b g hb hg => AuxNs1404.le_of_derivation_mvpoly_lem_9 l hE H hF hP a b g hb hg,
    fun a g ha => ⟨AuxNs1404.le_of_derivation_mvpoly_lem_2 l hE H hF hP a ha g,
      fun t ht hg => AuxNs1404.alg_hom_norm_le_of_derivation_lem_2 l hl hE H hF hP a ha g t ht hg⟩⟩, hF, hP⟩
  have h_step_44515 : H.v a ρ = H.v b ρ := H.aux_sym_1626 a ρ b ρ ha hb rfl hab
  have hb' := hap b ρ hb
  rw [← h_step_44515] at hb'
  exact AuxNs1404.le_of_derivation_mvpoly_lem_10 hE H hF hP hDz a ρ ha _ _ (hap a ρ ha) hb'
    (fun t => by rw [AuxNs1404.alg_hom_eq_of_derivation_mvpoly_lem, AuxNs1404.alg_hom_eq_of_derivation_mvpoly_lem])

end aux_sym_5167.AuxNs899
