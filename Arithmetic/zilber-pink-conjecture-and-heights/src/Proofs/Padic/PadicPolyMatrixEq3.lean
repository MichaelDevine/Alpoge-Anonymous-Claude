import Proofs.Polynomial.PolyMatrixSubmodule23

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)

theorem aux_eq_lem_6383 {R : Type} [Ring R] {e k d : R} (a : e * k = k * e) (b : e * d = d * e) (c : k * (1 - e) = 1 - e)
    (h : e * (d * k) = e * (k * d) ∨ d * k * e = k * d * e) : d * k = k * d := by
  have p : e * (d * k) = d * k * e := by rw [← mul_assoc, b, mul_assoc, a, mul_assoc]
  have q : e * (k * d) = k * d * e := by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
  rw [p, q, or_self] at h
  calc d * k = d * (k * (1 - e)) + d * k * e := by noncomm_ring
    _ = k * (1 - e) * d + k * (e * d) := by rw [c, h, b, mul_sub, sub_mul, b, mul_one, one_mul, mul_assoc]
    _ = k * d := by noncomm_ring
theorem aux_lem_1323 {u : ℂ} {c : ℕ} (u0 : u ≠ 0) (h : ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1) : Set.InjOn (fun i : ℤ => u ^ i) (Set.Icc (-c) c) := by
  have p : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ j ∈ Set.Icc (-c : ℤ) c, u ^ i = u ^ j → ¬ i < j := fun i a j b e n =>
    h (j - i).toNat (by omega) (by have := a.1; have := b.2; omega) (by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ u0, e, div_self (zpow_ne_zero _ u0)])
  exact fun i a j b e => le_antisymm (not_lt.1 (p j b i a e.symm)) (not_lt.1 (p i a j b e))
theorem aux_sym_10707 {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (h : a ∣ q) (q0 : 0 < q) : 0 < ‖(a : ℚ_[l])‖ ∧ ‖(a : ℚ_[l])‖⁻¹ ≤ ‖(q : ℚ_[l])‖⁻¹ := by
  obtain ⟨k, e⟩ := h
  have p : 0 < ‖(q : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 q0.ne')
  have : ‖(q : ℚ_[l])‖ ≤ ‖(a : ℚ_[l])‖ := by
    rw [← Int.cast_natCast, e, Int.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  exact ⟨p.trans_le this, inv_anti₀ p this⟩

variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) {a : Type}
def aux_sym_5344 (y : aux_sym_3583 D₁.n ℚ_[l]) : aux_sym_3583 D.n ℂ := b.J' *ᵥ (v.κ ∘ y)
def aux_sym_3505 (A : aux_sym_5046 D₁.n ℚ_[l]) (A₀ : aux_sym_5046 D.n ℂ) : Prop := b.J' * A.map v.κ = A₀ * b.J'
def aux_sym_8668 (y : aux_sym_3583 D₁.n ℚ_[l]) (y₀ : aux_sym_3583 D.n ℂ) (F₀ : AuxStruct297) : Prop :=
  ∀ σ : aux_sym_5908, b.J'.map σ *ᵥ (v.κ ∘ y) = 0 ∨ ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 F₀ σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ y) = ρ ∘ y₀
variable {b v} {A B e₁ e : aux_sym_5046 D₁.n ℚ_[l]} {A₀ B₀ e₀ : aux_sym_5046 D.n ℂ} {x y h : aux_sym_3583 D₁.n ℚ_[l]} {y₀ : aux_sym_3583 D.n ℂ} {F₀ : AuxStruct297}
theorem aux_sym_3505.mul (p : aux_sym_3505 b v A A₀) (r : aux_sym_3505 b v B B₀) : aux_sym_3505 b v (A * B) (A₀ * B₀) := by
  unfold aux_sym_3505 at *; rw [aux_decl_370, ← Matrix.mul_assoc, p, Matrix.mul_assoc, r, Matrix.mul_assoc]
theorem aux_sym_3505.aux_sym_317 (p : aux_sym_3505 b v A A₀) (y : aux_sym_3583 D₁.n ℚ_[l]) : aux_sym_5344 b v (A *ᵥ y) = A₀ *ᵥ aux_sym_5344 b v y := by
  unfold aux_sym_3505 aux_sym_5344 at *; rw [aux_sym_192, mulVec_mulVec, p, mulVec_mulVec]
theorem aux_sym_3505.aux_sym_3790 (p : aux_sym_3505 b v A A₀) (r : aux_sym_3505 b v A B₀) : A₀ * ε = B₀ * ε := by
  rw [← b.aux_sym_4775.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p, ← r]
theorem aux_lem_33014 : aux_sym_3505 b v 0 0 := by unfold aux_sym_3505; rw [aux_lem_419, Matrix.mul_zero, Matrix.zero_mul]
theorem aux_lem_20740 {g : aux_sym_5566 D₁.n} (h : b.aux_sym_10408 g A₀) : aux_sym_3505 b v (aux_sym_8265 l g).1 A₀ := by unfold aux_sym_3505; rw [aux_eq_lem_2129, h.2]
theorem aux_eq_zero_lem_1912 : aux_sym_5344 b v 0 = 0 := by unfold aux_sym_5344; rw [aux_decl_40, mulVec_zero]
theorem aux_eq_lem_5120 : aux_sym_5344 b v (x - y) = aux_sym_5344 b v x - aux_sym_5344 b v y := by unfold aux_sym_5344; rw [aux_decl_976, mulVec_sub]
theorem aux_sym_8668.aux_sym_326 (p : aux_sym_8668 b v y y₀ F₀) {r : ℝ} (aux_sym_6612 : 0 ≤ r) (h : AuxNs34 v.toVal r y₀) : AuxNs34 (aux_sym_10744 l) (l ^ q.factorization l * r) y :=
  aux_iff_lem_280.1 <| aux_lem_24564 b aux_sym_6612 fun σ => by
    rcases p σ with e | ⟨ρ, d, -, e⟩ <;> rw [e]
    exacts [fun i => (map_zero _).trans_le aux_sym_6612, (iff_of_complex_lem_92 d).2 h]
theorem aux_sym_8668.aux_sym_1289 (hε : ε ∈ aux_sym_5619 D.L ℂ) (p : aux_sym_8668 b v y y₀ F₀) {c : ℕ} (h : aux_sym_9732 D.L c y₀) : aux_sym_9732 D₁.L c y :=
  (aux_iff_lem_1896 v.κ).1 <| of_complex_lem_97 b hε fun σ => by
    rcases p σ with e | ⟨ρ, -, -, e⟩ <;> rw [e]
    exacts [aux_lem_9408 c, (aux_iff_lem_1896 ρ).2 h]
theorem complex_lem_343 (hε : ε ∈ aux_sym_5619 D.L ℂ) (y : aux_sym_3583 D₁.n ℚ_[l]) : aux_sym_3505 b v (ad D₁.L ℚ_[l] y) (ad D.L ℂ (aux_sym_5344 b v y)) := by
  unfold aux_sym_3505; rw [aux_decl_282]; exact hom b hε (.refl ℂ) _
theorem mem_of_complex_lem_86 (hε : ε ∈ aux_sym_5619 D.L ℂ) {i : ℤ} (m : y ∈ wt D₁.L h i) : aux_sym_5344 b v y ∈ wt D.L (aux_sym_5344 b v h) i :=
  mem_of_matrix_lem_18 (hom b hε (.refl ℂ) _) ((aux_lem_3856 v.κ).2 m)
theorem aux_sym_8668.aux_sym_35 (p : aux_sym_8668 b v y y₀ F₀) (aux_sym_3129 : y₀ ≠ 0) (f : ∀ i j, y₀ i * y₀ j ∈ F₀) {δ : aux_sym_5566 D₁.n} (u : b.aux_sym_10408 δ A₀) {P : ℂ[X]}
    (e : aeval A₀ P = ad D.L ℂ y₀) {k : aux_sym_9710 D₁.n l} (g : k ∈ G D₁.L ℚ_[l]) (c : (aux_sym_8265 l δ).1 * k.1 = k.1 * (aux_sym_8265 l δ).1) : k.1 *ᵥ y = y := by
  have H (K) (g : K ∈ G D₁.L ℂ) (c : K.1 * aux_sym_9701 δ.1 = aux_sym_9701 δ.1 * K.1) : K.1 *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := by
    refine aux_sym_6671.L.aux_injective_lem_139 D₁.mem (K.isUnit.mul_right_cancel ?_)
    rw [← (aux_iff_lem_718.1 g).1, b.aux_sym_4775.2.2.2.2.2.2, ← e, Matrix.mul_assoc b.J, ← aux_sym_8248 u.2 P, ← Matrix.mul_assoc b.J, ← mul_assoc,
      ← (aux_iff_lem_718.1 g).2 _ b.aux_sym_4775.2.2.2.2.1, mul_assoc, aux_sym_8248 c P, mul_assoc]
  have c' : k.1.map v.κ * aux_sym_9701 δ.1 = aux_sym_9701 δ.1 * k.1.map v.κ := by rw [← aux_eq_lem_2129 (v := v), ← aux_decl_370, ← aux_decl_370, c]
  refine aux_sym_3596 v.κ ?_
  rw [aux_sym_192, aux_sym_1898 b (v.κ ∘ y), mulVec_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases p σ with e | ⟨ρ, -, r, e⟩ <;> rw [e]
  · rw [mulVec_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 aux_sym_3129
  have s : ρ ∘ y₀ = (σ (y₀ j) / ρ (y₀ j)) • σ ∘ y₀ := funext fun i => by
    rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, div_mul_eq_mul_div, ← map_mul, r _ (f j i), map_mul,
      mul_div_cancel_left₀ _ ((_root_.map_ne_zero ρ).2 hj)]
  have : (k.1.map v.κ).map σ.symm *ᵥ b.J *ᵥ y₀ = b.J *ᵥ y₀ := H _ (aux_sym_5801 (σ.symm : ℂ →+* ℂ) (aux_sym_5801 v.κ g))
    (show (k.1.map v.κ).map σ.symm * _ = _ * (k.1.map v.κ).map σ.symm by rw [← eq_of_matrix_lem_109 σ.symm, ← aux_decl_370, ← aux_decl_370, c'])
  rw [s, mulVec_smul, mulVec_smul, ← aux_sym_192, ← aux_lem_16800 σ (k.1.map v.κ), ← aux_sym_192, this]

variable (t : aux_sym_9729 b v e₁)
include t
theorem aux_sym_9729.aux_eq_lem_5158 (p : e₁ *ᵥ x = x) (r : e₁ *ᵥ y = y) (h : aux_sym_5344 b v x = aux_sym_5344 b v y) : x = y := by rw [← p, ← r]; exact t.aux_eq_lem_5137 h
theorem aux_sym_9729.aux_eq_lem_6057 (p : e₁ * A = A) (r : e₁ * B = B) (h : aux_sym_3505 b v A A₀) (h' : aux_sym_3505 b v B B₀) (e : A₀ = B₀) : A = B := by
  rw [← p, ← r]; exact t.eq_of_matrix_lem_587 (h.trans (e ▸ h'.symm))
theorem aux_sym_9729.aux_sym_4629 (p : e₁ *ᵥ y = y) (le : F₀ ≤ F) : aux_sym_8668 b v y (aux_sym_5344 b v y) F₀ := fun σ =>
  (t.cases p σ).imp_right fun ⟨ρ, a, c, d⟩ => ⟨ρ, a, fun z m => c z (le m), d⟩
theorem aux_sym_9729.aux_decl_389 (p : e₁ * A = A) {r : ℝ} (aux_sym_6612 : 0 ≤ r) (h : aux_sym_8736 v.toVal r (b.J' * A.map v.κ)) : aux_sym_8736 (aux_sym_10744 l) (l ^ q.factorization l * r) A :=
  fun i j => (t.aux_sym_4629 (y := fun i => A i j) (funext fun i => congrFun (congrFun p i) j) le_rfl).aux_sym_326 aux_sym_6612 (fun i => h i j) i
variable (hε : ε ∈ aux_sym_5619 D.L ℂ)
include hε
theorem aux_sym_9729.aux_sym_4892 {i : ℤ} (p : e₁ *ᵥ y = y) (m : aux_sym_5344 b v y ∈ wt D.L (aux_sym_5344 b v h) i) : y ∈ wt D₁.L h i :=
  aux_iff_lem_1775.2 <| t.aux_eq_lem_5158 (by rw [mulVec_mulVec, t.aux_decl_458 hε, ← mulVec_mulVec, p]) (by rw [mulVec_smul, p]) <| by
    rw [(complex_lem_343 hε h).aux_sym_317, aux_iff_lem_1775.1 m]; unfold aux_sym_5344; rw [aux_eq_lem_15398, mulVec_smul, map_intCast]
theorem aux_sym_9729.aux_sym_35 {g : aux_sym_9710 D₁.n l} (m : g ∈ G D₁.L ℚ_[l]) (r : aux_sym_3505 b v g.1 A₀) (p : e₁ *ᵥ y = y) (h : A₀ *ᵥ aux_sym_5344 b v y = aux_sym_5344 b v y) :
    g.1 *ᵥ y = y := t.aux_eq_lem_5158 (by rw [mulVec_mulVec, (aux_iff_lem_718.1 m).2 _ (t.aux_decl_458 hε), ← mulVec_mulVec, p]) p ((r.aux_sym_317 y).trans h)
theorem aux_sym_9729.eq_of_poly_complex_lem {δ : aux_sym_5566 D₁.n} (u : b.aux_sym_10408 δ A₀) {P : ℂ[X]} (e : aeval (ad D.L ℂ (aux_sym_5344 b v h)) P = A₀) {k : aux_sym_9710 D₁.n l}
    (g : k ∈ G D₁.L ℚ_[l]) (o : k.1 * (1 - e₁) = 1 - e₁) (f : k.1 *ᵥ h = h) : (aux_sym_8265 l δ).1 * k.1 = k.1 * (aux_sym_8265 l δ).1 := by
  refine aux_eq_lem_6383 ((aux_iff_lem_718.1 g).2 _ (t.aux_decl_458 hε)) ((aux_iff_lem_718.1 (aux_sym_5801 _ u.1)).2 _ (t.aux_decl_458 hε)) o (.inl (t.eq_of_matrix_lem_587 ?_))
  have p : b.J' * aux_sym_9701 δ.1 = b.J' * aeval (ad D₁.L ℂ (v.κ ∘ h)) P := by
    rw [u.2, ← e]; exact (aux_sym_8248 (hom b hε (.refl ℂ) _) P).symm
  have r : k.1.map v.κ * ad D₁.L ℂ (v.κ ∘ h) = ad D₁.L ℂ (v.κ ∘ h) * k.1.map v.κ := by rw [← aux_decl_282, ← aux_decl_370, ← aux_decl_370, (aux_iff_lem_718.1 g).1, f]
  obtain ⟨K, s⟩ : ∃ K : aux_sym_5046 D.n ℂ, b.J' * k.1.map v.κ = K * b.J' := ⟨_, aux_sym_158 b (.refl ℂ) ((aux_iff_lem_718.1 (aux_sym_5801 v.κ g)).2 _ b.aux_sym_4775.2.2.2.2.1)⟩
  rw [aux_decl_370, aux_decl_370, aux_eq_lem_2129, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p, s, Matrix.mul_assoc, Matrix.mul_assoc, p, ← aux_sym_8248 r P,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s]
theorem aux_sym_9729.aux_decl_309 {c c' : ℕ} {E E' : aux_sym_3583 D₁.n ℚ_[l]} {P : Prop} (T : aux_sym_6522 D.L c e₀ (aux_sym_5344 b v h) (aux_sym_5344 b v x) (aux_sym_5344 b v E) (aux_sym_5344 b v E') P) (le : c ≤ c')
    (r : aux_sym_3505 b v e e₀) (aux_sym_2758 : ε * e₀ = e₀) (he : e₁ * e = e) (hh : e₁ *ᵥ h = h) (hx : e₁ *ᵥ x = x) (hE : e₁ *ᵥ E = E)
    (hF : e₁ *ᵥ E' = E') : aux_sym_6522 D₁.L c' e h x E E' P := by
  have s1 {y} (h : e *ᵥ y = y) : e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, he]
  have aux_sym_9054 {y} (h : e *ᵥ y = y) : e₀ *ᵥ aux_sym_5344 b v y = aux_sym_5344 b v y := by rw [← r.aux_sym_317, h]
  have up {y} (h : e₁ *ᵥ y = y) (p : e₀ *ᵥ aux_sym_5344 b v y = aux_sym_5344 b v y) : e *ᵥ y = y :=
    t.aux_eq_lem_5158 (by rw [mulVec_mulVec, he]) h ((r.aux_sym_317 y).trans p)
  have nz {y} (h : e *ᵥ y = y) (p : aux_sym_5344 b v y = 0) : y = 0 := t.aux_eq_lem_5158 (s1 h) (mulVec_zero _) (p.trans aux_eq_zero_lem_1912.symm)
  have s2 (a) : e₁ * (ad D₁.L ℚ_[l] a * e) = ad D₁.L ℚ_[l] a * e := by rw [← mul_assoc, t.aux_decl_458 hε, mul_assoc, he]
  have aux_sym_7098 (a) : e₁ * (e * a) = e * a := by rw [← mul_assoc, he]
  have e' : e₀ * ε = e₀ := ((isUnit_iff_isUnit_det _).2 (aux_sym_6671.L.det_ne_zero_lem_7 D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← T.aux_sym_3817.2.1, mul_assoc, ← aux_eq_lem_10577 hε, ← mul_assoc, ← transpose_mul, aux_sym_2758])
  refine ⟨⟨t.aux_eq_lem_6057 (aux_sym_7098 _) he (r.mul r) r T.aux_sym_3817.1, aux_sym_5879 v.κ ?_, fun a p => ⟨t.aux_eq_lem_6057 (s2 a) (aux_sym_7098 _) ((complex_lem_343 hε a).mul r) (r.mul (complex_lem_343 hε a))
      (T.aux_sym_3817.2.2 _ (aux_sym_9054 p)).1, fun z => nz p ((T.aux_sym_3817.2.2 _ (aux_sym_9054 p)).2 ?_)⟩⟩, ⟨up hh T.mem.1, up hE T.mem.2.1, up hF T.mem.2.2.1,
      t.aux_eq_lem_6057 (s2 _) (mul_zero _) ((complex_lem_343 hε _).mul r) aux_lem_33014 (by rw [aux_eq_lem_5120, r.aux_sym_317, T.mem.2.2.2.1]),
      fun z => T.mem.2.2.2.2.1 (z ▸ aux_eq_zero_lem_1912), fun z => T.mem.2.2.2.2.2 (z ▸ aux_eq_zero_lem_1912)⟩,
    ⟨(t.aux_sym_4629 hh le_rfl).aux_sym_1289 hε (aux_lem_25887 T.aux_sym_1289.1 le), (t.aux_sym_4629 hx le_rfl).aux_sym_1289 hε T.aux_sym_1289.2.1, t.aux_sym_4892 hε hx T.aux_sym_1289.2.2.1, t.aux_sym_4892 hε hE T.aux_sym_1289.2.2.2.1,
      t.aux_sym_4892 hε hF T.aux_sym_1289.2.2.2.2⟩, fun y i k p m m' n => T.aux_sym_7837 _ i k (aux_sym_9054 p) (mem_of_complex_lem_86 hε m) (mem_of_complex_lem_86 hε m') (mt (nz p) n),
    fun n => t.aux_sym_4892 hε hE (T.one n), fun n => ?_⟩
  · rw [aux_decl_370, aux_decl_370, aux_eq_lem_5615, transpose_map]
    refine complex_eq_lem_604 b hε fun σ => ?_
    by_cases n : aux_sym_7508 v F σ
    · obtain ⟨ρ, d, g⟩ := n
      exact ⟨e₀.map ρ, by rw [aux_sym_3510 b d g, r, aux_decl_370, eq_of_matrix_complex_lem_172 b.rat.2.1 g], by rw [← aux_eq_lem_5615 ρ, ← transpose_map, ← aux_decl_370, ← aux_decl_370, T.aux_sym_3817.2.1]⟩
    · exact ⟨0, by rw [t.iff_of_matrix_lem_34.1 he σ n, Matrix.zero_mul], by simp⟩
  · have := ((complex_lem_343 hε a).mul r).aux_sym_3790 (z ▸ aux_lem_33014)
    rwa [mul_assoc, e', zero_mul] at this
  · obtain ⟨a1, a2, a3, aux_sym_6438, m, aux_sym_6135⟩ := T.two n
    exact ⟨up hx a1, t.aux_sym_4892 hε hE a2, t.aux_sym_4892 hε hF a3, t.aux_eq_lem_5158 (by rw [mulVec_mulVec, t.aux_decl_458 hε, ← mulVec_mulVec, hF]) hx
      (((complex_lem_343 hε E).aux_sym_317 E').trans aux_sym_6438), m, fun y i p w n => aux_sym_6135 _ i (aux_sym_9054 p) (mem_of_complex_lem_86 hε w) (mt (nz p) n)⟩
end aux_sym_6671.aux_sym_6929.aux_sym_4990
