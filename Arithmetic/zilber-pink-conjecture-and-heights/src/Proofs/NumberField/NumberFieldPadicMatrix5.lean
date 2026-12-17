import Proofs.NumberField.NumberFieldMatrixSubmoduleLe4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq38
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_5898
open Matrix NumberField aux_sym_8460
open L (aux_sym_10576 aux_sym_2332 aux_eq_lem_10312 aux_sym_8511 aux_sym_6328 aux_sym_5935 sum_eq_of_finset_lem_161 aux_eq_zero_lem_1359 aux_eq_lem_3627 aux_eq_lem_351)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701 aux_sym_8639)
open W (aux_sym_816)

section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m} {T : Submodule ℂ (aux_sym_3583 n ℂ)} (R : AuxNs2394 L T) {e ε π : aux_sym_5046 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : aux_sym_3377 L L₁ J J' ε) {Y : aux_sym_3583 m ℂ} {u : aux_sym_3583 n ℂ}
def aux_sym_6817 (L : MatrixSumStruct n) (π : aux_sym_5046 n ℂ) (u : aux_sym_3583 n ℂ) : ℂ := u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ π *ᵥ u
theorem eq_of_ring_hom_complex_lem_79 (σ : ℂ ≃+* ℂ) : σ (aux_sym_6817 L π u) = aux_sym_6817 L (π.map σ) (σ ∘ u) := by simp [aux_sym_6817, dotProduct, mulVec, aux_sym_9261, map_sum]
theorem aux_sym_8905 (k : Fin R.m) (a b : aux_sym_3583 n ℂ) : (R.π (R.aux_sym_6568 k) *ᵥ a) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ b = a ⬝ᵥ aux_sym_9261 L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← aux_eq_lem_404, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem le_of_complex_lem_7 (aux_sym_1194 : auxDef_3310) (v : Val ℂ) {b r : ℝ} (aux_sym_3389 : 0 ≤ b) (aux_sym_6612 : 0 ≤ r) (h : aux_sym_8736 v b π) (q : AuxNs34 v r u) :
    v.ν (aux_sym_6817 L π u) ≤ r * (1 * (b * r)) := aux_le_lem_93 Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (aux_sym_8736.aux_sym_317 (A := aux_sym_9261 L ℂ) (fun _ _ => (aux_sym_1194 2).2.1 v _ (isIntegral_intCast _)) (h.aux_sym_317 q aux_sym_3389 aux_sym_6612) one_pos.le (by positivity) i) (v.ν.nonneg _) aux_sym_6612)
theorem aux_sym_9628 (d : (aux_sym_9261 L ℂ).det ≠ 0) {x : aux_sym_3583 n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : aux_sym_6817 L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => aux_eq_lem_4159 fun y => by
    obtain ⟨c, q⟩ := aux_eq_lem_3924 R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, aux_eq_lem_10312, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← aux_eq_lem_404, mul_assoc, ← neg_neg (aux_sym_9261 L ℂ * _), ← aux_eq_lem_351, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [aux_sym_6817, ← aux_sym_8905, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), aux_sym_5935, add_mul, mul_add, b, aux_eq_lem_2685 R k t, aux_eq_lem_708 R k t,
    a k fun w => o (by rw [aux_sym_6817, w, mulVec_zero, dotProduct_zero])]
include p
theorem complex_eq_lem_685 : aux_sym_6817 L π (J' *ᵥ Y) = Y ⬝ᵥ aux_sym_9261 L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [aux_eq_lem_3627, aux_sym_7353 p, aux_eq_lem_3627, aux_sym_6817]
theorem aux_sym_9285 {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem eq_of_complex_lem_617 {x : aux_sym_3583 m ℂ} {t : GL (Fin m) ℂ} (h : aux_sym_10576 L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : aux_sym_6817 L π (J' *ᵥ t.1 *ᵥ Y) = aux_sym_6817 L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (aux_eq_lem_4159 fun y => by
    simp only [← mulVec_mulVec]; rw [aux_sym_6436 p, aux_sym_10170 p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [complex_eq_lem_685 p, complex_eq_lem_685 p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.aux_sym_9261 t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : aux_sym_3583 n ℂ} {c : ℂ} (aux_sym_6643 : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [aux_eq_lem_10312, ← aux_eq_lem_8698 p, z, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right aux_sym_6643
  · exact aux_sym_209 h z (by rw [aux_sym_10170 p, q, mulVec_smul])
theorem aux_lem_4078 (z : aux_sym_10607 R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [aux_eq_lem_10312, mulVec_neg, mulVec_neg, aux_eq_lem_8698 p, aux_decl_77 R t, aux_sym_105, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [aux_sym_6328, sum_eq_of_finset_lem_161, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := aux_eq_lem_3924 R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, aux_eq_zero_lem_1359, zero_mul]
    · rw [← w, aux_sym_8511, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ aux_eq_lem_4159 fun y => (mulVec_mulVec _ _ _).symm.trans ((aux_sym_41 R z (LinearMap.ker (mulVecLin _)) (R.aux_sym_7358 _ t).1
    (fun k w => (((R.aux_sym_7358 _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.aux_sym_3763 k).1 (this.symm.trans ((R.aux_sym_7358 _ t).2 k).1), zero_smul]
theorem aux_decl_198 {x r : aux_sym_3583 m ℝ} (hx : x ∈ aux_sym_8060 L₁) (t : J' *ᵥ aux_sym_135 x ∈ T) (a : J.map aux_sym_4629 = J) (a' : J'.map aux_sym_4629 = J') (k : Fin R.m)
    (c : (R.π k).map aux_sym_4629 = R.π (R.aux_sym_6568 k)) : ‖aux_sym_6817 L (R.π k) (J' *ᵥ aux_sym_135 r)‖ ≤ r ⬝ᵥ (-(aux_sym_9261 L₁ ℝ * aux_sym_2332 L₁ x)) *ᵥ r ∧
      (aux_sym_6817 L (R.π k) (J' *ᵥ aux_sym_135 r) = 0 → R.π k *ᵥ J' *ᵥ aux_sym_135 r = 0) := by
  have s : star (aux_sym_135 r) = aux_sym_135 r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ aux_sym_135 r = R.π k *ᵥ J' *ᵥ aux_sym_135 r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, aux_eq_lem_6404 R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(aux_sym_9261 L₁ ℝ * aux_sym_2332 L₁ x)).map Complex.ofReal = -(aux_sym_9261 L₁ ℂ * aux_sym_2332 L₁ (aux_sym_135 x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [aux_sym_2332, aux_sym_2332, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, aux_sym_6671.L.complex_eq_lem_278, aux_sym_6671.L.complex_eq_lem_106]; rfl
  rw [complex_eq_lem_685 p]
  have b := aux_sym_10170 p (aux_sym_135 x) (R.π k *ᵥ J' *ᵥ aux_sym_135 r)
  have o : star (aux_sym_135 r - J *ᵥ R.π k *ᵥ J' *ᵥ aux_sym_135 r) ⬝ᵥ aux_sym_9261 L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ aux_sym_135 r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from eq_of_matrix_lem_783 aux_sym_4629 _ _, eq_of_matrix_lem_783, eq_of_matrix_lem_783, show aux_sym_4629 ∘ aux_sym_135 r = _ from s, s, a, a', c, sub_dotProduct,
      aux_sym_7353 p, aux_sym_8905, i, ← complex_eq_lem_685 p, aux_sym_6817, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), aux_eq_lem_2685 R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ aux_sym_135 r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, aux_sym_9261 L₁ ℂ *ᵥ w = μ • (-(aux_sym_9261 L₁ ℂ * aux_sym_2332 L₁ (aux_sym_135 x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | aux_sym_6643 := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, aux_sym_2332 L₁ (aux_sym_135 x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ aux_sym_135 x) * R.α k (J' *ᵥ aux_sym_135 x), by
      rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ aux_sym_6643 (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, aux_sym_6671.L.aux_eq_lem_5418 (aux_sym_6671.L.complex_eq_lem_155 hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := aux_sym_8293 (r := r ⬝ᵥ (-(aux_sym_9261 L₁ ℝ * aux_sym_2332 L₁ x)) *ᵥ r) (aux_sym_6671.L.aux_sym_5219 hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← aux_sym_6671.L.eq_of_matrix_lem_759]; simp only [dotProduct, aux_sym_135, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem aux_lem_18279 {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) {w : aux_sym_3583 D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [of_matrix_lem_197, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : AuxStruct54} {i : AuxStruct101 D D'} {c q c₁ C C' q₁ : ℕ} {s : AuxNs2662 i c q} {τ : aux_sym_5232 s} (κ : AuxNs6178 τ c₁ C C' q₁)
theorem aux_sym_2926 (aux_sym_1194 : auxDef_3310) (v : Val ℂ) {r : ℝ} (aux_sym_6612 : 0 ≤ r) {U : aux_sym_3583 κ.D₁.n ℂ} (h : AuxNs34 v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (aux_sym_6817 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have aux_sym_3389 := inv_nonneg.2 (v.ν.nonneg q₁)
  (le_of_complex_lem_7 aux_sym_1194 v aux_sym_3389 (mul_nonneg aux_sym_3389 aux_sym_6612) (of_matrix_complex_lem_83 (.refl ℂ) aux_sym_1194 v (s.aux_sym_638.2.1.pr j).2.1 κ.num.1 κ.b.aux_sym_10091.2.1)
    ((of_matrix_complex_lem_83 σ aux_sym_1194 v κ.b.rat.2.2.2.1 dvd_rfl κ.b.aux_sym_10091.2.1).aux_sym_317 h aux_sym_3389 aux_sym_6612)).trans_eq (by ring)
theorem le_of_ring_hom_complex_lem_4 (aux_sym_1194 : auxDef_3310) {l : aux_sym_7730} (m : l ∈ τ.𝓛) {y : aux_sym_3583 κ.D₁.n ℚ_[l]} {r : ℝ} (aux_sym_6612 : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → AuxNs34 (aux_sym_10744 l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (aux_sym_6817 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have aux_sym_3262 := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have aux_sym_4870 : ∀ σ ρ, aux_sym_9214 i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := aux_sym_2926 κ aux_sym_1194 v.toVal aux_sym_6612 (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (aux_eq_lem_4159 fun w => aux_sym_4990.aux_sym_3596 v.κ (by
    rw [zero_mulVec, aux_sym_4990.aux_decl_40]
    refine aux_lem_18279 κ.b fun σ => ?_
    by_cases aux_sym_7769 : ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ
    · obtain ⟨ρ, aux_sym_7769, a⟩ := aux_sym_7769
      rw [aux_sym_4870 σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => aux_sym_7769 _, ← eq_of_matrix_lem_783, eq_of_matrix_lem_783 v.κ, of_matrix_lem_197, aux_eq_lem_10227, mulVec_mulVec,
        ← Matrix.mul_assoc, p.aux_eq_lem_15149, Matrix.mul_assoc, aux_sym_3262.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, aux_sym_4990.aux_decl_40]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, eq_of_matrix_lem_783, mulVec_mulVec, (aux_sym_3262.off σ aux_sym_7769).1,
        zero_mulVec])) k)
  obtain ⟨t, aux_sym_987, t1, t2⟩ := aux_sym_4990.tor ((aux_sym_4990.aux_iff_lem_1896 v.κ).2 d.ty.1.aux_sym_1289.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := aux_sym_4990.aux_lem_27012 d.ty.1.aux_sym_1289.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, aux_sym_4990.aux_decl_40, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, aux_sym_4990.aux_eq_lem_189, aux_sym_4990.aux_eq_lem_189, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((aux_sym_4990.aux_lem_3856 v.κ).2 a), d.tt.2.2 k y a, aux_sym_4990.aux_eq_lem_15398, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases aux_sym_7769 : ∃ ρ, v.AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ
  · obtain ⟨ρ, aux_sym_7769, a⟩ := aux_sym_7769
    obtain ⟨k, hk⟩ := (s.aux_sym_638.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [aux_sym_4870 σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => aux_sym_7769 _, ← eq_of_matrix_lem_783,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← eq_of_ring_hom_complex_lem_79, v.iso ρ aux_sym_7769]
    by_cases o : aux_sym_6817 D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, eq_of_complex_lem_617 p (aux_sym_4990.aux_iff_lem_718.1 aux_sym_987).1 t2 (aux_sym_9628 s.R' (L.det_ne_zero_lem_7 D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [aux_sym_3262.on.2.2.2]
    obtain w | w := τ.aux_sym_5862.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.aux_sym_5284.2.1) s.aux_sym_5284.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, eq_of_complex_lem_617 (p.map σ) (aux_sym_4990.aux_iff_lem_718.1 aux_sym_987).1 t2 (by
      rw [← d.cut.2.2.2.1, eq_of_matrix_lem_783, mulVec_mulVec, (aux_sym_3262.off σ aux_sym_7769).1, zero_mulVec, aux_eq_zero_lem_1359, zero_mul, mul_zero])]
    exact U σ j

theorem aux_sym_43 (aux_sym_9828 : auxDef_11408) (aux_sym_2638 : numberFieldFinrankRingHomDef_21) (aux_sym_1194 : auxDef_3310) (aux_sym_8633 : aux_sym_4436) : aux_sym_3096 := by
  intro c c₁
  refine (aux_sym_9828 c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e aux_sym_1545 pa aux_sym_10448
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := aux_decl_204 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have q0 := κ.b.aux_sym_10091.2.1
  have aux_sym_10625 : aux_sym_9701 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (aux_sym_135 (aux_sym_8218 y')) := aux_eq_lem_10227 (Rat.castHom ℂ) y'
  have aux_sym_4386 : IsNilpotent (ad κ.D₁.L ℂ (aux_sym_135 (aux_sym_8218 y'))) := aux_sym_10625 ▸ aux_sym_1545.map (Rat.castHom ℂ).mapMatrix
  have ce := aux_lem_4078 s.R' p (aux_sym_3994 s aux_sym_8633) aux_sym_4386 (aux_sym_10625 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')) = κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y') := fun σ =>
    (eq_of_matrix_lem_783 σ _ (aux_sym_135 (aux_sym_8218 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => aux_decl_198 s.R' (p.map σ) (r := aux_sym_8218 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.aux_sym_10091.2.2.1.2.2.2.1 _ s.aux_sym_638.2.1.pt.1.1)) (by
      rw [AuxNs6178.x', aux_sym_816, L.eq_of_matrix_lem_759, show Matrix.map _ Complex.ofReal = (aux_sym_7081 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [aux_sym_7081],
        mulVec_mulVec, ← of_matrix_lem_197, aux_sym_9285 p κ.b.aux_sym_4775.2.2.2.1]
      exact aux_mem_lem_1712 s.R' (p.map σ).e (L.aux_lem_3956.2 fun φ =>
        L.aux_lem_33201.1 s.aux_sym_638.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (aux_sym_152 s κ.b.rat.1 σ) (aux_sym_152 s κ.b.rat.2.1 σ) k (s.aux_sym_638.2.1.pr k).2.2.2.2.1
  have aux_sym_2268 : ∀ (l : aux_sym_7730) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (aux_sym_6817 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [aux_sym_4990.aux_sym_887 _ h]; exact one_le_pow₀ (aux_decl_269 l)
    have h_step_42991 : AuxNs34 (aux_sym_10744 l) 1 (Rat.castHom ℚ_[l] ∘ aux_sym_7755 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have aux_sym_5223 : Rat.castHom ℚ_[l] ∘ y' = (aux_sym_8265 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ aux_sym_7755 y) := e ▸ eq_of_matrix_lem_783 _ _ _
    rw [show aux_sym_135 (aux_sym_8218 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, aux_sym_1615, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine le_of_ring_hom_complex_lem_4 κ aux_sym_1194 m (by positivity) ce (fun z => aux_sym_5843 (sp l m k ((κ.on l m).2.2.1 ▸ aux_sym_1615) _ z ?_) ?_) σ j
      · rw [aux_sym_5223, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ aux_sym_8736.aux_sym_317 kK.1.2.1.1 h_step_42991 one_pos.le one_pos.le
      · rw [pow_mul', ← aux_sym_4990.aux_sym_887 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine aux_sym_2926 κ aux_sym_1194 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [aux_sym_5223]
      refine (aux_sym_8736.aux_sym_317 ((tr.2.2 l).1 m).1 h_step_42991 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← aux_lem_13091 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have aux_sym_6147 : ∀ k, (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      aux_decl_130 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * aux_sym_6817 D.L (s.R'.π j) (κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (aux_sym_6147 k)
        (aux_decl_130 (A := aux_sym_9261 D.L ℂ) (fun _ _ => intCast_mem _ _) (aux_decl_130 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.aux_sym_638.2.1.pr j).2.2.1 a b)) aux_sym_6147) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * aux_sym_6817 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ aux_sym_135 (aux_sym_8218 y')) := fun φ => by
      obtain ⟨σ, h⟩ := aux_sym_2639.aux_sym_1633.ring_hom_complex_eq_lem_27 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.aux_sym_638.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [eq_of_ring_hom_complex_lem_79, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := aux_sym_2638 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * aux_sym_8639 κ.D₁ κ.x' (aux_sym_8218 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (aux_sym_2268 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) aux_sym_10448 Module.finrank_pos.ne').not_ge this)
  have t := aux_sym_208 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ aux_sym_135 (aux_sym_8218 y') = 0 := L.aux_eq_zero_lem_300 D.mem (eq_of_matrix_lem_323 s.R' (fun b w => by rw [zero_mulVec, (s.R'.aux_sym_7358 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.aux_sym_7358 _ t).2 k).1, nil' p aux_sym_4386 (s.R'.aux_sym_3763 k).1 ((s.R'.aux_sym_7358 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (aux_lem_18279 κ.b fun σ => by rw [← sY, u, aux_sym_4990.aux_decl_40]) k))
  have : aux_sym_7755 y = 0 := by rw [← one_mulVec (aux_sym_7755 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end aux_sym_6671.aux_sym_6929.aux_sym_5898
