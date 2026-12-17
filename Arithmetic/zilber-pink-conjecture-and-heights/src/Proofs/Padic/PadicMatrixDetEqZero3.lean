import Mathlib
import Proofs.Matrix.MatrixDetFinrank24
import Proofs.Padic.PadicMatrixSubmoduleEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)

section h_step_42723
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K]

theorem eq_zero_of_det_lem_7 (hk : (aux_sym_9261 L K).det ≠ 0) {M : aux_sym_5046 n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (aux_sym_3583 n K) := Submodule.span K (Set.range fun p : aux_sym_3583 n K × aux_sym_3583 n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨f, aux_sym_706, h_step_9062⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 aux_sym_8036)
    let w : aux_sym_3583 n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : aux_sym_3583 n K := (aux_sym_9261 L K)⁻¹ *ᵥ w
    have hka : aux_sym_9261 L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ aux_sym_9261 L K *ᵥ v = f v := fun v => by
      rw [aux_sym_6671.L.aux_eq_lem_3627, hfw, dotProduct_comm, hka]
    have h_step_6597 : ∀ x y, a ⬝ᵥ aux_sym_9261 L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact h_step_9062 (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := aux_sym_6671.L.aux_eq_lem_8861 (L := L) x a (Pi.single i 1)
      rw [h_step_6597, neg_zero, aux_sym_6671.L.aux_eq_lem_3627] at this
      simpa [single_dotProduct] using this
    have h_step_26854 : ad L K a = 0 := aux_eq_lem_6810 fun y => by rw [aux_sym_6671.L.aux_eq_lem_10312, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := aux_sym_6671.L.trace_eq_lem_82 (L := L) (Pi.single i 1) a
      rw [h_step_26854, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply aux_sym_706
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply aux_eq_lem_6810
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem eq_of_det_lem_3 (hk : (aux_sym_9261 L K).det ≠ 0) {z z' : aux_sym_5046 n K} (hz : z ∈ aux_sym_5619 L K) (hz' : z' ∈ aux_sym_5619 L K) :
    z * z' = z' * z := by
  have aux_sym_1439 : ∀ x, z * ad L K x = ad L K x * z := hz
  have h_step_21401 : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := eq_zero_of_det_lem_7 hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← aux_eq_lem_10247 hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, aux_sym_1439, ← mulVec_mulVec]
    have aux_sym_7858 : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, aux_sym_1439, ← mulVec_mulVec]
    have aux_sym_755 : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← aux_eq_lem_10247 hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, aux_sym_7858, aux_sym_755, sub_self]
  exact sub_eq_zero.1 this

theorem aux_iff_lem_191 {h y : aux_sym_3583 n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [aux_iff_lem_596, aux_iff_lem_596, aux_sym_6671.L.aux_eq_lem_14178, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem aux_lem_2418 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) : aux_sym_9732 L c (-h) := by
  unfold aux_sym_9732 at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (aux_iff_lem_191.2 (by simpa using hy))

variable [CharZero K]
theorem exp_eq_lem_9 {N P : aux_sym_5046 n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : aux_sym_5046 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem exp_eq_lem_78 {N P : aux_sym_5046 n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : aux_sym_5046 n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem mem_of_submodule_lem_100 {A p : aux_sym_5046 n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (aux_sym_3583 n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end h_step_42723

section h_step_37005
variable {R : Type} [Ring R]
theorem aux_eq_lem_8317 {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem aux_eq_lem_15361 {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem aux_eq_lem_7993 {g e z : R} (h_step_52450 : z * g = g * z) (h_step_35465 : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) h_step_52450 * e + g * h_step_35465 - h_step_35465
end h_step_37005

section h_step_28008
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem linear_map_iff_lem_9 {y : aux_sym_3583 n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.aux_sym_3817.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem linear_map_lem_16 : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [linear_map_iff_lem_9] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.aux_sym_3817.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem linear_map_eq_zero_lem_2 : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [linear_map_iff_lem_9] at ha
  refine (d.ty.1.aux_sym_3817.2.2 a ha).2 (aux_eq_lem_6810 fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem aux_eq_lem_9849 {y : aux_sym_3583 n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem aux_eq_zero_lem_150 {y : aux_sym_3583 n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← aux_eq_lem_9849 d hy]
    exact aux_eq_lem_10247 d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem aux_eq_lem_6388 {y : aux_sym_3583 n ℚ_[l]} {g : aux_sym_9710 n l} (hy : d.e *ᵥ y = y) (hg : aux_sym_2678 L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨exp_eq_lem_9 hg.1 (aux_eq_zero_lem_150 d hy).1, exp_eq_lem_78 hg.1 (aux_eq_zero_lem_150 d hy).2⟩

theorem prod_eq_of_list_lem_14 (s : List (aux_sym_9710 n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem eq_of_linear_map_lem_75 {c' : ℕ} {h : aux_sym_3583 n ℚ_[l]} {r : ℝ} {u : aux_sym_9710 n l}
    (hu : aux_sym_3254 L (aux_sym_10744 l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact prod_eq_of_list_lem_14 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact aux_eq_lem_6388 d ((linear_map_iff_lem_9 d).1 (Submodule.mem_inf.1 hy).1) hex

theorem aux_eq_lem_6275 {y : aux_sym_3583 n ℚ_[l]} {g g' : aux_sym_9710 n l} (h1 : aux_sym_2678 L y g) (h2 : aux_sym_2678 L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem eq_of_linear_map_lem_4 (hconj : ∀ y g (k : aux_sym_9710 n l), aux_sym_2678 L y g → aux_sym_10576 L k.1 → aux_sym_2678 L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : aux_sym_3583 n ℚ_[l]} {r : ℝ} {u : aux_sym_9710 n l}
    (hu : aux_sym_3254 L (aux_sym_10744 l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (aux_eq_lem_14268 d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have h_step_12413 : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (linear_map_iff_lem_9 d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := aux_eq_lem_6275 h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => h_step_12413 x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [h_step_12413 g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end h_step_28008

section h_step_1373
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K}

theorem aux_lem_29230 {M : aux_sym_5046 n K} {ε : ℝ} (h : aux_sym_8736 v ε (M - 1)) (hε : ε ≤ 1) : aux_sym_8736 v 1 M := by
  have := aux_sym_8736.add (of_matrix_lem_191 h hε) (aux_lem_25994 (v := v))
  simpa using this

theorem aux_lem_18680 {A B : aux_sym_5046 n K} {ε ε' : ℝ} (hA : aux_sym_8736 v 1 A) (hB : aux_sym_8736 v ε (B - 1)) (hA' : aux_sym_8736 v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : aux_sym_8736 v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact aux_sym_8736.add (of_matrix_lem_191 (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (of_matrix_lem_191 hA' (le_max_right _ _))

theorem aux_lem_29398 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ aux_sym_10459 L v r) : aux_sym_8736 v |r| (g.1 - 1) ∧ aux_sym_8736 v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem aux_mem_lem_2179 {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : aux_sym_8736 v 1 g.1) (h2 : aux_sym_8736 v 1 g⁻¹.1)
    (h3 : aux_sym_8736 v |r| (g.1 - 1)) (h4 : aux_sym_8736 v |r| (g⁻¹.1 - 1)) : g ∈ aux_sym_10459 L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem aux_mem_lem_163 {h : aux_sym_3583 n K} {r : ℝ} {g : GL (Fin n) K} (h1 : aux_sym_8736 v 1 g.1) (h2 : aux_sym_8736 v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ aux_sym_7328 L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem aux_mem_lem_1781 {h : aux_sym_3583 n K} {M : aux_sym_5046 n K} {i : ℤ} {x y : aux_sym_3583 n K} {s ε : ℝ} (hM : aux_sym_8736 v 1 M) (hs : 0 ≤ s)
    (hx : AuxNs34 v s x) (hy : y ∈ lo L h i) (he : AuxNs34 v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : AuxNs34 v s (M *ᵥ x) := by simpa using hM.aux_sym_317 hx zero_le_one hs
  have h2 : AuxNs34 v s (M *ᵥ x - y) := aux_lem_25741 he (by nlinarith)
  have := aux_lem_3687 h1 h2
  simpa using this

theorem aux_mem_lem_1554 {g g' : aux_sym_5046 n K} (hg : aux_sym_10576 L g) {h y : aux_sym_3583 n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [aux_iff_lem_596] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem aux_mem_lem_2299 {g : aux_sym_5046 n K} (hg : aux_sym_10576 L g) {h y : aux_sym_3583 n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact aux_mem_lem_332 hj (aux_mem_lem_1554 (g' := g) hg hz)
  exact this hy

theorem aux_lem_4403 {c : ℕ} {g : GL (Fin n) K} (hg : aux_sym_10576 L g.1) {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) : aux_sym_9732 L c (g.1 *ᵥ h) := by
  unfold aux_sym_9732 at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (aux_mem_lem_1554 (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end h_step_1373

section h_step_19243
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

include d in
theorem det_ne_zero_lem_47 : (aux_sym_9261 L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem aux_ne_lem_131 (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (aux_sym_9261 L ℚ_[3]).det = (((aux_sym_9261 L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (aux_sym_9261 L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (aux_sym_9261 L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (aux_sym_9261 L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (aux_sym_9261 L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (aux_sym_9261 L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem norm_le_lem_260 : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ aux_le_lem_10075, le_rfl⟩

include d in
theorem norm_le_lem_121 (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := aux_ne_lem_131 d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (norm_le_lem_260 (l := l)).1
    rw [div_le_iff₀ (pow_pos h_step_17229 _), le_inv_mul_iff₀ h_step_17229]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ aux_le_lem_10075 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ aux_le_lem_10075 (by nlinarith)

theorem aux_mem_lem_2705 {C : ℕ} {k : aux_sym_9710 n l} (hk : k ∈ d.P C) : k ∈ aux_sym_10459 L (aux_sym_10744 l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ aux_decl_411 {d.e, w.1} ∧ k ∈ aux_decl_371 (d.x - d.e *ᵥ d.x) ∧ k ∈ aux_sym_7328 L (aux_sym_10744 l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ aux_sym_7328 L (aux_sym_10744 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [aux_sym_5268.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end h_step_19243

section h_step_49197
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K]

theorem aux_eq_lem_14146 {a b : aux_sym_3583 n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := aux_sym_6671.L.aux_eq_lem_5927 (L := L) a b
  rw [h, aux_sym_6671.L.aux_eq_zero_lem_1359] at this
  exact sub_eq_zero.1 this.symm

theorem aux_mem_lem_1445 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) (ρ : ℤ → aux_sym_5046 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : aux_sym_3583 n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := aux_eq_lem_9630 hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact aux_iff_lem_596.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [aux_iff_lem_596, mulVec_mulVec, this, smul_mulVec]

theorem finset_sum_eq_lem_58 {c : ℕ} {h : aux_sym_3583 n K} (hz : aux_sym_9732 L c h) (ρ : ℤ → aux_sym_5046 n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : aux_sym_3583 n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : aux_sym_5046 n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := aux_eq_lem_9630 hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end h_step_49197

section h_step_3782
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_eq_lem_11319 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [aux_iff_lem_596] using d.ty.1.aux_sym_1289.2.2.1
  exact (aux_eq_lem_14146 h0).symm

theorem linear_map_mem_lem_9 {y : aux_sym_3583 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [linear_map_iff_lem_9] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, aux_eq_lem_16318 d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.aux_sym_3817.1]

theorem linear_map_mem_lem_4 {y : aux_sym_3583 n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  linear_map_lem_16 d d.h ((linear_map_iff_lem_9 d).2 d.ty.1.mem.1) y hy

theorem eq_zero_of_linear_map_lem_12 {aux_sym_7491 : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) {y : aux_sym_3583 n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (aux_sym_4173 : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.h := d.aux_sym_2926.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.aux_sym_1289.1 hb {i}
  have h_step_39170 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [finset_sum_eq_lem_58 d.ty.1.aux_sym_1289.1 ρ h_step_39170 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := mem_of_submodule_lem_100 (hρ i).1 _ (fun z hz => linear_map_mem_lem_4 d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    mem_of_submodule_lem_100 (hρ i).1 (wt L d.x k) (fun z hz => aux_mem_lem_1646 (aux_eq_lem_11319 d).symm hz) y hyx
  have h3 := aux_mem_lem_1445 d.ty.1.aux_sym_1289.1 ρ h_step_39170 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (h_step_39170 0 (-j) z (aux_iff_lem_191.1 hz)).2 (by omega)
      simpa using this
    simpa using hle aux_sym_4173
  · by_contra aux_sym_8036
    exact hk (d.ty.1.aux_sym_7837 _ i k ((linear_map_iff_lem_9 d).1 h1) h3 h2 aux_sym_8036 hi).1

theorem of_linear_map_lem_23 {aux_sym_7491 : ℕ} (hg : primeDef_91 L l β aux_sym_7491 c) {y : aux_sym_3583 n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (aux_sym_4173 : y ∈ lo L (-d.h) (-1)) (hy : AuxNs34 (aux_sym_10744 l) r y) :
    AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ aux_sym_7491 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := aux_eq_zero_lem_1408 d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := finset_sum_eq_lem_162 d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => aux_eq_lem_3860 d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [aux_sym_6671.L.aux_eq_lem_14178, mul_neg, neg_mul, aux_eq_lem_11319 d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ aux_sym_7491 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine aux_le_lem_93 _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ aux_le_lem_10075
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.aux_sym_317 hy (by positivity) hr p) ((aux_sym_10744 l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := eq_zero_of_linear_map_lem_12 d hg
      (mem_of_submodule_lem_100 (hπ i).1 _ (fun z hz => linear_map_mem_lem_9 d hz) y hyV)
      (mem_of_submodule_lem_100 (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => aux_mem_lem_1832 hxh (-1) hz) y aux_sym_4173)
      (aux_mem_lem_1445 d.ty.1.aux_sym_1289.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end h_step_3782

section h_step_9017
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_lem_20968 {z : aux_sym_3583 n ℚ_[l]} {M : aux_sym_5046 n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : aux_sym_9710 n l} (hG' : aux_sym_2678 L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem aux_eq_lem_4060 : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨h_step_25335, h_step_7003⟩ := aux_eq_lem_906 d
  obtain ⟨⟨-, h_step_55602⟩, -, -⟩ := aux_eq_lem_14268 h_step_25335
  have h_step_14893 : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← h_step_7003]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h_step_55602, h_step_14893]

theorem mem_of_linear_map_lem_2 {aux_sym_7491 aux_sym_1549 aux_sym_10302 C : ℕ} (hC : aux_sym_1549 + aux_sym_7491 + aux_sym_10302 + 2 ≤ C) (hg : primeDef_91 L l β aux_sym_7491 c)
    (hgu : aux_sym_9965 L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : aux_sym_9710 n l), aux_sym_2678 L y g → aux_sym_10576 L k.1 → aux_sym_2678 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (aux_sym_4200 : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, aux_sym_2678 L y g ∧ aux_sym_2678 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      AuxNs34 (aux_sym_10744 l) r y → aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ aux_sym_1549 * r) (g.1 - 1))
    {q : aux_sym_9710 n l} {y : aux_sym_3583 n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (aux_sym_4173 : y ∈ lo L (-d.h) (-1))
    (hy : AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : aux_sym_2678 L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_step_51346 : (l : ℝ) ≠ 0 := h_step_17229.ne'
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_step_25335, h_step_7003⟩ := aux_eq_lem_906 d
  obtain ⟨⟨h_step_42719, h_step_55602⟩, -, -⟩ := aux_eq_lem_14268 h_step_25335
  have hQ : aux_sym_2678 L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq h_step_55602
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_step_18726 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ aux_sym_7491 * (((l : ℝ) ^ β) ^ aux_sym_10302 *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.aux_sym_2926.2.2.2.2.aux_sym_317 (of_linear_map_lem_23 d hg hr0 hyV aux_sym_4173 hy) aux_sym_989 (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ aux_sym_7491 * (((l : ℝ) ^ β) ^ aux_sym_10302 *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ h_step_18726
  have h_step_46986 : ((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos h_step_17229 _)]
    calc ((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((aux_sym_7491 + aux_sym_10302) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_le_lem_10075 (by nlinarith)) aux_sym_989
  have h_step_22640 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', h_step_19386, h_step_35632, h_step_38810⟩ := aux_sym_4200 _ hQ.1
  have h_step_47964 : t⁻¹ * q * t = g' := aux_eq_lem_6275 hQ h_step_19386
  obtain ⟨g'', h_step_1073, -, h_step_14836⟩ := aux_sym_4200 (-(t⁻¹.1 *ᵥ y)) (by rw [aux_sym_6671.L.aux_eq_lem_14178]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [h_step_47964]; exact aux_eq_lem_6275 h_step_35632 h_step_1073
  have hε : ((l : ℝ) ^ β) ^ aux_sym_1549 * (((l : ℝ) ^ β) ^ (aux_sym_7491 + aux_sym_10302 + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact norm_le_lem_121 d _ C (by omega)
  have hn3 := norm_le_lem_260 (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_step_8187 : aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, h_step_47964]; exact of_matrix_lem_191 (h_step_38810 _ h_step_22640 h_step_46986 hz) hε
  have h_step_21208 : aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact of_matrix_lem_191 (h_step_14836 _ h_step_22640 h_step_46986 (fun i => by simpa using hz i)) hε
  have h_step_33389 : aux_sym_8736 (aux_sym_10744 l) 1 (t⁻¹ * q * t).1 := aux_lem_29230 h_step_8187 (by rw [h3a]; exact hn3.2)
  have h_step_55171 : aux_sym_8736 (aux_sym_10744 l) 1 (t⁻¹ * q * t)⁻¹.1 := aux_lem_29230 h_step_21208 (by rw [h3a]; exact hn3.2)
  have h_step_4172 : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have h_step_10104 : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem h_step_25335) h_step_4172) h_step_25335
  have h_step_48140 : t⁻¹ * q * t ∈ aux_sym_5953 L l := show _ ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ from
    aux_mem_lem_2179 h_step_10104 h_step_33389 h_step_55171 h_step_8187 h_step_21208
  have h_step_14134 : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := aux_eq_lem_9849 d ((linear_map_iff_lem_9 d).1 hyV)
    rw [mulVec_mulVec, ← aux_eq_lem_4060 d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), aux_eq_zero_lem_2123 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    aux_lem_20968 (show Commute (ad L ℚ_[l] d.h') _ from aux_eq_lem_14146 h_step_14134).symm hQ
  have h_step_32657 : aux_sym_2678 L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [h_step_47964]; exact h_step_35632
  have h_step_11326 : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, h_step_14134, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    aux_lem_20968 (show Commute (ad L ℚ_[l] d.h') _ from aux_eq_lem_14146 h_step_11326).symm h_step_32657
  have h_step_19372 : t⁻¹ * q * t ∈ aux_sym_7328 L (aux_sym_10744 l) d.h' ((l : ℝ) ^ a)⁻¹ := aux_mem_lem_163 h_step_33389 h_step_55171
    (fun i x hx s hs hxs => ⟨_, aux_mem_lem_1832 c1.eq i hx, by simpa using h_step_33389.aux_sym_317 hxs zero_le_one hs,
      by rw [sub_self]; exact aux_lem_17487 (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, aux_mem_lem_1832 c2.eq i hx, by simpa using h_step_55171.aux_sym_317 hxs zero_le_one hs,
      by rw [sub_self]; exact aux_lem_17487 (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨h_step_48140, h_step_19372⟩

end h_step_9017

section h_step_39944
variable {R : Type} [Ring R]
theorem aux_eq_lem_1198 {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem aux_eq_lem_1298 {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem aux_eq_lem_8733 {u k e : R} (hu1 : e * u = u * e) (h_step_1651 : (1 - e) * k = k * (1 - e)) (h_step_50981 : (1 - e) * u = 1 - e)
    (h_step_15817 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + h_step_1651 * u + k * h_step_50981 - h_step_15817 * k - h_step_1651
theorem aux_eq_lem_12221 {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end h_step_39944

section h_step_44641
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem aux_lem_18411 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨h_step_25335, h_step_7003⟩ := aux_eq_lem_906 d
  obtain ⟨⟨h_step_42719, -⟩, -, -⟩ := aux_eq_lem_14268 h_step_25335
  have h_step_31972 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_step_42719, h_step_7003]
  have h_step_17360 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := aux_eq_lem_4060 d
  have h_step_34455 := aux_lem_17060 d (M := ad L ℚ_[l] d.h') (aux_eq_lem_16021 d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact h_step_34455.2.mul_left h_step_31972
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact h_step_17360.mul_left h_step_34455.1

theorem prod_eq_of_list_lem_7 (s : List (aux_sym_9710 n l)) (x : aux_sym_9710 n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem of_submodule_lem_17 {c' : ℕ} {V : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])} {h : aux_sym_3583 n ℚ_[l]} {r r' : ℝ} {u : aux_sym_9710 n l}
    (hu : aux_sym_3254 L (aux_sym_10744 l) c' V h r u) (hr : r ≤ r') : aux_sym_3254 L (aux_sym_10744 l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, aux_lem_25741 hyr hr, hex⟩⟩

end h_step_44641

section h_step_18748
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem norm_le_lem_147 {C : ℕ} (hC : 4 ≤ C) {κ Y : aux_sym_9710 n l} (h_step_27824 : κ ∈ aux_sym_7328 L (aux_sym_10744 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (h_step_9480 : aux_sym_8736 (aux_sym_10744 l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    aux_sym_8736 (aux_sym_10744 l) 1 Y.1 ∧ aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → AuxNs34 (aux_sym_10744 l) s x → ∃ y ∈ lo L d.h' i, AuxNs34 (aux_sym_10744 l) s y ∧
      AuxNs34 (aux_sym_10744 l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := aux_le_lem_691 (l := l) β
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.aux_sym_2926.2.2.2.1
  have hmi := d.aux_sym_2926.2.2.2.2
  have h_step_8288 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β) (1 - d.e₁) := aux_lem_14491 (of_matrix_lem_191 aux_lem_25994 hb1) d.aux_sym_2926.2.2.1
  have h_step_2550 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_step_17229 _))
  have h_step_40752 : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have h_step_52102 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos h_step_17229 _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ aux_le_lem_10075 (by nlinarith)
  have h_step_9040 : aux_sym_8736 (aux_sym_10744 l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [h_step_40752]; exact (hmi.mul (h_step_8288.mul h_step_9480 aux_sym_989 (abs_nonneg _)) aux_sym_989 (by positivity)).mul hm (by positivity) aux_sym_989
  have h3 := norm_le_lem_121 d 3 C (by omega)
  have h_step_38850 : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [h_step_2550]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have h_step_22010 : aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact of_matrix_lem_191 h_step_9040 h_step_38850
  have h_step_23325 : aux_sym_8736 (aux_sym_10744 l) 1 Y.1 := aux_lem_29230 h_step_22010 (by rw [h3a]; exact (norm_le_lem_260 (l := l)).2)
  refine ⟨h_step_23325, h_step_22010, fun i x hx s hs hxs => ?_⟩
  obtain ⟨h_step_36768, h_step_38423⟩ := aux_lem_18411 d
  have h_step_54988 := aux_mem_lem_1832 h_step_36768.eq i hx
  obtain ⟨y₁, hy₁, -, h_step_5372⟩ := aux_le_lem_4543 h_step_27824 i _ h_step_54988 ((l : ℝ) ^ β * s) (mul_nonneg aux_sym_989 hs) (hm.aux_sym_317 hxs aux_sym_989 hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have aux_sym_9789 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    aux_mem_lem_1832 h_step_38423.eq i (Submodule.add_mem _ (aux_mem_lem_1832 ce i h_step_54988) (aux_mem_lem_1832 aux_sym_9789 i hy₁))
  have h_step_1806 : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have h_step_52888 := hmi.aux_sym_317 (h_step_8288.aux_sym_317 h_step_5372 aux_sym_989 (mul_nonneg (abs_nonneg _) (mul_nonneg aux_sym_989 hs))) aux_sym_989
    (mul_nonneg aux_sym_989 (mul_nonneg (abs_nonneg _) (mul_nonneg aux_sym_989 hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos h_step_17229 _))
  have h_step_1872 : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos h_step_17229 _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [h_step_1872, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right h_step_52102 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← h_step_1806] at h_step_52888
  exact aux_mem_lem_1781 h_step_23325 hs hxs hy₀ (aux_lem_25741 h_step_52888 hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ aux_le_lem_10075)) (abs_nonneg _)

end h_step_18748

section h_step_42891
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)

theorem eq_of_norm_lem_8 {g : aux_sym_9710 n l} (h_step_47354 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (h_step_41195 : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : aux_sym_8736 (aux_sym_10744 l) ε (g.1 - 1)) (h2 : aux_sym_8736 (aux_sym_10744 l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : aux_sym_9710 n l, m₁ ∈ aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨h_step_44158, h_step_31570⟩, aux_sym_8786, h_step_28074⟩ := aux_eq_lem_14268 h_step_47354
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := aux_sym_8786 _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := h_step_28074 _ d.cut.1
  let m₁ : aux_sym_9710 n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), aux_eq_lem_8317 (Units.mul_inv g) c2 he,
    aux_eq_lem_8317 (Units.inv_mul g) c1 he⟩
  have h_step_33195 : (1 - d.e₁) ∈ aux_sym_5619 L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have h_step_22721 : aux_sym_10576 L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, aux_sym_6671.L.aux_sym_5935, ← mulVec_mulVec, h_step_44158.aux_eq_lem_13733 (Units.mul_inv g), aux_eq_lem_10247 d.cut.1, aux_eq_lem_10247 h_step_33195]
      simp only [mul_assoc]
    rw [hx]
    exact aux_eq_lem_15361 (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have h_step_50182 : aux_sym_10576 L m₁⁻¹.1 := h_step_22721.aux_decl_130 (Units.mul_inv m₁)
  have hcz : ∀ z ∈ aux_sym_5619 L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    aux_eq_lem_7993 (aux_sym_8786 z hz) (eq_of_det_lem_3 (det_ne_zero_lem_47 d) hz d.cut.1)
  have h_step_44905 : ∀ z ∈ aux_sym_5619 L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    aux_eq_lem_7993 (h_step_28074 z hz) (eq_of_det_lem_3 (det_ne_zero_lem_47 d) hz d.cut.1)
  have h_step_43070 : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨h_step_22721, h_step_50182⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 h_step_44905⟩⟩
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_step_8288 := d.aux_sym_2926.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have aux_sym_3668 : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have aux_sym_8407 : aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact of_matrix_lem_191 (h1.mul h_step_8288 hε0 aux_sym_989) hε
  have aux_sym_6691 : aux_sym_8736 (aux_sym_10744 l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [aux_sym_3668, h3a]; exact of_matrix_lem_191 (h2.mul h_step_8288 hε0 aux_sym_989) hε
  have aux_sym_1186 := (norm_le_lem_260 (l := l)).2
  have h_step_2971 : m₁ ∈ aux_sym_5953 L l := show _ ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ from
    aux_mem_lem_2179 h_step_43070 (aux_lem_29230 aux_sym_8407 (by rw [h3a]; exact aux_sym_1186)) (aux_lem_29230 aux_sym_6691 (by rw [h3a]; exact aux_sym_1186)) aux_sym_8407 aux_sym_6691
  have h_step_38414 : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := aux_eq_lem_12221 he
  have h_step_12509 : d.e₁ *ᵥ d.h = d.h := aux_eq_lem_9849 d d.ty.1.mem.1
  have h_step_3223 : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ aux_decl_371 d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_step_12509, hgh, sub_mulVec, one_mulVec, h_step_12509, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, h_step_12509, h_step_3223, sub_mulVec, one_mulVec, h_step_12509, sub_self, add_zero]⟩
  have hδ : m₁ ∈ aux_decl_411 {δ.1} := (d.ww.2.2 m₁ h_step_43070).1 h_step_38414 hfx
  have hwG := (aux_eq_lem_14268 d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have h_step_17737 : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, h_step_41195, Units.val_mul]
  have h_step_31117 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, h_step_41195, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := aux_eq_lem_7993 h_step_17737 hwe
  have aux_sym_5848 : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := aux_eq_lem_7993 h_step_31117 hwe
  have h_step_53108 := aux_eq_lem_5937 hδ
  have aux_sym_7610 : m₁ ∈ aux_decl_411 {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_step_53108.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact h_step_53108.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact aux_sym_5848⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨h_step_2971, aux_sym_7610⟩, rfl⟩

end h_step_42891

theorem aux_lem_18077 (h_step_43326 : aux_sym_10213) (hU : auxDef_14023) (hE : auxDef_9297) (hG : auxDef_9884) : auxDef_650 := by
  intro c
  obtain ⟨aux_sym_10302, hCF⟩ := h_step_43326 c
  obtain ⟨aux_sym_7765, h_step_43362⟩ := hU c
  obtain ⟨aux_sym_1549, hCE⟩ := hE c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  refine ⟨2 * (aux_sym_1549 + aux_sym_7491 + aux_sym_10302 + aux_sym_7765 + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hU' := h_step_43362 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have h_step_42058 := hCE n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hg : primeDef_91 L l β aux_sym_7491 c := h_step_48981 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  intro k hk
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h_step_33329 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := aux_le_lem_691 β
  have aux_sym_989 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have h_step_55233 : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos h_step_17229 _
  obtain ⟨h_step_20869, h_step_51816, -, h_step_4858, h_step_38431⟩ := aux_mem_lem_2705 d hk
  obtain ⟨h_step_515, aux_sym_6640, hki⟩ := aux_mem_lem_2303 h_step_20869
  obtain ⟨h_step_608, h_step_40554⟩ := aux_lem_29398 h_step_20869
  obtain ⟨⟨h_step_6652, h_step_28375⟩, h_step_48542, h_step_29724⟩ := aux_eq_lem_14268 h_step_515
  have hce := aux_eq_lem_5937 h_step_51816
  have h_step_53919 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have h_step_20801 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have h_step_29025 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) d.h := d.aux_sym_2926.1 d.h (by simp)
  have h_step_12512 : d.h ∈ LinearMap.range d.e.mulVecLin := (linear_map_iff_lem_9 d).2 d.ty.1.mem.1
  have hz := d.ty.1.aux_sym_1289.1
  have h_step_2550 : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 h_step_55233)
  have hz2 : aux_sym_9732 L c (k⁻¹.1 *ᵥ d.h) := aux_lem_4403 (g := k⁻¹) h_step_28375 hz
  have h_step_33598 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (linear_map_iff_lem_9 d).2 (by
    rw [mulVec_mulVec, h_step_53919, ← mulVec_mulVec, d.ty.1.mem.1])
  have h_step_3248 : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have h_step_55136 : AuxNs34 (aux_sym_10744 l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := h_step_40554.aux_sym_317 h_step_29025 (abs_nonneg _) aux_sym_989
    rw [h_step_2550, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ h_step_55233 (pow_le_pow_right₀ aux_le_lem_10075 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have aux_sym_8090 : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left aux_sym_989 (inv_le_one_of_one_le₀ (one_le_pow₀ aux_le_lem_10075))
  have h_step_18345 : ((l : ℝ) ^ β) ^ aux_sym_10302 ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ aux_le_lem_10075 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have h_step_42392 : ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos h_step_17229 _), one_mul]
    exact h_step_18345.trans_lt (pow_lt_pow_right₀ h_step_33329 (by have := d.ok.2; omega))
  have h_step_55853 : ∀ i, aux_sym_7087 (aux_sym_10744 l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := aux_mem_lem_2299 h_step_6652 (Submodule.mem_inf.1 hx).2; rwa [h_step_3248] at this
      obtain ⟨y, hy, aux_sym_3988, h_step_25185⟩ := aux_le_lem_4543 (inv_mem h_step_4858) i _ hkx s hs (by simpa using aux_sym_6640.aux_sym_317 hxs zero_le_one hs)
      refine ⟨y, hy, aux_sym_3988, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at h_step_25185; exact h_step_25185
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(linear_map_iff_lem_9 d).2 ?_, aux_mem_lem_2299 h_step_28375 hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, h_step_53919, ← mulVec_mulVec, (linear_map_iff_lem_9 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', h_step_269⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 hr0 hrs aux_sym_8090).1
    (linear_map_eq_zero_lem_2 d) hz2 h_step_33598 h_step_55136 h_step_42392 h_step_55853

  have h_step_51860 : ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := h_step_42392.le.trans hb1
  have h_step_30219 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have h_step_42213 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have h_step_17200 : ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left aux_sym_989 (by rw [mul_inv_le_iff₀ h_step_55233, one_mul]; exact h_step_18345)
  have h_step_4566 : AuxNs34 (aux_sym_10744 l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using h_step_29025 i
  have h_step_4437 := (hU' _ d.h _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 h_step_30219 h_step_51860).2 u hu
  have h_step_12039 := (hU' _ (-d.h) _ (aux_lem_2418 hz) h_step_4566 (linear_map_lem_16 d) (neg_mem h_step_12512) h_step_42213 h_step_17200).2 u' hu'
  have h_step_43928 := (hU' _ d.h _ hz h_step_29025 (linear_map_lem_16 d) h_step_12512 h_step_30219 h_step_51860).2 u⁻¹ h_step_4437.2.2.1
  have h_step_18836 := (hU' _ (-d.h) _ (aux_lem_2418 hz) h_step_4566 (linear_map_lem_16 d) (neg_mem h_step_12512) h_step_42213 h_step_17200).2 u'⁻¹ h_step_12039.2.2.1
  have huG : u ∈ G L ℚ_[l] := h_step_42058.1 h_step_4437.1
  have h_step_51471 : u' ∈ G L ℚ_[l] := h_step_42058.1 h_step_12039.1
  have h_step_47354 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem h_step_515 huG) h_step_51471
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← h_step_269, h_step_3248]
  have hwk : w * k = k * w := Units.ext (by simpa using h_step_20801)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [eq_of_linear_map_lem_4 d h_step_42058.2.1 hu]; group
  have aux_sym_7858 : k * u * (w * u') = k * u * u' * w := by rw [eq_of_linear_map_lem_4 d h_step_42058.2.1 hu']; group
  have h_step_41195 : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans aux_sym_7858)
  have h_step_18803 : ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := norm_le_lem_121 d (aux_sym_7765 + aux_sym_10302 + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have h_step_53003 : ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (h_step_18803.trans (norm_le_lem_260 (l := l)).2)
  have aux_sym_3785 : ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ h_step_55233 (pow_le_pow_right₀ aux_le_lem_10075 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ aux_sym_7765 * (((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have h_step_11661 : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [h_step_2550]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := of_matrix_lem_191 h_step_4437.2.1 aux_sym_3785
  have h_step_46587 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := h_step_12039.2.1; rw [hε2] at this; exact this
  have h_step_12079 := of_matrix_lem_191 h_step_608 h_step_11661
  have hku : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using aux_lem_18680 aux_sym_6640 hu1 h_step_12079 hε0 hε0
  have hg1 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using aux_lem_18680 (aux_lem_29230 hku h_step_53003) h_step_46587 hku hε0 hε0
  have hv1 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := h_step_18836.2.1; rw [hε2] at this; exact this
  have aux_sym_3543 := of_matrix_lem_191 h_step_43928.2.1 aux_sym_3785
  have h_step_38136 := of_matrix_lem_191 h_step_40554 h_step_11661
  have hvu : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using aux_lem_18680 (aux_lem_29230 hv1 h_step_53003) aux_sym_3543 hv1 hε0 hε0
  have h_step_17754 : aux_sym_8736 (aux_sym_10744 l) (((l : ℝ) ^ β) ^ (aux_sym_7765 + aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using aux_lem_18680 (aux_lem_29230 hvu h_step_53003) h_step_38136 hvu hε0 hε0
  obtain ⟨m₁, hm₁, h_step_50937⟩ := eq_of_norm_lem_8 d h_step_47354 hgh h_step_41195 hε0 hg1 h_step_17754 h_step_18803
  have h_step_52546 : ((l : ℝ) ^ β) ^ aux_sym_10302 * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (aux_sym_10302 + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (aux_sym_10302 + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ aux_le_lem_10075 (by
        calc C / 2 * β + β * (aux_sym_10302 + 1) = (C / 2 + (aux_sym_10302 + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (aux_sym_10302 + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ h_step_55233, le_inv_mul_iff₀ (pow_pos h_step_17229 _)]; exact key
  have h_step_20974 := of_submodule_lem_17 h_step_12039.2.2.1 h_step_52546

  obtain ⟨h_step_25335, -⟩ := aux_eq_lem_906 d
  have aux_sym_8786 := (aux_eq_lem_14268 h_step_47354).2.1
  have h_step_1651 : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_48542 _ d.cut.1]
  have h_step_33667 : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, h_step_29724 _ d.cut.1]
  have h_step_50981 := (eq_of_linear_map_lem_75 d hu).2
  have h_step_28441 := eq_of_linear_map_lem_75 d hu'
  have h_step_6029 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, h_step_1651, mul_assoc k.1, h_step_50981, mul_assoc, h_step_28441.2]
  obtain ⟨k₂, h_step_25012, h_step_6646⟩ : ∃ k₂ : aux_sym_9710 n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, aux_eq_lem_1198 (Units.mul_inv k) (h_step_48542 _ d.cut.1) d.cut.2.1, aux_eq_lem_1198 (Units.inv_mul k) (h_step_29724 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have h_step_14534 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, h_step_50937, h_step_25012]; exact aux_eq_lem_1298 (Units.inv_mul _) (aux_sym_8786 _ d.cut.1) h_step_6029)
  have h_step_18145 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, h_step_25012]
    exact aux_eq_lem_8733 ((aux_eq_lem_14268 h_step_51471).2.1 _ d.cut.1) h_step_1651 h_step_28441.2 h_step_28441.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [h_step_14534, ← h_step_18145, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have aux_sym_5097 := (aux_lem_17060 d (d.cut.1 d.x)).1
  have h_step_42701 := (aux_eq_lem_6188 d).1
  have h_step_25955 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left aux_sym_5097.symm).eq.trans h_step_42701
  have h_step_30334 : ∀ κ : aux_sym_5046 n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ h_step_29867 => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, aux_sym_5097.eq, h_step_42701]
    have aux_sym_1247 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, h_step_29867, mul_assoc, h_step_25955]
    have h_step_41549 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, aux_sym_1247, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [h_step_41549]
  have aux_sym_6589 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, h_step_25012]; exact h_step_30334 _ h_step_1651
  have h_step_41242 : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, h_step_6646]
    exact h_step_30334 _ h_step_33667
  have A1 := norm_le_lem_147 d (C := C) (by omega) h_step_38431 h_step_608 aux_sym_6589
  have A2 := norm_le_lem_147 d (C := C) (by omega) (κ := k⁻¹) (inv_mem h_step_38431) h_step_40554 h_step_41242
  have h_step_43131 : m₁ ∈ G L ℚ_[l] := (aux_mem_lem_2303 (Subgroup.mem_inf.1 hm₁).1).1
  have h_step_11750 : k₂ ∈ G L ℚ_[l] := h_step_14534 ▸ mul_mem (inv_mem h_step_43131) h_step_47354
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖ from
      aux_mem_lem_2179 (mul_mem (mul_mem (inv_mem h_step_25335) h_step_11750) h_step_25335) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     aux_mem_lem_163 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, h_step_49251⟩ := h_step_4437.2.2.1
    rw [hs, prod_eq_of_list_lem_7]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := h_step_49251 q hq
    exact mem_of_linear_map_lem_2 d (by omega) hg h_step_42058.1 h_step_42058.2.1 h_step_42058.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, h_step_20974, ?_⟩
  rw [hX]; exact mul_mem hA hB

end aux_sym_6671.aux_sym_6929
