import Mathlib
import Proofs.Matrix.MatrixDetFinrank24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section h_step_50577
variable {K : Type} [Field K] (v : Val K)

theorem aux_le_lem_10243 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.aux_sym_2268 _ _).trans (max_le ih (by simp))

theorem aux_le_lem_1291 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using aux_le_lem_10243 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast aux_le_lem_10243 v (k + 1)

variable {n : ℕ} (L : MatrixSumStruct n)

theorem det_le_lem_19 : v.ν (aux_sym_9261 L K).det ≤ 1 := by
  have e : (aux_sym_9261 L K).det = (((aux_sym_9261 L ℤ).det : ℤ) : K) := (Int.cast_det (aux_sym_9261 L ℤ)).symm
  rw [e]; exact aux_le_lem_1291 v _

theorem aux_le_lem_6719 {c : ℕ} {b : ℝ} (ok : AuxNs149 L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_le_lem_19 v L
  have f := aux_le_lem_10243 v (2 * c).factorial
  have a0 := v.ν.nonneg (aux_sym_9261 L K).det
  have aux_sym_1305 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg aux_sym_1305 a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (aux_le_lem_10243 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem aux_lem_9299 {r : ℝ} {x : aux_sym_3583 n K} (aux_sym_6612 : 0 ≤ r) (hx : AuxNs34 v r x) : aux_sym_8736 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact aux_le_lem_93 _ aux_sym_6612 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (aux_le_lem_1291 v _) (v.ν.nonneg _) aux_sym_6612).trans (mul_one r).le

variable {v} in
theorem aux_lem_8244 {r s : ℝ} {A : aux_sym_5046 n K} (a : aux_sym_8736 v r A) (h : r ≤ s) : aux_sym_8736 v s A := fun p q => (a p q).trans h

variable {v} in
theorem aux_lem_17692 {r : ℝ} (aux_sym_6612 : 0 ≤ r) {A : aux_sym_5046 n K} (a : aux_sym_8736 v r A) (k : ℕ) : aux_sym_8736 v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (aux_lem_25994 : aux_sym_8736 v 1 (1 : aux_sym_5046 n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg aux_sym_6612 _) aux_sym_6612

variable [CharZero K]

variable {v} in
theorem aux_lem_12796 {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : aux_sym_5046 n K} (a : aux_sym_8736 v t A) :
    aux_sym_8736 v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem aux_eq_zero_lem_1232 {A : aux_sym_5046 n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem aux_sym_10870 {A w : aux_sym_5046 n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (aux_eq_zero_lem_1232 hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end h_step_50577

section h_step_1688
variable {n : ℕ} (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K]

def auxDef_5793 {n : ℕ} (_ : MatrixSumStruct n) (K : Type) : Type := aux_sym_3583 n K

instance h_step_56049 : AddCommGroup (auxDef_5793 L K) := inferInstanceAs (AddCommGroup (aux_sym_3583 n K))

instance h_step_44918 : LieRing (auxDef_5793 L K) :=
  { (inferInstance : AddCommGroup (auxDef_5793 L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : aux_sym_3583 n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : aux_sym_3583 n K)) (aux_sym_6671.L.aux_sym_5935 (L := L) (id x : aux_sym_3583 n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : aux_sym_3583 n K) (id z)
    lie_self := fun x => aux_sym_6671.L.aux_sym_6513 (L := L) x
    leibniz_lie := fun x y z => aux_sym_6671.L.aux_sym_211 (L := L) x y z }

instance h_step_9947 : Module K (auxDef_5793 L K) := inferInstanceAs (Module K (aux_sym_3583 n K))
instance h_step_36692 : LieAlgebra K (auxDef_5793 L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : aux_sym_3583 n K)
instance h_step_47876 : Module ℚ (auxDef_5793 L K) := inferInstanceAs (Module ℚ (aux_sym_3583 n K))

variable {L K}

theorem exp_lem_12 {y : aux_sym_3583 n K} (hy : IsNilpotent (ad L K y)) : aux_sym_6671.L.aux_sym_10576 L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (auxDef_5793 L K) (y : auxDef_5793 L K)
  have e : ∀ z : aux_sym_3583 n K, (D : Module.End K (auxDef_5793 L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (auxDef_5793 L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (auxDef_5793 L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : aux_sym_3583 n K), ((D : Module.End K (auxDef_5793 L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (auxDef_5793 L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : aux_sym_3583 n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := aux_eq_zero_lem_1232 hy
  have aux_sym_4200 : ∀ z : aux_sym_3583 n K, (IsNilpotent.exp (D : Module.End K (auxDef_5793 L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have h_step_41247 : (D : Module.End K (auxDef_5793 L K)) ^ n = 0 := LinearMap.ext fun (w : aux_sym_3583 n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum h_step_41247, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (auxDef_5793 L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : aux_sym_3583 n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (aux_sym_4200 w)
  have hl := (D.exp hD).map_lie (@id (auxDef_5793 L K) x) (@id (auxDef_5793 L K) (Pi.single j 1))
  exact (hx (⁅@id (auxDef_5793 L K) x, @id (auxDef_5793 L K) (Pi.single j 1)⁆ : auxDef_5793 L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : aux_sym_3583 n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end h_step_1688


section h_step_3988
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K]

def expDef_39 {y : aux_sym_3583 n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem mem_of_exp_lem_2 {y : aux_sym_3583 n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [aux_sym_6671.L.aux_eq_lem_14178]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [aux_sym_6671.L.aux_eq_lem_14178]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show aux_sym_6671.L.aux_sym_10576 L g.1
    rw [hg]; exact exp_lem_12 hy
  · show aux_sym_6671.L.aux_sym_10576 L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact exp_lem_12 hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact aux_sym_10870 hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact aux_sym_10870 hy' (hw (-y))

def ringHomDef_41 (k : GL (Fin n) K) : aux_sym_5046 n K →+* aux_sym_5046 n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end h_step_3988

theorem aux_lem_1069 : auxDef_9297 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨aux_sym_8407, hf⟩ := aux_le_lem_6719 v L ok
  have aux_sym_3389 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact mem_of_exp_lem_2 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have aux_sym_5150 : ad L K (k.1 *ᵥ y) = ringHomDef_41 k (ad L K y) := hk.aux_eq_lem_13733 k.mul_inv y
    refine ⟨by rw [aux_sym_5150]; exact hn.map (ringHomDef_41 k), ?_⟩
    rw [aux_sym_5150, ← IsNilpotent.map_exp hn (ringHomDef_41 k), ← hg]
    rfl
  · intro y hy
    refine ⟨expDef_39 hy, ⟨hy, rfl⟩, ⟨by rw [aux_sym_6671.L.aux_eq_lem_14178]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [aux_sym_6671.L.aux_eq_lem_14178]
    intro r aux_sym_6612 aux_sym_8370 hr
    have hA := aux_lem_9299 v L aux_sym_6612 hr
    show aux_sym_8736 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (aux_eq_zero_lem_1232 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (aux_sym_8736 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg aux_sym_3389 c) aux_sym_6612) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine aux_lem_8244 (aux_lem_12796 hq aux_sym_3389 (aux_lem_17692 aux_sym_6612 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_6612 aux_sym_8370 i) aux_sym_3389) aux_sym_6612
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_8407 hi') aux_sym_6612

end aux_sym_6671.aux_sym_6929
