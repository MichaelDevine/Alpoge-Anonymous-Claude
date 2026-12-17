import Proofs.Matrix.MatrixComplex25
import Proofs.Matrix.MatrixDetTrace49
import Proofs.Matrix.MatrixSubmoduleLinearMapMem3
import Proofs.Matrix.MatrixLinearMapLocalizationEq

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs5971
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_4730 aux_sym_6671.aux_sym_4730.Ab aux_sym_6671.aux_sym_2902.aux_sym_463
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_3376 of_matrix_lem_127 aux_le_lem_373 aux_lem_13115 aux_sym_3452)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : AuxStruct54}

theorem aux_sym_14 (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := aux_le_lem_373 (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, aux_sym_2616⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, aux_sym_5027, h_step_7997⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact aux_sym_5027 (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (h_step_7997 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert aux_sym_2616.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem aux_sym_8987 {R : Type} [CommRing R] (x s : aux_sym_5046 n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem aux_lem_30770 {R : Type} [CommRing R] (u x : aux_sym_5046 n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem aux_eq_lem_7136 (a b : aux_sym_5046 n ℤ) : aux_sym_3395 (a * b) = aux_sym_3395 a * aux_sym_3395 b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_sym_5846 (W K : aux_sym_5046 n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → aux_sym_5046 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, aux_sym_5701 B (x i)) →
    (∀ u : aux_sym_5046 n ℚ, (∀ i, Commute (aux_sym_3395 (x i)) u) → (∀ z, (∀ i, Commute (aux_sym_3395 (x i)) z) → (u * (aux_sym_3395 W * zᵀ * aux_sym_3395 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : aux_sym_5046 n ℤ), (∀ z, (∀ i, Commute (aux_sym_3395 (x i)) (aux_sym_3395 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, aux_sym_4569 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := aux_sym_14 (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := aux_sym_2859.Z.aux_sym_7014 (Fin n)
  obtain ⟨a, ha⟩ := aux_le_lem_373 (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := aux_le_lem_373 (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have aux_sym_8407 := one_le_two.trans hB
  let S : Set (aux_sym_5046 n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, aux_sym_5701 (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : aux_sym_5701 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact aux_lem_804 (aux_lem_3376 (aux_lem_9406 this (hx i)) (aux_lem_9406 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : aux_sym_5046 n ℚ, (∀ s ∈ S, (u * aux_sym_3395 s).trace = 0) ↔ ∀ i, Commute (aux_sym_3395 (x i)) u := fun u => by
    have e : ∀ i a b, (u * aux_sym_3395 (single a b 1 * x i - x i * single a b 1)).trace = (aux_sym_3395 (x i) * u - u * aux_sym_3395 (x i)) b a := fun i a b => by
      rw [← aux_lem_30770, aux_sym_3395, Matrix.map_sub _ Int.cast_sub, ← aux_sym_3395, ← aux_sym_3395, aux_eq_lem_7136, aux_eq_lem_7136, show aux_sym_3395 (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have aux_sym_10448 := (H (Submodule.span ℚ (aux_sym_3395 '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, aux_sym_1112⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (aux_sym_3395 (x i)) (aux_sym_3395 z)) ∧ aux_sym_5701 ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ aux_sym_8407 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ aux_sym_8407 (by omega))
    · exact (aux_lem_9406 (aux_lem_9406 (fun i j => (le_max_left _ _).trans (hC (i, j))) (of_matrix_lem_127 (aux_lem_804 h (aux_sym_2859.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ aux_sym_8407 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * aux_sym_3395 s).trace = 0 := fun s m => (aux_sym_8987 _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : aux_sym_5046 n ℚ, (of (Function.curry u) * (aux_sym_3395 W * zᵀ * aux_sym_3395 K)).trace = ((aux_sym_3395 K * of (Function.curry u) * aux_sym_3395 W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 ?_ (aux_sym_10448 fun y hy => aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [aux_eq_lem_7136, aux_eq_lem_7136]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => aux_sym_1112 l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← aux_sym_8987]
  · exact aux_lem_30770 w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def aux_sym_8755 (S v : aux_sym_5046 D.n R) : aux_sym_5046 D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem sum_eq_lem_789 (P Q v : aux_sym_5046 D.n R) : aux_sym_8755 D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : aux_sym_3583 D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, sum_eq_of_finset_lem_161]
    simp only [aux_sym_8511]
  simp only [aux_sym_8755, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem aux_eq_lem_9084 (c : R) (S v : aux_sym_5046 D.n R) : aux_sym_8755 D (c • S) v = c • aux_sym_8755 D S v := by
  simp only [aux_sym_8755, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem eq_of_ring_hom_lem_85 {S : Type} [CommRing S] (f : R →+* S) (P v : aux_sym_5046 D.n R) : (aux_sym_8755 D P v).map f = aux_sym_8755 D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [aux_eq_lem_15803, aux_sym_5248, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [aux_sym_8755, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem aux_eq_lem_14109 (g P : aux_sym_5046 n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem aux_eq_lem_7606 {g g' K : aux_sym_5046 D.n R} (h : aux_sym_10576 D.L g) (e : g * g' = 1) (k : K * aux_sym_9261 D.L R = 1) (P v : aux_sym_5046 D.n R) :
    aux_sym_8755 D (g * P * g' * K) (g * v * g') = g * aux_sym_8755 D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.aux_sym_9261 e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : aux_sym_5046 D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, sum_eq_lem_789, mul_one, ← mul_one (P * K), ← transpose_one, sum_eq_lem_789,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [aux_eq_lem_14109, h.aux_eq_lem_13733 e, ← b, ← b, ← h.aux_eq_lem_13733 e ((1 : aux_sym_5046 D.n R) i), ← transpose_one, ← aux_eq_lem_14109, mul_one]
end
theorem aux_sym_5119 : (aux_sym_9261 D.L ℚ)⁻¹ * aux_sym_9261 D.L ℚ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_7 D.mem).isUnit

theorem aux_lem_21920 (m0 : aux_sym_67) (aux_sym_5270 : K) (aux_sym_8975 : auxDef_10222) : auxDef_12089 := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (auxDef_13783 C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((aux_sym_5270 D u u' wf V V (aux_sym_8975 D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : aux_sym_3395 p' = aux_sym_3395 p := mulVec_injective (funext fun x => sub_eq_zero.1 (aux_le_lem_10687 hp ⟨sub_mem ((aux_iff_lem_1277.1 hp').2 x).1
    ((aux_iff_lem_1277.1 hp).2 x).1, by
      have := sub_mem ((aux_iff_lem_1277.1 hp).2 x).2 ((aux_iff_lem_1277.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (aux_iff_lem_1443 wf.c wf.c).1 c
  have k := aux_eq_lem_7606 wf.h wf.i (K := aux_sym_7848 (aux_sym_9261 D.L ℚ)⁻¹) (by rw [aux_eq_lem_9349, ← aux_eq_lem_11842, aux_sym_5119, aux_eq_lem_885]) (aux_sym_7848 (aux_sym_3395 p)) (aux_sym_7848 (aux_sym_3395 v))
  rw [c, this, (aux_iff_lem_1443 wf.c wf.c).1 (h σ u m), mul_assoc _ _ (aux_sym_41 u'), mul_assoc _ _ (aux_sym_41 u'), wf.i, mul_one, mul_one, ← aux_eq_lem_11842,
    ← show aux_sym_7848 _ = aux_sym_8755 D (aux_sym_7848 _) (aux_sym_7848 _) from eq_of_ring_hom_lem_85 (algebraMap ℚ aux_sym_7833) _ _] at k
  rw [aux_iff_lem_1443 wf.c wf.c, show aux_sym_3395 w = q • aux_sym_8755 D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem eq_of_det_lem_61 {K A A' : aux_sym_5046 n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : aux_sym_5046 n ℝ) :
    aux_sym_3452 K⁻¹ K ⁅A', u⁆ v = -aux_sym_3452 K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, aux_sym_9078.aux_sym_6091.G.eq_of_matrix_lem_443, aux_sym_9078.aux_sym_6091.G.eq_of_matrix_lem_443, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : aux_sym_5898 D.n} {y y' : aux_sym_3583 D.n ℝ} {N : ℕ} {p : aux_sym_5046 D.n ℤ} (hp : D.AuxNs244 V N p) {v z : aux_sym_5046 D.n ℝ}
include hp
theorem aux_sym_8686 (h : ∀ a ∈ aux_sym_4713 V, aux_sym_4596 a a z = 0) : aux_sym_3452 (aux_sym_9261 D.L ℝ)⁻¹ (aux_sym_9261 D.L ℝ) (aux_sym_8755 D (aux_sym_7674 p * (aux_sym_9261 D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (aux_sym_7674 p * _), ← transpose_one, sum_eq_lem_789, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [eq_of_det_lem_61 aux_sym_5271 (aux_eq_lem_351 _), aux_eq_lem_14109, show ⁅_, z⁆ = 0 from h _ (aux_decl_233 hp _), map_zero, neg_zero]
theorem aux_sym_233 (o : D.aux_sym_5787 V y) (h : aux_sym_8755 D (aux_sym_7674 p * (aux_sym_9261 D.L ℝ)⁻¹) v = 0) : ∀ a ∈ aux_sym_4713 V, aux_sym_4596 a a v = 0 := by
  have M := aux_sym_122.aux_lem_24295 o.1
  have k := (aux_sym_122.aux_sym_4841 o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : aux_sym_5046 D.n ℝ, B * Bᵀ = (D.aux_sym_6532 y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (aux_sym_7674 p) := sub_eq_zero.1 ((aux_iff_lem_339 hp o y).2 o.2.2)
  have c1 : aux_sym_2332 D.L y * aux_sym_7674 p = aux_sym_7674 p * aux_sym_2332 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : aux_sym_7674 p * B * (aux_sym_7674 p * B)ᵀ = (N : ℝ) • (aux_sym_7674 p * (D.aux_sym_6532 y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (aux_sym_7674 p)ᵀ mu, show (aux_sym_7674 p)ᵀ * _ = _ * aux_sym_7674 p from aux_sym_2364 hp o,
      mul_assoc (D.aux_sym_6532 y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show aux_sym_7674 p * aux_sym_7674 p = _ • aux_sym_7674 p from aux_sym_9366 hp o, smul_mul_assoc]
  have s := sum_eq_lem_789 (aux_sym_2332 D.L y * (aux_sym_7674 p * B)) (aux_sym_7674 p * B) v
  rw [mul_assoc, e, aux_eq_lem_6873 o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (aux_sym_2332 D.L y), aux_eq_lem_5418 k, mul_one,
    smul_neg, ← neg_smul, aux_eq_lem_9084, h, smul_zero] at s
  have s := congrArg (aux_sym_3452 (D.aux_sym_6532 y)⁻¹ (D.aux_sym_6532 y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.aux_sym_6532 y = -(D.aux_sym_6532 y * ad D.L ℝ (aux_sym_2332 D.L y *ᵥ b)) := fun b => by
    rw [(aux_lem_19859 k).aux_eq_lem_13733 (aux_eq_lem_5418 k), show D.aux_sym_6532 y = -(aux_sym_9261 D.L ℝ * aux_sym_2332 D.L y) from rfl, mul_neg, ← mul_assoc, aux_eq_lem_351]
    simp only [neg_mul, mul_assoc, ← mul_assoc (aux_sym_2332 D.L y) (aux_sym_2332 D.L y), aux_eq_lem_5418 k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, aux_eq_lem_14109 (aux_sym_2332 D.L y), eq_of_det_lem_61 mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((aux_sym_7674 p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (aux_lem_13115 M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((aux_sym_7674 p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (aux_lem_13115 M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((aux_sym_7674 p * B)ᵀ *ᵥ (D.aux_sym_6532 y *ᵥ a)) i • (aux_sym_7674 p * B)ᵀ i := by
    rw [mul_smul, ← aux_sym_838 hp o m, ← smul_mulVec, show aux_sym_9078.matrixDef_73 p = aux_sym_7674 p from rfl, ← nonsing_inv_mul_cancel_right _ (aux_sym_7674 p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [sum_eq_of_finset_lem_161, aux_sym_8511, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (aux_decl_421 hp).ne')
theorem aux_le_lem_171 (aux_sym_10256 : F.aux_sym_3740) {A : aux_sym_5898 D.n} (o : D.aux_sym_5787 A y) (o' : D.aux_sym_5787 A y') (t : D.AuxNs458 V y) (le : V ≤ A)
    (h : aux_sym_4713 A ⊓ D.pp y ≤ aux_sym_4713 V) : aux_sym_4713 A ⊓ D.pp y' ≤ aux_sym_4713 V := by
  have k := (aux_sym_122.aux_sym_4841 o.1).1
  have le' := aux_sym_2070.2 le
  have id : V ≤ V ⊓ aux_sym_6519 D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, aux_sym_5562.aux_iff_lem_523.2 fun x c => by
      rw [aux_sym_211]
      exact add_mem (t.1.2.1 _ (aux_sym_5562.aux_iff_lem_523.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (aux_sym_5562.aux_iff_lem_523.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine aux_eq_lem_7561.ge ⟨a, aux_lem_33201.2 fun φ => aux_sym_5562.aux_iff_lem_523.2 fun x m => ?_⟩
    have aux_sym_1112 := aux_sym_122.aux_mem_lem_2277 o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (aux_sym_8218 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 x) = 0 := by
      rw [mulVec_add, aux_eq_lem_12914 (x := ad D.L ℝ y *ᵥ aux_sym_8218 x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← eq_of_matrix_linear_map_lem_13, ← aux_eq_lem_11692, ← add_sub_cancel_right (aux_sym_8218 x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 x), aux_sym_6328, sub_mulVec]
    refine aux_lem_33201.1 (sub_mem (h ⟨aux_lem_13239 o.2.1 _ (add_mem (aux_sym_7515 m) aux_sym_1112) _ (le' a), _, (aux_sym_211 _ (aux_sym_8218 x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ aux_sym_8218 x) c).trans ?_⟩)
      (aux_lem_13239 t.1.2.1 _ (h ⟨aux_sym_1112, _, rfl⟩) _ a)) φ
    rw [z, aux_eq_zero_lem_1359, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D A y' o').2.2.1
  have aux_sym_8261 : ∀ b ∈ aux_sym_4713 V, ad D.L ℝ y' *ᵥ b ∈ aux_sym_4713 V := fun b m => by
    have := aux_iff_lem_1689.1 a2 b (le' m)
    rw [aux_eq_lem_10312, neg_eq_zero, aux_sym_6328, sub_mulVec, sub_eq_zero] at this
    exact this ▸ mem_of_submodule_lem_51 (fun x c w d => aux_sym_7515 (aux_sym_5562.aux_iff_lem_523.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - aux_sym_7674 p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have aux_sym_3055 : w ∈ aux_sym_4713 A := hw ▸ aux_sym_122.aux_mem_lem_2277 o' (sub_mem (Submodule.smul_mem _ _ (aux_sym_122.aux_mem_lem_2277 o' m)) (le' (aux_decl_233 hp _)))
  have aux_sym_2416 : ad D.L ℝ y *ᵥ w = 0 := aux_sym_115 t.1 (h ⟨aux_sym_122.aux_mem_lem_2277 o aux_sym_3055, _, rfl⟩) fun z c => by
    rw [aux_eq_lem_8861, hw, aux_eq_lem_8861, sub_dotProduct, smul_dotProduct, show (aux_sym_7674 p *ᵥ _) ⬝ᵥ _ = _ from aux_decl_287 hp _ (aux_sym_8261 _ (aux_sym_122.aux_mem_lem_2277 t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have aux_sym_9490 : w = 0 := by_contra fun z => by
    have u := (aux_sym_122.aux_lem_24295 o.1).dotProduct_mulVec_pos z
    have u' := (aux_sym_122.aux_lem_24295 o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, aux_sym_122.aux_lem_31129, aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [aux_sym_2416, mulVec_zero, smul_zero, add_zero] at u
    rw [aux_eq_lem_12914 o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [aux_sym_9490, mulVec_sub, mulVec_smul, aux_eq_lem_12914 o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((aux_sym_4713 V).smul_mem_iff (aux_decl_421 hp).ne').1 (hw ▸ aux_sym_8261 _ (aux_decl_233 hp _)))
end

theorem eq_of_linear_map_lem_22 (φ : ℝ →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (z : aux_sym_5046 n ℝ) : (aux_sym_4062 A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (eq_of_matrix_linear_map_lem_13 φ A (zᵀ j)) i
theorem eq_of_linear_map_lem_65 (φ : ℝ →ₗ[ℚ] ℚ) (A : aux_sym_5046 n ℚ) (z : aux_sym_5046 n ℝ) : (z * aux_sym_4062 A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact eq_of_linear_map_lem_22 φ Aᵀ zᵀ)
theorem aux_eq_lem_14906 (A : aux_sym_5046 n ℤ) : aux_sym_4062 (aux_sym_3395 A) = aux_sym_7674 A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → aux_sym_5046 D.n ℤ} {y a : aux_sym_3583 D.n ℝ} {z : aux_sym_5046 D.n ℝ}
theorem aux_lem_9587 (h : ∀ i, Commute (aux_sym_7674 (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (aux_sym_3395 (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← eq_of_linear_map_lem_22, ← eq_of_linear_map_lem_65, aux_eq_lem_14906, (h i).eq]
theorem aux_lem_7364 {u : aux_sym_5046 D.n ℚ} (h : ∀ i, Commute (aux_sym_3395 (x i)) u) (i : τ) : Commute (aux_sym_7674 (x i)) (aux_sym_4062 u) := by
  rw [Commute, SemiconjBy, ← aux_eq_lem_14906, ← aux_eq_lem_15563, ← aux_eq_lem_15563, (h i).eq]
theorem aux_eq_lem_9356 (h : ∀ i, Commute (aux_sym_7674 (x i)) z) : ∀ u ∈ submoduleDef_133 (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (mem_of_submodule_linear_map_lem_4 (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem aux_lem_24297 {g g' : aux_sym_5046 D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * aux_sym_7674 (x i) * g' ∈ submoduleDef_133 (Set.range x)) (h : ∀ i, Commute (aux_sym_7674 (x i)) z) (i : τ) :
    Commute (aux_sym_7674 (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (aux_eq_lem_9356 h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def aux_decl_340 : Submodule ℝ (aux_sym_3583 D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (aux_sym_7674 (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [aux_eq_zero_lem_1359, zero_lie]
  add_mem' u v z h := by rw [aux_sym_5935, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [aux_sym_8511, smul_lie, u z h, smul_zero]
variable (x) in
def aux_sym_1895 : aux_sym_5898 D.n := ((aux_decl_340 x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem aux_iff_lem_1457 : a ∈ aux_sym_4713 (aux_sym_1895 x) ↔ a ∈ aux_decl_340 x := ⟨fun h => aux_lem_31391.2 (fun _ h => h) h, fun h => aux_lem_33201.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (aux_lem_7364 (aux_lem_9587 c ψ))))
    simp only [eq_of_linear_map_lem_22, eq_of_linear_map_lem_65, ← e] at this
    change (ad D.L ℝ (aux_sym_8218 (φ ∘ a)) * z - z * ad D.L ℝ (aux_sym_8218 (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, aux_eq_lem_11692, eq_of_linear_map_lem_22, eq_of_linear_map_lem_65, this, sub_self, Matrix.zero_apply]⟩
theorem aux_mem_lem_1061 (s : ∀ z, (∀ i, Commute (aux_sym_7674 (x i)) z) → ∀ i, Commute (aux_sym_7674 (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ aux_decl_340 x) : ad D.L ℝ y *ᵥ a ∈ aux_decl_340 x :=
  fun z c => by rw [aux_eq_lem_5927, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem aux_lem_4308 (m : y ∈ D.X) (st : Stab (aux_sym_4596 y y) (Set.range x)) : D.aux_sym_5787 (aux_sym_1895 x) y :=
  ⟨m, fun u h w k => show aux_sym_8218 _ ∈ aux_decl_340 x from aux_eq_lem_7051 u w ▸ aux_mem_lem_1061 (fun z c i => (show ⁅ad D.L ℝ (aux_sym_8218 u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => aux_iff_lem_1457.2 (aux_mem_lem_1061 (fun z c i => by
      have e := aux_eq_lem_9356 c _ (st _ (aux_mem_lem_1948 ⟨i, rfl⟩))
      have f := (c i).eq
      rw [aux_eq_lem_13019] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem aux_lem_951 (aux_sym_10256 : F.aux_sym_3740) : primeDef_188 := fun D => by
  obtain ⟨c, hc⟩ := aux_sym_5846 (aux_sym_9261 D.L ℤ).adjugate (aux_sym_9261 D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := aux_lem_4308 o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ aux_sym_4713 (aux_sym_1895 x) ⊓ D.pp y ≤ aux_sym_4713 V ∧ ∀ U', D.Sub U' → aux_sym_4713 (aux_sym_1895 x) ⊓ D.pp y ≤ aux_sym_4713 U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ aux_sym_4713 (aux_sym_1895 x) ⊓ D.pp y ≤ aux_sym_4713 U'}, aux_lem_26039 fun _ => And.left, fun x a => aux_iff_lem_1676.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.AuxNs458 V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ aux_sym_4713 V, a ∈ aux_decl_340 x := fun a m => aux_iff_lem_1457.1 (aux_sym_2070.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨aux_iff_lem_1457.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (aux_sym_10256 D V y t.1).1
  obtain ⟨p, hp⟩ := aux_exists_lem_143 d
  have δ0 : ((aux_sym_9261 D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℝ) D.mem)
  have h_step_35953 : ∀ u z : aux_sym_5046 D.n ℝ, (u * (aux_sym_7674 (aux_sym_9261 D.L ℤ).adjugate * zᵀ * aux_sym_7674 (aux_sym_9261 D.L ℤ))).trace =
      (aux_sym_9261 D.L ℤ).det * aux_sym_3452 (aux_sym_9261 D.L ℝ)⁻¹ (aux_sym_9261 D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (aux_sym_7674 (aux_sym_9261 D.L ℤ).adjugate) aux_sym_5271, show aux_sym_7674 _ * aux_sym_9261 D.L ℝ = _ from (aux_eq_lem_1406 _ (aux_sym_9261 D.L ℤ)).symm,
      adjugate_mul, show aux_sym_7674 (_ • 1) = _ • aux_sym_7674 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, aux_eq_lem_15978, aux_sym_9078.aux_sym_6091.G.eq_of_matrix_lem_443]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have aux_sym_2158 : aux_sym_4062 (aux_sym_8755 D (aux_sym_3395 p * (aux_sym_9261 D.L ℚ)⁻¹) (aux_sym_3395 v)) = aux_sym_8755 D (aux_sym_7674 p * (aux_sym_9261 D.L ℝ)⁻¹) (aux_sym_7674 v) := by
    rw [inv_eq_left_inv (show aux_sym_4062 (aux_sym_9261 D.L ℚ)⁻¹ * aux_sym_9261 D.L ℝ = 1 by
      rw [show aux_sym_9261 D.L ℝ = aux_sym_4062 (aux_sym_9261 D.L ℚ) from (aux_eq_lem_14906 (aux_sym_9261 D.L ℤ)).symm, ← aux_eq_lem_15563, aux_sym_5119, aux_eq_lem_4667]), ← aux_eq_lem_14906, ← aux_eq_lem_14906, ← aux_eq_lem_15563]
    exact eq_of_ring_hom_lem_85 (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, aux_sym_1112⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := aux_eq_lem_5418 (aux_sym_122.aux_sym_4841 o.1).1
    have f := aux_sym_198 (δ := 1) ((nonsing_inv_mul _ aux_sym_5271).trans (one_smul _ _).symm) o.1 (aux_sym_4062 u) (aux_sym_4062 u)
    have q := aux_lem_24297 k (fun i => aux_mem_lem_1355 o.1 st (aux_mem_lem_1948 ⟨i, rfl⟩)) (aux_lem_7364 a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (aux_lem_13115 (aux_sym_122.aux_lem_24295 o.1).inv (aux_sym_122.aux_lem_24295 o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((h_step_35953 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (aux_lem_9587 q ψ))))
    rw [← transpose_map, ← eq_of_linear_map_lem_22, ← eq_of_linear_map_lem_65, ← eq_of_linear_map_lem_22, aux_eq_lem_14906, aux_eq_lem_14906]
    exact map_sum ψ _ _
  generalize hC : aux_sym_8755 D (aux_sym_3395 p * (aux_sym_9261 D.L ℚ)⁻¹) (aux_sym_3395 v) = C at aux_sym_2158
  obtain ⟨r, w, e⟩ := AuxNs2056.aux_sym_168 fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (aux_sym_233 hp t.1 (aux_sym_2158.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have aux_sym_8790 : aux_sym_3395 (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, aux_sym_8790.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((aux_sym_1112 l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => aux_lem_2473 (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← trace_eq_lem_80, show aux_sym_9078.matrixDef_73 _ = _ from aux_eq_lem_1406 _ _, aux_eq_lem_1406, aux_eq_lem_1406, show aux_sym_7674 zᵀ = (aux_sym_7674 z)ᵀ from rfl, h_step_35953, ← aux_eq_lem_14906 (of _), aux_sym_8790,
    show aux_sym_4062 (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • aux_sym_4062 C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, aux_sym_2158,
    aux_sym_8686 hp fun a m => h5 a m _ (aux_eq_lem_14906 z ▸ aux_lem_7364 q), smul_zero, mul_zero, Int.cast_zero]

theorem aux_lem_27257 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6849 : F.aux_sym_11004) : auxDef_7881 := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.AuxNs458 V y → D.AuxNs458 (V.map (aux_sym_5088 γ).mulVecLin) (aux_sym_47 γ y) := fun V t =>
    aux_sym_122.aux_eq_lem_9447 γ ▸ (aux_sym_6849 D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : aux_sym_5898 D.n, V.map (aux_sym_5088 γ).mulVecLin ≤ V → V.map (aux_sym_5088 γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (aux_eq_lem_10532 γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := aux_lem_4308 t.1.1 st
    have le : V ≤ aux_sym_1895 x := t.2 _ o.2.1 fun a k => aux_iff_lem_1457.2 ((h a k.2).1 k.1)
    have e := eq (aux_sym_1895 x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (aux_sym_7426 ℝ γ * · * aux_sym_7426 ℝ γ⁻¹) (show ⁅ad D.L ℝ (aux_sym_8218 a), aux_sym_7426 ℝ γ⁻¹ * z * aux_sym_7426 ℝ γ⁆ = 0 from k _ (aux_lem_24297 (aux_eq_lem_10532 γ).2 (fun i => by
        have := s i
        rwa [aux_eq_lem_1406, aux_eq_lem_1406] at this) c))
      change ⁅ad D.L ℝ (aux_sym_8218 (aux_sym_5088 γ *ᵥ a)), z⁆ = 0
      rw [AuxNs2056.aux_eq_lem_12821, show aux_sym_47 γ (aux_sym_8218 a) = aux_sym_7426 ℝ γ *ᵥ aux_sym_8218 a from rfl, aux_sym_10576.aux_eq_lem_13733 (aux_eq_lem_13218 g) (aux_eq_lem_10532 γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (aux_sym_7426 ℝ γ) (aux_sym_7426 ℝ γ⁻¹), (aux_eq_lem_10532 γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (aux_sym_10256 D V y t.1).1
    obtain ⟨p, hp⟩ := aux_exists_lem_143 d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (aux_sym_2070.2 ((Submodule.map_mono le).trans e.le))).trans
      (aux_le_lem_171 hp aux_sym_10256 o (e ▸ (aux_sym_122.aux_sym_79 lv aux_sym_6849 g o).1) t le fun a k => (h a k.2).2 (aux_iff_lem_1457.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, aux_lem_212 g hp, show aux_sym_3395 _ = q • aux_sym_8755 D (aux_sym_3395 _ * _) (aux_sym_3395 _) from ?_⟩
    simp only [aux_eq_lem_7136]
    rw [aux_eq_lem_7606 (aux_eq_lem_13218 g) (aux_eq_lem_10532 γ).1 aux_sym_5119, show aux_sym_3395 w = q • aux_sym_8755 D _ _ from e, mul_smul_comm, smul_mul_assoc]
end AuxNs1671.AuxNs5971
