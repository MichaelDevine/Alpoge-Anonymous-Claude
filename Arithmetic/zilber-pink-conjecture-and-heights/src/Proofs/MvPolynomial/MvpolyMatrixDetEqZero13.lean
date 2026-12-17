import Proofs.Complex.ComplexMod17
import Proofs.MvPolynomial.MvpolyMatrixSubmodule66
import Proofs.Matrix.MatrixDetTraceEqZero10
import Proofs.MvPolynomial.MvpolyMatrixSubgroup17
import Proofs.MvPolynomial.MvpolyMatrixDet211
import Proofs.Matrix.MatrixDetRingHom42
import Proofs.Matrix.MatrixDetTraceNeZero

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace AuxNs1671.AuxNs5971
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_4730 aux_sym_6671.aux_sym_4730.Ab aux_sym_6671.aux_sym_2902.aux_sym_463
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_9406 aux_lem_3376 of_matrix_lem_127 aux_le_lem_373 aux_lem_13115 aux_sym_3452)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {n : ℕ}
theorem aux_lem_14101 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (κ : Type) [Fintype κ] (q : Fintype.card κ ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 2 aux_sym_6930, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  have hc := aux_sym_4729.H.aux_decl_80 (K := (Fintype.card κ).factorial) le_rfl (Fintype.card κ)
  refine ⟨(Fintype.card κ).factorial + Fintype.card κ, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun S X hX b h => ?_⟩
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
theorem aux_lem_28275 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (W K : aux_sym_5046 n ℤ) (q : n ≤ aux_sym_6930) (hC : ∀ p : Fin n × Fin n, max ‖W p.1 p.2‖ ‖K p.1 p.2‖ ≤ aux_sym_6930) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930,
    ∀ (τ : Type) (x : τ → aux_sym_5046 n ℤ) (B : ℝ), 2 ≤ B → (∀ i, aux_sym_5701 B (x i)) →
    (∀ u : aux_sym_5046 n ℚ, (∀ i, Commute (aux_sym_3395 (x i)) u) → (∀ z, (∀ i, Commute (aux_sym_3395 (x i)) z) → (u * (aux_sym_3395 W * zᵀ * aux_sym_3395 K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : aux_sym_5046 n ℤ), (∀ z, (∀ i, Commute (aux_sym_3395 (x i)) (aux_sym_3395 z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, aux_sym_4569 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  have q0 : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  replace q := (Fintype.card_fin n).trans_le q
  obtain ⟨c, aux_sym_1323, hc⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 3) (aux_lem_14101 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675 (j := 1)) (Fin n × Fin n) (by
    rw [Fintype.card_prod]
    exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))
  obtain ⟨c₁, aux_sym_1492, H⟩ := aux_sym_4729.H.aux_decl_580 (aux_sym_2859.Z.aux_lem_9389 (Fin n) aux_sym_6930 aux_sym_8675 q)
  obtain ⟨a, aux_sym_4257, ha⟩ : ∃ a ≤ aux_sym_4729.A 2 aux_sym_6930, ∀ B : ℝ, 2 ≤ B → 2 * Fintype.card (Fin n) * B ^ 1 ≤ B ^ a := ⟨2 * Fintype.card (Fin n) + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    aux_sym_4729.H.aux_decl_80 (by push_cast; exact le_rfl) _⟩
  obtain ⟨k, aux_sym_9620, hk⟩ : ∃ k ≤ aux_sym_4729.A 5 aux_sym_6930, ∀ B : ℝ, 2 ≤ B → Fintype.card (Fin n) * Fintype.card (Fin n) * aux_sym_6930 * aux_sym_6930 * B ^ ((a + 2) * c₁) ≤ B ^ k :=
    ⟨Fintype.card (Fin n) * Fintype.card (Fin n) * aux_sym_6930 * aux_sym_6930 + (a + 2) * c₁, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    aux_sym_4729.H.aux_decl_80 (by push_cast; exact le_rfl) _⟩
  refine ⟨(k + a + 1) * c, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675,
    fun τ x B hB hx nd => ?_⟩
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
theorem aux_le_lem_10546 (aux_sym_10256 : F.aux_sym_3740) {D : AuxStruct54} {R : ℕ} (z : aux_sym_4729.H.aux_sym_1382 D R) : ∃ c ≤ aux_sym_4729.A 15 R, AuxNs5875.R.auxDef_9877 D c := by
  obtain ⟨c, q, hc⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 15) (aux_lem_28275 (aux_sym_4729.AuxNs4961.aux_sym_7269 z.aux_sym_7269 (j := 6)) (aux_sym_9261 D.L ℤ).adjugate (aux_sym_9261 D.L ℤ) (aux_sym_4729.AuxNs4961.aux_sym_151 z.sz.1) fun p =>
    max_le (le_trans (show |(((aux_sym_9261 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| ≤ |(((aux_sym_9261 D.L ℤ).det * (aux_sym_9261 D.L ℤ).adjugate p.1 p.2 : ℤ) : ℝ)| by
      rw [Int.cast_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by
        exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℝ) D.mem))))) ((aux_sym_4729.H.G.aux_sym_5578 z).w _ _))
      ((aux_sym_4729.H.G.aux_sym_5578 z).2.1 _ _))
  refine ⟨c, q, fun U y N v n x B o _ hB hx st => ?_⟩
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
end AuxNs1671.AuxNs5971
namespace aux_sym_6671.aux_sym_4730.AuxNs1340
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.aux_sym_4730.Ab
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509 aux_sym_7129)
open aux_sym_6671.aux_sym_2902 (aux_sym_6519)
open aux_sym_6671.aux_sym_2902.aux_sym_5562 (aux_iff_lem_523 aux_eq_lem_12982)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs457)
open aux_sym_9078.aux_sym_6091.G (aux_lem_804 aux_lem_5066)
open AuxNs1671 (sumDef_94)
def auxDef_2323 (D : AuxStruct54) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : primeDef_73 => h D
def auxDef_11068 (D : AuxStruct54) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : F.aux_sym_3085 ∧ auxDef_12405 ∧ AuxNs1671.primeDef_188 => prime_ne_zero_lem_4 h.1 h.2.1 h.2.2 D
def auxDef_2975 (D : AuxStruct54) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : F.aux_sym_10759 ∧ F.AuxNs5713 ∧ auxDef_9569 => aux_le_lem_6685 h.1 h.2.1 h.2.2 D
variable {D : AuxStruct54} {c c₁ c₂ : ℕ}
theorem aux_lem_10522 (lv : F.aux_sym_3085) (aux_sym_4680 : aux_sym_4729.H.auxDef_9814 D c₁) (cg : AuxNs5875.R.auxDef_9877 D c₂) : auxDef_11068 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  refine fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh h_step_1658 hn hp st aux_sym_1850 aux_sym_10091 ne => ?_
  obtain ⟨b, n, w, -, hw, -, sp⟩ := aux_sym_4680 H σ σ' A y B hB hy sh h_step_1658
  obtain ⟨sub, e⟩ := aux_decl_33 hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (aux_le_lem_10351 hB _)) (fun i => aux_lem_804 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (aux_decl_24 lv F hs aux_sym_1850 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => aux_lem_11769 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (aux_mem_lem_1948 (sub ⟨i, rfl⟩))⟩)) aux_sym_10091 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem aux_lem_23887 (lv : F.aux_sym_3085) (eq : aux_sym_2883) (un : auxDef_10752) (rr : auxDef_11068 D c) : auxDef_2323 D c := by
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh aux_sym_6833 => ⟨fun h_step_1658 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := of_submonoid_lem_3 (ρ := ρ) gen
    have aux_sym_6682 : Stab (aux_sym_4596 b b) (auxDef_12358 ρ A) := mem_of_submodule_linear_map_lem_4 _ _ (aux_mem_lem_561
      (by rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => aux_sym_7454 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, aux_sym_1112, aux_sym_9946⟩ := (rr G _ ρ 𝒯 F s hs _ _ (aux_sym_10162 ρ A) 1 B U N v (s true - s false) hB (aux_lem_804 aux_lem_5066 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, h_step_1658 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => aux_eq_lem_12910 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (aux_sym_6682 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (aux_mem_lem_1948 aux_mem_lem_1661)
        rwa [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_sym_6328, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, aux_sym_6513, sub_zero] at k)).symm).resolve_left aux_sym_6833
    exact ⟨w, m, m0, m1, aux_sym_1112, fun l q hl => aux_sym_9946 l q (aux_mem_lem_1913 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : AuxNs262 (ρ false) (ρ false) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => mem_of_submonoid_lem_4 (top γ)
    have aux_sym_4629 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have aux_sym_9323 : Stab (aux_sym_4596 (s false) (s false)) (aux_decl_638 (ρ false) (ρ false) A (ρ false T).1.1) := mem_of_submodule_linear_map_lem_4 _ _ fun z hz => by
      obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := F.split
      rw [← aux_eq_lem_12910 _ _ Z Z]
      refine add_mem (aux_sym_619 _ st s hs _ (aux_mem_lem_1948 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := aux_eq_lem_2100 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [aux_sym_7014] at this
      simp only [aux_sym_4629]
      rw [aux_eq_lem_13019, congrArg (· * aux_sym_7674 _) this, mul_assoc, aux_decl_375, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - aux_sym_47 (ρ false T).1 (s false)) hB hT sh sh hn hp aux_sym_9323 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left aux_sym_6833).imp fun w ⟨m, m0, m1, aux_sym_1112, aux_sym_9946⟩ =>
        ⟨m, m0, m1, aux_sym_1112, fun l q hl => aux_sym_9946 l q ?_⟩
    · have m' : Commute (aux_sym_7674 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ aux_sym_3010 z from h _ (aux_mem_lem_1948 aux_mem_lem_1661))
      have := (h _ (aux_sym_9323 _ (aux_mem_lem_1948 aux_mem_lem_1661))).mul_left m'
      rw [aux_eq_lem_13019, sub_mul, mul_assoc (ad D.L ℝ _), aux_sym_3, mul_one, ← aux_eq_lem_2100 lv, ← aux_sym_6328] at this
      exact this
    · rw [mulVec_sub, aux_sym_6513, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (aux_sym_122.aux_sym_7798 (aux_decl_416 lv _) hn.1)).1 k
      have aux_sym_9569 : ∀ k : ℕ, s false = aux_sym_47 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (aux_sym_122.aux_sym_324 _).symm
        | succ k ih => rw [pow_succ, aux_sym_122.aux_sym_10662, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (aux_sym_9569 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [aux_sym_4629] using hl γ
theorem aux_lem_22788 (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_407 : aux_sym_4729.H.G.auxDef_10006 D c) : auxDef_2975 D (2 * c) := by
  refine fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, aux_sym_5555, ne, aux_sym_5336, aux_sym_9236, aux_sym_9307, z⟩ ha' hd hN hn => ?_
  have aux_sym_5420 : ∀ {U y}, D.aux_sym_5787 U y → D.aux_sym_7570 (aux_sym_6519 D U U) y := fun o => ⟨o.1, aux_lem_2648, aux_iff_lem_1866.2 o.2.2⟩
  have pf := ((aux_sym_5655 D V _).2 aux_sym_5555).2.1
  have m1 : V ≤ D.aux_decl_364 (s false) := aux_sym_5555.2 _ (aux_lem_32166 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    aux_iff_lem_1866.2 ((aux_iff_lem_339 p (aux_lem_4423 ha.1) _).1 (z a m))).trans (aux_decl_300 ha.1 ha.2))
  have o' := aux_lem_4423 ha'.1
  have m0 := (((aux_sym_5791 D U' _ o').2.1 _ (aux_lem_4423 (aux_sym_5420 o')) fun _ m => ⟨m.1, aux_sym_7129 (fun a q => aux_iff_lem_523.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (aux_decl_300 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (aux_sym_5420 hn).2.2 (aux_sym_5420 o').2.2⟩
  have aux_sym_1112 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have aux_sym_9946 : D.aux_decl_364 (τ false) ≤ aux_sym_6519 D W W := sInf_le (aux_sym_5420 (aux_sym_9307 τ hτ)).2
  obtain ⟨M, n1, aux_sym_6544⟩ := aux_sym_407 U' V _ N' hn aux_sym_5555.1 aux_sym_1112 (fun z q => aux_mem_lem_1698 pf le_rfl fun a h => aux_lem_28690 aux_sym_5555 (aux_sym_9307 s hs) aux_sym_5336 aux_sym_9236
    (aux_mem_lem_1698 pf aux_sym_5336 (fun a h => aux_sym_9946 (ha'.2 z q a (aux_sym_1112 h))) a h)) pf hd
  refine ⟨V, M, ne, aux_sym_5555, m1, aux_sym_6544, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end aux_sym_6671.aux_sym_4730.AuxNs1340
namespace aux_sym_6671.aux_sym_4730.AuxNs1340
open Matrix Complex aux_sym_6671.AuxStruct54 aux_sym_6671.H Filter Topology Metric aux_sym_6671.aux_sym_4730.aux_sym_5800
open MvPolynomial (eval)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 AuxNs1675 complexNormDef_29 aux_sym_1389 aux_sym_7136 AuxNs6603 AuxNs32 mvpolyComplexDef_27 aux_sym_7026 AuxNs457 aux_sym_907 auxDef_8998 aux_sym_4569 prime_exp_le_lem_3)
open aux_sym_9078.aux_sym_5475 (AuxNs14)
open aux_sym_6671.aux_sym_298 (AuxStruct92 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 aux_sym_5466 auxDef_2809 aux_sym_5458 complexDef_360)
open aux_sym_9078.aux_sym_6091.G (aux_lem_26520 exp_le_lem_26)
open AuxNs1671 (sumDef_94)
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
def auxDef_7778 (D : AuxStruct54) (c₀ : ℕ) := aux_sym_4729.AuxNs4961.aux_sym_2926 fun h : F.aux_sym_10759 ∧ F.AuxNs5713 ∧ auxDef_9569 ∧ aux_sym_2883 ∧ auxDef_4949 ∧ auxDef_144 ∧ auxDef_12405 ∧ primeDef_73 ∧ aux_sym_7279 =>
  aux_sym_62 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2 D c₀
variable {D : AuxStruct54} {c₀ c₁ c₂ c₃ c₄ h_step_17870 c1 c2 : ℕ}
theorem aux_lem_5119 (aux_sym_425 : auxDef_4949) (aux_sym_2347 : aux_sym_4729.H.auxDef_3109 D c₁) (aux_sym_10700 : auxDef_2323 D c₂) (fin : auxDef_2767 D ((c₁ + 1) * (c₁ + 1) * (c₁ + 1)) c₂ c₃)
    (en : auxDef_2975 D c₄) (aux_sym_10007 : aux_sym_4729.H.auxDef_11606 D c₀ h_step_17870) : auxDef_7778 D c₀ (c₃ + (h_step_17870 + 1) * c₄) := by
  refine fun g R d e _ _ h S Γ A a Y P hb s hs U N v K ha hp aux_sym_10448 => ?_
  have G := P.aux_sym_1573 aux_sym_425
  have hY := P.two
  have ms := aux_mem_lem_1889 (R := R) P.aux_sym_5928.1 hs
  have aux_sym_6833 : ¬ aux_sym_2857 (aux_sym_9687 R S) v (R.pt false s.2.1) := fun k => by
    obtain ⟨τ, hτ, U', N', h1, h2, h3, h4⟩ := aux_sym_10007 g R Γ _ A a Y G hb
    refine aux_sym_10448 (aux_lem_30828 ?_ (en _ _ (hY.trans (aux_le_lem_10351 hY h_step_17870)) _ ms τ hτ U N v U' N' ha hp k h1 h2
      (h3.trans (pow_le_pow_right₀ (by linarith) h_step_17870.le_succ)) (h4 _ ms)))
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _)
  have e0 := exp_le_lem_26 hY
  have l1 := aux_le_lem_10351 e0 c₁
  have aux_sym_1247 := l1.trans (aux_le_lem_10351 (e0.trans l1) c₁)
  have aux_sym_2187 := aux_sym_1247.trans (aux_le_lem_10351 (e0.trans aux_sym_1247) c₁)
  have m0 : ∀ j, R.pt j (a.β 0) ∈ D.X := (G.base.2.2.2 0 (mem_ball_self G.base.1.1)).2
  have sz := fun y m y' m' (q : Eqv D (Real.exp Y) y y') B (l : Real.exp Y ≤ B) =>
    ((((aux_sym_2347 y m).2 y' m').2 _ q).2 B (e0.trans l) l)
  have up : ∀ {B : ℝ}, Real.exp Y ≤ B → B ^ c₁ ≤ B ^ (c₁ + 1) := fun l => pow_le_pow_right₀ (by linarith) c₁.le_succ
  have aux_sym_2926 := fun j (γ : D.aux_sym_5807 3) q n => ((sz _ (m0 j) _ (aux_sym_9938 γ (m0 j)) q _ aux_sym_1247 n).2 _ γ.2 rfl).imp (aux_lem_4494 · (up aux_sym_1247))
    (aux_lem_4494 · (up aux_sym_1247))
  have s0 : AuxStruct242 (aux_sym_74 R Γ false) A _ := fun γ m => aux_sym_2926 false _ (P.eq γ m false) (hb.trans aux_sym_1247)
  obtain ⟨r1, r2⟩ := aux_sym_10700 Γ _ _ A _ G.aux_sym_425 G.gen (e0.trans aux_sym_2187) _ ms U N v (L.aux_lem_4423 ha.1) hp s0 aux_sym_6833
  have w : (Y + K) ^ c₃ ≤ (Y + K) ^ (c₃ + (h_step_17870 + 1) * c₄) :=
    pow_le_pow_right₀ (by linarith [K.cast_nonneg (α := ℝ)]) (Nat.le_add_right _ _)
  refine ⟨fun b aux_sym_9404 q ne => ?_, fun T q ne => ?_⟩
  · have s1 : AuxStruct242 (aux_sym_74 R Γ true) A _ := fun γ m => aux_sym_2926 true _ (P.eq γ m true) ((sz _ (aux_sym_9404.2 true) _ (m0 true) (aux_lem_7241 (q true)) _ l1
      ((sz _ (m0 false) _ (aux_sym_9404.2 true) (q false) _ le_rfl hb).1.trans (up le_rfl))).1.trans (up l1))
    obtain ⟨u, m, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := r1 s1 ⟨b, aux_sym_9404⟩ ne
    refine of_prime_lem_113 w (fun l p k => aux_lem_10240 (G := Γ) aux_sym_5270 _ (aux_sym_3657 l p) fun u z v' => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _)
      (k _ v' fun a => z ?_)) (fin Γ _ _ A 1 (fun γ => (R.ρ true γ * (R.ρ false γ)⁻¹).1.1) Y _ K m (fun γ => by rw [mul_one]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four true) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) (fun i j => le_trans (by
          rw [one_apply]; split_ifs <;> simp) (e0.trans aux_sym_2187)) s1 s0 aux_sym_5336 aux_sym_5555)
    obtain rfl : aux_sym_3555 l u = v' := by simpa using a 1
    exact a
  · have aux_sym_1120 := (aux_sym_2926 false _ q (hb.trans aux_sym_1247)).1
    obtain ⟨u, m, aux_sym_5270, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := r2 T aux_sym_1120 ne
    exact of_prime_lem_113 w (fun l p k => aux_lem_10240 (G := Γ) aux_sym_5270 _ (aux_sym_3657 l p) fun u z => aux_lem_26520 (fun _ x => x) (Nat.le_add_right _ _) (k _ _ z))
      (fin Γ _ _ A _ (fun γ => (R.ρ false (γ * T * γ⁻¹)).1.1) Y _ K m (fun γ => by rw [map_mul, map_mul, Subgroup.coe_inv Γ γ, map_inv]; rfl)
        (by rw [pow_mul, pow_mul]) G.gen (G.aux_sym_425.four false) (G.aux_sym_425.four false) hY (e0.trans aux_sym_2187) aux_sym_1120 s0 s0 aux_sym_5336 aux_sym_5555)
theorem aux_lem_32178 (lv : F.aux_sym_3085) (h1 : auxDef_1072 D c₀ c1) (h2 : auxDef_7778 D c₀ c2) (d : Type) [Fintype d] : AuxNs5875.R.auxDef_12266 D c₀ d ((c1 + 2) * c2 + 5) := by
  refine fun g R e _ X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 => ?_
  obtain ⟨r, y, n, β, aux_sym_5201, T, A, a, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 g R d e X h S Γ hX a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7
  refine ⟨r, y, n, β, aux_sym_5201, T, hP, fun s hs U N v K κ aux_sym_8407 aux_sym_6691 => or_iff_not_imp_left.2 fun aux_sym_4595 => ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6200 : 1 ≤ X + K := by linarith
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ aux_sym_6200 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ aux_sym_6200 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have cc : c2 ≤ (c1 + 2) * c2 + 5 := by nlinarith
  have H := fun i => h2 g _ _ e _ S Γ A a _ (hG.aux_sym_192 fun j => cond j (α * (κ i)⁻¹) α) hα s hs _ N _ K (aux_lem_4935 α aux_sym_8407)
    (Ab.aux_lem_212 (aux_decl_416 α) aux_sym_6691) fun k => aux_sym_4595 (aux_lem_30828 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ hX1 (by nlinarith)) (aux_sym_3653 α.1 (R.pt false s.2.1) ▸ aux_lem_28701 α⁻¹ k))
  have aux_sym_8738 : ∀ i z, aux_sym_47 (α * (κ i)⁻¹).1 (aux_sym_47 (κ i).1 z) = aux_sym_47 α.1 z := fun i z => (aux_sym_10662 _ _ _).trans (congrArg _ (aux_sym_3653 _ z))
  have p0 : 0 ≤ (X ^ c1 + K) ^ c2 := by positivity
  have A1 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => (∃ b, AuxNs6770 D (fun u => R.pt false (β i u).1) b ∧
      AuxNs6770 D (fun u => R.pt true (β i u).1) (aux_sym_47 (κ i).1 b)) → R.pt true s.2.1 ≠ aux_sym_47 (κ i).1 (R.pt false s.2.1) →
      aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w =>
        ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ true := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ⟨b, l1, aux_sym_1247⟩ => aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l => aux_lem_23433 α fun w k v' => ?_)
      ((H i).1 (aux_sym_47 α.1 b) ?_ ?_ fun z => ne ?_)
    · refine aux_lem_26520 (fun γ q => ?_) cc (k (aux_sym_3555 l (α * (κ i)⁻¹).1.1 * v' * aux_sym_3555 l (α * (κ i)⁻¹).1⁻¹.1))
      have := eq_of_zmod_lem_54 l α (α * (κ i)⁻¹) (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) q
      rw [show α * (κ i)⁻¹ * (R.ρ true γ * κ i * (R.ρ false γ)⁻¹) * α⁻¹ = α * (κ i)⁻¹ * R.ρ true γ * (α * (κ i)⁻¹)⁻¹ *
        (α * R.ρ false γ * α⁻¹)⁻¹ by group] at this
      exact this
    · have aux_sym_1771 : ∀ γ : D.aux_sym_5807 3, Continuous (aux_sym_47 γ.1) := fun γ => (L.aux_sym_7426 ℝ γ.1).mulVecLin.continuous_of_finiteDimensional
      refine ⟨mem_closure_of_tendsto (b := atTop) (f := fun (t : ℝ) j => aux_sym_47 (cond j (α * (κ i)⁻¹) α).1 (R.pt j (β i (t * I)).1))
        (tendsto_pi_nhds.2 fun j => ?_) ((eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
        ⟨_, (hP.aux_sym_1028 i).2 (t * I) (by simpa [AuxNs14] using ht), rfl⟩), fun _ => aux_sym_9938 α l1.1⟩
      cases j
      · exact ((aux_sym_1771 α).tendsto _).comp l1.2
      · have := ((aux_sym_1771 (α * (κ i)⁻¹)).tendsto _).comp aux_sym_1247.2
        rw [aux_sym_8738] at this
        exact this
    · rintro (_ | _)
      · exact aux_lem_27914 α ((hE i false).2 b l1)
      · have := aux_lem_27914 (α * (κ i)⁻¹) ((hE i true).2 _ aux_sym_1247)
        rw [aux_sym_8738] at this
        exact this
    · exact (aux_sym_3653 (α * (κ i)⁻¹).1 _).symm.trans ((congrArg _ (Eq.trans z (aux_sym_8738 i _).symm)).trans (aux_sym_3653 _ _))
  have A2 : ∀ i, aux_sym_10349 ((X ^ c1 + K) ^ c2) fun l => R.ρ false (T i) ≠ 1 → aux_sym_3574 {w | sumDef_94 D (R.pt false s.2.1) v w} l fun w =>
      ∀ v', aux_sym_907 K ((c1 + 2) * c2 + 5) fun γ : Γ => lam R l (aux_sym_3555 l w) v' (κ i) (T i) γ false := fun i => by
    refine aux_sym_10349.aux_lem_508 p0 fun ne => aux_sym_10349.mono le_rfl (fun l => aux_lem_23433 α fun w k _ => aux_lem_26520 (fun γ q => ?_) cc k) ((H i).2 (T i)
      ((congrArg (Eqv D _ _) (aux_eq_lem_6565 α _ _)).mpr (aux_lem_27914 α (hE i false).1)) fun z => ne ((MulAut.conj α).map_eq_one_iff.1 z))
    have := eq_of_zmod_lem_54 l α α (R.ρ false (γ * T i * γ⁻¹)) q
    rw [← aux_eq_lem_5339 l α.1.1, ← aux_eq_lem_5339 l (α.1.1 * w)] at this
    exact this
  refine of_prime_lem_113 ?_ (fun l p k => ?_) (aux_lt_lem_718 (n + n) (prime_exp_le_lem_3 _ _ A1 A2))
  · have := hP.card
    have e1 : (n : ℝ) * (2 * (X ^ c1 + K) ^ c2) ≤ (X + K) * ((X + K) ^ 3 * ((X + K) ^ (c1 + 2)) ^ c2) := by
      have : 2 ≤ (X + K) ^ 3 := le_trans (by linarith) (le_self_pow₀ aux_sym_6200 three_ne_zero)
      gcongr; linarith
    have e2 : ((n + n : ℕ) : ℝ) ≤ (X + K) ^ 2 := by push_cast; nlinarith
    have aux_sym_7858 := le_mul_of_one_le_right (a := (X + K) ^ 2 * (X + K) ^ 2) (by positivity) (one_le_pow₀ (n := c2) (one_le_pow₀ (n := c1 + 2) aux_sym_6200))
    calc _ ≤ 2 * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by
          linarith [mul_le_mul e2 e2 (by positivity) (by positivity)]
      _ ≤ (X + K) * ((X + K) ^ 4 * ((X + K) ^ (c1 + 2)) ^ c2) := by gcongr; linarith
      _ = _ := by rw [← pow_mul]; ring
  · obtain ⟨w, m, z⟩ := aux_lem_117 (ι := Fin n ⊕ Fin n) (P := Sum.elim _ _) p (by simpa using k.1)
      (Sum.forall.2 ⟨fun i => aux_lem_21005 fun a => aux_lem_21005 ((k.2 i).1 a), fun i => aux_lem_21005 (k.2 i).2⟩)
    exact ⟨w, m, fun i v' => ⟨fun a b => z (.inl i) a b v', fun a => z (.inr i) a v'⟩⟩
theorem aux_lem_17855 (lv : F.aux_sym_3085) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_3181 : aux_sym_298.auxDef_1825) (bp : aux_sym_9078.aux_sym_6091.mvpolyComplexDistDef_8) (two : aux_sym_9078.aux_sym_6091.auxDef_4554) (ind : aux_sym_9078.aux_sym_6091.auxDef_3543)
    (aux_sym_425 : auxDef_4949) (g1 : aux_sym_4729.H.aux_sym_10825) : AuxNs5875.R.auxDef_4500 := fun D R c₀ d _ z aux_sym_7933 => by
  have aux_sym_8675 := z.aux_sym_7269
  obtain ⟨⟨_, l1, eq⟩, ⟨_, aux_sym_1247, aux_sym_4680⟩, ⟨_, aux_sym_2187, gp⟩, -, -, ⟨_, aux_sym_6523, ch⟩, _, aux_sym_2344, aux_sym_10007⟩ := g1 D R c₀ z aux_sym_7933
  obtain ⟨_, aux_sym_3490, cg⟩ := AuxNs1671.AuxNs5971.aux_le_lem_10546 aux_sym_10256 z
  obtain ⟨_, h_step_23250, bp⟩ := aux_sym_4729.H.aux_decl_580 (bp R aux_sym_8675)
  obtain ⟨_, aux_sym_9088, two⟩ := aux_sym_4729.H.aux_decl_580 (two R aux_sym_8675)
  obtain ⟨_, aux_sym_6849, us⟩ := z.us
  have h_step_50066 := aux_sym_4729.AuxNs4961.det_le_lem_20 aux_sym_8675 z.sz
  have h_step_20968 := z.sz.1
  refine ⟨_, ?_, aux_lem_32178 lv (aux_lem_29939 aux_sym_3181 ind bp (aux_lem_4140 two) ch (aux_lem_1312 us) (aux_lem_18192 us) (aux_lem_25059 _ _ _))
    (aux_lem_5119 aux_sym_425 eq (aux_lem_23887 lv aux_sym_2347 aux_lem_16277 (aux_lem_10522 lv aux_sym_4680 cg)) (aux_sym_6191 aux_sym_4680 gp) (aux_lem_22788 aux_sym_5791 aux_sym_5655 (AuxNs2096.det_lem_52 D)) aux_sym_10007) d⟩
  clear eq aux_sym_4680 gp cg ch aux_sym_10007 bp two us
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
end aux_sym_6671.aux_sym_4730.AuxNs1340
