import Proofs.SchemesCurves.CoreArithmeticNs50CoeffExists14
import Proofs.SchemesCurves.SchemeOrdArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs50

open CoreArithmeticNs3662 IsLocalRing Submodule
open scoped Classical TensorProduct

theorem IsCoreArithmeticExistsPred22 {R S : Type} [CommRing R] [IsLocalRing R] {N r : ℕ} (x : S → Fin N → R) (CombinatoricsGraphNs772 : S → S → Prop)
    (h1 : ∀ p p', CombinatoricsGraphNs772 p p' → CombinatoricsGraphNs772 p' p ∧ ∃ u, ∀ j, residue R (x p j) = u * residue R (x p' j))
    (h2 : ∀ (a : Fin N → R) j, IsUnit (a j) → ∃ p, IsUnit (∑ j, a j * x p j)) (ν : Fin r → S)
    (h3 : ∀ l l', CombinatoricsGraphNs772 (ν l) (ν l') → l = l')
    (h4 : ¬LinearIndependent (ResidueField R) fun l j => residue R (x (ν l) j)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → S) (c : ι → R), (∀ q q', CombinatoricsGraphNs772 (p q) (p q') → q = q') ∧
      ∑ q, c q • x (p q) = 0 ∧ (∃ q, IsUnit (c q)) ∧ ∀ q, c q ∈ maximalIdeal R ∨ p q ∈ Set.range ν := by
  let v (p : S) (j : Fin N) := residue R (x p j)
  have top : span (ResidueField R) (.range v) = ⊤ := by
    by_contra n
    obtain ⟨f, linear_recurrence_eq_lem_96, f1⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    choose a ha using fun i => residue_surjective (f fun j => if i = j then 1 else 0)
    refine linear_recurrence_eq_lem_96 (LinearMap.ext fun y => (f.pi_apply_eq_sum_univ y).trans (Finset.sum_eq_zero fun j _ => ?_))
    rw [← ha, smul_eq_zero]
    refine .inr (by_contra fun k => ?_)
    obtain ⟨p, hp⟩ := h2 a j ((residue_ne_zero_iff_isUnit _).1 k)
    refine (residue_ne_zero_iff_isUnit _).2 hp (.trans ?_ (f1 (subset_span ⟨p, rfl⟩)))
    simp only [f.pi_apply_eq_sum_univ (v p), map_sum, map_mul, ha, smul_eq_mul, mul_comm, v]
  let U := span (ResidueField R) (.range (v ∘ ν))
  obtain ⟨κ, a, -, ha, hi⟩ := exists_linearIndependent' (ResidueField R) (U.mkQ ∘ v)
  have := hi.finite
  have := Fintype.ofFinite κ
  rw [Function.comp_assoc, Set.range_comp, Set.range_comp U.mkQ, ← map_span, ← map_span, top, Submodule.map_top,
    range_mkQ, U.map_mkQ_eq_top, ← span_union, ← Set.Sum.elim_range, ← Sum.comp_elim] at ha
  have small : ∀ w : Fin N → R, (∀ j, residue R (w j) = 0) → w ∈ maximalIdeal R • (⊤ : Submodule R _) := fun w h =>
    pi_eq_sum_univ w ▸ sum_mem fun j _ => smul_mem_smul ((residue_eq_zero_iff _).1 (h j)) mem_top
  have matrix_linear_mem_of_ideal_submodule_lem_2 : ⊤ ≤ span R (.range (x ∘ Sum.elim ν a)) := le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) fun y _ => by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (ha.ge (mem_top (x := fun j => residue R (y j))))
      choose c' e using fun q => residue_surjective (c q)
      refine add_sub_cancel (∑ q, c' q • x (Sum.elim ν a q)) y ▸ add_mem_sup
        (sum_mem fun q _ => smul_mem _ _ (subset_span ⟨q, rfl⟩)) (small _ fun j => ?_)
      rw [Pi.sub_apply, map_sub, ← congrFun hc j]
      simp [e, v, -Fintype.sum_sum_type]
  obtain ⟨g, g1, l, g2⟩ := Fintype.not_linearIndependent_iff.1 h4
  choose c e using fun l => residue_surjective (g l)
  obtain ⟨μ, m1, log_sum_prod_exists_lem⟩ := (mem_ideal_smul_span_iff_exists_sum _ _ _).1 (smul_mono_right _ matrix_linear_mem_of_ideal_submodule_lem_2
    (small (∑ l, c l • x (ν l)) fun j => by simpa [e] using congrFun g1 j))
  have out : ∀ b l, ¬CombinatoricsGraphNs772 (a b) (ν l) := fun b l k => have ⟨u, hu⟩ := (h1 _ _ k).2
    hi.ne_zero b ((Quotient.mk_eq_zero U).2 (show v (a b) ∈ U from
      (show v (a b) = u • v (ν l) from funext hu) ▸ smul_mem _ _ (subset_span ⟨l, rfl⟩)))
  refine ⟨_, inferInstance, Sum.elim ν a, Sum.elim c 0 - ⇑μ, ?_, ?_, ⟨.inl l, ?_⟩, ?_⟩
  · rintro (q | q) (q' | q') k
    · exact congrArg _ (h3 q q' k)
    · exact (out _ _ (h1 _ _ k).1).elim
    · exact (out _ _ k).elim
    · obtain ⟨u, hu⟩ := (h1 _ _ k).2
      exact congrArg _ (hi.eq_of_smul_apply_eq_smul_apply 1 u q q' one_ne_zero
        ((one_smul _ _).trans ((congrArg U.mkQ (show v (a q) = u • v (a q') from funext hu)).trans (map_smul _ _ _))))
  · rw [Finsupp.sum_fintype _ _ (by simp)] at log_sum_prod_exists_lem
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (.trans (by simp) log_sum_prod_exists_lem.symm)
  · rw [← residue_ne_zero_iff_isUnit, Pi.sub_apply, map_sub, (residue_eq_zero_iff _).2 (m1 _), sub_zero]
    exact e l ▸ g2
  · rintro (q | q)
    · exact .inr ⟨q, rfl⟩
    · exact .inl (sub_mem (zero_mem _) (m1 _))

theorem polynomialRingsDef_18 {O Q B M : Type} [CommRing O] [CommRing Q] [CommRing B] [Algebra O Q] [Algebra O B] [AddCommGroup M]
    [Module Q M] (π : B →ₐ[O] Q) (D : B →+ M) (h : ∀ a b, D (a * b) = π a • D b + π b • D a)
    (h0 : ∀ a, D (algebraMap O B a) = 0) : ∃ L : Q ⊗[O] B →+ M, ∀ τ b,
      L (τ * (1 ⊗ₜ b - π b ⊗ₜ 1)) = Algebra.TensorProduct.productMap (.id O Q) π τ • D b := by
  refine ⟨TensorProduct.liftAddHom ((smulAddHom Q M).compl₂ D) fun r a b => ?_, fun τ b => ?_⟩
  · simp [Algebra.smul_def, h, h0, smul_smul, mul_comm]
  induction τ with
  | tmul a c => simp [mul_sub, h, smul_smul]
  | add a c k l => rw [add_mul, map_add, k, l, map_add, add_smul]

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hL : LinearRecurrenceNs64) (X : Frame k K)
include hL

theorem matrix_linear_eq_lem_7612 (P : Place k K) (a : K) : P.suppSumProdDef 1 a ↔ a ∈ P.R.nonunits := by
  rw [P.R.mem_nonunits_iff_or, hL.val_fld_892]
  refine or_congr_right' fun h => ?_
  rw [P.matrix_linear_iff_lem_570 (inv_ne_zero h), P.artin_galois_eq_lem_9850 hL.val_eq_lem_308 h]
  omega

theorem polynomial_rings_exists_lem_18 (P : Place k K) : ∃ (z : K) (E : Derivation k K K), P.nat_deg_exists_lem z = 1 ∧ z ≠ 0 ∧ E z = 1 ∧
    (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 ∧ P.nat_deg_exists_lem (X.D z) = -X.K P := by
  have hz := P.matrix_linear_exists_lem_1188 hL.val_fld_3306
  obtain ⟨E, hE⟩ := hL.val_fld_2444 k K _ (Scheme.SchemesCurvesOrdNs.core_arithmetic_ne_lem_166 hL P hz)
  have h : ∀ f, X.D f = X.D P.polynomial_rings_exists_lem_18 * E f := fun f => by
    simpa using DFunLike.congr_fun (hL.val_fld_2134 k K E X.D _ hE) f
  refine ⟨_, E, hz, P.matrix_linear_ne_zero_lem_230 hL.val_fld_3306, hE, h, fun c => ?_, by rw [hL.val_fld_2682 k K X P _ hz, neg_neg]⟩
  simpa [c, X.hD] using h X.x

variable {X}

theorem artin_galois_mem_lem_154 {P : Place k K} {t a : K} (t0 : t ≠ 0) (ht : P.nat_deg_exists_lem t = -X.K P) (ha : a ∈ P.R) : X.D a / t ∈ P.R := by
  obtain ⟨z, E, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := polynomial_rings_exists_lem_18 hL X P
  rw [matrix_linear_mem_lem_616, mul_div_right_comm]
  exact mul_mem ((hL.val_fld_892 ..).2 (.inr (by rw [P.sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 polynomialRingsDef_754 t0, h_step_hyp_15942, ht, sub_self])))
    (Scheme.SchemesCurvesOrdNs.core_arithmetic_mem_lem_152 hL P matrix_linear_mem_lem_1776 E matrix_linear_ne_zero_lem_38 a ha)

theorem combinatoricsGraphDef_72 {ι : Type} [Fintype ι] {P : ι → Place k K} (hP : Function.Injective P) {t : ι → K} (t0 : ∀ q, t q ≠ 0)
    (ht : ∀ q, (P q).nat_deg_exists_lem (t q) = -X.K (P q)) (c : ι → k) {N : ℕ} {G : Fin N → K} (x : ι → Fin N → k)
    (hG : X.R (2 : ℕ) 0 ≤ span k (.range G)) (hx : ∀ q j, G j / t q ^ 2 - algebraMap k K (x q j) ∈ (P q).R.nonunits)
    (h0 : ∀ j, ∑ q, c q * x q j = 0) : ∃ f, (∀ P' ∉ Set.range P, P'.suppSumProdDef (X.K P') f) ∧ ∀ q, ∀ z ∈ (P q).R.nonunits,
      f * t q * z - algebraMap k K (c q) * (X.D z / t q) ∈ (P q).R.nonunits := by
  choose z E matrix_linear_mem_lem_1776 z0 _ _ polynomialRingsDef_754 h_step_hyp_15942 using fun q => polynomial_rings_exists_lem_18 hL X (P q)
  obtain ⟨f, f1, f2⟩ := (hL.core_arithmetic_eq_lem_1738 k K X (-X.K) (Finset.univ.image P)
    (Function.extend P (fun q => algebraMap k K (c q) * (X.D (z q) / z q) / t q ^ 2) 0)).2 fun φ h => by
      rw [Finset.sum_image hP.injOn]
      simp only [hP.extend_apply]
      replace h := hG (show φ ∈ X.R (2 : ℕ) 0 by
        rwa [Frame.R, neg_neg, one_smul, ← two_zsmul, ← add_zero (_ • _)] at h)
      induction h using span_induction with
      | mem _ h =>
        obtain ⟨j, rfl⟩ := h
        refine .trans (Finset.sum_congr rfl fun q _ => ?_) (h0 j)
        obtain ⟨a, b, d⟩ : t q ≠ 0 ∧ z q ≠ 0 ∧ X.D (z q) ≠ 0 := ⟨t0 q, z0 q, polynomialRingsDef_754 q⟩
        rw [hL.val_fld_2530 k K X _ _ _ (matrix_linear_mem_lem_1776 q), (P q).matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816]
        · convert (matrix_linear_eq_lem_7612 hL ..).2 (coeff_exists_lem_14 ((P q).prop_fld_770 (c q)) (hx q j)) using 1
          rw [map_mul]
          field_simp
        · convert (P q).matrix_linear_le_lem_176 hL.val_eq_lem_308 ((hL.val_fld_892 ..).1 (mul_mem ((P q).prop_fld_770 (c q)) ((core_arithmetic_eq_zero_lem_372 (hx q j)).2
            ((P q).prop_fld_770 _)))) (.inr ((P q).sum_prod_ne_zero_lem_10 hL.val_eq_lem_308 d b).ge) using 1
          · rw [matrix_linear_mem_lem_1776, h_step_hyp_15942, zero_add]
          · field_simp
      | zero => exact Finset.sum_eq_zero fun q _ => hL.val_fld_6264 k K X _ _ (.inl (mul_zero _))
      | add a b _ _ ha hb => simp only [mul_add, (hL.val_fld_5768 k K X _ _ _ 0).1, Finset.sum_add_distrib, ha, hb, add_zero]
      | smul a b _ hb => simp only [Algebra.smul_def, mul_left_comm _ (algebraMap k K a),
          (hL.val_fld_5768 k K X _ _ 0 a).2, ← Finset.mul_sum, hb, mul_zero]
  refine ⟨f, fun P' h => by simpa using f2 P' (by simpa using h), fun q y hy => ?_⟩
  obtain ⟨a, b⟩ : t q ≠ 0 ∧ z q ≠ 0 := ⟨t0 q, z0 q⟩
  have h1 := (P q).matrix_linear_le_lem_176 hL.val_eq_lem_308 (f1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))) (.inr (ht q).ge)
  have h2 := (P q).matrix_linear_le_lem_176 hL.val_eq_lem_308 ((matrix_linear_eq_lem_7612 hL ..).2 hy) (.inr ((P q).artin_galois_eq_lem_9850 hL.val_eq_lem_308 b).ge)
  rw [hP.extend_apply, Finsupp.neg_apply, neg_neg, add_neg_cancel, ← hL.val_fld_892] at h1
  rw [matrix_linear_mem_lem_1776, add_neg_cancel, ← hL.val_fld_892] at h2
  have h3 := X.D.leibniz (y * (z q)⁻¹) (z q)
  rw [inv_mul_cancel_right₀ b] at h3
  convert sub_mem (coeff_exists_lem_14 h1 hy) (coeff_exists_lem_14 (mul_mem ((P q).prop_fld_770 (c q)) (artin_galois_mem_lem_154 hL a (ht q) h2))
    ((matrix_linear_eq_lem_7612 hL ..).1 (.inr (matrix_linear_mem_lem_1776 q).ge))) using 1
  rw [h3, smul_eq_mul, smul_eq_mul]
  generalize X.D (y * _) = w
  field_simp
  ring

end Arithmetic2.Parshin.CoreArithmeticNs50
