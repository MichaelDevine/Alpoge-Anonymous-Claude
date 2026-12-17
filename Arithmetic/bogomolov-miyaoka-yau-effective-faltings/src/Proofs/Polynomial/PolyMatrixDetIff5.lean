import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Proofs.NumberField.NumberFieldPlaceMvpolyMem6
import Proofs.Polynomial.PolyMatrixLinearMap4
import Proofs.Polynomial.PolyRingHomFinsetDefs2

open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs25
namespace AuxNs4304.AuxNs2639

open Polynomial Finset

variable {s n : ℕ} {f : Fin (s + 1) → ℤ}

variable (f) in
theorem aux_lem_4358 : ∃ P : ℤ[X], P.Monic ∧ P.natDegree = s + 1 ∧
    ∀ (A : Type) [CommRing A] (r : A), aeval r P = 0 ↔ r ^ (s + 1) = ∑ i, f i • r ^ i.1 := by
  have lt := degree_sum_fin_lt f
  refine ⟨X ^ (s + 1) - ∑ i, C (f i) * X ^ i.1, monic_X_pow_sub lt,
    natDegree_eq_of_degree_eq_some ?_, fun A _ r => ?_⟩
  · rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  · simp [sub_eq_zero]

theorem norm_sum_le_of_complex_lem_4 {z : ℂ} (h : z ^ (s + 1) = ∑ i, f i • z ^ i.1) :
    ‖z‖ ≤ (∑ i, (f i).natAbs + 1 : ℕ) := by
  by_contra! lt
  have one : 1 ≤ ‖z‖ := le_trans (by exact_mod_cast Nat.le_add_left _ _) lt.le
  have le : ‖z‖ ^ s * ‖z‖ ≤ ‖z‖ ^ s * (∑ i, (f i).natAbs : ℕ) := by
    rw [← pow_succ, ← norm_pow, h, Nat.cast_sum, mul_sum]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (Nat.lt_succ_iff.1 i.2)) (abs_nonneg _)
  have := le_of_mul_le_mul_left le (by positivity)
  rw [Nat.cast_succ] at lt
  linarith

theorem of_det_lem_26 {x : aux_sym_5890 f} (h : x.1.det ≠ 0) : IsUnit x := by
  obtain ⟨b, -, hb⟩ := aux_lem_44 (f := f)
  rwa [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← hb, Algebra.leftMulMatrix_apply,
    LinearMap.isUnit_toMatrix_iff, Algebra.lmul_isUnit_iff] at h

theorem alg_hom_exists_of_det_sum_lem (h : ∀ x ∈ finsetSumDef_4 f
    (AuxNs77.aux_sym_8086 ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) :
    ∃ ψ : aux_sym_5890 f →ₐ[ℚ] aux_sym_7787, Function.Injective ψ := by
  obtain ⟨P, monic, deg, zero⟩ := aux_lem_4358 f
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero aux_sym_7787 P (degree_ne_of_natDegree_ne (n := 0) (by
    omega))
  obtain ⟨ψ, -, hψ⟩ := alg_hom_eq_lem_17 ((zero aux_sym_7787 θ).1 hθ)
  have int : IsIntegral ℤ θ := ⟨P, monic, hθ⟩
  have m := minpoly.monic int
  have dvd := minpoly.isIntegrallyClosed_dvd int hθ
  obtain e | lt := ((natDegree_le_of_dvd dvd monic.ne_zero).trans_eq deg).eq_or_lt
  · have free := linearIndependent_pow (K := ℚ) θ
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int, m.natDegree_map, e] at free
    refine ⟨ψ, (injective_iff_map_eq_zero ψ).2 fun x hx => ?_⟩
    exact (aux_eq_lem_4250 x).symm.trans (sum_eq_zero fun i _ => smul_eq_zero_of_left
      (Fintype.linearIndependent_iff.1 free (x.1 · 0) ((hψ x).symm.trans hx) i) _)
  have bound (i : ℕ) : |(minpoly ℤ θ).coeff i| ≤ ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1) : ℕ) := by
    have := coeff_bdd_of_roots_le (Int.castRingHom ℂ) m (IsAlgClosed.splits _) lt.le (fun z hz =>
      norm_sum_le_of_complex_lem_4
      ((zero ℂ z).1 (aeval_eq_zero_of_dvd_aeval_eq_zero dvd (mem_aroots.1 hz).2))) i
    rw [max_eq_left (by exact_mod_cast Nat.le_add_left _ _), coeff_map, eq_intCast,
      Complex.norm_intCast] at this
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, mul_pow, mul_comm, Nat.cast_mul,
      Nat.cast_pow]
    exact this.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.choose_le_two_pow _ _)) (by
      positivity))
  obtain o | o := h _ (mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i : Fin (s + 1) =>
    AuxNs77.aux_mem_lem_1598 (x := (minpoly ℤ θ).coeff i) one_ne_zero (by
      simp) (bound i) (m.coeff_natDegree ▸ bound _)))
  · exact absurd ((sum_lem_32 _ ⟨_, lt⟩).symm.trans (congrArg (fun x : aux_sym_5890 f => x.1 _ 0) o))
      (Int.cast_ne_zero.2 (m.coeff_natDegree.trans_ne one_ne_zero))
  · refine absurd ?_ ((of_det_lem_26 o).map ψ).ne_zero
    rw [hψ, ← minpoly.aeval ℤ θ, aeval_eq_sum_range' lt, sum_range]
    simp only [sum_lem_32, Int.cast_smul_eq_zsmul]

theorem ring_hom_of_alg_hom_card_lem {B : ℕ} (card : #(aux_decl_108 f B) = s + 1) {ψ : aux_sym_5890 f →ₐ[ℚ] aux_sym_7787}
    (inj : Function.Injective ψ) :
    AuxNs1843 (aux_decl_108 f B) (ψ : aux_sym_5890 f →+* aux_sym_7787) := by
  classical
  have key (γ : RingAut aux_sym_7787) r (e : γ (ψ (aux_sym_196 f)) = ψ r) x : γ (ψ x) = ψ (aux_sym_114 r x) := by
    have (v : Fin (s + 1) → ℚ) : γ (ψ (∑ i, v i • aux_sym_196 f ^ i.1)) = ψ (∑ i, v i • r ^ i.1) := by
      simp only [map_sum, map_smul, map_rat_smul γ, map_pow, e]
    exact (congrArg (fun y => γ (ψ y)) (aux_eq_lem_4250 x)).symm.trans (this _)
  obtain ⟨P, monic, deg, zero⟩ := aux_lem_4358 f
  have val (φ : aux_sym_5890 f →+* aux_sym_7787) r (e : r ^ (s + 1) = ∑ i, f i • r ^ i.1) :
      (P.map (algebraMap ℤ aux_sym_7787)).eval (φ r) = 0 := by
    refine (eval_map_algebraMap _ _).trans ((zero aux_sym_7787 _).2 ?_)
    simp only [← map_pow, ← map_zsmul, ← map_sum, e]
  refine ⟨inj, fun γ => ?_, fun r hr => ?_⟩
  · by_contra! o
    have out : γ (ψ (aux_sym_196 f)) ∉ (aux_decl_108 f B).image ψ := fun k => by
      obtain ⟨r, hr, e⟩ := mem_image.1 k
      obtain ⟨x, hx⟩ := o r hr
      exact hx (key γ r e.symm x)
    refine (monic.map (algebraMap ℤ aux_sym_7787)).ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (cons _ _ out)
      (forall_mem_cons _ _ |>.2 ⟨val ((γ : aux_sym_7787 →+* aux_sym_7787).comp ψ) _ aux_lem_3189,
        forall_mem_image.2 fun r hr =>
        val ψ r (mem_filter.1 hr).2⟩) ?_)
    rw [monic.natDegree_map, card_cons, card_image_of_injective _ inj]
    omega
  obtain ⟨σ, e, hσ⟩ := alg_hom_eq_lem_17 (mem_filter.1 hr).2
  obtain ⟨γ, hγ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := ψ r) (y := ψ (aux_sym_196 f))
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _) (by
      rw [minpoly.algHom_eq ψ inj, ← e, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval,
        map_zero, map_zero])
  exact ⟨(hσ _).symm.trans e, γ.toRingEquiv, key _ r hγ⟩

theorem eq_of_poly_coeff_lem_8 {P : ℤ[X]} (P₀ : P ≠ 0) {z : aux_sym_7787} (hz : aeval z P = 0)
    {r : Fin P.natDegree → aux_sym_7787}
    (h : ∀ j ∈ range (P.natDegree + 1),
      ((∑ i : Fin (P.natDegree + 1), P.coeff i * j ^ i.1 : ℤ) : aux_sym_7787) =
      P.leadingCoeff * ∏ i, (j - r i)) : ∃ i, r i = z := by
  have e := eq_of_natDegree_lt_card_of_eval_eq (P.map (algebraMap ℤ aux_sym_7787))
    (C (P.leadingCoeff : aux_sym_7787) * ∏ i, (X - C (r i)))
    (f := fun j : Fin (P.natDegree + 1) =>
      ((j : ℕ) : aux_sym_7787)) (Nat.cast_injective.comp Fin.val_injective) (fun j => by
      simpa [eval_prod, aeval_eq_sum_range, sum_range] using h j (mem_range.2 j.2)) (by
      rw [Fintype.card_fin, Nat.lt_succ_iff]
      exact max_le natDegree_map_le ((natDegree_C_mul_le _ _).trans (by simp)))
  rw [← eval_map_algebraMap, e] at hz
  simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero, P₀, eq_comm (a := z)] using hz

variable {K : intermediateFieldDef_13} {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {H B : ℕ} {κ : Fin n → aux_sym_5890 f}
include table

theorem alg_hom_eq_of_sum_lem_2 {y : Fin n → aux_sym_7787} (y₀ : ∃ i, y i ≠ 0) (h : ∀ i j, y i * y j = ∑ k,
    T i k j • y k) :
    ∃ γ : aux_sym_7787 ≃ₐ[ℚ] aux_sym_7787, ∀ i, γ (y i) = β i := by
  have mul : ∀ a b, β.constr ℚ y (a * b) = β.constr ℚ y a * β.constr ℚ y b :=
    (LinearMap.map_mul_iff _).2
    (LinearMap.ext_basis β β fun i j => by
      simp [table, h, -zsmul_eq_mul, -Module.Basis.constr_apply_fintype])
  obtain ⟨i, y₀⟩ := y₀
  have one : β.constr ℚ y 1 = 1 :=
    mul_right_cancel₀ y₀ (by rw [← β.constr_basis ℚ y, ← mul, one_mul, one_mul])
  exact ⟨(AlgEquiv.ofBijective ((AlgHom.ofLinearMap _ one mul).liftNormal aux_sym_7787)
    (AlgHom.normal_bijective ℚ aux_sym_7787 aux_sym_7787 _)).symm,
    fun i => (AlgEquiv.symm_apply_eq _).2 ((β.constr_basis ℚ y i).symm.trans
      ((AlgHom.ofLinearMap _ one mul).liftNormal_commutes aux_sym_7787 (β i)).symm)⟩

theorem AuxNs55.ring_hom_eq_lem_46 (h : AuxNs55 T H B κ) :
    ∃ φ : aux_sym_5890 f →+* aux_sym_7787, AuxNs1843 (aux_decl_108 f B) φ ∧
    (∀ i, φ (κ i) = β i) ∧ ∀ z, AuxNs6547 H z → ∃ x ∈ finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), φ x = z := by
  obtain ⟨field, card, ⟨aux_sym_6518, mul⟩, split⟩ := h
  obtain ⟨ψ, inj⟩ := alg_hom_exists_of_det_sum_lem field
  obtain ⟨γ, hγ⟩ := alg_hom_eq_of_sum_lem_2 table (y := fun i => ψ (κ i))
    (aux_sym_6518.imp fun i => (map_ne_zero_iff ψ inj).2) fun i j => by
      simp only [← map_mul, mul, map_sum, map_zsmul]
  refine ⟨_, ring_hom_of_alg_hom_card_lem card (ψ := (γ : aux_sym_7787 →ₐ[ℚ] aux_sym_7787).comp ψ) (γ.injective.comp inj), hγ,
    fun z ⟨P, P₀, deg, small, hz⟩ => ?_⟩
  obtain ⟨r, hr, e⟩ := split _ (mem_range.2 (Nat.lt_succ_iff.2 deg)) (fun i => P.coeff i)
    (Fintype.mem_piFinset.2 fun i => mem_Icc.2 (by
      have := small i; omega)) (leadingCoeff_ne_zero.2 P₀)
  obtain ⟨i, hi⟩ := eq_of_poly_coeff_lem_8 P₀ hz (r := fun i => γ (ψ (r i))) fun j hj => by
    simpa only [map_intCast ψ, map_intCast γ, map_mul, map_prod, map_sub, map_natCast, Fin.val_last,
      coeff_natDegree] using congrArg (fun x => γ (ψ x)) (e j hj)
  exact ⟨_, Fintype.mem_piFinset.1 hr i, hi⟩

end AuxNs4304.AuxNs2639
