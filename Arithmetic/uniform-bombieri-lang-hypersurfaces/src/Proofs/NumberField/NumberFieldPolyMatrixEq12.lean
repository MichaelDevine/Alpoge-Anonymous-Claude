module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma number_field_ring_hom_eq_of_finset_lem {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (S : Finset ℂ) (hS : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ ∀ s ∈ S, ∃ x : M, ιM x = s := by
  classical
  set P : Polynomial ℚ := ∏ s ∈ S, minpoly ℚ s with h_step_45036
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s hs => minpoly.ne_zero (hS s hs).isIntegral
  set q : Polynomial L := P.map (algebraMap ℚ L) with h_step_4024
  let : Algebra L ℂ := ι.toAlgebra
  have : NumberField q.SplittingField := NumberField.of_module_finite L q.SplittingField
  have : Algebra.IsAlgebraic L q.SplittingField := Algebra.IsAlgebraic.of_finite _ _
  let f : q.SplittingField →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, f.toRingHom, ?_,
    fun s hs => ?_⟩
  · ext x
    exact f.commutes x
  · have aux_sym_8036 : q.map (algebraMap L q.SplittingField) ≠ 0 :=
      Polynomial.map_ne_zero (Polynomial.map_ne_zero hP)
    obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits q).mem_range_of_isRoot aux_sym_8036 (i := f.toRingHom)
      (x := s) (by
        have key : (f.toRingHom.comp (algebraMap L q.SplittingField)).comp (algebraMap ℚ L) =
            algebraMap ℚ ℂ := RingHom.ext_rat _ _
        change Polynomial.eval s (Polynomial.map f.toRingHom (Polynomial.map
          (algebraMap L q.SplittingField) (P.map (algebraMap ℚ L)))) = 0
        rw [Polynomial.map_map, Polynomial.map_map, key, Polynomial.eval_map,
          ← Polynomial.aeval_def, h_step_45036, map_prod]
        exact Finset.prod_eq_zero hs (minpoly.aeval ℚ s))
    exact ⟨x, hx⟩

private lemma aux_lem_26700 (p : ℕ) [Fact p.Prime] : IsAlgebraic ℚ (zmodComplexDef_20 p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zmodComplexDef_20, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private lemma of_prime_lem_24 (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ aux_sym_540 p, x ∈ algebraicClosure ℚ ℂ := by
  intro x hx
  have hζ : IsAlgebraic ℚ ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) := aux_lem_26700 p
  have hle : aux_sym_540 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [aux_sym_540, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 hζ
  exact hle hx

private lemma matrix_zmod_lem_2 {p : ℕ} (g h : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec v) =
      ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  have := (Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))).symm
  simpa using this

private lemma matrix_zmod_eq_lem_4 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : g.1 * (g⁻¹).1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
  rw [matrix_zmod_lem_2]
  change ((g.1 * (g⁻¹).1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma matrix_zmod_eq_lem_18 {p : ℕ} (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) :
    ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) = v := by
  have h : (g⁻¹).1 * g.1 = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_mul, g.2, one_smul]
  rw [matrix_zmod_lem_2]
  change (((g⁻¹).1 * g.1).map ((↑) : ℤ → ZMod p)).mulVec v = v
  rw [h]
  simp

private lemma complex_of_zmod_prime_lem_2 (hT : AuxStruct167) (p : ℕ) [Fact p.Prime] (k : Fin 3)
    (v : Fin 2 → ZMod p) (aux_sym_6589 : v ≠ 0) (τ : ℍ) (hj : IsAlgebraic ℚ (aux_sym_10519 τ)) :
    IsAlgebraic ℚ ((aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p v τ) := by
  classical
  set E := algebraicClosure ℚ ℂ
  let ι' := {w : Fin 2 → ZMod p // w ≠ 0}
  let F : ι' → ℍ → ℂ := fun i σ => (aux_sym_3180 k p : ℂ) * zmodComplexDef_17 k p i.1 σ
  have aux_sym_4200 := fun i : ι' => hT.fld_1800 k p i.1 i.2
  choose β h_step_22992 h_step_49525 using aux_sym_4200
  let c : ι' → ℕ → E := fun i n => ⟨β i n, of_prime_lem_24 p _ (h_step_22992 i n)⟩
  have hact : ∀ (g : SL(2, ℤ)) (w : Fin 2 → ZMod p), w ≠ 0 →
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec w ≠ 0 := by
    intro g w hw h0
    apply hw
    rw [← matrix_zmod_eq_lem_18 g w, h0, Matrix.mulVec_zero]
  have h_step_3546 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm ι', ∀ i (σ : ℍ), F i (γ • σ) = F (e i) σ := by
    intro γ
    refine ⟨⟨fun i => ⟨((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩,
      fun i => ⟨(γ.1.map ((↑) : ℤ → ZMod p)).mulVec i.1, hact _ _ i.2⟩, fun i => ?_,
      fun i => ?_⟩, fun i σ => ?_⟩
    · ext1
      exact matrix_zmod_eq_lem_4 γ i.1
    · ext1
      exact matrix_zmod_eq_lem_18 γ i.1
    · simp only [F, Equiv.coe_fn_mk]
      rw [← hT.fld_2885 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec i.1) σ,
        matrix_zmod_eq_lem_4]
  have hsum : ∀ i (σ : ℍ), HasSum (fun n => algebraMap E ℂ (c i n) *
      Function.Periodic.qParam p σ ^ n) (Function.Periodic.qParam p σ ^ p * F i σ) :=
    fun i σ => (h_step_49525 i).2 σ
  have hesymm : ∀ n, (Finset.univ.val.map fun i => F i τ).esymm n ∈ E := by
    intro n
    obtain ⟨P, -, -, hP⟩ := hT.fld_2444 E ⊤ ι' F p p c (Fact.out : p.Prime).pos h_step_3546
      (fun _ _ => Submodule.mem_top) hsum n
    rw [hP τ]
    have h_step_34832 : aux_sym_10519 τ = algebraMap E ℂ ⟨aux_sym_10519 τ, mem_algebraicClosure_iff.2 hj⟩ := rfl
    rw [h_step_34832, Polynomial.aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  set s := Finset.univ.val.map fun i => F i τ
  set Q := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have h_step_28149 : Q ∈ Polynomial.lifts (algebraMap E ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ≤ Multiset.card s
    · rw [Multiset.prod_X_sub_C_coeff s hn]
      exact ⟨⟨(-1) ^ (Multiset.card s - n) * s.esymm (Multiset.card s - n),
        mul_mem (pow_mem (neg_mem (one_mem E)) (Multiset.card s - n)) (hesymm _)⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q', hQ'⟩ := Polynomial.mem_lifts Q |>.1 h_step_28149
  have hy : F ⟨v, aux_sym_6589⟩ τ ∈ Q.roots := by
    rw [Polynomial.roots_multiset_prod_X_sub_C]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  obtain ⟨h_step_17208, aux_sym_5102⟩ := Polynomial.mem_roots'.1 hy
  have halg : IsAlgebraic E (F ⟨v, aux_sym_6589⟩ τ) := by
    refine ⟨Q', fun h => h_step_17208 ?_, ?_⟩
    · rw [← hQ', h, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQ']
      exact aux_sym_5102
  exact halg.restrictScalars ℚ

private lemma complex_eq_of_matrix_det_lem_4 {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ} {l : ℕ}
    (hl : 0 < l) (aux_sym_6395 : A.det = l) (hA : aux_sym_9908 A τ₀ τ₀) :
    ∃ x ∈ finsetDef_423 l, ∃ g : SL(2, ℤ),
      ((g • τ₀ : ℍ) : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
  obtain ⟨-, hfix⟩ := hA
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hdet' : a * d - b * c = l := by rw [← aux_sym_6395, Matrix.det_fin_two]
  set aux_sym_6713 : ℤ := (Int.gcd a c : ℤ) with hg0
  have h_step_24396 : aux_sym_6713 ≠ 0 := by
    intro h
    have h' : Int.gcd a c = 0 := by omega
    obtain ⟨ha, hc⟩ := Int.gcd_eq_zero_iff.1 h'
    rw [ha, hc] at hdet'
    simp at hdet'
    omega
  have h_step_47645 : 0 < aux_sym_6713 := lt_of_le_of_ne (by positivity) (Ne.symm h_step_24396)
  obtain ⟨α, hα⟩ : aux_sym_6713 ∣ a := Int.gcd_dvd_left ..
  obtain ⟨h_step_24064, hγ⟩ : aux_sym_6713 ∣ c := Int.gcd_dvd_right ..
  set s := Int.gcdA a c
  set t' := Int.gcdB a c
  have h_step_20222 : aux_sym_6713 = a * s + c * t' := Int.gcd_eq_gcd_ab a c
  have hunit : α * s + h_step_24064 * t' = 1 := by
    apply mul_left_cancel₀ h_step_24396
    linear_combination -h_step_20222 - s * hα - t' * hγ
  set e := α * d - b * h_step_24064
  have hle : (l : ℤ) = aux_sym_6713 * e := by rw [← hdet', hα, hγ]; ring
  have h_step_1284 : 0 < e := by
    have : (0 : ℤ) < aux_sym_6713 * e := by rw [← hle]; exact_mod_cast hl
    exact pos_of_mul_pos_right this h_step_47645.le
  set m := s * b + t' * d
  set t := -(m / e)
  set r := m % e
  have hr : r = m + t * e := by rw [show r = m % e from rfl, Int.emod_def]; ring
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h_step_1284.ne'
  have aux_sym_8919 : r < e := Int.emod_lt_of_pos _ h_step_1284
  let g : SL(2, ℤ) := ⟨!![s - t * h_step_24064, t' + t * α; -h_step_24064, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hunit⟩
  have heN : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg h_step_1284.le
  have hrN : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmul : Int.gcd a c * e.toNat = l := by
    have : ((Int.gcd a c * e.toNat : ℕ) : ℤ) = l := by
      push_cast
      rw [heN, hle]
    exact_mod_cast this
  refine ⟨(Int.gcd a c, r.toNat, e.toNat), ?_, g, ?_⟩
  · have h1 : Int.gcd a c ≤ l := Nat.le_of_dvd hl ⟨_, hmul.symm⟩
    have h2 : e.toNat ≤ l := Nat.le_of_dvd hl ⟨_, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have h3 : r.toNat < e.toNat := by omega
    simp only [finsetDef_423, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, hmul, h3⟩
  · rw [coe_specialLinearGroup_apply]
    have h_step_28933 : (a : ℂ) = aux_sym_6713 * α := by exact_mod_cast hα
    have h_step_5382 : (c : ℂ) = aux_sym_6713 * h_step_24064 := by exact_mod_cast hγ
    have h_step_34533 : (aux_sym_6713 : ℂ) = a * s + c * t' := by exact_mod_cast h_step_20222
    have h_step_2550 : (r : ℂ) = (s * b + t' * d : ℤ) + t * (α * d - b * h_step_24064 : ℤ) := by exact_mod_cast hr
    have h_step_24115 : (α : ℂ) * s + h_step_24064 * t' = 1 := by exact_mod_cast hunit
    have heC : ((e.toNat : ℕ) : ℂ) = (α * d - b * h_step_24064 : ℤ) := by
      rw [← Int.cast_natCast, heN]
    have h_step_6266 : ((r.toNat : ℕ) : ℂ) = (r : ℂ) := by rw [← Int.cast_natCast, hrN]
    have h_step_46364 : ((Int.gcd a c : ℕ) : ℂ) = (aux_sym_6713 : ℂ) := by rw [hg0, Int.cast_natCast]
    have h_step_4042 : (a : ℂ) * τ₀ + b = (c * τ₀ + d) * τ₀ := hfix
    simp only [g, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [heC, h_step_6266, h_step_46364, h_step_2550]
    push_cast
    have h_step_26836 : ((α : ℂ) * d - b * h_step_24064) = (c * τ₀ + d) * (-h_step_24064 * τ₀ + α) := by
      linear_combination (-(h_step_24064 : ℂ)) * h_step_4042 + (τ₀ : ℂ) * h_step_24064 * h_step_28933 - (τ₀ : ℂ) * α * h_step_5382
    have h_step_27816 : (e : ℂ) = α * d - b * h_step_24064 := by simp only [e]; push_cast; ring
    have aux_sym_7719 : (e : ℂ) ≠ 0 := by exact_mod_cast h_step_1284.ne'
    have hden : (-(h_step_24064 : ℂ)) * τ₀ + α ≠ 0 := by
      intro h0
      apply aux_sym_7719
      rw [h_step_27816, h_step_26836, h0, mul_zero]
    have h_step_15972 : ((α : ℂ) * d - b * h_step_24064) ≠ 0 := by rw [← h_step_27816]; exact aux_sym_7719
    rw [div_eq_div_iff hden h_step_15972]
    have h_step_23860 : (aux_sym_6713 : ℂ) * τ₀ + ((s * b + t' * d) + t * (α * d - b * h_step_24064)) =
        (c * τ₀ + d) * ((s - t * h_step_24064) * τ₀ + (t' + t * α)) := by
      linear_combination (s - t * (h_step_24064 : ℂ)) * h_step_4042 + (τ₀ : ℂ) * h_step_34533 + t * τ₀ * h_step_24064 * h_step_28933
        - t * τ₀ * α * h_step_5382
    linear_combination ((s - t * (h_step_24064 : ℂ)) * τ₀ + (t' + t * α)) * h_step_26836 - (-(h_step_24064 : ℂ) * τ₀ + α) * h_step_23860

theorem number_field_matrix_ne_zero_of_prime_lem (hT : AuxStruct167) {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (ιM : M →+* ℂ),
      ιM.comp (algebraMap L M) = ι ∧ (∃ z : M, ιM z = zmodComplexDef_20 p) ∧
      ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l →
        aux_sym_9908 A τ₀ τ₀ → (∃ x : M, ιM x = aux_sym_10519 τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
          ∃ x : M, ιM x = aux_sym_3180 k p * zmodComplexDef_17 k p v τ₀ := by
  classical
  obtain ⟨F, -, h_step_44518, -, h_step_41251⟩ := hT.fld_2067 l hl
  have hF0 : F.map (Int.castRingHom ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int]
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at h_step_44518
    exact absurd h_step_44518 (by norm_num)
  set aux_sym_2504 := (F.map (Int.castRingHom ℂ)).roots.toFinset
  have h_step_24239 : ∀ z ∈ aux_sym_2504, IsAlgebraic ℚ z := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot] at hz
    have aux_sym_5944 : IsAlgebraic ℤ z := by
      refine ⟨F, fun h => hF0 (by rw [h, Polynomial.map_zero]), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact hz
    exact aux_sym_5944.extendScalars (algebraMap ℤ ℚ).injective_int
  have hj : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → aux_sym_9908 A τ₀ τ₀ →
      aux_sym_10519 τ₀ ∈ aux_sym_2504 := by
    intro τ₀ A aux_sym_6395 hA
    obtain ⟨x₀, hx₀, g, hg⟩ := complex_eq_of_matrix_det_lem_4 hl.pos aux_sym_6395 hA
    let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ₀ + x.2.1) / x.2.2)
    have aux_sym_2202 : ∀ x ∈ finsetDef_423 l, (pt x : ℂ) = (x.1 * τ₀ + x.2.1) / x.2.2 := by
      intro x hx
      simp only [finsetDef_423, Finset.mem_filter] at hx
      have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by
        rw [h, zero_mul] at hx; exact hl.ne_zero hx.2.1.symm
      have hd : 0 < x.2.2 := by omega
      have aux_sym_6739 : 0 < ((x.1 * τ₀ + x.2.1) / x.2.2 : ℂ).im := by
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
          zero_mul, add_zero, coe_im]
        positivity
      simp only [pt, ofComplex_apply_of_im_pos aux_sym_6739]
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hF0, Polynomial.IsRoot, h_step_41251 τ₀ pt aux_sym_2202]
    refine Finset.prod_eq_zero hx₀ ?_
    have : pt x₀ = g • τ₀ := UpperHalfPlane.ext (by rw [aux_sym_2202 x₀ hx₀, hg])
    rw [this, sub_eq_zero]
    exact (hT.aux_sym_1287.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩
  choose τr h_step_39992 using hT.aux_sym_1287.1
  set W : Finset ℂ := ((aux_sym_2504 ×ˢ (Finset.univ : Finset (Fin 3 × (Fin 2 → ZMod p)))).filter
    (fun t => t.2.2 ≠ 0)).image
      (fun t => (aux_sym_3180 t.2.1 p : ℂ) * zmodComplexDef_17 t.2.1 p t.2.2 (τr t.1))
  have h_step_29748 : ∀ z ∈ W, IsAlgebraic ℚ z := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨aux_sym_799, aux_sym_4050⟩ := Finset.mem_filter.1 ht
    refine complex_of_zmod_prime_lem_2 hT p t.2.1 t.2.2 aux_sym_4050 _ ?_
    rw [h_step_39992]
    exact h_step_24239 _ (Finset.mem_product.1 aux_sym_799).1
  obtain ⟨M, hM, h_step_28705, h_step_53199, ιM, h_step_54900, hS⟩ := number_field_ring_hom_eq_of_finset_lem ι
    (insert (zmodComplexDef_20 p) (aux_sym_2504 ∪ W)) (by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact aux_lem_26700 p
    rcases Finset.mem_union.1 hz with hz | hz
    · exact h_step_24239 z hz
    · exact h_step_29748 z hz)
  refine ⟨M, hM, h_step_28705, h_step_53199, ιM, h_step_54900, hS _ (Finset.mem_insert_self _ _),
    fun τ₀ A aux_sym_6395 hA => ⟨hS _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (hj τ₀ A aux_sym_6395 hA))), fun k v aux_sym_6589 => hS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ ?_))⟩⟩
  obtain ⟨g, hg⟩ := (hT.aux_sym_1287.2 (τr (aux_sym_10519 τ₀)) τ₀).1 (h_step_39992 _)
  have aux_sym_8036 : ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
    intro h0
    apply aux_sym_6589
    rw [← matrix_zmod_eq_lem_4 g v, h0, Matrix.mulVec_zero]
  refine Finset.mem_image.2 ⟨(aux_sym_10519 τ₀, k, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hj τ₀ A aux_sym_6395 hA, Finset.mem_univ _⟩, aux_sym_8036⟩, ?_⟩
  simp only
  rw [← hT.fld_2885 k p g (((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec v) (τr (aux_sym_10519 τ₀)),
    matrix_zmod_eq_lem_4, hg]

end AuxNs3019
