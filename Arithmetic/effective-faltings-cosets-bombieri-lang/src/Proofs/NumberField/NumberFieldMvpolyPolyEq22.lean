module
public import Proofs.General.AuxLemmas939
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial AdmissibleAbsValues

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

private lemma poly_coeff_lem_17 {F : Type*} [Field F] {p : Polynomial F} {a : F}
    (ha : p.eval a = 0) :
    p.leadingCoeff * a ^ p.natDegree = -∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at ha
  linear_combination ha

private lemma poly_lt_of_eval_lem_2 {F : Type*} [Field F] {p : Polynomial F} (hp : p ≠ 0)
    {a : F} (ha : p.eval a = 0) : 0 < p.natDegree :=
  Polynomial.natDegree_pos_of_eval₂_root hp (RingHom.id F) ha fun _ h ↦ h

private lemma poly_finset_le_of_eval_lem_3 {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0) :
    v (p.leadingCoeff * a) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
  have aux_sym_8976 : 0 ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) :=
    Finset.sum_nonneg fun k _ ↦ v.nonneg _
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, map_mul]
  have hc := v.nonneg p.leadingCoeff
  rcases le_or_gt (v a) 1 with aux_sym_4153 | aux_sym_4153
  · nlinarith [v.nonneg a]
  have hd := poly_lt_of_eval_lem_2 hp ha
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤
      (∑ k ∈ Finset.range p.natDegree, v (p.coeff k)) * v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [poly_coeff_lem_17 ha, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k * a ^ k) := v.sum_le _ _
      _ ≤ ∑ k ∈ Finset.range p.natDegree, v (p.coeff k) * v a ^ (p.natDegree - 1) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [map_mul, map_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ aux_sym_4153.le (by have := Finset.mem_range.mp hk; omega)) (v.nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  have aux_sym_5406 : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [aux_sym_5406, ← mul_assoc] at hsum
  have := le_of_mul_le_mul_right hsum (by positivity)
  linarith

private lemma le_of_poly_lem_115 {F : Type*} [Field F] {v : AbsoluteValue F ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {p : Polynomial F} (hp : p ≠ 0) {a : F} (ha : p.eval a = 0)
    (hcoeff : ∀ k, v (p.coeff k) ≤ 1) :
    v (p.leadingCoeff * a) ≤ 1 := by
  have hc1 : v p.leadingCoeff ≤ 1 := by simpa [Polynomial.coeff_natDegree] using hcoeff p.natDegree
  have hc := v.nonneg p.leadingCoeff
  rw [map_mul]
  rcases le_or_gt (v a) 1 with aux_sym_4153 | aux_sym_4153
  · nlinarith [v.nonneg a]
  have hd := poly_lt_of_eval_lem_2 hp ha
  have hsum : v p.leadingCoeff * v a ^ p.natDegree ≤ v a ^ (p.natDegree - 1) := by
    calc v p.leadingCoeff * v a ^ p.natDegree = v (p.leadingCoeff * a ^ p.natDegree) := by
          rw [map_mul, map_pow]
      _ = v (∑ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k) := by
          rw [poly_coeff_lem_17 ha, AbsoluteValue.map_neg]
      _ ≤ ⨆ k : Finset.range p.natDegree, v (p.coeff k * a ^ (k : ℕ)) := aux_sym_6589.apply_sum_le
      _ ≤ _ := by
          have : Nonempty (Finset.range p.natDegree) := ⟨⟨0, Finset.mem_range.mpr hd⟩⟩
          refine ciSup_le fun k ↦ ?_
          have hk := Finset.mem_range.mp k.2
          rw [map_mul, map_pow]
          calc v (p.coeff k) * v a ^ (k : ℕ) ≤ 1 * v a ^ (p.natDegree - 1) :=
                mul_le_mul (hcoeff k) (pow_le_pow_right₀ aux_sym_4153.le (by omega)) (by positivity)
                  zero_le_one
            _ = _ := one_mul _
  have aux_sym_5406 : v a ^ p.natDegree = v a * v a ^ (p.natDegree - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [aux_sym_5406, ← mul_assoc] at hsum
  exact le_of_mul_le_mul_right (by simpa using hsum) (by positivity)

private lemma poly_finset_ne_zero_of_option_lem {σ F : Type} [IsEmpty σ] [Field F] {g : ℕ} {a : F}
    {y : σ → F} (h : aux_sym_6190 g fun o : Option σ ↦ o.elim a y) :
    ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval a q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ g := by
  classical
  obtain ⟨H, hH, ⟨-, h_step_38924⟩, h_step_35348⟩ := h
  let f : Option σ → Unit := fun _ ↦ ()
  have hf : Function.Injective f := by
    intro o o' _
    rcases o with _ | s
    · rcases o' with _ | s'
      · rfl
      · exact isEmptyElim s'
    · exact isEmptyElim s
  refine ⟨uniqueAlgEquiv ℤ Unit (rename f H), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (AlgEquiv.injective _)).mpr
      ((map_ne_zero_iff _ (rename_injective f hf)).mpr hH)
  · rw [Polynomial.aeval_def, eval₂_uniqueAlgEquiv (a := fun _ ↦ a), ← MvPolynomial.aeval_def,
      aeval_rename]
    have h_step_55675 : ((fun _ ↦ a) ∘ f) = fun o : Option σ ↦ o.elim a y := by
      funext o
      rcases o with _ | s
      · rfl
      · exact isEmptyElim s
    rw [h_step_55675]
    exact h_step_35348
  · calc ∑ k ∈ Finset.range _, ((uniqueAlgEquiv ℤ Unit (rename f H)).coeff k).natAbs
          = ∑ s ∈ (Finset.range _).image (Finsupp.single ()), ((rename f H).coeff s).natAbs := by
            rw [Finset.sum_image fun k _ k' _ hk ↦ Finsupp.single_injective () hk]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_uniqueAlgEquiv]
      _ ≤ ∑ s ∈ (rename f H).support, ((rename f H).coeff s).natAbs :=
            Finset.sum_le_sum_of_ne_zero fun s _ hs ↦
              mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, Int.natAbs_zero])
      _ ≤ 2 ^ g := (le_of_mvpoly_lem_15 f H).trans h_step_38924

private lemma le_of_poly_finset_lem_6 {F : Type*} [Field F] [CharZero F] {q : Polynomial ℤ}
    (hq : q ≠ 0) {a : F} (ha : Polynomial.aeval a q = 0) {B : ℝ}
    (hB : ∑ k ∈ Finset.range (q.natDegree + 1), ((q.coeff k).natAbs : ℝ) ≤ B)
    (v : AbsoluteValue F ℝ) :
    (v ((q.leadingCoeff : F) * a) ≤ B ∧ v (q.leadingCoeff : F) ≤ B) ∧
      (IsNonarchimedean v → v ((q.leadingCoeff : F) * a) ≤ 1 ∧ v (q.leadingCoeff : F) ≤ 1) := by
  set p := q.map (algebraMap ℤ F) with h_step_12248
  have hinj : Function.Injective (algebraMap ℤ F) := RingHom.injective_int _
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hq
  have hpa : p.eval a = 0 := by rw [h_step_12248, Polynomial.eval_map_algebraMap, ha]
  have aux_sym_8921 : p.natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective hinj q
  have hcoeff : ∀ k, p.coeff k = (q.coeff k : F) := fun k ↦ by simp [h_step_12248]
  have hlc : p.leadingCoeff = (q.leadingCoeff : F) := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, aux_sym_8921, hcoeff]
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) ≤ B := by
    rw [aux_sym_8921]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hB
    rw [hcoeff, ← v.apply_natAbs_eq]
    exact v.apply_nat_le_self _
  have hc : v p.leadingCoeff ≤ ∑ k ∈ Finset.range (p.natDegree + 1), v (p.coeff k) := by
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range p.natDegree) ↦ v.nonneg (p.coeff k)
    linarith
  rw [← hlc]
  refine ⟨⟨(poly_finset_le_of_eval_lem_3 v hp hpa).trans hsum, hc.trans hsum⟩, fun aux_sym_6589 ↦ ?_⟩
  have h_step_50793 : ∀ k, v (p.coeff k) ≤ 1 := fun k ↦ by
    rw [hcoeff]
    exact aux_sym_6589.apply_intCast_le_one (by simp) v.map_one (fun b ↦ v.map_neg b)
  exact ⟨le_of_poly_lem_115 aux_sym_6589 hp hpa h_step_50793,
    by simpa [Polynomial.coeff_natDegree] using h_step_50793 p.natDegree⟩

theorem finrank_card_le_of_number_field_lem {G : ℕ → ℕ} (h_step_26414 : AuxNs32.AuxNs454 G) {ι F : Type}
    [Fintype ι] [Field F] [NumberField F] {ρ : ι → MvPolynomial ι ℤ} {x : ι → F}
    {m : ℕ} (hx : mvpolyFinsetAevalDef_14 ∅ ρ x) (hρ : ∀ i, aux_sym_388 m (ρ i)) (hcard : Fintype.card ι ≤ m) :
    logHeight x ≤ (Fintype.card ι * G m : ℕ) * Module.finrank ℚ F := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, logHeight_zero]
    positivity
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hx0
  have : Nonempty ι := ⟨i₀⟩
  have : IsEmpty (∅ : Finset ι) := ⟨fun t ↦ Finset.notMem_empty _ t.2⟩
  have aux_sym_5102 : ∀ l, ∃ q : Polynomial ℤ, q ≠ 0 ∧ Polynomial.aeval (x l) q = 0 ∧
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k).natAbs ≤ 2 ^ G m := fun l ↦
    poly_finset_ne_zero_of_option_lem (h_step_26414 m ι F ∅ ρ x hcard (fun i _ ↦ hρ i) hx l)
  choose q hq h_step_14307 h_step_51483 using aux_sym_5102
  set B : ℝ := 2 ^ G m with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (by norm_num)
  let c : ι → F := fun l ↦ ((q l).leadingCoeff : F)
  have hc : ∀ l, c l ≠ 0 := fun l ↦
    Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hq l))
  have aux_sym_7917 := fun l ↦
    le_of_poly_finset_lem_6 (hq l) (h_step_14307 l) (B := B) (by rw [hB]; exact_mod_cast h_step_51483 l)
  set C := ∏ l, c l
  have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ hc l
  have hsplit : ∀ (v : AbsoluteValue F ℝ) i,
      v ((C • x) i) = v (c i * x i) * ∏ l ∈ Finset.univ.erase i, v (c l) := by
    intro v i
    have h_step_38903 : C = c i * ∏ l ∈ Finset.univ.erase i, c l :=
      (Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)).symm
    rw [Pi.smul_apply, smul_eq_mul, h_step_38903, ← map_prod, ← map_mul]
    congr 1
    ring
  have h_step_4221 : ∀ v : AbsoluteValue F ℝ, ⨆ i, v ((C • x) i) ≤ B ^ Fintype.card ι := by
    intro v
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    calc _ ≤ B * ∏ l ∈ Finset.univ.erase i, B :=
          mul_le_mul (aux_sym_7917 i v).1.1
            (Finset.prod_le_prod₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ (aux_sym_7917 l v).1.2)
            (Finset.prod_nonneg fun l _ ↦ v.nonneg _) (by positivity)
      _ = B ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
  have h_step_29258 : ∀ v ∈ nonarchAbsVal (K := F), ⨆ i, v ((C • x) i) ≤ 1 := by
    intro v aux_sym_6589
    have h_step_48820 := isNonarchimedean v aux_sym_6589
    refine ciSup_le fun i ↦ ?_
    rw [hsplit]
    exact (mul_le_mul ((aux_sym_7917 i v).2 h_step_48820).1
      (Finset.prod_le_one₀ (fun l _ ↦ v.nonneg _) fun l _ ↦ ((aux_sym_7917 l v).2 h_step_48820).2)
      (Finset.prod_nonneg fun l _ ↦ v.nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfin : ∏ᶠ v : nonarchAbsVal (K := F), ⨆ i, v.val ((C • x) i) ≤ 1 := by
    by_cases hf :
        Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := F) ↦ ⨆ i, v.val ((C • x) i)
    · rw [finprod_eq_prod _ hf]
      exact Finset.prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ ↦ h_step_29258 v.val v.prop
    · rw [finprod_of_infinite_mulSupport hf]
  have hmul : mulHeight x ≤ (B ^ Fintype.card ι) ^ totalWeight F := by
    rw [← mulHeight_smul_eq_mulHeight x hC, Height.mulHeight_eq (smul_ne_zero hC hx0)]
    calc _ ≤ (archAbsVal.map fun _ ↦ B ^ Fintype.card ι).prod * 1 :=
          mul_le_mul
            (Multiset.prod_map_le_prod_map₀ _ _
              (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ ↦ h_step_4221 v)
            hfin (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (Multiset.prod_map_nonneg fun v _ ↦ by positivity)
      _ = _ := by rw [mul_one, Multiset.map_const', Multiset.prod_replicate, totalWeight]
  have aux_sym_5417 := Real.log_le_log (mulHeight_pos x) hmul
  rw [hB, Real.log_pow, Real.log_pow, Real.log_pow, totalWeight_eq_finrank] at aux_sym_5417
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  rw [logHeight_eq_log_mulHeight]
  refine aux_sym_5417.trans ?_
  calc _ = ((Module.finrank ℚ F : ℝ) * Fintype.card ι * G m) * Real.log 2 := by ring
    _ ≤ ((Module.finrank ℚ F : ℝ) * Fintype.card ι * G m) * 1 :=
        mul_le_mul_of_nonneg_left h_step_11388 (by positivity)
    _ = _ := by push_cast; ring

end aux_sym_7037

end AuxNs3019.AuxNs4389
