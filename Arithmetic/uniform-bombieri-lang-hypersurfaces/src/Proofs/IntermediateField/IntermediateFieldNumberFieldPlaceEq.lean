import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G.IntermediateFieldNumberFieldNs39

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K] [NumberField K]

lemma eq_of_place_lem_33 (v : InfinitePlace K) (a : ℤ) : v (a : K) = |(a : ℝ)| := by
  rw [InfinitePlace.map_intCast, Int.norm_eq_abs]

lemma of_place_lem_20 (v : FinitePlace K) : IsNonarchimedean v.val := fun x y => v.add_le x y

lemma le_of_place_lem_70 (v : FinitePlace K) (a : ℤ) : v (a : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v) (by simp) (by simp) (fun a => by simp) (fun x y => v.add_le x y)

lemma place_finrank_eq_lem_14 (a : ℤ) (ha : a ≠ 0) :
    ∏ᶠ v : FinitePlace K, v (a : K) = (|(a : ℝ)| ^ Module.finrank ℚ K)⁻¹ := by
  have h := prod_abs_eq_one (K := K) (x := (a : K)) (by exact_mod_cast ha)
  have h2 : ∏ w : InfinitePlace K, w (a : K) ^ w.mult = |(a : ℝ)| ^ Module.finrank ℚ K := by
    simp_rw [eq_of_place_lem_33]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [h2] at h
  exact eq_inv_of_mul_eq_one_right h

lemma prod_le_lem_44 {α : Type} {f g : α → ℝ} (hf : ∀ a, 1 ≤ f a) (hfg : ∀ a, f a ≤ g a)
    (hg : Function.HasFiniteMulSupport g) : ∏ᶠ a, f a ≤ ∏ᶠ a, g a := by
  have hf' : Function.HasFiniteMulSupport f := by
    refine Set.Finite.subset hg ?_
    intro a ha
    simp only [Function.mem_mulSupport] at ha ⊢
    intro hga
    have h1 := hfg a
    rw [hga] at h1
    exact ha (le_antisymm h1 (hf a))
  exact finprod_le_finprod₀ hf' (fun a => zero_le_one.trans (hf a)) hg (fun a => hfg a)

lemma place_lem (z : K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => max 1 (v z)) := by
  by_cases hz : z = 0
  · subst hz
    simp only [map_zero, zero_le_one, max_eq_left]
    exact Function.hasFiniteMulSupport_one
  · exact Function.hasFiniteMulSupport_one.max (FinitePlace.hasFiniteMulSupport hz)

lemma place_lem_13 (n : ℕ) (hn : 1 ≤ n) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => (v (n : K))⁻¹) := by
  have aux_sym_1930 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (FinitePlace.hasFiniteMulSupport aux_sym_1930).inv

lemma i_sup_le_lem_25 {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) : 1 ≤ ⨆ o, f (optionDef_69 x o) :=
  Finite.le_ciSup_of_le none (by simp [optionDef_69, hf])

lemma i_sup_le_lem_23 {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (x : ι → F) (i : ι) :
    f (x i) ≤ ⨆ o, f (optionDef_69 x o) :=
  Finite.le_ciSup_of_le (some i) (le_of_eq rfl)

lemma i_sup_le_lem_13 {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) (B : ℝ) (hB : 1 ≤ B) (h : ∀ i, f (x i) ≤ B) : ⨆ o, f (optionDef_69 x o) ≤ B := by
  refine ciSup_le ?_
  intro o
  cases o with
  | none => simpa [optionDef_69, hf] using hB
  | some i => exact h i

lemma i_sup_eq_lem_70 {F : Type} [Field F] {ι : Type} [Fintype ι] (f : F → ℝ) (hf : f 1 = 1)
    (x : ι → F) : (⨆ o, f (optionDef_69 x o)) = ⨆ o, max 1 (f (optionDef_69 x o)) := by
  apply le_antisymm
  · exact ciSup_mono (Finite.bddAbove_range _) (fun o => le_max_right _ _)
  · refine ciSup_le (fun o => max_le (i_sup_le_lem_25 f hf x) ?_)
    exact Finite.le_ciSup_of_le o le_rfl

lemma place_i_sup_lem_2 {ι : Type} [Fintype ι] (x : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => ⨆ o, v (optionDef_69 x o)) := by
  have e : (fun v : FinitePlace K => ⨆ o, v (optionDef_69 x o)) =
      fun v : FinitePlace K => ⨆ o, max 1 (v (optionDef_69 x o)) := by
    funext v
    exact i_sup_eq_lem_70 (fun z => v z) (map_one v) x
  rw [e]
  exact Function.HasFiniteMulSupport.iSup (fun o => place_lem (optionDef_69 x o))

lemma aux_ne_zero_lem_318 {F : Type} [Field F] {ι : Type} (x : ι → F) : optionDef_69 x ≠ 0 := by
  intro h
  have := congrFun h none
  simp [optionDef_69] at this

end

end aux_sym_8266.G.IntermediateFieldNumberFieldNs39

namespace aux_sym_8266.G.IntermediateFieldNumberFieldNs39

open NumberField Polynomial Height Real

noncomputable section

theorem log_sum_le_of_number_field_lem_4 (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F) :
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b := by
  classical
  by_cases hb : b = 0
  · subst hb
    simp
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
  have hsupp : (Function.support fun v : FinitePlace F => log⁺ (v b⁻¹)).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hb)) ?_
    intro v aux_sym_6589
    simp only [Function.mem_support, Function.mem_mulSupport] at aux_sym_6589 ⊢
    intro h
    apply aux_sym_6589
    rw [h, posLog_one]
  have h1 : ∑ w ∈ S, Real.log (w b)⁻¹ ≤ ∑ w ∈ S ∪ hsupp.toFinset, log⁺ (w b⁻¹) := by
    calc ∑ w ∈ S, Real.log (w b)⁻¹ ≤ ∑ w ∈ S, log⁺ (w b⁻¹) := by
          apply Finset.sum_le_sum
          intro w _
          rw [map_inv₀, posLog_apply]
          exact le_max_right _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => posLog_nonneg)
  have h2 : ∑ᶠ v : FinitePlace F, log⁺ (v b⁻¹) = ∑ w ∈ S ∪ hsupp.toFinset, log⁺ (w b⁻¹) := by
    apply finsum_eq_sum_of_support_subset
    intro v aux_sym_6589
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    exact Or.inr aux_sym_6589
  have h3 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v b⁻¹) :=
    Finset.sum_nonneg (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)
  linarith

theorem finrank_le_of_number_field_place_lem_2 (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K)
    (k m n : ℕ) (c : ℝ) (hn : 1 ≤ n) (hc : 1 ≤ c)
    (hfin : ∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m)
    (hinf : ∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) :
    mulHeight (optionDef_69 y) ≤
      c ^ Module.finrank ℚ K * mulHeight₁ l ^ k * (n : ℝ) ^ (Module.finrank ℚ K * m) := by
  set d := Module.finrank ℚ K with hd
  have aux_sym_1930 : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [NumberField.mulHeight_eq (aux_ne_zero_lem_318 y), NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 y o)) ^ v.mult ≤
      c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    calc ∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 y o)) ^ v.mult
        ≤ ∏ v : InfinitePlace K, (c * max (v l) 1 ^ k) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (i_sup_le_lem_25 (fun z => v z) (map_one v) y)) _
          · intro v _
            apply pow_le_pow_left₀ ((zero_le_one).trans (i_sup_le_lem_25 (fun z => v z) (map_one v) y))
            apply i_sup_le_lem_13 (fun z => v z) (map_one v) y
            · exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_max_right _ _))
            · intro i
              rw [max_comm]
              exact hinf v i
      _ = c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
          rw [← Finset.prod_pow]
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          rw [mul_comm]
  have hfm : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1) := by
    simpa only [max_comm] using place_lem (K := K) l
  have hg1 : Function.HasFiniteMulSupport (fun v : FinitePlace K => max (v l) 1 ^ k) := hfm.pow k
  have hg2 : Function.HasFiniteMulSupport (fun v : FinitePlace K => ((v (n : K))⁻¹) ^ m) :=
    (place_lem_13 n hn).pow m
  have hP2 : ∏ᶠ v : FinitePlace K, ((v (n : K))⁻¹) ^ m = (n : ℝ) ^ (d * m) := by
    rw [← finprod_pow (place_lem_13 n hn) m, finprod_inv_distrib]
    have h := place_finrank_eq_lem_14 (K := K) (n : ℤ) (by exact_mod_cast (show n ≠ 0 by omega))
    simp only [Int.cast_natCast, Nat.abs_cast] at h
    rw [h, inv_inv, ← pow_mul]
  have hB : ∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 y o)) ≤
      (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
    calc ∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 y o))
        ≤ ∏ᶠ v : FinitePlace K, (max (v l) 1 ^ k * ((v (n : K))⁻¹) ^ m) := by
          apply prod_le_lem_44
          · intro v
            exact i_sup_le_lem_25 (fun z => v z) (map_one v) y
          · intro v
            apply i_sup_le_lem_13 (fun z => v z) (map_one v) y
            · have h1 : 1 ≤ (v (n : K))⁻¹ := by
                have hp : 0 < v (n : K) := FinitePlace.pos_iff.mpr aux_sym_1930
                have h2 := le_of_place_lem_70 v (n : ℤ)
                rw [Int.cast_natCast] at h2
                exact (one_le_inv₀ hp).mpr h2
              exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _)) (one_le_pow₀ h1)
            · intro i
              rw [max_comm]
              exact hfin v i
          · exact hg1.mul hg2
      _ = (∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m) := by
          rw [finprod_mul_distrib hg1 hg2, hP2, ← finprod_pow hfm k]
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 y o)) :=
    finprod_nonneg (fun v => (zero_le_one).trans (i_sup_le_lem_25 (fun z => v z) (map_one v) y))
  have aux_sym_9176 : 0 ≤ c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k := by
    have : 0 ≤ ∏ v : InfinitePlace K, max (v l) 1 ^ v.mult :=
      Finset.prod_nonneg (fun v _ => pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _)
    have hc0 : 0 ≤ c := by linarith
    positivity
  calc (∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 y o)) ^ v.mult) * ∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 y o))
      ≤ (c ^ d * (∏ v : InfinitePlace K, max (v l) 1 ^ v.mult) ^ k) *
          ((∏ᶠ v : FinitePlace K, max (v l) 1) ^ k * (n : ℝ) ^ (d * m)) :=
        mul_le_mul hA hB hF0 aux_sym_9176
    _ = _ := by ring

end

end aux_sym_8266.G.IntermediateFieldNumberFieldNs39

namespace aux_sym_8266.G

open NumberField Height

theorem aux_lem_27733 : aux_sym_8266.G.numberFieldPlaceLogDef_9 := fun F _ _ S b => IntermediateFieldNumberFieldNs39.log_sum_le_of_number_field_lem_4 F S b

theorem aux_lem_881 : aux_sym_8266.G.numberFieldPlaceFinrankDef_52 := by
  intro K _ _ ι _ y l k m n c hn hc hfin hinf
  have h := IntermediateFieldNumberFieldNs39.finrank_le_of_number_field_place_lem_2 K ι y l k m n c hn hc hfin hinf
  have hH := mulHeight₁_pos l
  have hc0 : 0 < c := by linarith
  have aux_sym_1930 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  have h2 := Real.log_le_log (mulHeight_pos _) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  exact h2.trans (le_of_eq (by ring))

end aux_sym_8266.G

namespace aux_sym_8266.G.IntermediateFieldNumberFieldNs39

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K]

lemma aux_sym_5917 (w : AbsoluteValue K ℝ) {ι : Type} (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M)
    (hle : ∀ i, w (ξ i) ≤ M) (G : MvPolynomial ι ℤ) (s : ι →₀ ℕ) (hs : s ∈ G.support) :
    w (∏ i ∈ s.support, ξ i ^ s i) ≤ M ^ G.totalDegree := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ s.support, w (ξ i) ^ s i ≤ ∏ i ∈ s.support, M ^ s i :=
        Finset.prod_le_prod₀ (fun i _ => pow_nonneg (w.nonneg _) _)
          (fun i _ => pow_le_pow_left₀ (w.nonneg _) (hle i) _)
    _ = M ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ M ^ G.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hs)

lemma mvpoly_aeval_le_lem_15 (w : AbsoluteValue K ℝ) (hw : ∀ z : ℤ, w (z : K) ≤ |(z : ℝ)|) {ι : Type}
    (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M) (hle : ∀ i, w (ξ i) ≤ M) (G : MvPolynomial ι ℤ) :
    w (MvPolynomial.aeval ξ G) ≤ (aux_sym_1060 G : ℝ) * M ^ G.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc w (∑ d ∈ G.support, algebraMap ℤ K (G.coeff d) * ∏ i ∈ d.support, ξ i ^ d i)
      ≤ ∑ d ∈ G.support, w (algebraMap ℤ K (G.coeff d) * ∏ i ∈ d.support, ξ i ^ d i) :=
        w.sum_le _ _
    _ ≤ ∑ d ∈ G.support, |((G.coeff d : ℤ) : ℝ)| * M ^ G.totalDegree := by
        apply Finset.sum_le_sum
        intro d hd
        rw [map_mul, eq_intCast]
        exact mul_le_mul (hw _) (aux_sym_5917 w ξ M h1 hle G d hd) (w.nonneg _) (abs_nonneg _)
    _ = (aux_sym_1060 G : ℝ) * M ^ G.totalDegree := by
        rw [← Finset.sum_mul, aux_sym_1060, Nat.cast_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        rw [Nat.cast_natAbs, Int.cast_abs]

lemma mvpoly_aeval_le_lem_17 (w : AbsoluteValue K ℝ) (hna : IsNonarchimedean w) (hw : ∀ z : ℤ, w (z : K) ≤ 1)
    {ι : Type} (ξ : ι → K) (M : ℝ) (h1 : 1 ≤ M) (hle : ∀ i, w (ξ i) ≤ M)
    (G : MvPolynomial ι ℤ) :
    w (MvPolynomial.aeval ξ G) ≤ M ^ G.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (hna.apply_sum_le).trans ?_
  refine Real.iSup_le (fun d => ?_) (pow_nonneg (zero_le_one.trans h1) _)
  rw [map_mul, eq_intCast]
  calc _ ≤ 1 * M ^ G.totalDegree :=
        mul_le_mul (hw _) (aux_sym_5917 w ξ M h1 hle G d d.2) (w.nonneg _) zero_le_one
    _ = _ := one_mul _

lemma le_of_mvpoly_lem_170 {ι : Type} (G : MvPolynomial ι ℤ) (hG : G ≠ 0) : (1 : ℝ) ≤ aux_sym_1060 G := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hG
  have hs' : s ∈ G.support := MvPolynomial.mem_support_iff.mpr hs
  have h : 1 ≤ aux_sym_1060 G := by
    unfold aux_sym_1060
    exact le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hs))
      (Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hs')
  exact_mod_cast h

theorem mvpoly_finrank_le_of_number_field_lem_5 (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (G : MvPolynomial ι ℤ) (ξ : ι → K) (hG : G ≠ 0) :
    mulHeight₁ (MvPolynomial.aeval ξ G) ≤
      (aux_sym_1060 G : ℝ) ^ Module.finrank ℚ K * mulHeight (optionDef_69 ξ) ^ G.totalDegree := by
  set d := Module.finrank ℚ K with hd
  set D := G.totalDegree with hD
  have hN := le_of_mvpoly_lem_170 G hG
  rw [NumberField.mulHeight_eq (aux_ne_zero_lem_318 ξ), NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult ≤
      (aux_sym_1060 G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult) ^ D := by
    calc ∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, ((aux_sym_1060 G : ℝ) * (⨆ o, v (optionDef_69 ξ o)) ^ D) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _
          · intro v _
            have hM := i_sup_le_lem_25 (fun z => v z) (map_one v) ξ
            apply pow_le_pow_left₀ ((zero_le_one).trans (le_max_right _ _))
            refine max_le ?_ (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hM))
            exact mvpoly_aeval_le_lem_15 v.val (fun z => (eq_of_place_lem_33 v z).le) ξ _ hM
              (fun i => i_sup_le_lem_23 (fun z => v z) ξ i) G
      _ = (aux_sym_1060 G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult) ^ D := by
          rw [← Finset.prod_pow]
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          apply Finset.prod_congr rfl
          intro v _
          rw [mul_comm]
  have hB : ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ≤
      (∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 ξ o))) ^ D := by
    calc ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1
        ≤ ∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ D := by
          apply prod_le_lem_44 (fun v => le_max_right _ _)
          · intro v
            have hM := i_sup_le_lem_25 (fun z => v z) (map_one v) ξ
            refine max_le ?_ (one_le_pow₀ hM)
            exact mvpoly_aeval_le_lem_17 v.val (of_place_lem_20 v) (fun z => le_of_place_lem_70 v z) ξ _ hM
              (fun i => i_sup_le_lem_23 (fun z => v z) ξ i) G
          · exact (place_i_sup_lem_2 ξ).pow D
      _ = _ := (finprod_pow (place_i_sup_lem_2 ξ) D).symm
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 :=
    finprod_nonneg (fun v => (zero_le_one).trans (le_max_right _ _))
  have aux_sym_9176 : 0 ≤ (aux_sym_1060 G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult) ^ D := by
    have : 0 ≤ ∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult :=
      Finset.prod_nonneg (fun v _ =>
        pow_nonneg ((zero_le_one).trans (i_sup_le_lem_25 (fun z => v z) (map_one v) ξ)) _)
    positivity
  calc (∏ v : InfinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1 ^ v.mult) *
        ∏ᶠ v : FinitePlace K, max (v (MvPolynomial.aeval ξ G)) 1
      ≤ ((aux_sym_1060 G : ℝ) ^ d * (∏ v : InfinitePlace K, (⨆ o, v (optionDef_69 ξ o)) ^ v.mult) ^ D) *
          (∏ᶠ v : FinitePlace K, (⨆ o, v (optionDef_69 ξ o))) ^ D :=
        mul_le_mul hA hB hF0 aux_sym_9176
    _ = _ := by ring

end

end aux_sym_8266.G.IntermediateFieldNumberFieldNs39

namespace aux_sym_8266.G

open NumberField Height

theorem aux_lem_2061 : aux_sym_8266.G.numberFieldMvpolyFinrankDef_45 := by
  intro K _ _ ι _ G ξ
  by_cases hG : G = 0
  · subst hG
    simp [aux_sym_1060]
  have h := IntermediateFieldNumberFieldNs39.mvpoly_finrank_le_of_number_field_lem_5 K ι G ξ hG
  have hN := IntermediateFieldNumberFieldNs39.le_of_mvpoly_lem_170 G hG
  rw [Height.logHeight_eq_log_mulHeight, Height.logHeight₁_eq_log_mulHeight₁]
  have h2 := Real.log_le_log (mulHeight₁_pos _) h
  rw [Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (mulHeight_pos _) _).ne',
    Real.log_pow, Real.log_pow] at h2
  linarith

end aux_sym_8266.G

namespace aux_sym_8266.G.IntermediateFieldNumberFieldNs39

open NumberField Polynomial Height Real

noncomputable section

variable {K : Type} [Field K]

lemma finset_sum_le_lem_17 (w : AbsoluteValue K ℝ) (hw : ∀ z : ℤ, w (z : K) = |(z : ℝ)|) (c : ℕ → ℤ) (m : ℕ)
    (α : K)
    (hrel : ((c (m + 1) : ℤ) : K) * α ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), (c i : K) * α ^ i) :
    |((c (m + 1) : ℤ) : ℝ)| * max (w α) 1 ≤
      ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| + |((c (m + 1) : ℤ) : ℝ)| := by
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  rcases le_or_gt (w α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    linarith
  · rw [max_eq_left h.le]
    have hpos : 0 < w α ^ m := pow_pos (by linarith) _
    have e1 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) = w α ^ m * (|((c (m + 1) : ℤ) : ℝ)| * w α) := by
      rw [map_mul, hw, map_pow, pow_succ]
      ring
    have e2 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) ≤
        w α ^ m * ∑ i ∈ Finset.range (m + 1), |((c i : ℤ) : ℝ)| := by
      rw [hrel, w.map_neg, Finset.mul_sum]
      refine (w.sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i hi
      rw [map_mul, map_pow, hw, mul_comm]
      have hi' : i ≤ m := by
        simp only [Finset.mem_range] at hi
        omega
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le hi') (abs_nonneg _)
    rw [e1] at e2
    have := le_of_mul_le_mul_left e2 hpos
    linarith [abs_nonneg ((c (m + 1) : ℤ) : ℝ)]

lemma le_of_finset_sum_lem_11 (w : AbsoluteValue K ℝ) (hna : IsNonarchimedean w) (hw : ∀ z : ℤ, w (z : K) ≤ 1)
    (c : ℕ → ℤ) (m : ℕ) (α : K) (ha : 0 < w ((c (m + 1) : ℤ) : K))
    (hrel : ((c (m + 1) : ℤ) : K) * α ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), (c i : K) * α ^ i) :
    max (w α) 1 ≤ (w ((c (m + 1) : ℤ) : K))⁻¹ := by
  rcases le_or_gt (w α) 1 with h | h
  · rw [max_eq_right h]
    exact (one_le_inv₀ ha).mpr (hw _)
  · rw [max_eq_left h.le]
    have hpos : 0 < w α ^ m := pow_pos (by linarith) _
    have e1 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) =
        w α ^ m * (w ((c (m + 1) : ℤ) : K) * w α) := by
      rw [map_mul, map_pow, pow_succ]
      ring
    have e2 : w (((c (m + 1) : ℤ) : K) * α ^ (m + 1)) ≤ w α ^ m * 1 := by
      rw [hrel, w.map_neg, mul_one]
      refine (hna.apply_sum_le).trans ?_
      refine Real.iSup_le (fun i => ?_) hpos.le
      have hi' : (i : ℕ) ≤ m := by
        have := i.2
        simp only [Finset.mem_range] at this
        omega
      rw [map_mul, map_pow]
      calc w ((c i : ℤ) : K) * w α ^ (i : ℕ) ≤ 1 * w α ^ m :=
            mul_le_mul (hw _) (pow_le_pow_right₀ h.le hi') (pow_nonneg (w.nonneg _) _) zero_le_one
        _ = w α ^ m := one_mul _
    rw [e1] at e2
    have h3 := le_of_mul_le_mul_left e2 hpos
    calc w α = (w ((c (m + 1) : ℤ) : K))⁻¹ * (w ((c (m + 1) : ℤ) : K) * w α) := by
          field_simp
      _ ≤ (w ((c (m + 1) : ℤ) : K))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr ha.le)
      _ = _ := mul_one _

lemma poly_le_of_aeval_lem_7 {R : Type} [Field R] [CharZero R] (G : ℤ[X]) (x : R) (hG : G ≠ 0)
    (hx : aeval x G = 0) : 1 ≤ G.natDegree := by
  by_contra h
  have h0 : G.natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  rw [hC, aeval_C, eq_intCast] at hx
  have h1 : G.coeff 0 = 0 := by exact_mod_cast hx
  apply hG
  rw [hC, h1, map_zero]

lemma le_of_poly_lem_133 (G : ℤ[X]) (hG : G ≠ 0) : (1 : ℝ) ≤ coeffSumDef_5 G := by
  have hs : G.natDegree ∈ G.support := Polynomial.natDegree_mem_support_of_nonzero hG
  have hc : G.coeff G.natDegree ≠ 0 := Polynomial.mem_support_iff.mp hs
  have h : 1 ≤ coeffSumDef_5 G := by
    unfold coeffSumDef_5
    exact le_trans (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc))
      (Finset.single_le_sum (f := fun i => (G.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hs)
  exact_mod_cast h

theorem finrank_le_of_number_field_poly_lem_3 (K : Type) [Field K] [NumberField K] (G : ℤ[X]) (α : K) (hG : G ≠ 0)
    (hα : aeval α G = 0) : mulHeight₁ α ≤ (coeffSumDef_5 G : ℝ) ^ Module.finrank ℚ K := by
  set d := Module.finrank ℚ K with hd
  obtain ⟨m, hm⟩ : ∃ m, G.natDegree = m + 1 := ⟨G.natDegree - 1, by
    have := poly_le_of_aeval_lem_7 G α hG hα
    omega⟩
  have ha : G.coeff (m + 1) ≠ 0 := by
    rw [← hm]
    exact Polynomial.leadingCoeff_ne_zero.mpr hG
  have hsum := Polynomial.aeval_eq_sum_range (p := G) α
  rw [hα, hm, Finset.sum_range_succ] at hsum
  simp only [zsmul_eq_mul] at hsum
  have hrel : ((G.coeff (m + 1) : ℤ) : K) * α ^ (m + 1) =
      -∑ i ∈ Finset.range (m + 1), (G.coeff i : K) * α ^ i := by
    linear_combination -hsum
  have hnorm : (coeffSumDef_5 G : ℝ) = ∑ i ∈ Finset.range (m + 1), |((G.coeff i : ℤ) : ℝ)| +
      |((G.coeff (m + 1) : ℤ) : ℝ)| := by
    have h1 : coeffSumDef_5 G = ∑ i ∈ Finset.range (G.natDegree + 1), (G.coeff i).natAbs := by
      unfold coeffSumDef_5
      apply Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ)
      intro i _ hi
      rw [Polynomial.notMem_support_iff.mp hi, Int.natAbs_zero]
    rw [h1, hm, Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_natAbs, Int.cast_abs]
  have h_step_19706 : 0 < |((G.coeff (m + 1) : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have haK : ((G.coeff (m + 1) : ℤ) : K) ≠ 0 := by exact_mod_cast ha
  rw [NumberField.mulHeight₁_eq]
  have hA : ∏ v : InfinitePlace K, max (v α) 1 ^ v.mult ≤
      ((coeffSumDef_5 G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d := by
    calc ∏ v : InfinitePlace K, max (v α) 1 ^ v.mult
        ≤ ∏ v : InfinitePlace K, ((coeffSumDef_5 G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ v.mult := by
          apply Finset.prod_le_prod₀
          · intro v _
            exact pow_nonneg ((zero_le_one).trans (le_max_right _ _)) _
          · intro v _
            apply pow_le_pow_left₀ ((zero_le_one).trans (le_max_right _ _))
            rw [le_div_iff₀ h_step_19706, mul_comm, hnorm]
            exact finset_sum_le_lem_17 v.val (fun z => eq_of_place_lem_33 v z) G.coeff m α hrel
      _ = _ := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hg : Function.HasFiniteMulSupport
      (fun v : FinitePlace K => (v ((G.coeff (m + 1) : ℤ) : K))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport haK).inv
  have hB : ∏ᶠ v : FinitePlace K, max (v α) 1 ≤ |((G.coeff (m + 1) : ℤ) : ℝ)| ^ d := by
    calc ∏ᶠ v : FinitePlace K, max (v α) 1
        ≤ ∏ᶠ v : FinitePlace K, (v ((G.coeff (m + 1) : ℤ) : K))⁻¹ := by
          apply prod_le_lem_44 (fun v => le_max_right _ _) _ hg
          intro v
          exact le_of_finset_sum_lem_11 v.val (of_place_lem_20 v) (fun z => le_of_place_lem_70 v z) G.coeff m α
            (FinitePlace.pos_iff.mpr haK) hrel
      _ = _ := by
          rw [finprod_inv_distrib, place_finrank_eq_lem_14 (K := K) _ ha, inv_inv]
  have hF0 : 0 ≤ ∏ᶠ v : FinitePlace K, max (v α) 1 :=
    finprod_nonneg (fun v => (zero_le_one).trans (le_max_right _ _))
  have aux_sym_6804 : 0 ≤ ((coeffSumDef_5 G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d := by positivity
  calc (∏ v : InfinitePlace K, max (v α) 1 ^ v.mult) * ∏ᶠ v : FinitePlace K, max (v α) 1
      ≤ ((coeffSumDef_5 G : ℝ) / |((G.coeff (m + 1) : ℤ) : ℝ)|) ^ d *
          |((G.coeff (m + 1) : ℤ) : ℝ)| ^ d := mul_le_mul hA hB hF0 aux_sym_6804
    _ = (coeffSumDef_5 G : ℝ) ^ d := by
        rw [← mul_pow, div_mul_cancel₀ _ h_step_19706.ne']

end

end aux_sym_8266.G.IntermediateFieldNumberFieldNs39

namespace aux_sym_8266.G

open NumberField Height Polynomial IntermediateField

theorem aux_lem_4181 : aux_sym_8266.G.polyLogAevalDef := by
  intro F _ _ G l hG hl
  have halg : IsAlgebraic ℚ l := by
    refine ⟨G.map (algebraMap ℤ ℚ), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr hG
    · rw [Polynomial.aeval_map_algebraMap]
      exact hl
  have hint : IsIntegral ℚ l := halg.isIntegral
  have aux_sym_8921 := IntermediateFieldNumberFieldNs39.poly_le_of_aeval_lem_7 G l hG hl
  have h_step_12979 : 0 ≤ Real.log (G.natDegree : ℝ) :=
    Real.log_nonneg (by exact_mod_cast aux_sym_8921)
  have : FiniteDimensional ℚ ℚ⟮l⟯ := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField ℚ⟮l⟯ := {}
  have hα : aeval (AdjoinSimple.gen ℚ l) G = 0 := by
    apply (algebraMap ℚ⟮l⟯ F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    exact hl
  have hb := IntermediateFieldNumberFieldNs39.finrank_le_of_number_field_poly_lem_3 ℚ⟮l⟯ G _ hG hα
  have hD : 0 < Module.finrank ℚ ℚ⟮l⟯ := Module.finrank_pos
  have hN1 := IntermediateFieldNumberFieldNs39.le_of_poly_lem_133 G hG
  have key : absMulHeight₁ l ≤ coeffSumDef_5 G := by
    unfold absMulHeight₁
    rw [dif_pos hint]
    have h1 := Real.rpow_le_rpow (mulHeight₁_nonneg _) hb
      (inv_nonneg.mpr (Nat.cast_nonneg (Module.finrank ℚ ℚ⟮l⟯)))
    rw [Real.pow_rpow_inv_natCast (by linarith) hD.ne'] at h1
    exact h1
  have hpos : 0 < absMulHeight₁ l := by
    unfold absMulHeight₁
    rw [dif_pos hint]
    exact Real.rpow_pos_of_pos (mulHeight₁_pos _) _
  show Real.log (absMulHeight₁ l) ≤ _
  have := Real.log_le_log hpos key
  linarith

end aux_sym_8266.G
