module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset Real

private lemma sum_le_lem_275 {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (Q : ℤ → (Fin n → ℤ) → Prop) [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma aux_eq_lem_11045 {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma zmod_le_lem_2 {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤
      #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have aux_sym_4295 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤
      (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have aux_sym_4918 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast aux_sym_4295
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    exact_mod_cast hmul
  have h_step_40546 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ h_step_40546]; exact hmul'
  linarith

private lemma poly_eval_le_of_zmod_lem {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have h_step_23817 : ∀ r ∈ s.image f,
      (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (zmod_le_lem_2 hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum h_step_23817
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma zmod_ne_zero_of_poly_coeff_lem {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma eval_le_lem_15 {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma aux_le_lem_3031 {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  set S := N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)
  calc T ^ #S = ∏ _p ∈ S, T := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma aux_le_lem_2862 {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ}
    (hη : 0 < η) (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤
      ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := aux_le_lem_3031 hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

private lemma aux_le_lem_8643 {n E : ℕ} (R : MvPolynomial (Fin n) ℤ) (hR : R.totalDegree ≤ E) :
    #R.support ≤ (E + 1) ^ n := by
  calc #R.support ≤ #(Fintype.piFinset fun _ : Fin n => range (E + 1)) := by
        refine card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hm)).trans
          ((MvPolynomial.degreeOf_le_totalDegree R i).trans hR))
    _ = (E + 1) ^ n := by simp

private lemma mvpoly_eval_le_lem_4 {n E aux_sym_7051 : ℕ} {R : MvPolynomial (Fin n) ℤ}
    (hR : AuxNs5898 E aux_sym_7051 R) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ ((E : ℝ) + 1) ^ n * aux_sym_7051 * X ^ E := by
  refine (eval_le_lem_15 R y hX hy).trans ?_
  have hsum : ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ((E : ℝ) + 1) ^ n * aux_sym_7051 := by
    calc ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ∑ _m ∈ R.support, (aux_sym_7051 : ℝ) :=
          sum_le_sum fun m _ => by exact_mod_cast hR.2 m
      _ = #R.support * (aux_sym_7051 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((E : ℝ) + 1) ^ n * aux_sym_7051 := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast aux_le_lem_8643 R hR.1
  have aux_sym_5406 : X ^ R.totalDegree ≤ X ^ E := pow_le_pow_right₀ hX hR.1
  exact mul_le_mul hsum aux_sym_5406 (by positivity) (by positivity)

private lemma sum_le_lem_40 {z : ℕ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
  have aux_sym_10234 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have key : ∀ k : ℕ, ∑ i ∈ range k, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / z - 1 / ((z : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hu : (0 : ℝ) < z + k := by linarith
      have hu1 : (0 : ℝ) < z + (k + 1) := by linarith
      have aux_sym_5024 : (((z : ℝ) + 1 + k) ^ 2)⁻¹ ≤ 1 / ((z : ℝ) + k) - 1 / ((z : ℝ) + (k + 1)) := by
        rw [div_sub_div _ _ hu.ne' hu1.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (mul_pos hu hu1)]
        nlinarith
      push_cast at ih ⊢
      linarith
  have hsub : Ioo z N ⊆ (range N).image fun i => z + 1 + i := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_image]
    exact ⟨i - (z + 1), mem_range.2 (by omega), by omega⟩
  calc ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ (range N).image (fun i => z + 1 + i), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ i ∈ range N, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_image fun x _ y _ h => by simpa using h
    _ ≤ 1 / z - 1 / ((z : ℝ) + N) := key N
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z : ℝ) + N) := by positivity
        linarith

theorem aux_lem_6952 : auxDef_10382 := by
  classical
  intro aux_sym_5944 n R G E aux_sym_7051 e hR hsize hG a z hz X hX lo hi hB
  obtain ⟨η, h_step_55017⟩ : ∃ η : ℝ, 1 / ((a : ℝ) + 1) = η := ⟨_, rfl⟩
  rw [h_step_55017] at hB
  have hη : 0 < η := by rw [← h_step_55017]; positivity
  obtain ⟨h_step_14199, h_step_1054⟩ := aux_sym_5944 n R E hR hsize.1
  obtain ⟨zc, h_step_41792⟩ : ∃ zc : ℝ, (auxDef_4184 n E : ℝ) = zc := ⟨_, rfl⟩
  simp only [h_step_41792] at h_step_14199 h_step_1054
  have aux_sym_1439 : 0 ≤ zc := h_step_41792 ▸ Nat.cast_nonneg _
  obtain ⟨K, h_step_23840⟩ : ∃ K : ℕ, (a + 1) * (E + 1) = K := ⟨_, rfl⟩
  have hconst : (auxDef_8162 n E aux_sym_7051 e a : ℝ) =
      aux_sym_7051 + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1) := by
    rw [← h_step_41792, ← h_step_23840]; simp only [auxDef_8162]; push_cast; ring
  have h_step_18726 : (0 : ℝ) < z := by exact_mod_cast hz
  have h_step_16030 : (z : ℝ) ^ (a + 1) + ((E : ℝ) + 1) ^ n * aux_sym_7051 * 2 ^ E + 1 ≤ X := by
    have h := hX
    simp only [auxDef_6288] at h
    push_cast at h
    exact h
  have aux_sym_5406 : (0 : ℝ) ≤ (z : ℝ) ^ (a + 1) := by positivity
  have h_step_26089 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have h_step_11016 : (0 : ℝ) ≤ ((E : ℝ) + 1) ^ n * aux_sym_7051 := by positivity
  have h_step_30511 : ((E : ℝ) + 1) ^ n * aux_sym_7051 < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have h_step_37400 : (z : ℝ) ≤ X ^ η := by
    have h1 : (z : ℝ) ^ (a + 1) ≤ X := by nlinarith
    calc (z : ℝ) = ((z : ℝ) ^ (a + 1)) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_18726.le, ← h_step_55017]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow aux_sym_5406 h1 hη.le
  have hL : 0 < X ^ η := h_step_18726.trans_le h_step_37400
  by_cases h_step_44395 : z < aux_sym_7051
  · have h_step_21811 : (1 : ℝ) ≤ aux_sym_7051 / z := by
      rw [one_le_div h_step_18726]; exact_mod_cast h_step_44395.le
    have h_step_52281 : (aux_sym_7051 : ℝ) ≤ auxDef_8162 n E aux_sym_7051 e a := by
      rw [hconst]
      have h1 : (0 : ℝ) ≤ 2 * e * zc := by positivity
      have h2 : (0 : ℝ) ≤ 2 * e * ((K : ℝ) + 1) := by positivity
      linarith
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    calc (#(Icc lo hi) : ℝ) ≤ aux_sym_7051 / z * #(Icc lo hi) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h_step_21811
      _ ≤ auxDef_8162 n E aux_sym_7051 e a / z * #(Icc lo hi) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h_step_52281 h_step_18726.le) (Nat.cast_nonneg _)
  have h_step_12074 : aux_sym_7051 ≤ z := not_lt.1 h_step_44395
  obtain ⟨m₁, hm₁⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  have h_step_26370 : ∀ p : ℕ, z < p → R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro p h_step_2415 h_step_39931
    have hc : (p : ℤ) ∣ R.coeff m₁ := by
      have := congrArg (fun q => q.coeff m₁) h_step_39931
      simp only [MvPolynomial.coeff_map, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₁) (Int.ofNat_dvd_left.1 hc)
    have h2 : ((R.coeff m₁).natAbs : ℤ) ≤ aux_sym_7051 := by
      rw [Int.natCast_natAbs]; exact hsize.2 m₁
    have h3 : (R.coeff m₁).natAbs ≤ aux_sym_7051 := by exact_mod_cast h2
    omega
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ y, (g y).natDegree ≤ e := fun y => by
    rw [hg]
    exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv G).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree G 0).trans hG))
  have hK : ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ ((E : ℝ) + 1) ^ n * aux_sym_7051 * X ^ E →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K := by
    intro N hN hNX
    have h := aux_le_lem_2862 hN hη hX1 h_step_30511 hNX
    have e1 : ((E : ℝ) + 1) / η = (K : ℝ) := by
      rw [← h_step_55017, div_div_eq_mul_div, div_one, ← h_step_23840]; push_cast; ring
    rwa [e1, Nat.ceil_natCast] at h
  have h_step_51285 : ∀ i, X ^ η ≤ ((hi i - lo i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : lo 0 ≤ hi 0 := by
    have h0 : (0 : ℝ) < ((hi 0 - lo 0 : ℤ) : ℝ) := hL.trans_le (h_step_51285 0)
    have : (0 : ℤ) < hi 0 - lo 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, h_step_47527⟩ : ∃ L : ℝ, ((hi 0 - lo 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (lo 0) (hi 0)) : ℝ) = h := ⟨_, rfl⟩
  have h_step_56133 : L + 1 = h := by
    have e : ((#(Icc (lo 0) (hi 0)) : ℕ) : ℤ) = hi 0 + 1 - lo 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (lo 0) (hi 0)) : ℝ) = ((hi 0 + 1 - lo 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← h_step_47527]; push_cast; ring
  have h_step_24291 : X ^ η ≤ L := h_step_47527 ▸ h_step_51285 0
  have h_step_14704 : 0 ≤ L := hL.le.trans h_step_24291
  have aux_sym_8602 : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail lo) (Fin.tail hi) = s := ⟨_, rfl⟩
  have h_step_1735 : (0 : ℝ) ≤ #B' := Nat.cast_nonneg _
  have aux_sym_903 : (#(Icc lo hi) : ℝ) = h * #B' := by rw [aux_eq_lem_11045, hh, hB']
  have h_step_23817 : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := sum_le_lem_275 lo hi Q
    rw [hB'] at h1
    calc (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, h_step_52295⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have h_step_39849 : ∀ p y, p.Prime →
      (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) ≤ e * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg h_step_14704 hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (lo 0) (hi 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((h_step_52295 _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((hi 0 - lo 0 : ℤ) : ℝ) / p + 1) := poly_eval_le_of_zmod_lem hp hgm hab
        _ ≤ e * (L / p + 1) := by
            rw [h_step_47527]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((h_step_52295 _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ :
      ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by
      simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨aux_sym_3715, h_step_33559⟩ : ∃ aux_sym_3715 : (Fin n → ℤ) → Finset ℕ, ∀ y,
      aux_sym_3715 y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ =>
        X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨aux_sym_3342, h_step_31429⟩ :
      ∃ aux_sym_3342 : (Fin n → ℤ) → Prop, ∀ y, aux_sym_3342 y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨aux_sym_5635, h_step_22712⟩ : ∃ aux_sym_5635 : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, aux_sym_5635 p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨aux_sym_7717, h_step_16276⟩ : ∃ aux_sym_7717 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, aux_sym_7717 t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ aux_sym_3715 y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨h_step_43046, h_step_10494⟩ :
      ∃ h_step_43046 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, h_step_43046 t y ↔ ∃ p ∈ P, aux_sym_5635 p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc lo hi | aux_sym_3342 (Fin.tail x)} ∪
    {x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} ∪ {x ∈ Icc lo hi | aux_sym_7717 (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, h_step_2415, h_step_40546, ⟨j, hj⟩, h_step_7780⟩ := hx
    have hG' : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      zmod_ne_zero_of_poly_coeff_lem (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG'] at h_step_7780
    have h_step_43889 := (h_step_52295 p (x 0) (Fin.tail x)).2 ⟨hgm, h_step_7780⟩
    by_cases h_step_12408 : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (h_step_31429 _).2 h_step_12408⟩)
    by_cases h_step_13302 : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (h_step_10494 _ _).2 ⟨p, (hP p).2 ⟨hp, h_step_2415, h_step_13302⟩,
        (h_step_22712 _ _ _).2 ⟨h_step_40546, h_step_43889⟩⟩⟩)
    · refine Or.inr ⟨hxB, (h_step_16276 _ _).2 ⟨h_step_12408, p, ?_, h_step_43889⟩⟩
      rw [h_step_33559, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 h_step_40546, Int.natAbs_ne_zero.2 h_step_12408⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 h_step_13302)⟩
  have hA : (#{x ∈ Icc lo hi | aux_sym_3342 (Fin.tail x)} : ℝ) ≤ zc * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | aux_sym_3342 y} : ℝ) ≤ if aux_sym_3342 y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | aux_sym_3342 y} : ℝ) ≤ zc * #B' / X ^ η := by
      have h4 := h_step_1054 (Fin.tail lo) (Fin.tail hi) (X ^ η) hL fun i => h_step_51285 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => h_step_31429 y]
      exact h4
    calc (#{x ∈ Icc lo hi | aux_sym_3342 (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if aux_sym_3342 y then h else 0 := h_step_23817 (fun _ y => aux_sym_3342 y) _ h2
      _ = #{y ∈ B' | aux_sym_3342 y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / X ^ η * h := mul_le_mul_of_nonneg_right h3 aux_sym_8602
  have hSp : ∀ p ∈ P, (#{x ∈ Icc lo hi | aux_sym_5635 p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, h_step_2415, h_step_13302⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 h_step_13302
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have h_step_40890 : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ zc * #B' / p := by
      have h4 := h_step_14199 p (Fin.tail lo) (Fin.tail hi) hp (h_step_26370 p h_step_2415)
        fun i => hpX.trans (h_step_51285 i.succ)
      rw [hB'] at h4
      exact h4
    have hy : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | aux_sym_5635 p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (h_step_39849 p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((h_step_22712 _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((h_step_22712 _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans h_step_24291)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc lo hi | aux_sym_5635 p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 :=
          h_step_23817 (aux_sym_5635 p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (e * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / p * (e * (2 * h / p)) := by
          refine mul_le_mul h_step_40890 (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg h_step_14704 hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg aux_sym_1439 h_step_1735) hp0.le
      _ = 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [aux_sym_903]; field_simp
  have hM : (#{x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc / z * #(Icc lo hi) := by
    have hsub : {x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc lo hi | aux_sym_5635 p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (h_step_10494 _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 1 / z := sum_le_lem_40 hz _
    have hB0 : 0 ≤ 2 * e * zc * #(Icc lo hi) :=
      mul_nonneg (mul_nonneg (by positivity) aux_sym_1439) (Nat.cast_nonneg _)
    calc (#{x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc lo hi | aux_sym_5635 p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * e * zc * #(Icc lo hi) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * e * zc * #(Icc lo hi) * (1 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 2 * e * zc / z * #(Icc lo hi) := by ring
  have aux_sym_9862 : (#{x ∈ Icc lo hi | aux_sym_7717 (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := by
    have hnn : (0 : ℝ) ≤ e * (2 * h / X ^ η) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hL.le)
    refine h_step_23817 aux_sym_7717 _ fun y hy => ?_
    by_cases h_step_12408 : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((h_step_16276 _ _).1 ht).1 h_step_12408]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have h_step_44705 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((lo i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(aux_sym_3715 y) ≤ K := by
      rw [h_step_33559]; exact hK _ h_step_12408 (mvpoly_eval_le_lem_4 hsize y hX1 h_step_44705)
    have hsub : {t ∈ Icc (lo 0) (hi 0) | aux_sym_7717 t y} ⊆
        (aux_sym_3715 y).biUnion fun p => {t ∈ Icc (lo 0) (hi 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (h_step_16276 _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (lo 0) (hi 0) | aux_sym_7717 t y} : ℝ)
        ≤ ∑ p ∈ aux_sym_3715 y, (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ aux_sym_3715 y, (e : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [h_step_33559, mem_filter] at hp
          refine (h_step_39849 p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left h_step_14704 hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(aux_sym_3715 y) * (e * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (e * (2 * h / X ^ η)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
  calc (#({x ∈ Icc lo hi | aux_sym_3342 (Fin.tail x)} ∪ {x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc lo hi | aux_sym_7717 (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc lo hi | aux_sym_3342 (Fin.tail x)} + #{x ∈ Icc lo hi | h_step_43046 (x 0) (Fin.tail x)} +
          #{x ∈ Icc lo hi | aux_sym_7717 (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ zc * #B' / X ^ η * h + 2 * e * zc / z * #(Icc lo hi) +
          ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) aux_sym_9862
    _ ≤ auxDef_8162 n E aux_sym_7051 e a / z * #(Icc lo hi) := by
        rw [sum_const, nsmul_eq_mul, aux_sym_903, hconst]
        have hnum : 0 ≤ zc + 2 * K * e := add_nonneg aux_sym_1439 (by positivity)
        have key : (zc + 2 * K * e) / X ^ η ≤ (zc + 2 * K * e) / z :=
          div_le_div_of_nonneg_left hnum h_step_18726 h_step_37400
        have e1 : zc * #B' / X ^ η * h + #B' * (K * (e * (2 * h / X ^ η))) =
            (zc + 2 * K * e) / X ^ η * (h * #B') := by ring
        have aux_sym_8200 : (zc + 2 * K * e) / X ^ η * (h * #B') ≤
            (zc + 2 * K * e) / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (mul_nonneg aux_sym_8602 h_step_1735)
        have e2 : (aux_sym_7051 + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1)) / z * (h * #B') =
            (zc + 2 * K * e) / z * (h * #B') + 2 * e * zc / z * (h * #B') +
              (aux_sym_7051 + 2 * e) / z * (h * #B') := by ring
        have h_step_12352 : 0 ≤ (aux_sym_7051 + 2 * e) / z * (h * #B') :=
          mul_nonneg (div_nonneg (by positivity) h_step_18726.le) (mul_nonneg aux_sym_8602 h_step_1735)
        linarith

end AuxNs3019.AuxNs5030
