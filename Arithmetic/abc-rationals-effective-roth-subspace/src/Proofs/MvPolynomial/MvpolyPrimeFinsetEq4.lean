import Proofs.MvPolynomial.MvpolyRingHomPrime2

open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26 aux_sym_5167.AuxNs6095.AuxNs4870
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs3239 aux_sym_325)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_87 aux_sym_384 AuxStruct4 aux_sym_10383 aux_sym_5845)

noncomputable section
namespace aux_sym_5167.AuxNs6095

section aux_sym_5890
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  (Z : AuxStruct160 p dep) (h : ℕ)
variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
private theorem aux_eq_lem_13123 {V : Type} [AddCommGroup V] (wt : aux_sym_384 dep → V) (a : aux_sym_87 dep) :
    Finsupp.weight (fun β => -wt β) a = -Finsupp.weight wt a := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem eq_of_finset_lem_72 {V : Type} [AddCommGroup V] (wt : aux_sym_384 dep → V)
    (S : Finset (aux_sym_384 dep)) (t : aux_sym_384 dep → ℕ) :
    finsetSumDef_44 (fun β => -wt β) S t = -finsetSumDef_44 wt S t := by
  simp [finsetSumDef_44]

omit [Fact p.Prime] [Fintype ι] in
private theorem finsupp_eq_lem_34 (a : aux_sym_87 dep) (l : ι) :
    Finsupp.weight (aux_sym_7156 p) a l = aux_sym_10383 p (aux_sym_5845 {l}) a := by
  simp [Finsupp.weight_apply, Finsupp.sum, aux_sym_7156, aux_sym_10383, Finset.sum_apply]

omit [Fact p.Prime] in
private theorem sum_eq_lem_39 (t : aux_sym_384 dep → ℕ) (l : ι) :
    finsetSumDef_44 (aux_sym_7156 p) ∅ t l = ∑ β ∈ aux_sym_325 dep {l}, auxDef_8919 p t β := by
  simp only [finsetSumDef_44, Finset.compl_empty, Finset.sum_apply, Pi.smul_apply, aux_sym_7156, aux_sym_325,
    Finset.sum_filter, auxDef_8919, aux_sym_5845]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

omit [Fintype ι] in
private theorem finsupp_eq_lem_143 {β : aux_sym_384 dep} {s : aux_sym_87 dep} (hs : s ∈ (Z.r β).support) :
    Finsupp.weight (aux_sym_7156 p) s = aux_sym_7156 p β := by
  funext l
  rw [finsupp_eq_lem_34]
  have hb := (Z.aux_sym_8281 β s hs).2
  simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] at hb ⊢
  rw [aux_sym_7156, div_eq_mul_one_div, ← hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [((Z.aux_sym_8281 β s hs).1 γ hγ).1, nsmul_eq_mul, nsmul_eq_mul]
  ring

omit [Fact p.Prime] [Fintype ι] in
private theorem aux_le_lem_10378 (β : aux_sym_384 dep) : 0 ≤ aux_sym_7156 p β := fun l =>
  div_nonneg (by unfold aux_sym_5845; split_ifs <;> norm_num) (by positivity)

omit [Fact p.Prime] [Fintype ι] in
private theorem finsupp_le_lem_30 (a : aux_sym_87 dep) : 0 ≤ Finsupp.weight (aux_sym_7156 p) a :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (aux_le_lem_10378 β) _

omit [Fact p.Prime] in
private theorem le_of_finset_lem_131 (S : Finset (aux_sym_384 dep)) (t : aux_sym_384 dep → ℕ) :
    0 ≤ finsetSumDef_44 (aux_sym_7156 p) S t :=
  Finset.sum_nonneg fun β _ => nsmul_nonneg (aux_le_lem_10378 β) _

omit [Fact p.Prime] [Fintype ι] in
private theorem aux_le_lem_2023 (a : aux_sym_87 dep) (l : ι) : aux_sym_10383 p (aux_sym_5845 {l}) a ≤ aux_sym_10383 p 1 a := by
  simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  gcongr
  unfold aux_sym_5845; split_ifs <;> simp

private theorem sum_eq_of_coeff_lem (a : aux_sym_87 dep) (t : aux_sym_384 dep → ℕ)
    (aux_sym_8036 : (auxDef_2758 Z h).coeff a * Z.G.π t ≠ 0) (l : ι) :
    aux_sym_10383 p (aux_sym_5845 {l}) a = ∑ β ∈ aux_sym_325 dep {l}, auxDef_8919 p t β := by
  obtain ⟨t', ht'⟩ : ∃ t', Z.G.π t' * (auxDef_2758 Z h).coeff a * Z.G.π t ≠ 0 := by
    by_contra aux_sym_3246
    exact aux_sym_8036 (aux_eq_zero_lem_1199 Z.G fun t' => not_not.1 fun h' => aux_sym_3246 ⟨t', h'⟩)
  have h₁ := finset_of_finsupp_lem Z h (aux_sym_7156 p)
    (fun β s hs => (finsupp_eq_lem_143 Z hs).ge) a t t' ht'
  have h₂ := finset_of_finsupp_lem Z h (fun β => -aux_sym_7156 p β)
    (fun β s hs => by rw [aux_eq_lem_13123, finsupp_eq_lem_143 Z hs]) a t t' ht'
  rw [finset_eq_zero_lem_13, add_zero, add_zero] at h₁ h₂
  rw [eq_of_finset_lem_72, aux_eq_lem_13123, neg_le_neg_iff] at h₂
  rw [← finsupp_eq_lem_34, ← sum_eq_lem_39]
  exact congrFun (le_antisymm h₂ h₁) l

private theorem mvpoly_coeff_eq_zero_lem_5 (β : aux_sym_384 dep) (a : aux_sym_87 dep) (ha : aux_sym_10383 p 1 a ≤ h) :
    (auxDef_2758 Z h).coeff a * Z.ϱ (MvPolynomial.X β) =
      if a β = 0 then 0 else (auxDef_2758 Z h).coeff (a - Finsupp.single β 1) := by
  classical
  obtain ⟨l₁, l₂, hL⟩ := List.append_of_mem (aux_mem_lem_2140 β)
  have hnd : (l₁ ++ β :: l₂).Nodup := hL ▸ aux_lem_28460
  have h_step_4386 : (l₁ ++ β :: l₂).Pairwise fun a b => a.1.2 ≤ b.1.2 := hL ▸ aux_le_lem_6872
  have h_step_320 := (List.perm_middle.nodup_iff).1 hnd
  rw [List.nodup_cons, List.mem_append, not_or] at h_step_320
  have hdisj := List.disjoint_of_nodup_append h_step_320.2
  have hl₂ : l₂.Nodup := h_step_320.2.sublist (List.sublist_append_right l₁ l₂)
  rw [List.pairwise_append, List.pairwise_cons] at h_step_4386
  have h_step_21901 : ∀ j ∈ l₁, j.1.2 ≤ β.1.2 := fun j hj => h_step_4386.2.2 j hj β (by simp)
  set T := auxDef_14040 p h β
  set F := finsetSumDef_29 Z h
  have hcomm : Commute (aux_sym_381 Z F l₁) (ringHomDef_92 Z (Z.ϱ (MvPolynomial.X β))) :=
    of_list_lem_2 Z _ _ l₁ fun j hj =>
      mvpoly_lem_209 Z h (fun e => h_step_320.1.1 (e ▸ hj)) (h_step_21901 j hj)
  have h_step_7688 : auxDef_2758 Z h * ringHomDef_92 Z (Z.ϱ (MvPolynomial.X β)) =
      auxDef_9973 Z β * auxDef_2758 Z h - aux_sym_381 Z F l₂ *
        ((auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β)) ^ (T + 1) *
          (ringHomDef_92 Z (slice Z β T) * aux_sym_381 Z F l₁)) := by
    have aux_sym_8200 : auxDef_2758 Z h = aux_sym_381 Z F l₂ * F β * aux_sym_381 Z F l₁ := by
      rw [auxDef_2758, hL, eq_of_list_lem_88]; rfl
    rw [aux_sym_8200, mul_assoc, hcomm.eq, ← mul_assoc, mul_assoc (aux_sym_381 Z F l₂), mvpoly_eq_lem_146,
      mul_sub, sub_mul, ← mul_assoc (aux_sym_381 Z F l₂) (auxDef_9973 Z β),
      ← (aux_lem_14337 Z β _).eq]
    simp only [mul_assoc]
    rfl
  have hE : (aux_sym_381 Z F l₂ * ((auxDef_9973 Z β - ringHomDef_92 Z (sumDef_229 Z β)) ^ (T + 1) *
      (ringHomDef_92 Z (slice Z β T) * aux_sym_381 Z F l₁))).coeff a = 0 := by
    refine aux_eq_zero_lem_132 Z.G fun t t' => not_not.1 fun aux_sym_8036 => ?_
    set S' := insert β l₁.toFinset
    have h_step_25169 : ∀ γ ∈ l₁.toFinset, γ.1.2 ≤ β.1.2 := fun γ hγ => h_step_21901 γ (by simpa using hγ)
    have hd := fun s hs => mem_of_finset_lem_3 Z h_step_25169 (β := β) (s := s) hs
    have hA := (of_finset_lem_130 Z (aux_sym_7156 p) β S').aux_sym_60
      (of_finset_finsupp_lem_4 Z (aux_sym_7156 p) hd fun s hs => (finsupp_eq_lem_143 Z hs).ge)
    have hG := of_finsupp_lem_5 (G := Z.G) (finsupp_le_lem_30 (p := p))
      (le_of_finset_lem_131 (p := p) S') (ringHomDef_92 Z (slice Z β T) * aux_sym_381 Z F l₁)
    have hL₂ := finset_le_of_list_lem Z (aux_sym_7156 p) F
      (fun γ _ hγ hS => of_finset_finsupp_lem_3 Z h _ (fun s hs => (finsupp_eq_lem_143 Z hs).ge)
        hγ hS) l₂ S' hl₂
      (fun γ hγ hmem => by
        rcases Finset.mem_insert.1 hmem with rfl | hmem
        exacts [h_step_320.1.2 hγ, hdisj (by simpa using hmem) hγ])
      h_step_4386.2.1.2 (fun γ hγ b hb => by
        rcases Finset.mem_insert.1 hγ with rfl | hγ
        exacts [h_step_4386.2.1.1 b hb, h_step_4386.2.2 γ (by simpa using hγ) b (by simp [hb])])
    have key := (hL₂.mul ((hA.pow (T + 1)).mul hG)) a t t' aux_sym_8036
    have hU : S' ∪ l₂.toFinset = Finset.univ := by
      ext γ
      have := aux_mem_lem_2140 γ
      rw [hL] at this
      simp only [List.mem_append, List.mem_cons] at this
      simp only [S', Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Finset.mem_univ,
        iff_true]
      tauto
    rw [hU, finset_eq_zero_lem_13] at key
    simp only [zero_add, add_zero] at key
    have hl := key β.1.1
    rw [Pi.smul_apply, finsupp_eq_lem_34, aux_sym_7156] at hl
    have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 :=
      pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
    have aux_sym_1515 : ((T + 1) • (aux_sym_5845 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) : ℝ) =
        h + 1 / (p : ℝ) ^ β.1.2 := by
      simp only [T, auxDef_14040, aux_sym_5845, Finset.mem_singleton, ite_true, nsmul_eq_mul]
      push_cast
      field_simp
    rw [aux_sym_1515] at hl
    have := (aux_le_lem_2023 a β.1.1).trans ha
    have : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    linarith
  have hc := congrArg (fun F => AddMonoidAlgebra.coeff F a) h_step_7688
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hE, sub_zero] at hc
  rw [aux_eq_lem_3320, AddMonoidAlgebra.coeff_mul_single_zero] at hc
  rw [hc, auxDef_9973]
  split_ifs with h_step_36335
  · exact AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ fun d hd => by
      have := congrArg (fun f => f β) hd
      simp [h_step_36335] at this
  · have hle : Finsupp.single β 1 ≤ a :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h_step_36335)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (a - Finsupp.single β 1), one_mul]
    intro m' _
    rw [eq_tsub_iff_add_eq_of_le hle, add_comm]

omit [Fintype ι] in
private theorem finsupp_le_lem_12 {β : aux_sym_384 dep} {s : aux_sym_87 dep} (hs : s ∈ (Z.r β).support) :
    (1 : ℝ) + 1 ≤ Finsupp.weight (fun _ : aux_sym_384 dep => (1 : ℝ)) s := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (by linarith) _
  have hle : aux_sym_10383 p 1 s ≤
      Finsupp.weight (fun _ : aux_sym_384 dep => (1 : ℝ)) s / (p : ℝ) ^ (β.1.2 + 1) := by
    simp only [aux_sym_10383, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, Pi.one_apply,
      nsmul_eq_mul, mul_one]
    refine Finset.sum_le_sum fun γ hγ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) (aux_lt_lem_1190 Z hs hγ))
  rw [(Z.aux_sym_8281 β s hs).2, pow_succ, div_le_div_iff₀ hk (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_right hp hk.le]

private theorem sum_eq_lem_759 (t : aux_sym_384 dep → ℕ) :
    finsetSumDef_44 (fun _ : aux_sym_384 dep => (1 : ℝ)) ∅ t = ∑ β, (t β : ℝ) := by
  simp [finsetSumDef_44]

private theorem finset_lem_41 :
    AuxNs618 Z.G (fun _ : aux_sym_384 dep => (1 : ℝ)) (finsetSumDef_44 (fun _ => (1 : ℝ)) ∅)
      (finsetSumDef_44 (fun _ => (1 : ℝ)) Finset.univ)
      (auxDef_2758 Z h - aux_sym_381 Z (finsetSumDef_82 Z h) (aux_sym_97 dep)) 1 := by
  have h₁ : ∀ β, ∀ s ∈ (Z.r β).support,
      (1 : ℝ) ≤ Finsupp.weight (fun _ : aux_sym_384 dep => (1 : ℝ)) s :=
    fun β s hs => le_trans (by norm_num) (finsupp_le_lem_12 Z hs)
  have := finset_le_of_list_lem_2 Z (fun _ => (1 : ℝ)) (finsetSumDef_29 Z h) (finsetSumDef_82 Z h)
    (fun β _ hβ hS => of_finset_finsupp_lem_3 Z h _ (h₁ β) hβ hS)
    (fun β _ hβ _ => of_finset_lem_386 Z h _ β hβ)
    (fun β _ hβ hS => of_finset_finsupp_lem_2 Z h _ zero_le_one
      (fun s hs => finsupp_le_lem_12 Z hs) hβ hS)
    (aux_sym_97 dep) ∅ aux_lem_28460 (by simp) aux_le_lem_6872 (by simp)
  rwa [Finset.empty_union, finset_eq_lem_23] at this

omit [DecidableEq ι] in
private theorem finsupp_eq_lem_181 (u : aux_sym_384 dep → ℕ) :
    aux_sym_4545 (aux_sym_97 dep) u = Finsupp.equivFunOnFinite.symm u := by
  classical
  rw [aux_sym_4545, ← List.sum_toFinset _ aux_lem_28460, finset_eq_lem_23,
    Finsupp.equivFunOnFinite_symm_eq_sum]

private theorem coeff_finsupp_eq_of_sum_lem {a u : aux_sym_384 dep → ℕ} (hu : ∀ β, u β ≤ auxDef_14040 p h β)
    (hau : ∑ β, a β ≤ ∑ β, u β) :
    (auxDef_2758 Z h).coeff (Finsupp.equivFunOnFinite.symm a) * Z.G.π u =
      if a = u then prodDef_37 Z (aux_sym_97 dep) (fun β => auxDef_14040 p h β - u β) * Z.G.π u
      else 0 := by
  classical
  have hD : (auxDef_2758 Z h - aux_sym_381 Z (finsetSumDef_82 Z h) (aux_sym_97 dep)).coeff
      (Finsupp.equivFunOnFinite.symm a) * Z.G.π u = 0 := by
    refine aux_eq_zero_lem_1199 Z.G fun t' => not_not.1 fun aux_sym_8036 => ?_
    have key := finset_lem_41 Z h _ u t' aux_sym_8036
    rw [finset_eq_zero_lem_13, add_zero, Finsupp.weight_eq_sum, sum_eq_lem_759] at key
    simp only [Finsupp.coe_equivFunOnFinite_symm, nsmul_eq_mul, mul_one] at key
    have : (∑ β, (a β : ℝ)) ≤ ∑ β, (u β : ℝ) := by exact_mod_cast hau
    linarith
  rw [← add_sub_cancel (aux_sym_381 Z (finsetSumDef_82 Z h) (aux_sym_97 dep)) (auxDef_2758 Z h),
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, hD, add_zero,
    ← AddMonoidAlgebra.coeff_mul_single_zero, ← aux_eq_lem_3320,
    le_of_list_lem_7 Z h u _ aux_lem_28460, ite_eq_left (fun β _ => hu β),
    aux_eq_lem_3320, AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, finsupp_eq_lem_181]
  by_cases hua : a = u
  · subst hua; simp
  · rw [ite_eq_right (fun e => hua (Finsupp.equivFunOnFinite.symm.injective e).symm),
      ite_eq_right hua]

private theorem aux_lem_31475 :
    Z.kernel h = Sub.linearMapComapDef_2 (prodDef_37 Z (aux_sym_97 dep) (auxDef_14040 p h)) ⊥ := by
  rw [eq_of_list_lem_78 Z finset_lem_20]; rfl

private theorem aux_lem_15838 : Z.G.AuxNs427 (Z.kernel h) := by
  obtain ⟨δ, hδ⟩ := exists_of_list_lem Z (aux_sym_97 dep) (auxDef_14040 p h)
  rw [aux_lem_31475]
  exact Z.G.aux_lem_20659 (φ := fun i => i + δ) hδ

omit [DecidableEq ι] [Fintype ι] in
private theorem aux_le_lem_2983 {t : aux_sym_384 dep → ℕ} (ht : ∀ β, auxDef_8919 p t β ≤ h) (β : aux_sym_384 dep) :
    t β ≤ auxDef_14040 p h β := by
  have hk : (0 : ℝ) < (p : ℝ) ^ β.1.2 := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have := ht β
  rw [auxDef_8919, div_le_iff₀ hk] at this
  rw [auxDef_14040]
  exact_mod_cast (by linarith : (t β : ℝ) ≤ (p : ℝ) ^ β.1.2 * h)

private theorem coeff_finsupp_le_of_finset_lem (F : Finset (aux_sym_384 dep → ℕ)) :
    (∀ t ∈ F, ∀ β, t β ≤ auxDef_14040 p h β) → ∀ S : Z.N.Sub Unit, S ≤ Z.G.aux_sym_60 ↑F →
    (∀ t ∈ F, S.linearMapDef_4 ((auxDef_2758 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) →
    aux_sym_6360 S ≤ ∑ t ∈ F, aux_sym_6360 (Z.kernel h ⊓ Z.G.aux_sym_60 {t}) := by
  classical
  refine Finset.induction_on_min_value (fun t => ∑ β, t β) F ?_ ?_
  · intro _ S hS _
    rw [Finset.coe_empty, Z.G.aux_eq_lem_150, le_bot_iff] at hS
    rw [hS, aux_eq_zero_lem_1398, Finset.sum_empty]
  intro a s ha aux_sym_2099 ih aux_sym_903 S hS h_step_12634
  set x := (auxDef_2758 Z h).coeff (Finsupp.equivFunOnFinite.symm a)
  have h_step_35346 : Z.G.aux_sym_297 ↑(insert a s) = Z.G.π a + Z.G.aux_sym_297 ↑s := by
    rw [Finset.coe_insert, Set.insert_eq, Z.G.aux_eq_lem_8747 (by simpa using ha), Z.G.aux_eq_lem_14439]
  have hxs : x * Z.G.aux_sym_297 ↑s = 0 := by
    rw [sum_eq_of_finset_lem_155, Finset.mul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [coeff_finsupp_eq_of_sum_lem Z h (aux_sym_903 u (Finset.mem_insert_of_mem hu)) (aux_sym_2099 u hu),
      ite_eq_right fun (e : a = u) => ha (e ▸ hu)]
  have hxa : x * Z.G.π a =
      prodDef_37 Z (aux_sym_97 dep) (fun β => auxDef_14040 p h β - a β) * Z.G.π a := by
    rw [coeff_finsupp_eq_of_sum_lem Z h (aux_sym_903 a (Finset.mem_insert_self a s)) le_rfl, ite_eq_left rfl]
  have hsplit : prodDef_37 Z (aux_sym_97 dep) (auxDef_14040 p h) = prodDef_37 Z (aux_sym_97 dep) a *
      prodDef_37 Z (aux_sym_97 dep) (fun β => auxDef_14040 p h β - a β) := by
    rw [← eq_of_list_lem_87]
    congr 1
    funext β
    simp [Nat.add_sub_cancel' (aux_sym_903 a (Finset.mem_insert_self a s) β)]
  have aux_sym_9255 : prodDef_37 Z (aux_sym_97 dep) (auxDef_14040 p h) * Z.G.π a =
      prodDef_37 Z (aux_sym_97 dep) a * (x * Z.G.aux_sym_297 ↑(insert a s)) := by
    rw [h_step_35346, mul_add, hxs, add_zero, hxa, hsplit, mul_assoc]
  have hfix : ∀ y ∈ S.1, ∀ i, (Z.G.aux_sym_297 ↑(insert a s)).1 (y i) = y i :=
    fun y hy => (aux_iff_lem_1415 Z.G).1 (hS hy)
  have aux_sym_6647 : ∀ y ∈ S.1, ∀ i, x.1 (y i) = 0 := fun y hy i => by
    have hmem : (fun i => x.1 (y i)) ∈ (S.linearMapDef_4 x).1 := ⟨y, hy, rfl⟩
    rw [h_step_12634 a (Finset.mem_insert_self a s), aux_iff_lem_291] at hmem
    exact congrFun hmem i
  rw [Finset.sum_insert ha, aux_eq_lem_3533 (Z.G.π a) S]
  refine add_le_add (aux_sym_4351.monotone (le_inf ?_ ?_))
    (ih (fun t ht => aux_sym_903 t (Finset.mem_insert_of_mem ht)) _ ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [aux_lem_31475, Sub.aux_iff_lem_262, aux_iff_lem_291]
    funext i
    change (prodDef_37 Z (aux_sym_97 dep) (auxDef_14040 p h)).1 ((Z.G.π a).1 (y i)) = 0
    rw [← aux_eq_lem_4517, aux_sym_9255, aux_eq_lem_4517, aux_eq_lem_4517, hfix y hy i, aux_sym_6647 y hy i, map_zero]
  · rw [AuxNs3239.aux_sym_60, Z.G.aux_eq_lem_14439]
    exact (Sub.aux_lem_23800 _).monotone_l le_top
  · rintro y ⟨hyS, hyk⟩
    rw [aux_iff_lem_1415]
    intro i
    have h₁ := hfix y hyS i
    have h₂ : (Z.G.π a).1 (y i) = 0 := congrFun (aux_iff_lem_291.1 (Sub.aux_iff_lem_262.1 hyk)) i
    rw [h_step_35346] at h₁
    change (Z.G.π a).1 (y i) + (Z.G.aux_sym_297 ↑s).1 (y i) = y i at h₁
    rwa [h₂, zero_add] at h₁
  · intro t ht
    exact le_bot_iff.1 (((Sub.aux_lem_23800 _).monotone_l inf_le_left).trans
      (h_step_12634 t (Finset.mem_insert_of_mem ht)).le)

private theorem le_of_coeff_finsupp_lem (H : Set (aux_sym_384 dep → ℕ)) (S : Z.N.Sub Unit)
    (hH : ∀ t ∈ H, ∀ β, auxDef_8919 p t β ≤ h) (hS : S ≤ Z.G.aux_sym_60 H)
    (h_step_12634 : ∀ t ∈ H, S.linearMapDef_4 ((auxDef_2758 Z h).coeff (Finsupp.equivFunOnFinite.symm t)) = ⊥) :
    aux_sym_6360 S ≤ aux_sym_6360 (Z.G.aux_sym_60 H ⊓ Z.kernel h) := by
  classical
  set F := (Fintype.piFinset fun β => Finset.range (auxDef_14040 p h β + 1)).filter (· ∈ H)
  have hF : (↑F : Set (aux_sym_384 dep → ℕ)) = H := by
    ext t
    simp only [F, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun h' => h'.2, fun ht => ⟨fun β => Nat.lt_succ_of_le (aux_le_lem_2983 h (hH t ht) β), ht⟩⟩
  have aux_sym_903 : ∀ t ∈ F, ∀ β, t β ≤ auxDef_14040 p h β := fun t ht β =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 ht).1 β))
  rw [← hF] at hS h_step_12634 ⊢
  have hU : (⋃ t ∈ F, ({t} : Set (aux_sym_384 dep → ℕ))) = ↑F := by ext; simp
  calc aux_sym_6360 S ≤ ∑ t ∈ F, aux_sym_6360 (Z.kernel h ⊓ Z.G.aux_sym_60 {t}) := coeff_finsupp_le_of_finset_lem Z h F aux_sym_903 S hS h_step_12634
    _ = aux_sym_6360 (Z.kernel h ⊓ Z.G.aux_sym_60 ↑F) := by
      rw [← hU, (aux_lem_15838 Z h).i_union_sum_eq_of_finset_lem F (fun t => {t})
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab)]
    _ = aux_sym_6360 (Z.G.aux_sym_60 ↑F ⊓ Z.kernel h) := by rw [inf_comm]
end aux_sym_5890

theorem aux_lem_10344 : primeDef_42 := fun _ _ _ _ _ _ Z h =>
  ⟨{ π := (auxDef_2758 Z h).coeff
     degree := sum_eq_of_coeff_lem Z h
     linear := mvpoly_coeff_eq_zero_lem_5 Z h
     short := le_of_coeff_finsupp_lem Z h }⟩

end aux_sym_5167.AuxNs6095
