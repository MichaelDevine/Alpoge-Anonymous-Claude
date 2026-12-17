import Proofs.NumberField.NumberFieldMatrixFinrankEq43
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
open NumberField
open aux_sym_9078.aux_sym_6091.aux_sym_5345 (aux_sym_5800)

theorem sum_exists_of_number_field_complex_lem (wt : aux_sym_10314) {k : AuxStruct297} [NumberField k] {ι : Type} [Fintype ι] (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ)
    (h : ∀ i, aux_sym_7418 k (P i) (t i)) : aux_sym_7418 k (fun O => ∃ i, P i O) (∑ i, t i) :=
  (wt k).1 ι _ P t _ (fun i _ => h i) fun _ _ ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, hi⟩
theorem aux_lem_12440 (wt : aux_sym_10314) {k : AuxStruct297} [NumberField k] {P Q R : ValuationSubring ℂ → Prop} {t t' : ℝ} (h : aux_sym_7418 k P t)
    (h' : aux_sym_7418 k Q t') (e : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → R O → P O ∨ Q O) : aux_sym_7418 k R (t + t') := by
  have := (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b t t') R (by rintro (_ | _) -; exacts [h', h])
    fun O a b => (e O a b).elim (fun x => ⟨true, Finset.mem_univ _, x⟩) fun x => ⟨false, Finset.mem_univ _, x⟩
  rwa [Fintype.sum_bool] at this
def aux_sym_7689 {k : AuxStruct297} (u : aux_sym_3063 g r M → k) (aux_sym_8261 : aux_sym_6554 r → ℕ) (C N₀ : ℕ) (c₁ : aux_sym_6119 g M) (a : aux_sym_3063 g r M → ℕ) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ u (none, c₁) ≠ 0 ∧ 0 < a (none, c₁) ∧
  (∃ b : AuxStruct24 g, ∀ c, aux_sym_9078.aux_sym_6091.AuxNs2220 b c → u (none, c) = 0 ∨ 0 < a (none, c)) ∧
  (∀ c, u c ≠ 0 → C * |(a c : ℚ) - N₀ * a (none, c₁) * aux_sym_8261 c.1| ≤ N₀) ∧ ∃ π : k, π ≠ 0 ∧ O.valuation (π : ℂ) < 1 ∧
    (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ c, u c ≠ 0 → O.valuation ((u c * u (none, c₁) ^ (N₀ * aux_sym_8261 c.1) : k) : ℂ) = O.valuation (π : ℂ) ^ a c
theorem exists_of_number_field_prime_lem (M0 : 0 < M) {T : aux_sym_3628 (g + r)} {k : AuxStruct297} [NumberField k] {y : aux_sym_3063 g r M × aux_sym_3063 g r M → k} (hy : aux_sym_7939 M T k y)
    {U : Finset (aux_sym_6119 g M)} (hU : finsetCardDef_52 U) (off : ∀ c ∈ U, aux_sym_2832.co M T (none, c) ≠ 0) {aux_sym_8261 : aux_sym_6554 r → ℕ} (n0 : aux_sym_8261 none = 0)
    (n1 : ∀ o, aux_sym_8261 o ≤ r ∧ (o ≠ none → 0 < aux_sym_8261 o)) (C : ℕ) {A : ℕ} (aux_sym_2105 : 0 < A) {O : ValuationSubring ℂ} {p : ℕ}
    (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) (h_step_51333 : O.valuation (M : ℂ) = 1) (aux_sym_8494 : ¬ complexDef_463 M T O)
    (aux_sym_10448 : ∀ i, y i ≠ 0 → ∀ π : k, O.valuation (π : ℂ) < 1 → O.valuation (π : ℂ) ^ A < O.valuation (y i : ℂ)) :
    ∃ (c₀ c₁ : aux_sym_6119 g M) (a : aux_sym_3063 g r M → Fin (A + (C + 1) * A * A * r)),
      aux_sym_7689 (fun c => y (c, none, c₀)) aux_sym_8261 C ((C + 1) * A) c₁ (fun c => a c) O := by
  haveI : Nonempty (aux_sym_6119 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  obtain ⟨c₀, aux_sym_4537⟩ := Finite.exists_max fun c => O.valuation (aux_sym_2832.co M T (none, c))
  obtain ⟨b₀, hb₀⟩ := not_forall.1 aux_sym_8494
  obtain ⟨c₁, aux_sym_1323, aux_sym_1492⟩ := hU.2 b₀
  have d0 : 0 < O.valuation (aux_sym_2832.co M T (none, c₀)) := (zero_lt_iff.2 ((map_ne_zero _).2 (off c₁ aux_sym_1323))).trans_le (aux_sym_4537 c₁)
  have v : ∀ x, O.valuation (y (x, none, c₀) : ℂ) = O.valuation (aux_sym_2832.co M T x) / O.valuation (aux_sym_2832.co M T (none, c₀)) :=
    fun x => by rw [hy.2.2, aux_sym_638, map_div₀]
  have aux_sym_1850 : ∀ x, y ((none, c₀), x) = (y (x, none, c₀))⁻¹ := fun x => Subtype.ext (by
    rw [IntermediateField.coe_inv, hy.2.2, hy.2.2, aux_sym_638, aux_sym_638, inv_div])
  have z0 : y ((none, c₁), none, c₀) ≠ 0 := fun e => by
    have := v (none, c₁)
    rw [e, ZeroMemClass.coe_zero, map_zero] at this
    exact div_ne_zero ((map_ne_zero _).2 (off c₁ aux_sym_1323)) d0.ne' this.symm
  obtain ⟨π, h_step_47251, h_step_31248, h_step_20989, ord⟩ := complex_ne_zero_of_prime_lem_3 (k := k) pp vp
  have aux_sym_6713 : 0 < O.valuation (π : ℂ) := zero_lt_iff.2 ((map_ne_zero _).2 fun e => h_step_47251 (Subtype.ext e))
  have : ∀ x : aux_sym_3063 g r M, ∃ b : ℤ, -(A : ℤ) < b ∧ b < A ∧ (x.1 = none → 0 ≤ b) ∧ (y (x, none, c₀) ≠ 0 →
      O.valuation (y (x, none, c₀) : ℂ) = O.valuation (π : ℂ) ^ b ∧ (x.1 = none → aux_sym_9078.aux_sym_6091.AuxNs2220 b₀ x.2 → 0 < b)) := fun x => by
    by_cases x0 : y (x, none, c₀) = 0
    · exact ⟨0, by omega, by omega, fun _ => le_rfl, fun h => (h x0).elim⟩
    obtain ⟨b, e⟩ := ord _ x0
    have a1 := aux_sym_10448 _ x0 π h_step_31248
    have a2 := aux_sym_10448 ((none, c₀), x) (by rw [aux_sym_1850]; exact inv_ne_zero x0) π h_step_31248
    rw [aux_sym_1850, IntermediateField.coe_inv, map_inv₀, e, ← _root_.zpow_neg, ← _root_.zpow_natCast,
      zpow_lt_zpow_iff_right_of_lt_one₀ aux_sym_6713 h_step_31248] at a2
    rw [e, ← _root_.zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ aux_sym_6713 h_step_31248] at a1
    obtain ⟨o, c⟩ := x
    refine ⟨b, by omega, a1, ?_, fun _ => ⟨e, ?_⟩⟩
    · rintro rfl
      rw [← zpow_le_one_iff_right_of_lt_one₀ aux_sym_6713 h_step_31248, ← e, v]
      exact div_le_one_of_le₀ (aux_sym_4537 c) zero_le
    · rintro rfl cl
      rw [← zpow_lt_one_iff_right_of_lt_one₀ aux_sym_6713 h_step_31248, ← e, v, div_lt_one₀ d0]
      exact not_le.1 fun h => hb₀ ⟨c, cl, fun c' => (aux_sym_4537 c').trans h⟩
  choose b aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 using this
  obtain ⟨β, hβ⟩ := Int.eq_ofNat_of_zero_le (aux_sym_5404 (none, c₁) rfl)
  have h_step_31829 : 0 < β := by have := (aux_sym_9087 _ z0).2 rfl aux_sym_1492; omega
  have h_step_42040 : β ≤ A := by have := aux_sym_6691 (none, c₁); omega
  have : ∀ x : aux_sym_3063 g r M, ∃ a : Fin (A + (C + 1) * A * A * r), ((a : ℕ) : ℤ) = b x + ((C + 1) * A * β * aux_sym_8261 x.1 : ℕ) := fun x => by
    have aux_sym_5336 : (C + 1) * A * β * aux_sym_8261 x.1 ≤ (C + 1) * A * A * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h_step_42040) (n1 _).1
    have aux_sym_5555 : 0 ≤ b x ∨ A ≤ (C + 1) * A * β * aux_sym_8261 x.1 := by
      by_cases h : x.1 = none
      · exact .inl (aux_sym_5404 x h)
      · exact .inr (((Nat.le_mul_of_pos_left A C.succ_pos).trans (Nat.le_mul_of_pos_right _ h_step_31829)).trans
          (Nat.le_mul_of_pos_right _ ((n1 _).2 h)))
    have := aux_sym_8407 x
    have := aux_sym_6691 x
    generalize (C + 1) * A * β * aux_sym_8261 x.1 = s at *
    exact ⟨⟨(b x + s).toNat, by omega⟩, by simp only; omega⟩
  choose a ha using this
  have aux_sym_5420 : ∀ c, ((a (none, c) : ℕ) : ℤ) = b (none, c) := fun c => by rw [ha, n0]; simp
  have a1 : (a (none, c₁) : ℕ) = β := by have := aux_sym_5420 c₁; omega
  refine ⟨c₀, c₁, a, h_step_51333, z0, h_step_31829.trans_eq a1.symm, ⟨b₀, fun c cl => or_iff_not_imp_left.2 fun h => ?_⟩, fun x _ => ?_, π, h_step_47251, h_step_31248, h_step_20989,
    fun x h => ?_⟩
  · have := (aux_sym_9087 _ h).2 rfl cl
    have := aux_sym_5420 c
    simp only; omega
  · have e : ((a x : ℕ) : ℚ) = b x + ((C + 1) * A : ℕ) * β * aux_sym_8261 x.1 := by exact_mod_cast ha x
    have f : |(b x : ℚ)| ≤ A := by exact_mod_cast (abs_lt.2 ⟨aux_sym_8407 x, aux_sym_6691 x⟩).le
    simp only [a1, e, add_sub_cancel_right]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℚ) C), Nat.cast_nonneg (α := ℚ) A]
  · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow]
    rw [(aux_sym_9087 _ h).1, (aux_sym_9087 _ z0).1, hβ, ← _root_.zpow_natCast _ (a x : ℕ), ha, zpow_add₀ aux_sym_6713.ne', _root_.zpow_natCast,
      _root_.zpow_natCast, ← pow_mul]
    congr 2; ring

set_option maxHeartbeats 600000 in
theorem aux_lem_32200 (aux_sym_1699 : AuxStruct184) (l : aux_sym_3875) (hM : aux_sym_7922) : auxDef_5930 := by
  intro hC h2 wt aux_sym_8407 _ g M lw r
  classical
  have M0 := aux_lt_lem_882 lw
  obtain ⟨m, I, hI⟩ := aux_eq_lem_16431 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨aux_sym_8261, n0, n1⟩ := aux_eq_zero_lem_2034 r
  obtain ⟨c', 𝒯, aux_sym_1573, hT⟩ := lw.2.1 g (.inl rfl)
  have aux_sym_9404 := hM g r M c' 𝒯 aux_sym_1573
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (aux_sym_6119 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (aux_sym_3063 g r M) = q := ⟨_, rfl⟩
  have aux_sym_2443 := (aux_sym_5800.const 2).mul aux_sym_5800.aux_decl_6
  have aux_sym_1137 := (aux_sym_5800.const (C + 1)).mul aux_sym_2443
  have pE := aux_sym_2443.add ((aux_sym_1137.mul aux_sym_2443).mul (aux_sym_5800.const r))
  have aux_sym_2030 := (aux_sym_5800.const q₀).mul ((aux_sym_5800.const q₀).mul (pE.pow q))
  have aux_sym_5994 := (((aux_sym_5800.const 2).mul pE).add (aux_sym_5800.const 1)).mul ((aux_sym_5800.const 1).add (aux_sym_1137.mul (aux_sym_5800.const r)))
  have aux_sym_5409 := ((aux_sym_2443.mul (aux_sym_2030.mul ((aux_sym_5800.const m).mul aux_sym_5994))).add pE).add (aux_sym_5800.const 2)
  obtain ⟨e, he⟩ := (aux_sym_5800.const (M + 1)).add ((aux_sym_2030.add (aux_sym_5800.const 1)).mul (aux_sym_5409.pow c))
  refine ⟨2 * e, fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := aux_le_lem_8293 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩ := aux_sym_9404.off T hy.1
  have aux_sym_5928 := fun O p => exists_of_number_field_prime_lem (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 aux_sym_8753) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top aux_sym_5928
  generalize (C + 1) * (2 * a) = N₀ at top aux_sym_5928
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have aux_sym_6643 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have aux_sym_3055 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have aux_sym_2416 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  have h_step_44196 := aux_sym_6339 y
  obtain ⟨H, hb, hH⟩ := aux_le_lem_1471 y
  have aux_sym_7014 : aux_sym_7288.aux_sym_9820 M ^ (8 * M ^ 2) = 1 := aux_sym_9078.aux_sym_6091.R.aux_eq_lem_2796 M0
  have h_step_30105 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : aux_sym_6119 g M) (o : aux_sym_3063 g r M → ℕ), (∀ x, o x ≤ E) →
      aux_sym_7418 k (aux_sym_7689 (fun x => y (x, none, c₀)) aux_sym_8261 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o h_step_43641
    by_cases ex : ∃ O, aux_sym_7689 (fun x => y (x, none, c₀)) aux_sym_8261 C N₀ c₁ o O
    swap
    · exact aux_lem_29647 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, aux_sym_543, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have aux_sym_10798 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : aux_sym_2832.co M T (none, c₀) ≠ 0 := fun e => aux_sym_10798 (by rw [← hz, hy.2.2, aux_sym_638, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : aux_sym_3628 r) ∈ aux_sym_9204 ℂ (submoduleDef_146 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := aux_eq_lem_13636 l aux_sym_8407 M aux_lem_11128 hy.1 hS
    have w₁ := (((l.fld_1691 g r).2.2 T hy.1).2.2.2.2.2 _ aux_lem_11128).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + aux_sym_161 g _ = T₁ at sh w₁
    replace sh : ∀ x, aux_sym_2832.co M T₁ x = aux_sym_2832.co M T x * z ^ (N₀ * aux_sym_8261 x.1) := fun x => by
      have e : aux_sym_5202 1 x.1 = aux_sym_8261 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [aux_sym_5202, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, eq_of_complex_lem_713, e, aux_sym_9078.ex]
      nth_rewrite 2 [← exp_log aux_sym_10798]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : aux_sym_2832.co M T₁ (none, c₀) = aux_sym_2832.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : aux_sym_7939 M T₁ k fun i => y i * z ^ (N₀ * aux_sym_8261 i.1.1) / z ^ (N₀ * aux_sym_8261 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [aux_sym_638, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, aux_sym_638]⟩
    obtain ⟨u, hu⟩ : ∃ u : aux_sym_3063 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * aux_sym_8261 x.1) = u x := ⟨_, fun _ => rfl⟩
    have aux_sym_10895 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have aux_sym_10152 : ∀ x, aux_sym_2832.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have aux_sym_538 : ∀ x, (u x : ℂ) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T₁ x := fun x => by
      rw [F.aux_sym_138, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, aux_sym_638]
    have bu : ∀ x, aux_sym_5258 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : aux_sym_5258 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have aux_sym_2422 : ∀ x, aux_sym_5258 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have h_step_45353 : ∀ x, aux_sym_5258 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).aux_decl_448 ((aux_sym_10895 ▸ bu _ : aux_sym_5258 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := h_step_43641 x; have := h_step_43641 (none, c₁); omega))
    obtain ⟨ξ, yz, h_step_49825, -, -, aux_sym_7049, h_step_5015, h_step_37281, h_step_9530, aux_sym_3246⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : aux_sym_6738 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [h_step_49825],
      fun x => ⟨by simp only [aux_sym_7049, aux_sym_538], by simp only [h_step_5015, aux_sym_538]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [aux_sym_10895] using z0, aux_sym_543, fun x => (h_step_43641 x).trans (by omega), by rw [yz, aux_sym_7049, aux_sym_10895], fun x => by rw [aux_sym_7049, h_step_5015],
        fun x h => by simpa [aux_sym_7049] using h, fun x h => ⟨by rw [aux_sym_7049, yz, h_step_37281, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, aux_sym_10152 _ (Finset.prod_ne_zero_iff.1 aux_sym_8753 x h)⟩⟩, fun o => (aux_sym_10939 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_10152 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [h_step_37281, h_step_9530]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have aux_sym_3389 := (aux_sym_2422 (none, c₁)).aux_lem_95 (y := 0) Height.logHeight₁_zero W
    refine aux_lem_11278 ((hC I c₀ _ T₁ T₁ (submoduleDef_146 r) k ξ hat his (by rwa [yz]) aux_lem_11128 rfl).resolve_left
      fun o => nd (aux_lem_13257 aux_sym_1699 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (aux_sym_3246 (aux_sym_5258 H · W) (aux_sym_10895 ▸ aux_sym_2422 _) (aux_sym_3389.aux_lem_95 (aux_sym_9078.aux_sym_6091.aux_sym_5345.eq_zero_of_number_field_lem_13 h_step_30105 (Subtype.ext aux_sym_7014)) _) aux_sym_3389 aux_sym_3389 aux_sym_2422 aux_sym_2422 h_step_45353
          fun x => (h_step_45353 x).aux_decl_130)) (Nat.cast_nonneg _)) _)
    rintro O ⟨h_step_51333, -, -, -, -, π, h_step_47251, h_step_31248, aux_sym_4537, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have aux_sym_6713 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => h_step_47251 (Subtype.ext e)
    have aux_sym_5163 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := aux_sym_10895 ▸ ord _ (aux_sym_10895 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' h_step_31248.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow aux_sym_543.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, aux_sym_5163, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ aux_sym_6713)
    refine ⟨aux_sym_3246 (fun x => (x : ℂ) ∈ O) (aux_sym_10895 ▸ mem _) ((O.valuation_le_one_iff _).1 (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_lem_18375 O h_step_30105 aux_sym_7014).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, aux_sym_5163]; exact pow_lt_one' h_step_31248 aux_sym_543.ne',
      fun O' e p j pp aux_sym_8204 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := aux_sym_1626 e
    obtain ⟨N, s', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := h2 g r M lw c₀ T₁ k _ (submoduleDef_146 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) aux_lem_11128 pp (by omega)
      (by rw [map_mul, complex_eq_of_alg_hom_comap_lem e h_step_51333, vp, one_mul]) π.2 (fun e => h_step_47251 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 h_step_31248)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (aux_sym_4537 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using aux_sym_5163))
      fun h => by have := Nat.le_of_dvd aux_sym_543 h; have := h_step_43641 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', aux_sym_5336, aux_sym_5555, aux_sym_3657, fun a η D i _ => aux_sym_9236 a η D i⟩
  have f1 := sum_exists_of_number_field_complex_lem wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases aux_sym_3129 : y i = 0
      · exact aux_lem_29647 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 aux_sym_3129
      · exact aux_lem_11278 ((wt k).2.2.1 (y i) (2 * a) aux_sym_3129 (by omega)) (fun O h => h.2) le_rfl
  have f2 := sum_exists_of_number_field_complex_lem wt _ _ fun c₀ => sum_exists_of_number_field_complex_lem wt _ _ fun c₁ => sum_exists_of_number_field_complex_lem wt _ _ fun o : aux_sym_3063 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine aux_lem_11278 (aux_lem_12440 wt ((wt k).2.1 M M0) (aux_lem_12440 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact aux_sym_5928 O p pp vp v h fun i aux_sym_3129 π h_step_31248 => not_le.1 fun le => hn ⟨i, aux_sym_3129, π, h_step_31248, le⟩
  · have := aux_le_lem_7289 (n := n) (w := m * W) (P := P) h_step_44196 A2 a1 (by omega)
    have := Real.log_le_self aux_sym_2416
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left h_step_44196 (by positivity) (by push_cast; linarith)
    linarith
end aux_sym_2832.aux_sym_7288.aux_sym_2249
