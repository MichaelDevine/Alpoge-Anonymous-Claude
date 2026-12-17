import Proofs.Measure.MeasurableMeasureIntegrableEq51
import Proofs.Matrix.MatrixRingHomComplexDefs3
import Proofs.Measure.MeasureIntegrableIntegral114

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs4493
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open MeasureTheory Metric

theorem aux_sym_9551 {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem aux_sym_225 {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (aux_sym_2418 : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (h_step_30194 : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ aux_sym_4729.AuxNs915.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ aux_sym_4729.AuxNs915.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [aux_sym_2418]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have aux_sym_9222 : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) aux_sym_9222)⟩
  have u1 := aux_sym_9551 (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have aux_sym_8753 := aux_sym_9551 (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have aux_sym_10939 := aux_sym_9551 (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := aux_sym_9551 (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have h_step_45198 : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (aux_sym_9551 (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have h_step_16111 : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have h_step_49931 : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have h_step_19994 : (T ^ 2).exp ^ 7 ≤ aux_sym_4729.AuxNs915.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast aux_sym_9222)
  generalize (T ^ 2).exp = U at u1 aux_sym_8753 aux_sym_10939 u4 h_step_45198 h_step_16111 h_step_49931 h_step_19994
  have u0 : 0 ≤ U := by linarith
  have h_step_54870 : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, h_step_30194]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact h_step_19994

theorem aux_le_lem_6707 (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have h_step_10881 : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h_step_53081 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := aux_le_lem_2735 N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have aux_sym_3668 : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have h_step_35146 : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have aux_sym_3668 : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have h_step_2030 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have h_step_54076 : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have aux_sym_8976 : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have h_step_54353 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : AuxStruct54)
def auxDef_5142 : Type := {c : ℕ // 0 < c ∧ aux_sym_4729.AuxNs915.aux_sym_4414 c D}
def auxDef_11356 (aux_sym_4231 : auxDef_5142 D) : ℕ := aux_sym_4231.1

theorem aux_lt_lem_1275 (aux_sym_4231 : auxDef_5142 D) : 0 < auxDef_11356 D aux_sym_4231 := aux_sym_4231.2.1

theorem aux_lt_lem_752 (aux_sym_4231 : auxDef_5142 D) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < aux_sym_7793 D x y :=
  (aux_sym_4231.2.2 x hx y hy).1

theorem aux_le_lem_6529 (aux_sym_4231 : auxDef_5142 D) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    aux_sym_7793 D x y * (1 + aux_decl_452 D y x / auxDef_11356 D aux_sym_4231) ≤ 1 :=
  (aux_sym_4231.2.2 x hx y hy).2.1

theorem aux_le_lem_652 (aux_sym_4231 : auxDef_5142 D) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ aux_sym_7793 D x y * (1 + aux_decl_452 D y x) ^ auxDef_11356 D aux_sym_4231 :=
  (aux_sym_4231.2.2 x hx y hy).2.2.1

theorem aux_le_lem_3774 (aux_sym_4231 : auxDef_5142 D) {x y : aux_sym_3583 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) :
    aux_sym_8639 D x v ≤ (1 + √(aux_decl_452 D y x)) ^ auxDef_11356 D aux_sym_4231 * aux_sym_8639 D y v :=
  (aux_sym_4231.2.2 x hx y hy).2.2.2.1 v

theorem ennreal_le_of_measure_lem {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (h_step_11496 : aux_sym_8323) (h_step_15831 : auxDef_144) (aux_sym_4231 : auxDef_5142 D) (h_step_39488 : finsetCardDef_78)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | auxDef_4422 D g ≤ s} ≤ (⌊(2 * √s / √(r / (auxDef_11356 D aux_sym_4231 * 2 ^ auxDef_11356 D aux_sym_4231 *
      (1 + √s) ^ auxDef_11356 D aux_sym_4231)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | auxDef_4422 D g ≤ r} := by
  set c := auxDef_11356 D aux_sym_4231 with h_step_47321
  have hc : 0 < c := aux_lt_lem_1275 D aux_sym_4231
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with h_step_52427
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.aux_sym_6532 D.y₀).PosDef := D.mem.2
  have hy0 := aux_mem_lem_583 D
  have hnq := aux_le_lem_2521 D D.mem
  have h_step_45646 : ∀ v, aux_sym_8639 D D.y₀ (-v) = aux_sym_8639 D D.y₀ v := by intro v; simp [aux_sym_8639, Matrix.mulVec_neg]
  let O : Set (aux_sym_3583 D.n ℝ) := {x | (∃ h ∈ aux_sym_11009 D, x = h *ᵥ D.y₀) ∧ aux_sym_8639 D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (aux_sym_3583 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ aux_sym_8639 D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := h_step_39488 D.n ((δ ^ 2)⁻¹ • D.aux_sym_6532 D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v aux_sym_6589
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 aux_sym_6589
      refine ⟨?_, ?_⟩
      · have h1 : aux_sym_8639 D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have aux_sym_8036 : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem aux_sym_8036 hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have h_step_42453 : ∀ x ∈ O, ∃ x' ∈ F, aux_sym_8639 D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [aux_sym_8639] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' aux_sym_8036
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) aux_sym_8036
        · rw [h]; exact hcon z' h'
        · rw [h', ← h_step_45646, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' aux_sym_8036
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have h_step_1316 : ∀ x' ∈ F, ∃ h ∈ aux_sym_11009 D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh h_step_41708 hhx using h_step_1316
  have hsub : {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ s} ⊆ (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases h_step_47354 : g ∈ (aux_sym_11009 D : Set (aux_sym_6047 D.n))
    · right
      set x := of g *ᵥ D.y₀ with h_step_5469
      have h_step_30374 : x ∈ O := ⟨⟨of g, h_step_47354, rfl⟩, hg⟩
      obtain ⟨x', h_step_50451, hlt⟩ := h_step_42453 x h_step_30374
      refine Set.mem_iUnion₂.2 ⟨x', h_step_50451, ?_⟩
      set h := hh x' with h_step_41166
      have h_step_48353 : h ∈ aux_sym_11009 D := h_step_41708 x' h_step_50451
      have h_step_2136 : x' = h *ᵥ D.y₀ := hhx x' h_step_50451
      have h_step_55861 := aux_lem_4673 D h_step_48353
      have h_step_42674 : h⁻¹ ∈ aux_sym_11009 D := ((h_step_15831 D).2.2.1 h h_step_48353).2.1
      have h_step_49850 := aux_lem_4673 D h_step_42674
      have h_step_51427 : x ∈ D.X := (aux_lem_4673 D h_step_47354).2 D.y₀ hy0
      have hpX : x' ∈ D.X := h_step_2136 ▸ h_step_55861.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := h_step_49850.2 x h_step_51427
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [h_step_2136, mulVec_mulVec, nonsing_inv_mul _ h_step_55861.1.1, one_mulVec]
      show aux_decl_452 D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have h_step_27897 : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [h_step_27897]
      have ha : aux_decl_452 D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := aux_le_lem_3774 D aux_sym_4231 hpX hy0 (x - x')
        have hs' : aux_decl_452 D D.y₀ x' ≤ s := (hF.1 h_step_50451).2
        calc aux_decl_452 D x' x = aux_sym_8639 D x' (x - x') := rfl
          _ ≤ (1 + √(aux_decl_452 D D.y₀ x')) ^ c * aux_sym_8639 D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have aux_sym_5082 : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have aux_sym_9449 : 0 ≤ aux_decl_452 D x' x := aux_le_lem_2521 D (aux_mem_lem_1272 D hpX) _
      have aux_sym_799 : aux_decl_452 D x' x ≤ r / (c * 2 ^ c) := ha.trans aux_sym_5082.le
      have aux_sym_514 : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have h_step_46994 : aux_decl_452 D x' x ≤ 1 := aux_sym_799.trans ((div_le_one (by linarith)).2 (hr1.trans aux_sym_514))
      have hb1 := aux_le_lem_6529 D aux_sym_4231 hix hy0
      rw [← hip, aux_eq_lem_7001 D h_step_11496 (aux_sym_9159.aux_sym_373 h_step_11496) h_step_49850 h_step_51427 hpX] at hb1
      rw [hip] at hb1
      have hb2 := aux_le_lem_652 D aux_sym_4231 h_step_51427 hpX
      have aux_sym_989 := aux_lt_lem_752 D aux_sym_4231 h_step_51427 hpX
      have hle : 1 + aux_decl_452 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + aux_decl_452 D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) aux_sym_989
      have hbe := aux_le_lem_7042 c aux_sym_9449 h_step_46994
      have h_step_53852 : (2 : ℝ) ^ c * aux_decl_452 D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * aux_decl_452 D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : aux_decl_452 D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact h_step_47354
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  have hU : ∀ x' ∈ F, ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | auxDef_4422 D g ≤ r} := by
    intro x' hx'
    have hinv := ((h_step_15831 D).2.2.1 _ (h_step_41708 x' hx')).2.1
    have hm : @Measure.map (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ (fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := aux_sym_6047 D.n))).measurable
    have aux_sym_6184 : MeasurableSet {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (aux_sym_6047 D.n) (aux_sym_6047 D.n) _ _ (fun g : aux_sym_6047 D.n => ((hh x')⁻¹ * of g : aux_sym_5046 D.n ℝ)) ν)
          {g | auxDef_4422 D g ≤ r} := (Measure.map_apply hL aux_sym_6184).symm
      _ = ν {g | auxDef_4422 D g ≤ r} := by rw [hm]
  have h_step_41509 : ν (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ = 0 := hH.1
  calc ν {g | auxDef_4422 D g ≤ s}
      ≤ ν ((aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ ∪ ⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (aux_sym_11009 D : Set (aux_sym_6047 D.n))ᶜ + ν (⋃ x' ∈ F, {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : aux_sym_6047 D.n | auxDef_4422 D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq h_step_41509) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | auxDef_4422 D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | auxDef_4422 D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem ennreal_le_of_measure_lem_2 {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (h_step_11496 : aux_sym_8323) (h_step_15831 : auxDef_144) (aux_sym_4231 : auxDef_5142 D) (h_step_39488 : finsetCardDef_78) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * auxDef_11356 D aux_sym_4231 * 4 ^ auxDef_11356 D aux_sym_4231 + 1) ^ D.n ∧
      P = (auxDef_11356 D aux_sym_4231 + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | auxDef_4422 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | auxDef_4422 D g ≤ 1 / k} := by
  set c := auxDef_11356 D aux_sym_4231
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact h_step_53081
  refine (ennreal_le_of_measure_lem D hH h_step_11496 h_step_15831 aux_sym_4231 h_step_39488 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with aux_sym_5944
  have h_step_1054 : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [aux_sym_5944, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have h_step_33515 : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have aux_sym_1427 : 0 ≤ k * s := by positivity
  have h_step_53239 : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have aux_sym_1266 : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem aux_le_lem_8685 (aux_sym_4231 : auxDef_5142 D) {g : aux_sym_6047 D.n} (hg : g ∈ (aux_sym_11009 D : Set (aux_sym_6047 D.n))) :
    0 < aux_decl_156 D (of g *ᵥ D.y₀) ∧ aux_decl_156 D (of g *ᵥ D.y₀) * (1 + auxDef_4422 D g / auxDef_11356 D aux_sym_4231) ≤ 1 ∧
      1 ≤ aux_decl_156 D (of g *ᵥ D.y₀) * (1 + auxDef_4422 D g) ^ auxDef_11356 D aux_sym_4231 ∧ 0 ≤ auxDef_4422 D g := by
  have hy0 := aux_mem_lem_583 D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (aux_lem_4673 D hg).2 D.y₀ hy0
  have hr := aux_eq_lem_2225 D (aux_mem_lem_1272 D hx)
  refine ⟨?_, ?_, ?_, aux_le_lem_2521 D D.mem _⟩
  · rw [← hr]; exact aux_lt_lem_752 D aux_sym_4231 hx hy0
  · rw [← hr]; exact aux_le_lem_6529 D aux_sym_4231 hx hy0
  · rw [← hr]; exact aux_le_lem_652 D aux_sym_4231 hx hy0

theorem integral_ennreal_le_of_measure_lem_2 {ν : Measure (aux_sym_6047 D.n)} (hH : measureDef D ν) (aux_sym_4231 : auxDef_5142 D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (h_step_47766 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | auxDef_4422 D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | auxDef_4422 D g ≤ 1 / k})
    (h_step_2030 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (auxDef_11356 D aux_sym_4231 * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | auxDef_4422 D g ≤ 1 / k} := by
  set c := auxDef_11356 D aux_sym_4231
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have h_step_22640 : 0 < ρ := by positivity
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  set S : ℕ → Set (aux_sym_6047 D.n) := fun j => {g | ρ * 2 ^ j ≤ auxDef_4422 D g ∧ auxDef_4422 D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | auxDef_4422 D g ≤ 1 / k}
  have hsub : {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g} ⊆ ⋃ j, S j := by
    intro g hg
    have h_step_10759 : ρ ≤ auxDef_4422 D g := by
      rw [hρ, div_le_iff₀ aux_sym_6142, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (auxDef_4422 D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, auxDef_4422 D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ h_step_22640] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact h_step_10759
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := mem_of_measure_lem_2 D hH
  have h_step_12338 : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have h_step_54353 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have h_step_46593 : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have h_step_50624 : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem h_step_50624, ae_restrict_of_ae hG] with g h_step_2469 h_step_47354
      obtain ⟨h0, h1, -, aux_sym_2439⟩ := aux_le_lem_8685 D aux_sym_4231 h_step_47354
      refine ENNReal.ofReal_le_ofReal ?_
      have aux_sym_1386 : 1 ≤ 1 + auxDef_4422 D g / c := le_add_of_nonneg_right (by positivity)
      have h_step_22516 : aux_decl_156 D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : aux_decl_156 D (of g *ᵥ D.y₀) ≤ (1 + auxDef_4422 D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ (k / 2) := aux_le_lem_8724 h0.le h_step_22516 k
        _ ≤ ((1 + auxDef_4422 D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + auxDef_4422 D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact h_step_2469.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | auxDef_4422 D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact h_step_47766 k aux_sym_6640 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have h_step_3210 : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [h_step_3210]
          have hk' := h_step_2030 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, h_step_46593]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have h_step_54523 : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum h_step_12338
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, h_step_54523]
end

theorem aux_decl_255 (h_step_11496 : aux_sym_8323) (h_step_15831 : auxDef_144) (h_step_39488 : finsetCardDef_78) : aux_sym_4729.AuxNs915.auxDef_3462 := by
  intro D ν R₀ hH ⟨aux_sym_6612, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨aux_sym_4231, aux_sym_1252⟩ : ∃ h : auxDef_5142 D, auxDef_11356 D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, aux_sym_2418⟩, h_step_47766⟩ := ennreal_le_of_measure_lem_2 D hH h_step_11496 h_step_15831 aux_sym_4231 h_step_39488
  obtain ⟨A₁, hA₁, h_step_30194, h_step_2030⟩ := aux_le_lem_6707 (auxDef_11356 D aux_sym_4231) P (aux_lt_lem_1275 D aux_sym_4231)
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_225 aux_sym_6612 r1 aux_sym_1252 aux_sym_2418 eA h_step_30194
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast aux_sym_6691.trans hk'
  clear eA aux_sym_2418 h_step_30194 aux_sym_6691 hk'
  generalize aux_sym_4729.AuxNs915.X 2 (R₀ : ℝ) = Y at aux_sym_8407 ⊢
  set c := auxDef_11356 D aux_sym_4231 with h_step_47321
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast aux_lt_lem_1275 D aux_sym_4231
  set E := Real.exp c with hE
  have h_step_4308 : 0 < E := Real.exp_pos _
  dsimp only
  have aux_sym_6640 : 1 ≤ k := by omega
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
  have aux_sym_6142 : (0 : ℝ) < k := by linarith
  set m := ν {g | auxDef_4422 D g ≤ 1 / k} with h_step_20199
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := mem_of_measure_lem_2 D hH
  have hqm : Measurable (auxDef_4422 D) := (continuous_lem_56 D).measurable
  have hcont : Continuous fun g : aux_sym_6047 D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := aux_sym_6047 D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) := (measurable_lem_116 D).comp hcont.measurable
  have h_step_31256 : Measurable fun g : aux_sym_6047 D.n => aux_decl_156 D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have aux_sym_4595 : Measurable fun g : aux_sym_6047 D.n => √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) := h_step_31256.sqrt
  have h_step_44514 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have aux_sym_2202 : ∀ᵐ g ∂ν, 0 ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∧
      aux_decl_156 D (of g *ᵥ D.y₀) ^ k ≤ √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∧ √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (auxDef_4422 D g ≤ 1 / k → E⁻¹ ≤ aux_decl_156 D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, aux_sym_2439⟩ := aux_le_lem_8685 D aux_sym_4231 hg
    set a := aux_decl_156 D (of g *ᵥ D.y₀)
    have aux_sym_4153 : a ≤ 1 := by
      have : 1 ≤ 1 + auxDef_4422 D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le aux_sym_4153
    have h_step_48997 : 0 ≤ a ^ k := by positivity
    refine ⟨h_step_48997, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq h_step_48997).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + auxDef_4422 D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + auxDef_4422 D g) ^ c)]
      have hb2 : ((1 + auxDef_4422 D g) ^ c) ^ k ≤ E := by
        calc ((1 + auxDef_4422 D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + auxDef_4422 D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + auxDef_4422 D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have aux_sym_6184 : MeasurableSet {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have h_step_15753 := integral_ennreal_le_of_measure_lem_2 D hH aux_sym_4231 hA hA₁ h_step_47766 h_step_2030 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have h_step_20283 : ∫⁻ g in {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (aux_sym_2202.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : aux_sym_6047 D.n | 1 ≤ k * auxDef_4422 D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * auxDef_4422 D g < 1 := not_le.1 hg
          show auxDef_4422 D g ≤ 1 / k
          rw [le_div_iff₀ aux_sym_6142]; linarith [mul_comm (auxDef_4422 D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add h_step_15753 h_step_20283
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have h_step_43311 : ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : aux_sym_6047 D.n => √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨aux_sym_4595.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 h_step_43311⟩
  have h_step_5244 : ∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (aux_sym_2202.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have h_step_15818 : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : aux_sym_6047 D.n | auxDef_4422 D g ≤ 1 / k}, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem aux_sym_6184, ae_restrict_of_ae aux_sym_2202] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (aux_sym_2202.mono fun g h => h.1) h_step_31256.aestronglyMeasurable
  have h_step_36126 : ∫ g, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) aux_sym_4595.aestronglyMeasurable
  have h_step_35881 := h_step_5244.trans_lt h_step_43311
  have h_step_37784 : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have h_step_11860 : E⁻¹ * m.toReal ≤ ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono h_step_35881.ne h_step_15818
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) h_step_11860, ?_, ?_⟩
  · rw [h_step_36126]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_8407 (le_trans (by positivity) h_step_11860)
  · intro R hR1
    have h_step_12408 : 0 < R := by linarith
    obtain ⟨ε, h_step_52731⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := h_step_52731 ▸ div_pos (lt_of_lt_of_le (by positivity) aux_sym_8407) h_step_12408
    rw [← h_step_52731]
    have ht := integral_ennreal_le_of_measure_lem_2 D hH aux_sym_4231 hA hA₁ h_step_47766 h_step_2030 hk hR1
    have hT : MeasurableSet {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have h_step_39840 : ∫ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, ENNReal.ofReal √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) aux_sym_4595.aestronglyMeasurable
    show ∫ g in {g : aux_sym_6047 D.n | R ≤ k * auxDef_4422 D g}, √(aux_decl_156 D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [h_step_39840]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have h_step_3676 : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ h_step_4308, h_step_52731, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) h_step_12408.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, aux_decl_156 D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end aux_sym_6671.aux_sym_10278.AuxNs4493
