import Proofs.General.AuxLemmas639
import Proofs.NumberField.NumberFieldValuationMvpoly9

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module

namespace aux_sym_5167.AuxNs5216.AuxNs5170

private theorem log_i_sup_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : AuxNs400 k K} (Δ : AuxNs4000 Y) (P : aux_sym_4157.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem le_of_number_field_place_lem_22 {F : Type} [Field F] [NumberField F] (z : AuxStruct13 K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : aux_decl_310 Δ P ι m f u y i ∈ z.A) (aux_sym_1386 : w (z.val (aux_decl_310 Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (aux_sym_5952 : ι (P.aux_sym_10671 u) ∈ z.A) (h_step_35628 : ι (P.aux_sym_10671 u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.aux_sym_10671 u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = aux_decl_310 Δ P ι m f u y i * y ^ m * ι (P.aux_sym_10671 u) ^ (m * Δ.level) := by
    simp only [aux_decl_310, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← aux_lem_531 z hfi, key, aux_lem_585 z (mul_mem hq (pow_mem hy m)) (pow_mem aux_sym_5952 _),
    aux_lem_585 z hq (pow_mem hy m), aux_lem_531 z hy, aux_lem_531 z aux_sym_5952, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.aux_sym_10671 u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (aux_decl_310 Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.aux_sym_10671 u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.aux_sym_10671 u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right aux_sym_1386 h0
    _ = _ := by ring

open Classical in
theorem aux_lem_5742 {F : Type} [Field F] [NumberField F] [Algebra k F] (z : AuxStruct13 K F) (w : FinitePlace F)
    (c : AuxNs5881 Δ P) (u : Fin P.n → P.K) (hc : AuxNs91 Δ P c) (hu : aux_sym_288 Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ finsetDef_232 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ auxDef_9224 Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (aux_sym_706 : z.val (f 0) ≠ 0)
    (aux_sym_5952 : ι (P.aux_sym_10671 u) ∈ z.A) (hJ' : (ι (P.aux_sym_10671 u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, aevalDef_34 Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.aux_sym_10671 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.numberFieldPlaceIdealDef_5 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := ideal_lt_lem w
  have h_step_33088 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_step_7190 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_step_35628 : ι (P.aux_sym_10671 u) ≠ 0 := (map_ne_zero ι).2 (aux_ne_zero_lem_286 Δ P hc hu)
  have h_step_54908 : 0 < w (z.val (ι (P.aux_sym_10671 u))) := FinitePlace.pos_iff.2 (aux_lem_253 z aux_sym_5952 hJ' h_step_35628)
  have hL : Δ.level ≠ 0 := Δ.aux_sym_1705.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_7639 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.aux_sym_10671 u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.aux_sym_10671 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.numberFieldPlaceIdealDef_5 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_i_sup_le_lem w (fun i => z.val (f i)) hL aux_sym_706 (mul_pos (pow_pos h_step_54908 m) (pow_pos h_step_7190 m)).le h
    rw [Real.log_mul (pow_pos h_step_54908 m).ne' (pow_pos h_step_7190 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have h_step_52665 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.aux_sym_10671 u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.numberFieldPlaceIdealDef_5 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.aux_sym_10671 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.numberFieldPlaceIdealDef_5 (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := log_i_sup_le_lem w (fun i => z.val (f i)) hL aux_sym_706 (pow_pos h_step_54908 m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ finsetDef_210 Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [finsetDef_232, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ finsetDef_55 Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [auxDef_9224, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [aux_sym_288] at hu
  | unit u' =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.aux_sym_10671 u' ≠ 0 from hc)
      rw [aux_sym_4157.Pair.aux_sym_10671]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, aux_sym_4153⟩ := hA' (ι (u' i)) (by simp [finsetDef_210])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [finsetDef_210])
      have aux_sym_8036 : z.val (ι (u' i)) ≠ 0 := aux_lem_253 z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [aux_sym_63 z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 aux_sym_8036)] at hb1
      exact le_antisymm aux_sym_4153 hb1
    refine h_step_52665 (fun i => ?_) ?_
    · have hq := hA' (aux_decl_310 Δ P ι m f u' 1 i) (by simp [finsetDef_210])
      refine (le_of_number_field_place_lem_22 Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) aux_sym_5952 h_step_35628).trans ?_
      rw [aux_lem_319, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [finsetDef_55])
    have h_step_55359 := ideal_le_of_place_lem_3 w hx1
    refine h_step_7639 fun i => ?_
    have hq := hA' (aux_decl_310 Δ P ι m f u' (x ^ Δ.level) i) (by simp [finsetDef_210])
    refine (le_of_number_field_place_lem_22 Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      aux_sym_5952 h_step_35628).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_step_55359 _
    rw [aux_lem_531 z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_step_54908.le _) _)
  | eqn u' x j b l =>
    simp only [aux_sym_288, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, h_step_38068⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [finsetDef_55])
    have aux_sym_989 : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := aux_lem_253 z (hx b) (hx' b) aux_sym_989
    have h_step_12737 : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have h_step_54047 : ∀ l', z.val (aevalDef_34 Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (aeval_eq_of_mvpoly_lem_144 z hk Y.x hx (Δ.eqn j l')).2
    have h_step_4981 : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [finsetDef_210])).2
      rwa [aux_lem_517 z (hx i) (hx b) (hx' b), map_div₀, div_le_one h_step_12737] at h
    have h_step_12001 : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← h_step_54047, ← h_step_54047]
      have hq := hA' (aevalDef_34 Δ j l' / aevalDef_34 Δ j l) (by simp [finsetDef_210])
      have e : aevalDef_34 Δ j l' = aevalDef_34 Δ j l' / aevalDef_34 Δ j l * aevalDef_34 Δ j l := (div_mul_cancel₀ _ h_step_38068).symm
      calc w (z.val (aevalDef_34 Δ j l')) = w (z.val (aevalDef_34 Δ j l' / aevalDef_34 Δ j l * aevalDef_34 Δ j l)) := by rw [← e]
        _ = w (z.val (aevalDef_34 Δ j l' / aevalDef_34 Δ j l)) * w (z.val (aevalDef_34 Δ j l)) := by
          rw [aux_lem_585 z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (aevalDef_34 Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (aevalDef_34 Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l) (by simp [finsetDef_210])
      have ha' := hA' (aevalDef_34 Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [finsetDef_210])
      have aux_sym_8200 : x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l * (aevalDef_34 Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (aevalDef_34 Δ j l)]
        exact div_self (mul_ne_zero h_step_38068 (mul_ne_zero hx0 (pow_ne_zero _ aux_sym_989)))
      have hw := congrArg w (congrArg z.val aux_sym_8200)
      rw [aux_lem_585 z ha.1 ha'.1, map_mul, aux_lem_319, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / aevalDef_34 Δ j l * aevalDef_34 Δ j l :=
        (div_mul_cancel₀ _ h_step_38068).symm
      have he := congrArg w (congrArg z.val e)
      rw [aux_lem_585 z hxA (pow_mem (hx b) _), aux_lem_531 z (hx b), aux_lem_585 z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have h_step_28292 : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [aux_lem_14704 Δ (fun i => z.val (Y.x i)) w j b l h_step_4981 h_step_12001, ← h_step_54047, ← hX,
        mul_div_assoc, div_self (pow_pos h_step_12737 _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.aux_sym_10671 u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (aux_decl_310 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [finsetDef_210])
      have h := le_of_number_field_place_lem_22 Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) aux_sym_5952 h_step_35628
      rwa [aux_lem_531 z hxA, map_pow, pow_mul] at h
    by_cases h_step_21078 : Δ.numberFieldPlaceIdealDef_5 (fun i => z.val (Y.x i)) w
    · refine h_step_52665 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg h_step_54908.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [h_step_21078, ↓reduceIte]
        split_ifs <;> linarith
    · have h_step_38512 := ideal_aeval_le_of_place_lem Δ (fun i => z.val (Y.x i)) w j h_step_21078 (h_step_28292 ▸ hx1)
      rw [h_step_28292] at h_step_38512
      refine h_step_7639 fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.aux_sym_10671 u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) h_step_38512 m)
            (pow_nonneg (pow_nonneg h_step_54908.le _) _)
        _ = _ := by ring

end aux_sym_5167.AuxNs5216.AuxNs5170
