module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
public import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890 aux_sym_5167.AuxNs890.aux_sym_7242 Real

private theorem aux_eq_lem_14377 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem aux_eq_zero_lem_1280 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private theorem aux_eq_lem_3338 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

private theorem aux_lem_4993 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := aux_lem_585 z ha hi
  rw [mul_inv_cancel₀ h0, aux_eq_lem_3338] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem norm_eq_of_number_field_lem_2 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem le_of_number_field_lem_65 (hPL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (aux_decl_18 a) ≤ w.bound (aux_decl_18 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : aux_decl_18 c = aux_decl_18 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (aux_decl_18 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (aux_decl_18 a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem aeval_lem_22 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem mvpoly_lem_247 {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : aux_sym_388 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem aux_sym_5402 {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem aux_le_lem_8134 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem aux_eq_lem_15137 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using aux_le_lem_8134 O hi (inv_ne_zero h0)

private theorem aeval_ne_zero_lem_9 {P : Pair} {m k : ℕ} {f : P.K} (hf : aevalDef_11 P m k f) (aux_sym_706 : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : mvpolyAlgHomAevalDef_18 ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.aux_sym_10671 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.aux_sym_10671 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, aux_sym_5952, hc, hu⟩ := hf O b hO ht
  refine ⟨u, aux_sym_5952, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.aux_sym_10671 u ^ m) ≠ 0 :=
    div_ne_zero aux_sym_706 (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ aux_sym_5952))
  have he : P.x b ^ k / f * P.aux_sym_10671 u ^ m = (f / (P.x b ^ k * P.aux_sym_10671 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact aux_le_lem_8134 O hc hc0

private theorem le_of_number_field_lem_51 (hPL : AuxNs1230) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : aux_sym_9762 F) (h : ¬ ∃ v, w = .inr v ∧ ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P y v) :
    normDef_23 w c ≤ numberFieldDef_215 P y w := by
  have hn : 0 ≤ w.aux_sym_4393 := ((hPL F).2.1 w 1 1).2.2.1
  have hc : normDef_23 w c ≤ w.aux_sym_4393 := by
    unfold normDef_23; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : numberFieldDef_215 P y (.inl v) ≥ 0 := by
      unfold numberFieldDef_215; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show aux_sym_9762.aux_sym_4393 (Sum.inl v : aux_sym_9762 F) = 0 from rfl).le.trans h0)
  · have hm : AuxNs6103.numberFieldPlaceAevalDef_2 P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold numberFieldDef_215
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem aux_lem_7833 : AuxNs1332 := by
  intro hPL G G' h_step_51950 hS h_step_32314 h_step_14264 h_step_3579 g P T m k N f h_step_43326 hT hDiv aux_sym_706 F _ _ z w hz
  have hG := h_step_51950.1
  have h_step_55255 := h_step_43326.1
  have h_step_42696 := h_step_43326.2.1
  have aux_sym_6822 := (h_step_32314 g P T m k N f h_step_43326 hT).1
  let E : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, h_step_55255.2.1⟩
  have h_step_32240 := hS.1
  have h_step_50180 := hS.2.1
  have h_step_10996 : g + 2 ≤ G g := aux_le_lem_2123 hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans h_step_10996
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have aux_sym_10146 : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (aux_le_lem_5421 hG (show 4 ≤ 99 by norm_num) g).trans (h_step_51950.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → aux_sym_9536 s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (aux_sym_10705 (hs.trans hfin) hx)
  have hgen : auxDef_12161 (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (aux_sym_10705 hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := aux_le_lem_2123 hG g
    have := h_step_55255.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := h_step_42696; omega
  have hxs : ∀ b, aux_sym_9536 g (P.x ∘ T) (P.x b) := h_step_55255.2.2.1
  have h_step_48036 : ∀ b, aux_sym_9536 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (h_step_32240 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have aux_sym_1270 : ∀ b j, aux_sym_9536 (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (h_step_32240 E (G g) _ _ (aux_sym_10705 c0 (hxs j)) (h_step_48036 b)).2.1
  have h_step_27853 : ∀ i, aux_sym_9536 (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (h_step_32240 E (G g) _ _ (aux_sym_6822 i) (aux_sym_6822 i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → aux_sym_9536 (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (h_step_50180 E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact aux_sym_6822 i
      | some c => exact aux_sym_10705 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, mvpoly_lem_247 _ (by omega), mvpoly_lem_247 _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have h_step_9631 : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (h_step_48036 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (aux_sym_6822 i)
  have h_step_44766 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (h_step_27853 i)
  have hl := (hPL F).1 w
  have aux_sym_7917 := (hPL F).2.1 w
  have h_step_28807 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have h_step_54213 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (h_step_28807 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨aux_sym_3389, aux_sym_989⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x aux_sym_3389)) := fun b => by
    rw [aux_sym_989]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x aux_sym_3389)) := by
    have := hle 0
    rwa [P.x_zero, aux_eq_lem_3338, ← pow_zero (1 : F), norm_eq_of_number_field_lem_2 hPL, pow_zero] at this
  have h_step_28435 : 0 < w.norm (z.val (P.x aux_sym_3389)) := zero_lt_one.trans_le hb01
  obtain ⟨aux_sym_7635, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact aux_sym_706 (funext h)
  haveI : Nonempty (Fin N) := ⟨aux_sym_7635⟩
  obtain ⟨i0, aux_sym_8999⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have h_step_48416 : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [aux_sym_8999]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have h_step_20924 : z.val (f aux_sym_7635) ≠ 0 := by
    have h := aux_lem_585 z (hfA aux_sym_7635) (h_step_44766 aux_sym_7635)
    rw [mul_inv_cancel₀ hi1, aux_eq_lem_3338] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have h_step_13917 : 0 < w.norm (z.val (f i0)) := (h_step_54213 _ h_step_20924).trans_le (h_step_48416 aux_sym_7635)
  have h_step_22771 : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at h_step_13917; exact lt_irrefl _ h_step_13917
  have h_step_82 : f i0 ≠ 0 := fun h => h_step_22771 (by rw [h, aux_eq_zero_lem_1280])
  obtain ⟨aux_sym_1749, h_step_51704⟩ : ∃ aux_sym_1749, aux_sym_1749 = P.x aux_sym_3389 ^ k / f i0 := ⟨_, rfl⟩
  have h_step_55777 : aux_sym_1749 ≠ 0 := by rw [h_step_51704]; exact div_ne_zero (pow_ne_zero _ (P.x_ne aux_sym_3389)) h_step_82
  have h_step_43247 : aux_sym_9536 (G (G g)) (P.x ∘ T) aux_sym_1749 := h_step_51704 ▸ hbs aux_sym_3389 i0 h_step_82
  have h_step_13763 : z.val aux_sym_1749 = z.val (P.x aux_sym_3389) ^ k * (z.val (f i0))⁻¹ := by
    rw [h_step_51704, div_eq_mul_inv, aux_lem_585 z (z.A.pow_mem (hxA aux_sym_3389) k) (h_step_44766 i0), aux_eq_lem_14377 z (hxA aux_sym_3389),
      aux_lem_4993 z (hfA i0) (h_step_44766 i0) h_step_82]
  have h_step_46344 : w.norm (z.val aux_sym_1749) = w.norm (z.val (P.x aux_sym_3389)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [h_step_13763, (hl _ _).1, norm_eq_of_number_field_lem_2 hPL, (hl _ 1).2.1]
  have h_step_49393 : 0 < w.norm (z.val aux_sym_1749) := by rw [h_step_46344]; positivity
  have h_step_2030 : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val aux_sym_1749)) := by
    rw [← aux_sym_989, ← aux_sym_8999, h_step_46344, log_mul (pow_ne_zero _ h_step_28435.ne') (inv_ne_zero h_step_13917.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x aux_sym_3389 := ⟨_, rfl⟩
  have aux_sym_3332 : ∀ j, t j = P.x j / P.x aux_sym_3389 := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => aux_sym_3332 j ▸ hA (by omega) (aux_sym_1270 aux_sym_3389 j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x aux_sym_3389))⁻¹ := fun j => by
    rw [aux_sym_3332, div_eq_mul_inv, aux_lem_585 z (hxA j) (h_step_9631 aux_sym_3389), aux_lem_4993 z (hxA aux_sym_3389) (h_step_9631 aux_sym_3389) (P.x_ne aux_sym_3389)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one h_step_28435]
    exact hle j
  have aux_sym_2075 := fun O hO (h_step_27837 : ∀ j, t j ∈ O) =>
    aeval_ne_zero_lem_9 (hDiv i0) h_step_82 aux_sym_3389 O hO (fun j => aux_sym_3332 j ▸ h_step_27837 j)
  have hB : log (w.bound (aux_decl_18 (G (G (G (G g)))))) ≤ log (w.bound (aux_decl_18 (G' g))) :=
    log_le_log (zero_lt_one.trans_le (aux_sym_7917 _ 1).1) (le_of_number_field_lem_65 hPL w hfin)
  have h_step_25519 : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have h_step_14704 : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg h_step_25519 (by positivity)
  by_cases h_step_49023 : ∃ v, w = .inr v ∧ ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := h_step_49023
    have h_step_31735 : numberFieldDef_215 P (z.val ∘ P.x) w = 0 := by
      unfold numberFieldDef_215
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [AuxNs6103.numberFieldPlaceAevalDef_2, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, h_step_3438⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have aux_sym_1977 := aeval_eq_lem_158 z t htA (P.g j)
    rw [← h_step_3438] at aux_sym_1977
    have h_step_41484 : z.val h = (z.val (P.x aux_sym_3389))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [aux_sym_1977.2, ← aeval_lem_22 (P.homogeneous j)]
      have h_step_55675 : (fun l => z.val (t l)) = fun i => (z.val (P.x aux_sym_3389))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [h_step_55675]
    have h_step_13461 : 1 ≤ w.norm (z.val h) := by
      rw [h_step_41484, (hl _ _).1, norm_eq_of_number_field_lem_2 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos h_step_28435 _), hwv]
      simp only [aux_sym_9762.norm]
      exact hj aux_sym_3389
    have aux_sym_8602 : h ≠ 0 := fun h0 => by
      rw [h0, aux_eq_zero_lem_1280, (hl 0 0).2.2.2.1.2 rfl] at h_step_13461; exact absurd h_step_13461 (by norm_num)
    have h_step_40747 : aux_sym_9536 (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (h_step_50180 E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => aux_sym_3332 l ▸ aux_sym_1270 aux_sym_3389 l) ⟨X 0 ^ 0, P.g j,
        mvpoly_lem_247 _ (Nat.zero_le _), aux_sym_6714 (c0.trans c1) (h_step_55255.2.2.2 j), h_step_3438 ▸ aux_sym_8602, ?_⟩
      rw [← h_step_3438, mul_inv_cancel₀ aux_sym_8602]; simp
    have h_step_22109 : h⁻¹ ∈ z.A := hA (by omega) h_step_40747
    have h_step_25896 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [aux_lem_4993 z aux_sym_1977.1 h_step_22109 aux_sym_8602, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ h_step_13461
    obtain ⟨t', h_step_42759, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have h_step_16706 : auxDef_6837 (G (G (G g))) P T m t' aux_sym_1749 := by
      refine ⟨aux_sym_9639 (c0.trans (c1.trans c2)) h_step_55255, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        aux_sym_10705 c2 h_step_43247, h_step_55777, ?_⟩
      · rw [h_step_42759]; exact h_step_40747
      · rw [ht's, aux_sym_3332]; exact aux_sym_10705 c2 (aux_sym_1270 aux_sym_3389 l)
      · intro O hO hC
        have h_step_44625 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := aux_sym_2075 O hO h_step_44625
        refine ⟨u, hu ⟨j, ?_⟩, h_step_51704 ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x aux_sym_3389) (P.g j) = h := by rw [h_step_3438, htd]
        rw [hm]
        exact aux_eq_lem_15137 O (h_step_3438 ▸ aux_sym_5402 O t h_step_44625 (P.g j)) (h_step_42759 ▸ hC.2 0) aux_sym_8602
    obtain ⟨u, hu, hineq⟩ := h_step_3579 (G (G (G g))) P T m (P.M + 1 + 1) t' aux_sym_1749 h_step_16706 F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [h_step_42759]; exact h_step_25896, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => aux_sym_10705 hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [h_step_2030, h_step_31735, add_zero]
    have hinv : log⁺ (w.norm (z.val aux_sym_1749))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (h_step_28807 (z.val aux_sym_1749))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [h_step_46344, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (h_step_28807 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val aux_sym_1749))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left h_step_25519 (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, aux_sym_5952, hineq⟩ := h_step_14264 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => aux_sym_1749)
      (aux_sym_9639 (c0.trans (c1.trans c2)) h_step_55255) hT (by omega) (by omega) hm1
      (fun l => by rw [aux_sym_3332]; exact aux_sym_10705 c2 (aux_sym_1270 aux_sym_3389 l)) (fun _ => aux_sym_10705 c2 h_step_43247) ⟨0, h_step_55777⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := aux_sym_2075 O hO hC.2; exact ⟨u, 0, h_step_51704 ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (aux_sym_7917 _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => aux_sym_10705 hfin (hu l), aux_sym_5952⟩, ?_⟩
    rw [h_step_2030]
    have aux_sym_7610 := le_of_number_field_lem_51 hPL P (z.val ∘ P.x) (z.val ∘ u) w h_step_49023
    have hB1 : 0 < w.bound (aux_decl_18 (G (G (G (G g))))) := zero_lt_one.trans_le (aux_sym_7917 _ 1).1
    have h_step_45809 : 0 < w.norm (z.val (P.aux_sym_10671 u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (h_step_28807 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have aux_sym_5417 := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos h_step_49393 h_step_45809).ne', log_mul h_step_49393.ne' h_step_45809.ne', log_pow] at aux_sym_5417
    have aux_sym_2239 : 0 ≤ (m : ℝ) * (numberFieldDef_215 P (z.val ∘ P.x) w - normDef_23 w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 aux_sym_7610)
    have he : (m : ℝ) * (log (w.norm (z.val (P.aux_sym_10671 u))) - normDef_23 w (z.val ∘ u) +
        numberFieldDef_215 P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.aux_sym_10671 u))) +
        m * (numberFieldDef_215 P (z.val ∘ P.x) w - normDef_23 w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end aux_sym_5167.aux_sym_6159
