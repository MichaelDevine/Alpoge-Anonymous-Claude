module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24
public import Proofs.NumberField.NumberFieldDerivationMvpoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934.AuxNs228

private theorem aux_sym_3933 {G : ℕ → ℕ} (h : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem aux_le_lem_2440 {G : ℕ → ℕ} (h : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (aux_sym_3933 h b).le hij

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem aux_lem_25584 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem of_subalgebra_lem_53 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem aux_eq_lem_265 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem aux_eq_lem_6 {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem aux_eq_lem_34 (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem aux_eq_lem_203 {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem aux_eq_lem_266 {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem aux_sym_5001 : auxDef_4330 := by
  classical
  intro G G' hL aux_sym_8186 aux_sym_9085 factor E _ O g γ ι _ c ξ R hQ aux_sym_9871 aux_sym_6778 hR
  obtain ⟨aux_sym_5779, -⟩ := aux_sym_8186
  have h_step_52168 := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (aux_le_lem_2440 h_step_52168 hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, aux_sym_9536 k E.y a → aux_sym_9536 k E.y b →
      aux_sym_9536 (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (aux_sym_5779 E (G k) a (-b) (aux_sym_10705 (aux_sym_3933 h_step_52168 k).le ha)
      (aux_sym_5779 E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | aux_sym_9536 (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have h_step_19817 : B.Finite :=
    (aux_sym_9085 E (G g) (aux_sym_9871.1.trans (aux_sym_3933 h_step_52168 g).le)).1.subset fun b hb => hb.1
  have h_step_15414 : (0 : E.K) ∈ B :=
    ⟨aux_lem_19447 _ (Nat.one_le_of_lt (aux_sym_3933 h_step_52168 g)), isAlgebraic_zero⟩
  obtain ⟨α, h_step_54163, h_step_760⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) h_step_19817 ⟨0, h_step_15414⟩
  have aux_sym_8036 : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    aux_sym_6778 (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := aux_sym_8036 α h_step_54163.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with h_step_19755
  have h_step_46878 : ∀ b, r b ∈ O := fun b => by
    simp only [h_step_19755]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have aux_sym_989 := aux_sym_8036 b hb.2
    simp only [h_step_19755]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero aux_sym_989 hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (h_step_760 b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have aux_sym_6589 := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at aux_sym_6589; exact zero_ne_one aux_sym_6589, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, aux_sym_6589, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ aux_sym_9536 g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have h_step_39743 : S.Finite :=
    (((aux_sym_9085 E g aux_sym_9871.1).1.subset fun s hs => hs.2.1).union (h_step_19817.image _)).union (h_step_19817.image _)
  have h_step_45050 : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact h_step_46878 b
    · exact (hunit b hb).2.1
  obtain ⟨h_step_40488, h_step_16706, -, h_step_30612⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, h_step_54163.2,
    aux_sym_10705 (hG 3 (by norm_num))
      (hsub (aux_sym_10705 (aux_sym_3933 h_step_52168 g).le (aux_sym_9871.2.2 none)) h_step_54163.1),
    h_step_40488.sup (Subalgebra.fg_def.2 ⟨S, h_step_39743, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => h_step_16706 x hx) (Algebra.adjoin_le h_step_45050)
    exact fun x hx => hle hx
  · exact fun s hs aux_sym_2965 h_step_16278 => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, aux_sym_2965, h_step_16278⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨aux_sym_6386, hqz⟩ := hD none
  obtain ⟨h_step_44974, h_step_40940⟩ := h_step_30612 D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have h_step_8600 : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    of_subalgebra_lem_53 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have aux_sym_5771 : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact h_step_8600 aux_sym_6386
  have aux_sym_9059 : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    aux_lem_25584 hle (h_step_40940 (b - α) (hb.2.isIntegral.sub h_step_54163.2.isIntegral).isAlgebraic
      (aux_sym_10705 (hG 3 (by norm_num)) (hsub hb.1 h_step_54163.1)))
  have h_step_21353 : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [h_step_19755]
      split_ifs with h
      · exact Or.inl (aux_eq_lem_203 D hz)
      · exact Or.inr (aux_eq_lem_203 D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (of_subalgebra_lem_53 hrR).mul ((aux_sym_9059 b hb).sub aux_sym_5771)
    · exact (of_subalgebra_lem_53 hrR).mul (aux_sym_5771.sub (aux_sym_9059 b hb))
  have aux_sym_2591 : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (h_step_21353 b hb).neg.mul (of_subalgebra_lem_53 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have aux_sym_3628 : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, aux_eq_lem_265 D hz hu0]
      exact aux_sym_5771.add (aux_sym_2591 b hb)
    · rw [hfac, aux_eq_lem_265 D (neg_ne_zero.mpr hde) hu0, aux_eq_lem_34]
      exact (aux_sym_9059 b hb).add (aux_sym_2591 b hb)
  have key : ∀ f ∈ gen c, aux_sym_9536 g E.y f → IsIntegral R' (D f / f) := by
    intro f hf aux_sym_6822
    by_cases aux_sym_706 : f = 0
    · rw [aux_sym_706, div_zero]
      exact isIntegral_zero
    obtain ⟨a, aux_sym_5292, n, hfeq, h_step_44751, aux_sym_10975, h_step_17747, hroots⟩ := factor E g γ c f aux_sym_9871 hf aux_sym_706 aux_sym_6822
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact aux_sym_706 (by rw [hfeq, zero_mul])
    have aux_sym_8200 : ∀ s ⊆ aux_sym_5292, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have h_step_12549 : b ∈ B := ⟨h_step_44751.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (aux_sym_8036 b h_step_12549.2)
        rw [Finset.prod_insert hbs, aux_eq_lem_265 D hx0 hP0, aux_eq_lem_6 D (aux_sym_8036 b h_step_12549.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (aux_sym_3628 b h_step_12549)) hP⟩
        simpa using h_step_8600 (n b)
    obtain ⟨hP0, hP⟩ := aux_sym_8200 aux_sym_5292 subset_rfl
    rw [hfeq, aux_eq_lem_265 D ha0 hP0]
    exact (aux_lem_25584 hle (h_step_40940 a h_step_17747 (aux_sym_10705 (hG 1 (by norm_num)) aux_sym_10975))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (mem_of_derivation_subalgebra_lem_4 R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨of_subalgebra_lem_53 (hle hs), aux_lem_25584 hle (h_step_44974 s hs)⟩
  refine ⟨of_subalgebra_lem_53 (hSR s hs), ?_⟩
  rcases hs with (⟨aux_sym_9897, aux_sym_2965, h_step_16278⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (of_subalgebra_lem_53 (hSR s (Or.inl (Or.inl ⟨aux_sym_9897, aux_sym_2965, h_step_16278⟩)))).mul (key s aux_sym_9897 aux_sym_2965)
  · exact h_step_21353 b hb
  · rw [aux_eq_lem_266 D (hunit b hb).1]
    exact (of_subalgebra_lem_53 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (aux_sym_2591 b hb)

end aux_sym_5167.AuxNs2660
