module
public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Arithmetic2.V.EffectiveForm

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem combinatorics_graph_eq_of_poly_lem {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Polynomial Ω) :
    polyProdDef_12 p.leadingCoeff p.roots.toList.get = p := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (Polynomial.X - Polynomial.C (p.roots.toList.get i)) =
      (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod := by
    simp only [List.get_eq_getElem]
    rw [Fin.prod_univ_fun_getElem p.roots.toList fun a => Polynomial.X - Polynomial.C a]
    conv_rhs => rw [← Multiset.coe_toList p.roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [polyProdDef_12, mvpoly_poly_tot_deg_le_lem_206,
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree]

private theorem val_le_lem_274 {Ω : Type} [Field Ω] (O : ValuationSubring Ω)
    {z : Ω} (h : O.valuation (z - 1) < 1) : O.valuation z ≤ 1 := by
  rw [← sub_add_cancel z 1]
  exact (O.valuation.map_add _ _).trans (max_le h.le (by simp))

private theorem val_lt_lem_160 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {y z : Ω}
    (hy : O.valuation y ≤ 1) (hz : O.valuation z < 1) : O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hy) hz

private theorem val_prod_lt_lem {Ω ι : Type} [Field Ω] (O : ValuationSubring Ω)
    (s : Finset ι) (f : ι → Ω)
    (hf : ∀ k ∈ s, O.valuation (f k - 1) < 1) : O.valuation (∏ k ∈ s, f k - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    have h1 := hf k (Finset.mem_insert_self k s)
    have h2 := ih fun k' hk' => hf k' (Finset.mem_insert_of_mem hk')
    have h3 : f k * ∏ k ∈ s, f k - 1 = f k * (∏ k ∈ s, f k - 1) + (f k - 1) := by ring
    rw [h3]
    exact lt_of_le_of_lt (O.valuation.map_add _ _)
      (max_lt (val_lt_lem_160 O (val_le_lem_274 O h1) h2) h1)

private theorem combinatorics_graph_prop_lem_624 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
    {𝒲 : CoreArithmeticNs88 O N} {D : Derivation ℚ Ω Ω}
    (hmul : ∀ y y', 𝒲.MatrixLinearExpansionNs D y → 𝒲.MatrixLinearExpansionNs D y' → 𝒲.MatrixLinearExpansionNs D (y * y')) {y : Ω}
    (hy : 𝒲.MatrixLinearExpansionNs D y) (k : ℕ) : 𝒲.MatrixLinearExpansionNs D (y ^ (k + 1)) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ]
    exact hmul _ _ ih hy

private theorem combinatorics_graph_prop_lem_882 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω}
    {N : ℕ} {𝒲 : CoreArithmeticNs88 O N} {D : Derivation ℚ Ω Ω}
    (hmul : ∀ y y', 𝒲.MatrixLinearExpansionNs D y → 𝒲.MatrixLinearExpansionNs D y' → 𝒲.MatrixLinearExpansionNs D (y * y'))
    (hinv : ∀ y, 𝒲.MatrixLinearExpansionNs D y → 𝒲.MatrixLinearExpansionNs D y⁻¹) {a c : Ω} (ha : a ≠ 0) (h_step_hyp_62530 : 𝒲.MatrixLinearExpansionNs D a)
    (k : ℕ) (h : 𝒲.MatrixLinearExpansionNs D (a ^ (k + 1) * c)) : 𝒲.MatrixLinearExpansionNs D c := by
  have := hmul _ _ (hinv _ (combinatorics_graph_prop_lem_624 hmul h_step_hyp_62530 k)) h
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ ha)] at this

private theorem val_ne_lem_10 (hD : CoreArithmeticNs3464) {Ω : Type} [Field Ω] [CharZero Ω]
    (O : ValuationSubring Ω) {n : ℕ} {a : Ω} (x : Fin n → Ω) (ha : a ≠ 0)
    (hn : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) (i k : Fin n) (hik : x i ≠ x k) :
    ∃ m : Fin n, polyDef_40 a x m i ≠ polyDef_40 a x m k ∧
      O.valuation (polyDef_40 a x m i) ≤ O.valuation (polyDef_40 a x m i - polyDef_40 a x m k) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = x i - x k := ⟨_, rfl⟩
  have h_lt_hyp_894 : ρ ≠ 0 := by rw [hρ]; exact sub_ne_zero.2 hik
  have h_val_lt_hyp_10 : 0 < O.valuation ρ := (Valuation.pos_iff _).mpr h_lt_hyp_894
  have hki : O.valuation (x i - x k) ≤ O.valuation ρ := by rw [hρ]
  have hii : O.valuation (x i - x i) ≤ O.valuation ρ := by rw [sub_self, map_zero]; exact zero_le
  let U : Finset (Fin n) := Finset.univ.filter fun j => O.valuation (x i - x j) ≤ O.valuation ρ
  have hU : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      ∀ j, j ∈ U ↔ O.valuation (x l - x j) ≤ O.valuation ρ := by
    intro l hl j
    have hl' : O.valuation (x l - x i) ≤ O.valuation ρ := by rwa [Valuation.map_sub_swap]
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      rw [← sub_add_sub_cancel (x l) (x i) (x j)]
      exact (O.valuation.map_add _ _).trans (max_le hl' hj)
    · intro hj
      rw [← sub_add_sub_cancel (x i) (x l) (x j)]
      exact (O.valuation.map_add _ _).trans (max_le hl hj)
  have hiU : i ∈ U := (hU i hii i).mpr hii
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 :=
    ⟨U.card - 1, by have := Finset.card_pos.mpr ⟨i, hiU⟩; omega⟩
  have hmn : m < n := by
    have := Finset.card_le_univ U
    simp only [Fintype.card_fin] at this
    omega
  have hu : O.valuation ((m : Ω) + 1) = 1 := by
    have := hn (m + 1) (by omega) (by omega)
    rwa [Nat.cast_succ] at this
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Ω, ∀ l, polyDef_40 a x m l = w l := ⟨_, fun _ => rfl⟩
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P : Fin n → Ω, ∀ l, P l = ∏ j ∈ Uᶜ, (x l - x j) := ⟨_, fun _ => rfl⟩
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ : Fin n → Ω, ∀ l, σ l = ∑ j ∈ U, (x l - x j) / ρ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : Fin n → Ω, ∀ l, E l = w l / (a * ρ * P l) - σ l :=
    ⟨_, fun _ => rfl⟩
  have hE : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (E l) < 1 := by
    intro l hl
    rw [h_step_hyp_46612, h_step_hyp_50862, h_step_hyp_62168, ← hw]
    exact (hD Ω O n m a ρ x U l ha h_lt_hyp_894 (hU l hl) hm).1
  have hP : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → P l ≠ 0 := by
    intro l hl
    rw [h_step_hyp_50862]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h0 => ?_
    have := (hU l hl j).not.mp (Finset.mem_compl.mp hj)
    rw [h0, map_zero] at this
    exact this zero_le
  have h_val_hyp_88 : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      O.valuation (P l / P i - 1) < 1 := by
    intro l hl
    rw [h_step_hyp_50862, h_step_hyp_50862, ← Finset.prod_div_distrib]
    refine val_prod_lt_lem O _ _ fun j hj => ?_
    have hj' := (hU i hii j).not.mp (Finset.mem_compl.mp hj)
    rw [not_le] at hj'
    have coeff_ne_zero_of_val_lem : x i - x j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hj'
      exact not_lt.mpr zero_le hj'
    rw [div_sub_one coeff_ne_zero_of_val_lem, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ ((Valuation.pos_iff _).mpr coeff_ne_zero_of_val_lem), Valuation.map_sub_swap]
    exact lt_of_le_of_lt hl hj'
  have hσ : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (σ l) ≤ 1 := by
    intro l hl
    rw [h_step_hyp_62168]
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [map_div₀, div_le_one₀ h_val_lt_hyp_10]
    exact (hU l hl j).mp hj
  have h_step_hyp_17474 : σ i - σ k = (m : Ω) + 1 := by
    rw [h_step_hyp_62168, h_step_hyp_62168, ← Finset.sum_sub_distrib]
    have h1 : ∀ j ∈ U, (x i - x j) / ρ - (x k - x j) / ρ = 1 := fun j _ => by
      rw [← sub_div, sub_sub_sub_cancel_right, ← hρ, div_self h_lt_hyp_894]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hm, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have h_val_hyp_156 : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ → O.valuation (σ l + E l) ≤ 1 :=
    fun l hl => (O.valuation.map_add _ _).trans (max_le (hσ l hl) (hE l hl).le)
  obtain ⟨t, ht⟩ : ∃ t, t = a * ρ * P i := ⟨_, rfl⟩
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rw [ht]; exact mul_ne_zero (mul_ne_zero ha h_lt_hyp_894) (hP i hii)
  have h_val_hyp_36 : ∀ l, O.valuation (x i - x l) ≤ O.valuation ρ →
      w l = t * (P l / P i * (σ l + E l)) := by
    intro l hl
    have h1 : σ l + E l = w l / (a * ρ * P l) := by rw [h_step_hyp_46612]; ring
    have := hP l hl
    have := hP i hii
    rw [h1, ht]
    field_simp
  have h_val_hyp_170 : O.valuation (w i) ≤ O.valuation t := by
    rw [h_val_hyp_36 i hii, map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [map_mul]
    exact mul_le_one' (val_le_lem_274 O (h_val_hyp_88 i hii)) (h_val_hyp_156 i hii)
  have hdiff : O.valuation (w i - w k) = O.valuation t := by
    have IsConvexMeasureExistsPred82 : w i - w k =
        t * ((m : Ω) + 1 + (E i - E k - (P k / P i - 1) * (σ k + E k))) := by
      rw [h_val_hyp_36 i hii, h_val_hyp_36 k hki, div_self (hP i hii)]
      linear_combination t * h_step_hyp_17474
    have h_step_hyp_47216 : O.valuation (E i - E k - (P k / P i - 1) * (σ k + E k)) <
        O.valuation ((m : Ω) + 1) := by
      rw [hu]
      refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt (hE i hii) (hE k hki))
      · rw [mul_comm]
        exact val_lt_lem_160 O (h_val_hyp_156 k hki) (h_val_hyp_88 k hki)
    rw [IsConvexMeasureExistsPred82, map_mul, add_comm, O.valuation.map_add_eq_of_lt_right h_step_hyp_47216, hu, mul_one]
  have hvt : O.valuation t ≠ 0 := (Valuation.ne_zero_iff _).mpr matrix_linear_exists_lem_1318
  refine ⟨⟨m, hmn⟩, ?_⟩
  simp only [hw]
  rw [hdiff]
  refine ⟨fun h => hvt ?_, h_val_hyp_170⟩
  rw [← hdiff, h, sub_self, map_zero]

theorem mvpoly_poly_eq_lem_2638 : IsPolynomialRingsEqPred1152 := by
  intro h_ne_zero_hyp_354 hD hML h_step_hyp_39190 h_step_hyp_49848 Ω γ _ _ _ y b g hb hg
  classical
  set φ : MvPolynomial γ ℤ →+* Ω := (MvPolynomial.aeval y).toRingHom
  have h_surj_hyp_32 : ∀ s, φ s = MvPolynomial.aeval y s := fun _ => rfl
  set p := g.map φ with hp
  have hpb : p.natDegree ≤ b := Polynomial.natDegree_map_le.trans hg.1
  have hlen : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  have hroots : ∀ z ∈ p.roots, ∃ i, p.roots.toList.get i = z := fun z hz =>
    List.mem_iff_get.1 (Multiset.mem_toList.2 hz)
  have hnb : p.roots.toList.length ≤ b := hlen.trans_le hpb
  set n := p.roots.toList.length
  set x : Fin n → Ω := p.roots.toList.get
  set a := p.leadingCoeff
  set B := 4 * b ^ 3 with hB
  have h_le_hyp_3448 : b ≤ B := by
    have := Nat.le_self_pow (by norm_num : 3 ≠ 0) b
    omega
  obtain ⟨ℰ, h_step_hyp_7486, h_step_hyp_10398, h_step_hyp_36068⟩ := h_step_hyp_39190 Ω n (fun i m => polyDef_40 a x m i)
  have hgB : PolynomialRingsNs1488 B g := ⟨hg.1.trans h_le_hyp_3448, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h_le_hyp_3448 (hg.2 k)⟩
  have h_sum_hyp_226 : ∀ e ∈ ℰ, ∑ m, e m ≤ B := by
    intro e he
    have h1 := h_step_hyp_10398 e he
    have h2 : n ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hnb 2
    have h3 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right hb (by norm_num)
    omega
  have IsPolyCoeffNatDegLePred6 : ∀ e ∈ ℰ, n * ∑ m, e m ≤ B := by
    intro e he
    calc n * ∑ m, e m ≤ n * (4 * n ^ 2) := Nat.mul_le_mul_left _ (h_step_hyp_10398 e he)
      _ = 4 * n ^ 3 := by ring
      _ ≤ 4 * b ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnb 3)
  have h_step_hyp_28838 := fun e (he : e ∈ ℰ) => hML.2.2 γ n B g e (hnb.trans h_le_hyp_3448) (h_sum_hyp_226 e he) hgB
  refine ⟨insert (g.coeff n) (ℰ.biUnion fun e =>
    (Finset.range (n + 1)).image fun k => (polyProdPolyDef B g e).coeff k), ?_, ?_, ?_⟩
  · have h1 : (ℰ.biUnion fun e =>
        (Finset.range (n + 1)).image fun k => (polyProdPolyDef B g e).coeff k).card ≤
          (b + 1) ^ 18 := by
      calc _ ≤ ∑ e ∈ ℰ, ((Finset.range (n + 1)).image fun k =>
              (polyProdPolyDef B g e).coeff k).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ ℰ, (n + 1) :=
            Finset.sum_le_sum fun e _ => Finset.card_image_le.trans (by simp)
        _ = ℰ.card * (n + 1) := by simp
        _ ≤ (n + 1) ^ 17 * (n + 1) := Nat.mul_le_mul_right _ h_step_hyp_7486
        _ = (n + 1) ^ 18 := by ring
        _ ≤ (b + 1) ^ 18 := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (b + 1) ^ 18 := Nat.one_le_pow _ _ (by omega)
    have h3 : (b + 1) ^ 18 + 1 ≤ (b + 1) ^ 19 := by
      have h4 := Nat.mul_le_mul_left ((b + 1) ^ 18) (show 2 ≤ b + 1 by omega)
      rw [pow_succ]
      linarith
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro s hs
    rw [Finset.mem_insert, Finset.mem_biUnion] at hs
    rcases hs with rfl | ⟨e, he, hs⟩
    · have := Nat.le_self_pow (by norm_num : 9 ≠ 0) b
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (hg.2 n)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
      have h1 := (h_step_hyp_28838 e he).2 k
      rwa [show 9 * B ^ 3 = 576 * b ^ 9 by rw [hB]; ring] at h1
  · intro O N 𝒲 D hN hS g'
    change 𝒲.MatrixLinearExpansionNs D a ∧ ∀ z ∈ p.roots, ∀ z' ∈ p.roots, 𝒲.MatrixLinearExpansionNs D (z - z')
    have h_step_hyp_62530 : 𝒲.MatrixLinearExpansionNs D a := by
      have h1 : a = φ (g.coeff n) := by
        change p.coeff p.natDegree = _
        rw [← hlen]
        exact Polynomial.coeff_map _ _
      rw [h1, h_surj_hyp_32]
      exact hS _ (Finset.mem_insert_self _ _)
    refine ⟨h_step_hyp_62530, ?_⟩
    by_cases hp0 : p = 0
    · intro z hz
      rw [hp0] at hz
      simp at hz
    have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
    have hxp : polyProdDef_12 a x = p := combinatorics_graph_eq_of_poly_lem p
    have hnN : n ≤ N := hnb.trans hN
    have hunit : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1 :=
      fun j h0 hj => 𝒲.nat j h0 (hj.trans hnN)
    have hmul : ∀ z z', 𝒲.MatrixLinearExpansionNs D z → 𝒲.MatrixLinearExpansionNs D z' → 𝒲.MatrixLinearExpansionNs D (z * z') :=
      fun z z' hz hz' => ((h_ne_zero_hyp_354 Ω O N 𝒲 D).1 z z' hz hz').1
    have hinv : ∀ z, 𝒲.MatrixLinearExpansionNs D z → 𝒲.MatrixLinearExpansionNs D z⁻¹ :=
      fun z hz => ((h_ne_zero_hyp_354 Ω O N 𝒲 D).1 z z hz hz).2.1
    have hsep : ∀ i k : Fin n, (fun m : Fin n => polyDef_40 a x m i) =
        (fun m : Fin n => polyDef_40 a x m k) ∨ ∃ m : Fin n, polyDef_40 a x m i ≠
          polyDef_40 a x m k ∧
          O.valuation (polyDef_40 a x m i) ≤
            O.valuation (polyDef_40 a x m i - polyDef_40 a x m k) := by
      intro i k
      by_cases hik : x i = x k
      · left
        funext m
        simp only [polyDef_40, hik]
      · exact Or.inr (val_ne_lem_10 hD O x ha hunit i k hik)
    have h_step_hyp_40776 : ∀ e ∈ ℰ, ∀ j, 𝒲.MatrixLinearExpansionNs D ((∏ i, (1 - Polynomial.X *
        Polynomial.C (∏ m : Fin n, polyDef_40 a x m i ^ e m))).coeff j) := by
      intro e he j
      have mvpoly_poly_coeff_eq_lem_106 : (polyProdPolyDef B g e).map φ = Polynomial.C (a ^ B) * ∏ i, (1 - Polynomial.X *
          Polynomial.C (∏ m : Fin n, polyDef_40 a x m i ^ e m)) := by
        rw [← hML.2.1 (MvPolynomial γ ℤ) Ω φ n B g e, ← hp, ← hxp]
        exact hML.1 Ω n B a x e ha (IsPolyCoeffNatDegLePred6 e he)
      have hc := congrArg (fun q => q.coeff j) mvpoly_poly_coeff_eq_lem_106
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
      refine combinatorics_graph_prop_lem_882 hmul hinv ha h_step_hyp_62530 (B - 1) ?_
      rw [Nat.sub_add_cancel (by omega : 1 ≤ B), ← hc]
      by_cases hj : j ≤ n
      · rw [h_surj_hyp_32]
        exact hS _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
          ⟨e, he, Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩⟩))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_step_hyp_28838 e he).1 (by omega)),
          map_zero]
        exact Or.inl rfl
    have core_arithmetic_eq_lem_15176 := h_step_hyp_36068 O N 𝒲 D hnN hsep h_step_hyp_40776
    intro z hz z' hz'
    obtain ⟨i, rfl⟩ := hroots z hz
    obtain ⟨k, rfl⟩ := hroots z' hz'
    exact h_step_hyp_49848 Ω O N n 𝒲 D a x hnN ha h_step_hyp_62530 (fun m i => core_arithmetic_eq_lem_15176 i m) i k

end Arithmetic2.V.SharpForm
