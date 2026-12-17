import Proofs.General.AuxLemmas639
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq2
import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe5
import Proofs.Derivation.DerivationMatrixDetEq4
import Proofs.General.RingHomAlgHom3

namespace aux_sym_5167.AuxNs5216.AuxNs3226

variable {K : Type} [Field K]

theorem prod_le_lem_64 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem aux_sym_385 (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (h_step_29544 : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (aux_sym_8606 : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (h_step_18238 : aux_sym_8606 x₀)
    (aux_sym_10077 : ∀ i a e, ∃ y, aux_sym_8606 y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, aux_sym_8606 y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy h_step_33460 using aux_sym_10077
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have h_step_47354 : ∀ r, aux_sym_8606 (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact h_step_18238
    · simp only [g]
      split_ifs
      exacts [h_step_18238, hy i a e]
  have h_step_2978 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := h_step_33460 i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact h_step_33460 i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, h_step_47354 r, hg0 r, fun i => ?_⟩
  have h_step_12338 : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (h_step_2978 i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow h_step_29544.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (h_step_12338 a₀)

end aux_sym_5167.AuxNs5216.AuxNs3226

namespace aux_sym_5167.AuxNs5216

open aux_sym_5167.V aux_sym_5167.V.aux_sym_956 AuxNs3226

theorem aux_lem_24408 : auxDef_12416 := by
  intro h_step_51169 h_step_54047 k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ h_step_23817 hbase O h_step_14438
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, h_step_13602, aux_sym_2511⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z aux_sym_5829 aux_sym_9320 hc heq using fun i => h_step_23817.2.2 i O h_step_14438
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have h_step_39428 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using h_step_14438 (a : k)
  obtain ⟨u', D, h_step_48121, h_step_28888, h_step_35628, aux_sym_5952⟩ := h_step_51169 ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T h_step_39428 (of_ring_hom_lem_190 ι τ₀ h_step_13602)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (h_step_48121 i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.aux_sym_1508 a y) := fun a =>
    eq_of_derivation_ring_hom_lem_21 ι (D a) (P.aux_sym_1508 a) τ₀ h_step_13602 fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, h_step_28888 a i, aux_sym_2511 a i]
      split_ifs <;> simp
  set J := aux_sym_343 D u' with h_step_5234
  have h_step_11479 : ι (P.aux_sym_10671 u) = J := by
    rw [h_step_5234, aux_sym_343, ← Matrix.det_transpose, aux_sym_4157.Pair.aux_sym_10671, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => numberFieldDerivationRingHomDef_2 (D a)
  obtain ⟨-, aux_sym_398⟩ := h_step_54047 k K P.n
  obtain ⟨ev, aux_sym_398⟩ := aux_sym_398 m D'
  have h_step_22139 : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [eq_of_number_field_derivation_lem, ← hτ' i]
    exact h_step_28888 a i
  have h_step_4656 : ∀ w : Fin P.n → K, aux_sym_343 D' w = aux_sym_343 D w := fun w => by
    simp [aux_sym_343, D', eq_of_number_field_derivation_lem]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (aux_sym_343 D (z i a e) / J) := fun i => by
    rw [sum_prod_eq_of_derivation_lem_8 D' ev aux_sym_398 τ h_step_22139 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [h_step_4656]
  have h_step_19878 : O.valuation J ≠ 0 := (map_ne_zero _).2 h_step_35628
  have aux_sym_10234 : ∀ i a e j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := aux_sym_9320 i a e j
    cases hl : aux_sym_5829 i a e j with
    | none => simp
    | some aux_sym_4775 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (le_of_alg_hom_lem_47 Δ O h_step_14438 h) _
      · simp [hw]
  have aux_sym_1386 : ∀ i a e, O.valuation (aux_sym_343 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_step_19878)]
    exact (aux_sym_5952 _ fun j => hT i a e j).1
  have h_step_23860 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight) *
      O.valuation (aux_sym_343 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => aux_sym_10234 i a e j) (pow_le_one' (aux_sym_1386 i a e) _)
  refine ⟨u, ?_⟩
  have h_step_14704 : P.aux_sym_10671 u ≠ 0 := fun h0 => h_step_35628 (by rw [← h_step_11479, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := aux_sym_385 O Δ.aux_sym_1705 c z (fun i a e j => (aux_sym_5829 i a e j).elim 0 Δ.weight)
      (fun i a e => aux_sym_343 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_step_23860 i a e⟩
    refine ⟨1, h_step_14704, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [h_step_11479, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => h_step_35628 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_step_48903, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let aux_sym_8606 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j)
    have aux_sym_10077 : ∀ i a e, ∃ y, aux_sym_8606 y ∧ (∏ j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight) *
        O.valuation (aux_sym_343 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := aux_sym_9320 i a e j
        cases hl : aux_sym_5829 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some aux_sym_4775 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight aux_sym_4775, ⟨x, hx1, Or.inr ⟨aux_sym_4775, hx, rfl⟩⟩, by simpa [hw] using h_step_23860 i a e⟩
          replace hj := lt_of_le_of_ne (le_of_alg_hom_lem_47 Δ O h_step_14438 hlj) hj
          refine ⟨z i a e j ^ Δ.weight aux_sym_4775, ⟨z i a e j, hj, Or.inr ⟨aux_sym_4775, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (aux_sym_5829 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (aux_sym_1386 i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_lem_64 _ (fun j' => aux_sym_10234 i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight aux_sym_4775) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (aux_sym_343 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_step_19878)]
          exact (aux_sym_5952 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(aux_sym_343 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_step_55440, hy0, hy⟩ := aux_sym_385 O Δ.aux_sym_1705 c z (fun i a e j => (aux_sym_5829 i a e j).elim 0 Δ.weight)
      (fun i a e => aux_sym_343 D (z i a e) / J) hc aux_sym_8606 (x₀ ^ Δ.level) (pow_ne_zero _ h_step_48903)
      ⟨x₀, hx₀, Or.inl rfl⟩ aux_sym_10077
    refine ⟨y, h_step_14704, hy0, fun i => ?_, Or.inr h_step_55440⟩
    rw [h_step_11479, hf]
    exact hy i

end aux_sym_5167.AuxNs5216
