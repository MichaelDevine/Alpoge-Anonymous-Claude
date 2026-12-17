import Proofs.Valuation.ValuationDerivationLt
import Proofs.Valuation.ValuationDerivationAlgHom10
import Proofs.Valuation.ValuationDerivationPoly11

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_eq_lem_12047 (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem aux_eq_lem_6920 [CharZero F] {b : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D b) (side : Bool)
    (hR : aux_sym_4461.aux_sym_644 D v δ (aux_sym_4461.aux_sym_389 side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_step_13601 : v (b j) = max (v (b 2)) (v (b 3))) :
    finsetDef_442 D v b = aux_sym_4461.auxDef_189 D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have aux_sym_6589 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 0)) (le_max_left _ _))
  have aux_sym_3668 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 2)) (le_max_left _ _))
  have hN := aux_eq_lem_14625 v b
  have aux_sym_6804 : aux_sym_4 v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have aux_sym_2099 : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [aux_sym_4461.auxDef_189, aux_eq_lem_9454, aux_sym_43, aux_eq_lem_12047 _ _ _ aux_sym_2099 aux_sym_6804, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 aux_sym_3668)]

theorem eq_of_alg_hom_lem_114 [CharZero F] {b : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D b) (side : Bool)
    (hR : aux_sym_4461.aux_sym_644 D v δ (aux_sym_4461.aux_sym_389 side b)) {aux_sym_5270 : K} {L : Γ} (hL : aux_sym_4461.auxDef_189 D v b = L)
    (hk : v (algebraMap K F aux_sym_5270) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_step_13601 : v (b j) = max (v (b 2)) (v (b 3))) :
    v (derivationAlgHomDef_20 D b aux_sym_5270 i j) = 1 := by
  have aux_sym_6589 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := aux_eq_lem_6920 D v δ s side hR hi hj hmi h_step_13601
  have htop := (aux_eq_zero_lem_1170 D v δ s side hR).1 i j hi hj hmi h_step_13601
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 0)) (le_max_left _ _))
  have aux_sym_3668 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 2)) (le_max_left _ _))
  have h_step_4308 : finsetDef_442 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.aux_sym_8187 0 1 (by decide)))) (aux_le_lem_10495 D v b 0 1))
  have h_step_53017 : aux_sym_4461.auxDef_189 D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact h_step_4308 hE
  rw [derivationAlgHomDef_20, map_div₀, map_mul, map_mul, aux_eq_lem_12672 D v b j i, htop, hE, hmi, h_step_13601, hk, ← hL,
    mul_comm (aux_sym_4461.auxDef_189 D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 aux_sym_3668) h_step_53017)


theorem lt_of_alg_hom_lem_9 [CharZero F] {b : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D b) (side : Bool)
    (hR : aux_sym_4461.aux_sym_644 D v δ (aux_sym_4461.aux_sym_389 side b)) {aux_sym_5270 : K} {L : Γ} (hL : aux_sym_4461.auxDef_189 D v b = L)
    (hk : v (algebraMap K F aux_sym_5270) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (h_step_13601 : v (b j) = max (v (b 2)) (v (b 3)))
    (h_step_20067 : v (b i') = max (v (b 0)) (v (b 1))) (h_step_20822 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (derivationAlgHomDef_20 D b aux_sym_5270 i j - derivationAlgHomDef_20 D b aux_sym_5270 i' j') < 1 := by
  have aux_sym_6589 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := aux_eq_lem_6920 D v δ s side hR hi hj hmi h_step_13601
  rw [hL] at hE
  obtain ⟨-, aux_sym_7014, aux_sym_619⟩ := aux_eq_zero_lem_1170 D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 0)) (le_max_left _ _))
  have aux_sym_3668 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (aux_sym_6589 2)) (le_max_left _ _))
  have h_step_4308 : finsetDef_442 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.aux_sym_8187 0 1 (by decide)))) (aux_le_lem_10495 D v b 0 1))
  have h_step_14704 : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact h_step_4308 hE
  have aux_sym_6142 : algebraMap K F aux_sym_5270 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact h_step_14704 hk.symm
  have e : derivationAlgHomDef_20 D b aux_sym_5270 i j - derivationAlgHomDef_20 D b aux_sym_5270 i' j' =
      aux_sym_68 D b i' i / (b i * b i' * algebraMap K F aux_sym_5270) - aux_sym_68 D b j' j / (b j * b j' * algebraMap K F aux_sym_5270) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [derivationAlgHomDef_20, aux_sym_68]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [aux_sym_68]
    have hp : v (aux_sym_68 D b i' i) = v (aux_sym_68 D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact aux_eq_lem_12672 D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, h_step_20067, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) h_step_14704))).2
    apply aux_lt_lem_1285 (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (aux_sym_68 D b 0 1) < max (v (b 0)) (v (b 1)) * finsetDef_442 D v b := aux_sym_7014
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases h_step_34372 : j' = j
    · rw [h_step_34372]; simp [aux_sym_68]
    have hp : v (aux_sym_68 D b j' j) = v (aux_sym_68 D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl h_step_34372
      · exact aux_eq_lem_12672 D v b 3 2
      · rfl
      · exact absurd rfl h_step_34372
    rw [map_div₀, map_mul, map_mul, hp, h_step_13601, h_step_20822, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero aux_sym_3668 aux_sym_3668) h_step_14704))).2
    apply aux_lt_lem_1285 (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (aux_sym_68 D b 2 3) < max (v (b 2)) (v (b 3)) * finsetDef_442 D v b := aux_sym_619
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem alg_hom_eq_lem_181 (S : aux_sym_348 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have aux_sym_6544 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [aux_sym_2097 n1 aux_sym_6544]; exact Or.inr ⟨S.size d _, by rw [S.aux_sym_4058, S.const d c]⟩
  · rw [aux_sym_2097 aux_sym_6544 n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.aux_sym_4058, S.const d c]⟩

theorem aux_le_lem_8255 (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.aux_sym_6643 (b k) ≤ S.aux_sym_6643 (b i) := by
  apply aux_le_lem_10689 S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem aux_lem_32798 : AuxNs6628.derivationAlgHomNormDef := by
  intro K F _ _ _ _ _ _ D S b X L aux_sym_5270 s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, h_step_55963⟩ := hF
  obtain ⟨h_step_14704, h_step_30822, -⟩ := hSt
  have aux_sym_5302 : ∀ d, S.w d (algebraMap K F aux_sym_5270) = L := fun d => by rw [alg_hom_eq_lem_181, hk]
  obtain ⟨⟨s0, h_step_12408, -⟩, -⟩ := hF0
  have h_step_29834 : ∀ d, ∃ sd, aux_sym_4461.aux_sym_644 D (S.w d) (S.δ d) (aux_sym_4461.aux_sym_389 sd b) := fun d => by
    obtain ⟨⟨sd, h_step_29834, -⟩, -⟩ := h_step_55963 d
    exact ⟨sd, h_step_29834⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, h_step_13601⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, h_step_13601⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.aux_sym_6643 (b i) = max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ∧ S.aux_sym_6643 (b j) = max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) := by
    intro d i j hi hj hmi h_step_13601
    constructor
    · have a0 : S.aux_sym_6643 (b 0) ≤ S.aux_sym_6643 (b i) := aux_le_lem_10689 S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.aux_sym_6643 (b 1) ≤ S.aux_sym_6643 (b i) := aux_le_lem_10689 S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.aux_sym_6643 (b 2) ≤ S.aux_sym_6643 (b j) := aux_le_lem_10689 S d (by rw [h_step_13601]; exact le_max_left _ _)
      have a3 : S.aux_sym_6643 (b 3) ≤ S.aux_sym_6643 (b j) := aux_le_lem_10689 S d (by rw [h_step_13601]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, aux_sym_3336, aux_sym_8999, hj0, h_step_9154, h_step_6927⟩ := ex S.aux_sym_6643
  have aux_sym_6713 : S.aux_sym_6643 (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336) = 1 := eq_of_alg_hom_lem_114 D S.aux_sym_6643 S.δ0 s s0 h_step_12408 h_step_14704 hk aux_sym_8999 hj0 h_step_9154 h_step_6927
  have aux_sym_1573 : ∀ d, S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, h_step_13601⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := h_step_29834 d
    obtain ⟨u1, aux_sym_8753⟩ := up d i j hi hj hmi h_step_13601
    have h1 : S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i j) = 1 := eq_of_alg_hom_lem_114 D (S.w d) (S.δ d) s sd hR (h_step_30822 d) (aux_sym_5302 d) hi hj hmi h_step_13601
    have h2 : S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - derivationAlgHomDef_20 D b aux_sym_5270 i j) < 1 :=
      aux_lt_lem_684 S d (lt_of_alg_hom_lem_9 D S.aux_sym_6643 S.δ0 s s0 h_step_12408 h_step_14704 hk aux_sym_8999 hj0 hi hj h_step_9154 h_step_6927 u1 aux_sym_8753)
    calc S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336) = S.w d ((derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - derivationAlgHomDef_20 D b aux_sym_5270 i j) + derivationAlgHomDef_20 D b aux_sym_5270 i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - derivationAlgHomDef_20 D b aux_sym_5270 i j)) (S.w d (derivationAlgHomDef_20 D b aux_sym_5270 i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ aux_sym_1573
  have hc1 : S.aux_sym_6643 (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.aux_sym_6643 (by rw [aux_sym_6713]; exact hc), aux_sym_6713]
  have aux_sym_7077 : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have aux_sym_8210 : valuationDerivationAlgHomDef_3 D b aux_sym_5270 c S.aux_sym_6643 := by
    intro i j hi hj hmi h_step_13601
    have h2 := lt_of_alg_hom_lem_9 D S.aux_sym_6643 S.δ0 s s0 h_step_12408 h_step_14704 hk hi hj aux_sym_8999 hj0 hmi h_step_13601 h_step_9154 h_step_6927
    calc S.aux_sym_6643 (derivationAlgHomDef_20 D b aux_sym_5270 i j - algebraMap K F c)
        = S.aux_sym_6643 ((derivationAlgHomDef_20 D b aux_sym_5270 i j - derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336) + (derivationAlgHomDef_20 D b aux_sym_5270 i0 aux_sym_3336 - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.aux_sym_6643.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, aux_sym_7077, aux_sym_8210, fun d i j hi hj hmi h_step_13601 => ?_⟩
  obtain ⟨u1, aux_sym_8753⟩ := up d i j hi hj hmi h_step_13601
  exact aux_lt_lem_684 S d (aux_sym_8210 i j hi hj u1 aux_sym_8753)

end aux_sym_5167.AuxNs1900
