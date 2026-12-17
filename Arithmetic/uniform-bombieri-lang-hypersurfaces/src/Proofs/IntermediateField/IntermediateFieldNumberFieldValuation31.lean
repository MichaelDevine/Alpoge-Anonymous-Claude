import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22

noncomputable section

namespace aux_sym_5167.AuxNs228.AuxNs6495

open MvPolynomial NumberField Height aux_sym_4157 V.aux_sym_7037 Module Classical

variable {K : Type} [Field K] {M : ℕ} (x : Fin (M + 1) → K)

def aux_sym_84 {R : Type} [One R] (y : Fin (M + 1) → R) (b : Fin (M + 1)) : R := if x b = 0 then 1 else y b

def aux_decl_178 : MvPolynomial (Fin (M + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin (M + 1)) ℤ :=
  aeval fun b => if x b = 0 then 0 else X b

variable {x}

theorem aux_eq_lem_9535 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b ≠ 0) : aux_sym_84 x y b = y b :=
  if_neg h

theorem aux_eq_lem_8356 {R : Type} [One R] (y : Fin (M + 1) → R) {b : Fin (M + 1)} (h : x b = 0) : aux_sym_84 x y b = 1 :=
  if_pos h

theorem aux_ne_zero_lem_906 (b : Fin (M + 1)) : aux_sym_84 x x b ≠ 0 := by
  unfold aux_sym_84
  split_ifs with h
  exacts [one_ne_zero, h]

theorem aux_ne_zero_lem_39 (hx : x 0 = 1) (b : Fin (M + 1)) :
    ∃ c, x c ≠ 0 ∧ ∀ (R : Type) [One R] (y : Fin (M + 1) → R), y 0 = 1 → aux_sym_84 x y b = y c := by
  by_cases h : x b = 0
  · exact ⟨0, hx ▸ one_ne_zero, fun _ _ y hy => (aux_eq_lem_8356 y h).trans hy.symm⟩
  · exact ⟨b, h, fun _ _ y _ => aux_eq_lem_9535 y h⟩

theorem aeval_eq_of_mvpoly_lem_39 {R : Type} [CommRing R] {y z : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (hz : ∀ b, x b ≠ 0 → z b = y b) (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval z (aux_decl_178 x p) = aeval y p := by
  rw [aux_decl_178, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext b
  split_ifs with hb
  · rw [map_zero, h b hb]
  · rw [aeval_X, hz b hb]

theorem aeval_eq_of_mvpoly_lem_27 {R : Type} [CommRing R] {y : Fin (M + 1) → R} (h : ∀ b, x b = 0 → y b = 0)
    (p : MvPolynomial (Fin (M + 1)) ℤ) : aeval (aux_sym_84 x y) (aux_decl_178 x p) = aeval y p :=
  aeval_eq_of_mvpoly_lem_39 h (fun _ hb => aux_eq_lem_9535 y hb) p

theorem of_mvpoly_lem_6 {p : MvPolynomial (Fin (M + 1)) ℤ} {e : ℕ} (h : p.IsHomogeneous e) :
    (aux_decl_178 x p).IsHomogeneous e := by
  have := h.aeval (n := 1) (fun b => if x b = 0 then (0 : MvPolynomial (Fin (M + 1)) ℤ) else X b) fun b => by
    split_ifs
    exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]
  rwa [one_mul] at this

theorem aux_decl_408 {p : MvPolynomial (Fin (M + 1)) ℤ} {g : ℕ} (h : aux_sym_388 g p) : aux_sym_388 (g + g * 1) (aux_decl_178 x p) :=
  (aux_lem_31905 _ _ g 1 p 0).2.2.2.2.2.2.2.2.2.2.2.1 h _ fun b => by
    split_ifs
    exacts [(aux_lem_31905 _ Unit 1 1 0 0).2.1, (aux_lem_31905 _ Unit 1 1 0 0).2.2.1 b]

variable {F : Type} [Field F] {y : Fin (M + 1) → F}

theorem aux_lem_98 (h : AuxNs3351 x y) (b : Fin (M + 1)) (hb : x b = 0) : y b = 0 := by
  simpa using h (X b) (by simpa using hb)

theorem aux_lem_6361 (h : AuxNs3351 x y) (hx : x 0 = 1) : y 0 = 1 := by
  have := h (X 0 - 1) (by simp [hx])
  simpa [sub_eq_zero] using this

theorem aux_sym_3745 (h : AuxNs3351 x y) : AuxNs3351 (aux_sym_84 x x) (aux_sym_84 x y) := fun f hf => by
  have key : ∀ (R : Type) [CommRing R] (z : Fin (M + 1) → R),
      aeval z (aeval (aux_sym_84 x (X : _ → MvPolynomial (Fin (M + 1)) ℤ)) f) = aeval (aux_sym_84 x z) f := fun R _ z => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext b
    unfold aux_sym_84
    split_ifs <;> simp
  rw [← key] at hf ⊢
  exact h _ hf

theorem eq_of_number_field_lem_14 [NumberField F] (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) :
    logHeight (aux_sym_84 x y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : aux_sym_84 x y = y ∘ fun b => if x b = 0 then 0 else b := funext fun b => by
      simp only [aux_sym_84, Function.comp]
      split_ifs <;> simp [hy]
    rw [this]
    exact logHeight_comp_le _ _
  · have : y = Matrix.vecCons 0 (aux_sym_84 x y) ∘ fun b => if x b = 0 then 0 else b.succ := funext fun b => by
      simp only [Function.comp]
      split_ifs with hb
      · simp [h₀ b hb]
      · simp [aux_eq_lem_9535 y hb]
    calc logHeight y = _ := congrArg logHeight this
      _ ≤ _ := logHeight_comp_le _ _
      _ = _ := logHeight_cons_zero _

theorem iff_of_valuation_lem_13 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (hx : x 0 = 1)
    (h₀ : ∀ b, x b = 0 → y b = 0) (hy : y 0 = 1) (a : Γ) (e : ℕ) :
    (∃ b, a < v (aux_sym_84 x y b) ^ e) ↔ ∃ b, a < v (y b) ^ e := by
  refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨b, hb.trans_le (pow_le_pow_left' ?_ e)⟩⟩
  · obtain ⟨c, -, hc⟩ := aux_ne_zero_lem_39 hx b
    exact ⟨c, by rwa [hc F y hy] at hb⟩
  · by_cases h : x b = 0
    · simp [h₀ b h]
    · rw [aux_eq_lem_9535 y h]

abbrev aux_sym_352 [CharZero K] (hx : x 0 = 1) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) {n r : ℕ}
    (D : Basis (Fin n) K (Derivation ℚ K K)) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (ne : ∃ j, aeval x (B j) ≠ 0) : Pair where
  K := K
  M := M
  x := aux_sym_84 x x
  x_zero := (aux_eq_lem_9535 x (hx ▸ one_ne_zero)).trans hx
  x_ne := aux_ne_zero_lem_906
  intermediate_field_fld_3 := by
    refine top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨b, rfl⟩
    by_cases h : x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, aux_eq_lem_9535 x h⟩
  n := n
  aux_sym_1508 := D
  r := r
  g j := aux_decl_178 x (B j)
  deg := e
  homogeneous j := of_mvpoly_lem_6 (hB j)
  proper := ne.imp fun j hj => by rwa [aeval_eq_of_mvpoly_lem_27 fun _ h => h]

theorem aux_sym_7565 (hx : x 0 = 1) (O : ValuationSubring K) (b : Fin (M + 1)) (h : ∀ i, aux_sym_84 x x i / aux_sym_84 x x b ∈ O) :
    ∃ c, x c ≠ 0 ∧ aux_sym_84 x x b = x c ∧ (∀ i, x i / x c ∈ O) ∧
      ∀ p, aeval (fun i => aux_sym_84 x x i / aux_sym_84 x x b) (aux_decl_178 x p) = aeval (fun i => x i / x c) p := by
  obtain ⟨c, hc, e⟩ := aux_ne_zero_lem_39 hx b
  replace e := e K x hx
  refine ⟨c, hc, e, fun i => ?_, aeval_eq_of_mvpoly_lem_39 (fun i hi => by rw [hi, zero_div]) fun i hi => by rw [aux_eq_lem_9535 x hi, e]⟩
  by_cases hi : x i = 0
  · rw [hi, zero_div]
    exact zero_mem _
  · simpa only [aux_eq_lem_9535 x hi, e] using h i

end aux_sym_5167.AuxNs228.AuxNs6495
