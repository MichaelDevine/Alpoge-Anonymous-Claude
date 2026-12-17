import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

noncomputable section

namespace aux_sym_5167.aux_sym_7962.Cone

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs2938

namespace AuxNs5410

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem aux_sym_768 {σ : Type} (i : σ) : aux_sym_388 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

theorem aux_sym_10347 {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    aux_sym_388 g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.1 c h

theorem of_mvpoly_lem_441 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 h

theorem aux_lem_4153 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) :=
  (aux_lem_31905 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem aux_sym_1517 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem aux_sym_10705 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  unfold aux_sym_9536 aux_sym_6190 at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

theorem aux_sym_6756 {n r : ℕ} (F : aux_sym_6047 n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.AuxStruct302 s e) :
    F.AuxStruct302 s' e := by
  unfold aux_sym_6047.AuxStruct302 at *
  exact ⟨he.1.trans h, fun i => aux_sym_10705 h (he.2 i)⟩

theorem aux_sym_5411 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : AuxNs2938.AuxNs4866 g z) : AuxNs2938.AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => aux_sym_10705 h (hw l), hg⟩

theorem aux_lem_12558 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : AuxNs193 s τ O) : AuxNs193 s' τ O := by
  unfold AuxNs193 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => aux_sym_10705 h (hs i), hu⟩

theorem aux_lem_20046 {n : ℕ} (F : aux_sym_6047 n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.AuxNs6579 s b S) : F.AuxNs6579 s' b S := by
  unfold aux_sym_6047.AuxNs6579 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, aux_lem_12558 h hO, aux_sym_10705 h hl, hbl, hS⟩

theorem aux_lem_16021 {n : ℕ} (F : aux_sym_6047 n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ aux_sym_9536 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have h_step_31128 : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact aux_sym_6714 (by norm_num)
          (aux_lem_4153 (aux_lem_4153 (aux_sym_768 _) (of_mvpoly_lem_441 (aux_sym_768 _))) (aux_sym_10347 (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact aux_sym_6714 (by norm_num) (aux_lem_4153 (aux_sym_768 _) (of_mvpoly_lem_441 (aux_sym_768 _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have aux_sym_6589 : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ aux_sym_6589, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h_step_31128)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact aux_sym_6714 (by norm_num)
          (aux_lem_4153 (aux_lem_4153 (aux_sym_1517 (aux_sym_768 _) (aux_sym_768 _)) (aux_sym_6714 (by norm_num) (of_mvpoly_lem_441 (aux_sym_768 _))))
            (aux_sym_10347 (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem prod_eq_lem_126 {n : ℕ} (F : aux_sym_6047 n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    auxDef_13294 F.D u = ∏ i, d i / u i := by
  unfold auxDef_13294
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem aux_decl_134 {n : ℕ} (F : aux_sym_6047 n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.AuxStruct302 s u ∧ (∀ i, O.valuation (u i) = 1) ∧ auxDef_13294 F.D u ≠ 0 ∧
      F.AuxNs1001 O (2 * n) (auxDef_13294 F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using aux_lem_16021 F O
  have hlv := prod_eq_lem_126 F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => aux_sym_10705 h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem aux_lem_23429 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (h_step_13317 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have h_step_46942 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_step_22640 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have h_step_36804 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_step_46942, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [h_step_46942]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, h_step_13317, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, h_step_36804, mul_ne_zero (pow_ne_zero _ h_step_22640) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem aux_lem_17168 {n : ℕ} (F : aux_sym_6047 n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.AuxNs1001 O e x⁻¹) :
    F.AuxNs1001 O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end AuxNs5410

open AuxNs5410 in
theorem AuxNs5410 : auxDef_4374 := by
  intro G G' aux_sym_5952 hR s n L m r X t b O aux_sym_2720 ht h_step_3799 hms hb hO
  have hG := aux_sym_5952.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.aux_le_lem_5661 (by have := hG.aux_le_lem_9459 99 s; omega)).trans (by simpa using aux_sym_5952.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := aux_sym_2720.2.1.trans (hG.aux_sym_582 1 s)
  have key : ∀ k ≤ L, X.auxDef_9850 O L m b ∨ X.AuxNs6579 (G' s) b {f | X.auxDef_6705 t m f} ∨
      ∃ u : Fin n → X.K, X.AuxStruct302 (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * auxDef_13294 X.D u ≠ 0 ∧
          X.AuxNs1001 O (2 * n) (π ^ k * auxDef_13294 X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := aux_decl_134 X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, h_step_13317, aux_sym_5293, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.aux_sym_582 (k + 1) s
      have hu0 : auxDef_13294 X.D u ≠ 0 := right_ne_zero_of_mul aux_sym_5293
      rcases hR (G^[k + 1] s) n m r X t b O u (aux_sym_5411 hsk aux_sym_2720) (aux_sym_6756 X hsk ht)
          (hms.trans hsk) (aux_sym_10705 hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', h_step_14437, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have h_step_19278 : auxDef_13294 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := aux_lem_23429 h_step_13317 aux_sym_5293 h_step_19278 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_step_14437, π', h1, h2, aux_lem_17168 X aux_sym_5293 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (aux_lem_20046 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, h_step_13317, aux_sym_5293, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, h_step_13317, aux_sym_5293, hP⟩⟩

end aux_sym_5167.aux_sym_7962.Cone
