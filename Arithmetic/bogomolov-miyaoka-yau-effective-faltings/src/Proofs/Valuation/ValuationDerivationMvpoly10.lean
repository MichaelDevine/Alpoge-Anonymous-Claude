import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5
import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
import Proofs.IntermediateField.IntermediateFieldIff
import Proofs.Derivation.DerivationMvpolySubmoduleDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037
open MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

namespace AuxNs4197

theorem aux_sym_10705 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (aux_lem_31905 (Option τ) Empty g g' H 0).1 h hb, he⟩

theorem aux_sym_5411 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : AuxNs4866 g z) : AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => aux_sym_10705 h (hw l), hgen⟩

theorem aux_lem_13593 {d s : ℕ} (X : AuxNs6477 d) (hy : X.AuxStruct302 s X.y) : AuxNs4866 s X.τ := by
  have hinj : Function.Injective X.T := fun i j h =>
    X.basis.1.injective (show X.y (X.T i) = X.y (X.T j) by rw [h])
  have hT := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at hT
  exact ⟨X.basis.1, hT.trans hy.1, d + 2, hy.1, X.y, hy.2, X.top⟩

theorem prod_eq_of_derivation_lem_7 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    auxDef_13294 D u = aux_sym_211 D u / ∏ i, u i := by
  unfold auxDef_13294 aux_sym_211
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.of fun a i => (u i)⁻¹ * Matrix.transpose (Matrix.of fun i j => D j (u i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [h, Matrix.det_mul_row, Matrix.det_transpose, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_comm]

theorem eq_of_derivation_lem_801 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hu : ∀ i, O.valuation (u i) = 1) :
    O.valuation (auxDef_13294 D u) = O.valuation (aux_sym_211 D u) := by
  rw [prod_eq_of_derivation_lem_7, map_div₀, map_prod]
  simp [hu]

theorem mem_of_derivation_lem_37 {K : Type} [Field K] [CharZero K] {n : ℕ} (O : ValuationSubring K)
    (D : Fin n → Derivation ℚ K K) {u : Fin n → K} (hD : ∀ j, ∀ x ∈ O, D j x ∈ O)
    (hu : ∀ l, u l ∈ O) : aux_sym_211 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨D j (u i), hD j _ (hu i)⟩
  have h : aux_sym_211 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

theorem aux_eq_lem_15137 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have ha := (O.valuation_le_one_iff x).2 h1
  have hb := (O.valuation_le_one_iff x⁻¹).2 h2
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have h : O.valuation x * O.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h' : O.valuation x * O.valuation x⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb) hlt
  rw [h] at h'
  exact lt_irrefl _ h'

theorem mvpoly_lem_247 {σ : Type} (i : σ) {m g : ℕ} (h : m ≤ g) :
    aux_sym_388 g (MvPolynomial.X i ^ m : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ Empty (m * 1) g (MvPolynomial.X i ^ m) 0).1 (by omega)
    ((aux_lem_31905 σ Empty 1 1 (MvPolynomial.X i) 0).2.2.2.2.2.2.2.1
      ((aux_lem_31905 σ Empty 1 1 0 0).2.2.1 i) m)

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (MvPolynomial.C 1 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ Empty g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

end AuxNs4197

open AuxNs4197 in
theorem AuxNs4197 : AuxNs6029 := by
  intro h_step_10328 hSC G G' hG hS hRb hSt s d m X b O u hy hm hb hO hu hunit hω
  have h_step_52168 := hG.1
  have aux_sym_10764 : ∀ k, s ≤ G^[k] s := fun k => h_step_52168.aux_sym_582 k s
  have hn : X.n ≤ s := hu.1
  have hcard : ∀ k, Fintype.card (Fin X.n) ≤ G^[k] s := fun k => by
    rw [Fintype.card_fin]; exact hn.trans (aux_sym_10764 k)
  have h_step_42397 : aux_sym_211 (⇑X.D) u ≠ 0 := fun h => hω (by rw [prod_eq_of_derivation_lem_7, h, zero_div])
  obtain ⟨hind, D, h_step_16601, hchain⟩ := (h_step_10328 X.K X.n (⇑X.D) u).2 h_step_42397
  have h_step_28212 := (h_step_10328 X.K X.n D u).1 h_step_16601
  obtain ⟨h_step_25000, aux_sym_6778⟩ := hRb s X.K X.n X.τ u (aux_lem_13593 X hy) hind hu.2
  let E₀ : AuxNs1828 := ⟨X.K, Fin X.n, X.τ, X.basis.1⟩
  have h_step_32240 := hS.1
  have h_step_30107 := hS.2.1
  have h_step_41706 := hS.2.2.2.2.2.2.2.1
  have hτ : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → aux_sym_9536 (G^[k] s) X.τ x →
      aux_sym_9536 (G^[k'] s) X.τ x :=
    fun hk hx => aux_sym_10705 (h_step_52168.aux_sym_3857 hk le_rfl) hx
  have hU : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → aux_sym_9536 (G^[k] s) u x → aux_sym_9536 (G^[k'] s) u x :=
    fun hk hx => aux_sym_10705 (h_step_52168.aux_sym_3857 hk le_rfl) hx
  have h_step_43906 : ∀ {k : ℕ} {x : X.K}, aux_sym_9536 (G^[k] s) X.τ x → aux_sym_9536 (G^[k + 1] s) u x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (aux_sym_6778 _ (aux_sym_10764 k) x).1 hx
  have toT : ∀ {k : ℕ} {x : X.K}, aux_sym_9536 (G^[k] s) u x → aux_sym_9536 (G^[k + 1] s) X.τ x := by
    intro k x hx; rw [Function.iterate_succ_apply']; exact (aux_sym_6778 _ (aux_sym_10764 k) x).2 hx
  have h0 : ∀ {x : X.K}, aux_sym_9536 s X.τ x → aux_sym_9536 (G^[0] s) X.τ x := fun hx => hx
  have hconst : ∀ k : ℤ, k.natAbs ≤ 2 ^ s → aux_sym_9536 (G^[1] s) X.τ (k : X.K) :=
    (h_step_32240 E₀ s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
  have aux_sym_3753 : aux_sym_9536 (G^[1] s) X.τ (1 : X.K) := by
    simpa using hconst 1 (by simp [Nat.one_le_two_pow])
  have h_step_32482 : ∀ a i, aux_sym_9536 (G^[2] s) X.τ (X.D a (u i)) := by
    intro a i
    have aux_sym_9871 : E₀.AuxStruct302 (G^[1] s) fun l => X.D a (E₀.y l) := by
      refine ⟨hcard 1, hcard 1, fun l => ?_⟩
      change aux_sym_9536 (G^[1] s) X.τ (X.D a (X.τ l))
      rw [show X.D a (X.τ l) = _ from X.dual a l]
      split_ifs
      · exact aux_sym_3753
      · simpa using hconst 0 (by simp)
    rw [Function.iterate_succ_apply']
    exact h_step_41706 E₀ (G^[1] s) (X.D a) (u i) aux_sym_9871 (hτ (k := 0) (by norm_num) (hu.2 i))
  have h_step_25764 : ∀ i, aux_sym_9536 (G^[1] s) X.τ (u i)⁻¹ := fun i =>
    (h_step_32240 E₀ s (u i) (u i) (hu.2 i) (hu.2 i)).2.2.2.1
  have hentry : ∀ a i, aux_sym_9536 (G^[3] s) X.τ (X.D a (u i) / u i) := by
    intro a i
    rw [div_eq_mul_inv, Function.iterate_succ_apply']
    exact (h_step_32240 E₀ _ _ _ (h_step_32482 a i) (hτ (by norm_num) (h_step_25764 i))).2.1
  have h_step_30941 : aux_sym_9536 (G^[4] s) X.τ (auxDef_13294 (⇑X.D) u) := by
    rw [Function.iterate_succ_apply']
    exact (h_step_30107 E₀ (G^[3] s) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i) (hcard 3)
      fun a i => hentry a i
  have h_step_38611 : ∀ a c, aux_sym_9536 (G^[2] s) X.τ (X.y a - X.y c) := fun a c => by
    rw [sub_eq_add_neg, Function.iterate_succ_apply']
    exact (h_step_32240 E₀ (G^[1] s) _ _ (hτ (k := 0) (k' := 1) (by norm_num) (hy.2 a))
      (show aux_sym_9536 (G^[1] s) X.τ (-X.y c) from
        (h_step_32240 E₀ s (X.y c) (X.y c) (hy.2 c) (hy.2 c)).2.2.1)).1
  have h_step_10281 : ∀ a c, aux_sym_9536 (G^[3] s) X.τ (X.y a - X.y c)⁻¹ := fun a c => by
    rw [Function.iterate_succ_apply']
    exact (h_step_32240 E₀ _ _ _ (h_step_38611 a c) (h_step_38611 a c)).2.2.2.1
  set ω := auxDef_13294 (⇑X.D) u with h_step_52443
  have h_step_18300 : s ≤ G' s := hG.le (i := 0) le_rfl (by norm_num)
  by_cases h_step_49023 : ∃ x ∈ O, aux_sym_9536 (G (G^[7] s)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_step_30374, hxs, j, hxj⟩ := h_step_49023
    right; left
    rw [← Function.iterate_succ_apply' G 7 s] at hxs
    have h_step_14262 : aux_sym_9536 (G^[9] s) X.τ x := toT hxs
    obtain ⟨w, hw1, h_step_37703, hws⟩ : ∃ w, O.valuation w = 1 ∧ D j w = D j x ∧
        aux_sym_9536 (G^[10] s) X.τ w := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, hτ (by norm_num) h_step_14262⟩
      · have h_step_39617 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_step_30374) hx1
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_step_39617, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (h_step_32240 E₀ _ 1 x (hτ (k := 1) (by norm_num) aux_sym_3753) h_step_14262).1
    have h_step_25630 : ∀ l, O.valuation (Function.update u j w l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hw1
      · simpa [hl] using hunit l
    have h_step_37572 : aux_sym_211 (⇑X.D) (Function.update u j w) = D j x * aux_sym_211 (⇑X.D) u := by
      rw [hchain (Function.update u j w), h_step_28212 j w, h_step_37703]
    have h_step_14152 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation ω < O.valuation (auxDef_13294 (⇑X.D) (Function.update u j w)) := by
      rw [h_step_52443, eq_of_derivation_lem_801 O _ hunit, eq_of_derivation_lem_801 O _ h_step_25630, h_step_37572, map_mul]
      have hpos : 0 < O.valuation (aux_sym_211 (⇑X.D) u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_step_42397
      simpa using mul_lt_mul_of_pos_right h_step_14152 hpos
    refine ⟨Function.update u j w, ⟨hn.trans h_step_18300, fun l => ?_⟩, h_step_25630, hlt⟩
    rcases eq_or_ne l j with rfl | hl
    · simpa using aux_sym_10705 (hG.le le_rfl (by norm_num)) hws
    · simpa [hl] using aux_sym_10705 h_step_18300 (hu.2 l)
  ·
    push Not at h_step_49023
    by_cases hle : X.Le O m b u
    · exact Or.inl hle
    right; right
    have hlt : O.valuation ω ^ m < O.valuation b := not_le.1 (by simpa [AuxNs6477.Le] using hle)
    have aux_sym_989 : b ≠ 0 := by
      rintro rfl
      simp at hlt
    have h_step_6004 : aux_sym_9536 (G^[4] s) X.τ b := hτ (k := 0) (by norm_num) hb
    have h_step_35612 : 1 ≤ G^[4] s := by have := h_step_52168.aux_le_lem_9459 4 s; omega
    have hc : aux_sym_9536 (G^[5] s) X.τ (ω ^ m * b⁻¹) := by
      rw [Function.iterate_succ_apply']
      refine (h_step_30107 E₀ (G^[4] s) (Fin 2)).1 ![ω, b] _ (fun l => by fin_cases l; exacts [h_step_30941, h_step_6004])
        ⟨MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ 1, mvpoly_lem_247 0 (hm.trans (aux_sym_10764 4)),
          mvpoly_lem_247 1 h_step_35612, by simpa using aux_sym_989, ?_⟩
      simp
      field_simp
    have hl : aux_sym_9536 (G^[5] s) X.τ (ω ^ m)⁻¹ := by
      rw [Function.iterate_succ_apply']
      refine (h_step_30107 E₀ (G^[4] s) (Fin 1)).1 ![ω] _ (fun l => by fin_cases l; exact h_step_30941)
        ⟨MvPolynomial.C 1, MvPolynomial.X 0 ^ m, aux_sym_413 _, mvpoly_lem_247 0 (hm.trans (aux_sym_10764 4)),
          by simpa using pow_ne_zero m hω, ?_⟩
      simp [hω]
    have hcU : aux_sym_9536 (G^[7] s) u (ω ^ m * b⁻¹) := hU (by norm_num) (h_step_43906 hc)
    have hcb : ω ^ m * b⁻¹ * b = ω ^ m := inv_mul_cancel_right₀ aux_sym_989 _
    have hvc : O.valuation (ω ^ m * b⁻¹) < 1 := by
      by_contra aux_sym_1561
      push Not at aux_sym_1561
      have h' := mul_le_mul_left aux_sym_1561 (O.valuation b)
      rw [one_mul, ← map_mul, hcb, map_pow] at h'
      exact absurd hlt (not_lt.2 h')
    have hc0 : ω ^ m * b⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ hω) (inv_ne_zero aux_sym_989)
    have hOu : AuxNs711 O u := ⟨hO.1.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', aux_sym_2075, h_step_54628, hdom⟩ := hSt (G^[7] s) X.K O X.n u D (ω ^ m * b⁻¹)
      (aux_sym_5411 (show G s ≤ G^[7] s from h_step_52168.aux_sym_3857 (i := 1) (by norm_num) le_rfl) h_step_25000)
      h_step_16601 hOu hc0 hcU hvc h_step_49023
    have h_step_51788 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → aux_sym_9536 (G^[k] s) u x → x ∈ O → x ∈ O' :=
      fun hk hx h_step_30374 => (hdom _ (hU hk hx)).1 h_step_30374
    have h_step_49855 : ∀ {k : ℕ} {x : X.K}, k ≤ 7 → aux_sym_9536 (G^[k] s) u x →
        aux_sym_9536 (G^[k] s) u x⁻¹ → O.valuation x = 1 → O'.valuation x = 1 := by
      intro k x hk hx hxi h1
      have hx0 : x ≠ 0 := by rintro rfl; simp at h1
      refine aux_eq_lem_15137 O' hx0 (h_step_51788 hk hx ((O.valuation_le_one_iff _).1 h1.le))
        (h_step_51788 hk hxi ((O.valuation_le_one_iff _).1 ?_))
      rw [map_inv₀, h1, inv_one]
    have hu' : ∀ i, O'.valuation (u i) = 1 := fun i =>
      h_step_49855 (k := 2) (by norm_num) (hU (by norm_num) (h_step_43906 (h0 (hu.2 i)))) (h_step_43906 (h_step_25764 i))
        (hunit i)
    have h_step_39698 : X.aux_sym_8606 O' := by
      refine ⟨⟨fun q => by simpa using aux_sym_2075.1 q, fun a => ?_⟩, fun a c hac => ?_⟩
      · exact h_step_51788 (k := 1) (by norm_num) (h_step_43906 (h0 (hy.2 a))) (hO.1.2 a)
      · exact h_step_49855 (k := 4) (by norm_num) (hU (by norm_num) (h_step_43906 (h_step_38611 a c)))
          (h_step_43906 (h_step_10281 a c)) (hO.2 a c hac)
    have h_step_45132 : AuxNs711 O' u := ⟨h_step_39698.1.1, fun i => (O'.valuation_le_one_iff _).1 (hu' i).le⟩
    obtain ⟨I, hI⟩ := hSC X.K O' X.n u D hind h_step_16601 h_step_45132 h_step_54628
    refine ⟨O', (ω ^ m)⁻¹, ⟨u ∘ I, ⟨h_step_45132.1, fun i => h_step_45132.2 (I i)⟩,
      fun i => aux_sym_10705 h_step_18300 (hu.2 (I i)), hI⟩,
      aux_sym_10705 (hG.le le_rfl (by norm_num)) hl, ?_, ?_⟩
    · intro hbl
      have hc' := (hdom _ hcU).2 hvc
      have h1 : ω ^ m * b⁻¹ * (b * (ω ^ m)⁻¹) = 1 := by field_simp
      have h' := mul_le_of_le_one_right' (a := O'.valuation (ω ^ m * b⁻¹))
        ((O'.valuation_le_one_iff _).2 hbl)
      rw [← map_mul, h1, map_one] at h'
      exact lt_irrefl _ (lt_of_le_of_lt h' hc')
    · intro f hf
      obtain ⟨u'', h_step_26551, h_step_35510⟩ := hf O' aux_sym_2075
      have hu'' := h_step_26551 h_step_39698
      have h_step_12722 : O'.valuation (aux_sym_211 D u'') ≤ 1 := (O'.valuation_le_one_iff _).2
        (mem_of_derivation_lem_37 O' D h_step_54628 fun l => (O'.valuation_le_one_iff _).1 (hu'' l).le)
      have hvol : O'.valuation (auxDef_13294 (⇑X.D) u'') ≤ O'.valuation ω := by
        rw [eq_of_derivation_lem_801 O' _ hu'', hchain u'', map_mul, h_step_52443, eq_of_derivation_lem_801 O' _ hu']
        exact mul_le_of_le_one_left' h_step_12722
      have hf' : O'.valuation f ≤ O'.valuation ω ^ m :=
        le_trans (by simpa [AuxNs6477.Le] using h_step_35510) (pow_le_pow_left' hvol m)
      rw [← O'.valuation_le_one_iff]
      by_contra hgt
      push Not at hgt
      have hpos : 0 < O'.valuation (ω ^ m) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hω)
      have h' := mul_lt_mul_of_pos_right hgt hpos
      rw [one_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω), mul_one, map_pow] at h'
      exact absurd hf' (not_le.2 h')

end aux_sym_5167.aux_sym_7962.AuxNs2938
