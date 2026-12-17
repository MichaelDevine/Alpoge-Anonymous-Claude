module
public import Proofs.Derivation.DerivationMvpolyMatrix
public import Proofs.Measure.MeasureIntermediateFieldNumberField12
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934.aux_sym_66 aux_sym_5167.V.AuxNs289
open aux_sym_5167.V.aux_sym_6479.AuxNs3730.aux_sym_141 (aux_sym_4397 aux_le_lem_156 optionDef_6 eq_of_option_lem_17)
open aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937 (aux_lem_585 aux_lem_531)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private theorem aux_sym_7553 {X : AuxStruct121} {g g' : ℕ} (h : g ≤ g') (hX : X.AuxNs32 g) : X.AuxNs32 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => aux_sym_10705 h (hX.size.1 j), fun l => aux_sym_10705 h (hX.size.2.1 l),
    fun i => aux_sym_10705 h (hX.size.2.2 i)⟩

private theorem aux_sym_6036 {X : AuxStruct121} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.AuxNs670 g u) : X.AuxNs670 g' u :=
  ⟨hu.1, hu.2.1, fun a i => aux_sym_10705 h (hu.2.2 a i)⟩

private theorem aux_le_lem_7899 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_lem_20275 {X : AuxStruct121} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.AuxNs1374 g e J) : X.AuxNs1374 g' e' J := by
  obtain ⟨hS, hT, h_step_16026, h_step_17875⟩ := hX
  have aux_sym_5952 : 0 ≤ J := le_trans (Nat.cast_nonneg _) h_step_16026.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have aux_sym_7719 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨aux_sym_7553 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => h_step_17875 f (aux_sym_10705 he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' aux_sym_5952)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' aux_sym_5952)
  · exact le_trans aux_sym_7719 h_step_16026.1
  · exact le_trans (mul_le_mul_of_nonneg_right aux_sym_7719 (aux_le_lem_7899 _)) (h_step_16026.2 k)

private def auxDef_4941 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) : AuxNs1828 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem of_derivation_lem_264 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (aux_sym_8186 : AuxNs32.AuxNs263 G) (aux_sym_1508 : derivationDef_119 G)
    {X : AuxStruct121} {g n : ℕ} (hX : X.AuxNs32 g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.AuxNs670 g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, aux_sym_9536 g X.y (f i)) :
    aux_sym_9536 (G (G (G g))) X.y (aux_sym_7846 u f) := by
  obtain ⟨-, aux_sym_2511, -⟩ := aux_sym_1508 X g (Fin n) u hX hu
  have hmul := aux_sym_8186.1 (auxDef_4941 X hX)
  have hentry : ∀ a i, aux_sym_9536 (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : aux_sym_9536 (G g) X.y (u a (f i)) := aux_sym_2511 a (f i) (hf i)
    have h2 : aux_sym_9536 (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.aux_sym_582 2 g)
  exact (aux_sym_8186.2.1 (auxDef_4941 X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem aux_sym_1765 {X : AuxStruct121} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.AuxNs2493 g Φ) :
    X.AuxNs2493 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => aux_sym_10705 h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem aux_lem_4070 {G : ℕ → ℕ} (aux_sym_8186 : AuxNs32.AuxNs263 G) (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) :
    X.AuxNs670 (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (aux_sym_8186.1 (auxDef_4941 X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem ne_zero_of_option_lem_5 {K : Type} [Field K] {z : AuxStruct13 K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < aux_sym_5179 w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : aux_sym_5179 w (0 : ℚ) = 0 := by
    rw [← eq_of_option_lem_17]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_eq_zero_lem_42 z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937.aux_sym_290 z, h0] at hx
    exact lt_irrefl 0 hx

private theorem log_le_lem_720 {h_step_29502 h_step_39934 h_step_43886 a aux_sym_1749 c aux_sym_4684 : ℝ} (hc : h_step_29502 = c) (hcpos : 0 < c) (hΔ : 0 < h_step_43886)
    (hd : 0 < aux_sym_4684) (ha : 0 ≤ a) (hb : 0 ≤ aux_sym_1749) (hR : a * aux_sym_1749 = h_step_43886 * c * aux_sym_4684) (hle : aux_sym_1749 ≤ h_step_39934) :
    Real.log h_step_29502 + Real.log h_step_43886 ≤ Real.log h_step_39934 + Real.log a - Real.log aux_sym_4684 := by
  subst hc
  have hpos : 0 < a * aux_sym_1749 := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < aux_sym_1749 := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem aux_lem_23135 : auxDef_13023 := by
  classical
  intro G G' hGG' aux_sym_8186 values aux_sym_1508 volume aux_sym_6266 split aux_sym_2013 X E Φ b r g t D v J h_step_14730 hΦ h_step_42392 ht
    h_step_51338 hD h_step_39949 h_step_54807 hvt
  have hG : aux_sym_8606 G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.aux_sym_3857 hk le_rfl).trans (hGG'.2 g)
  have hX : X.AuxNs32 g := h_step_14730.1
  have h_step_47354 : g ≤ G g := hG.aux_sym_582 1 g
  have hg2 : g ≤ G (G g) := hG.aux_sym_582 2 g
  have h_step_44752 : X.AuxNs1374 (G g) (G (G g)) J := aux_lem_20275 h_step_47354 (hle 2 (by norm_num)) h_step_14730
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, h_step_5685, hsplit⟩ := split X b r g t D v hX h_step_42392 hD h_step_39949 h_step_54807 hvt
  have h_step_36501 : X.z.val Δ ≠ 0 := ((values X (G g) J).2 h_step_44752 Δ h_step_5685).1 hΔ
  refine ⟨X.z.val Δ, h_step_36501, fun w => ?_⟩
  have h_step_30061 : X.AuxNs2493 (G g) Φ := aux_sym_1765 h_step_47354 hΦ
  obtain ⟨h_step_13740, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J h_step_44752 h_step_30061 (aux_lem_4070 aux_sym_8186 X hX)
  obtain ⟨h_step_22704, ⟨f, hf, hfne, h_step_9062⟩, -⟩ := h_step_13740 w
  obtain ⟨h_step_16589, -⟩ := volume X E Φ (G g) (Fin r) v J h_step_44752 h_step_30061 (aux_sym_6036 h_step_47354 h_step_54807)
  obtain ⟨-, -, h_step_21305⟩ := h_step_16589 w
  have h_step_24339 : ∀ k, aux_sym_9536 g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', h_step_18838, h_step_3477⟩ := (aux_sym_6266 X g hX).1 f h_step_24339 hfne
  obtain ⟨τ, B, hτ, aux_sym_1538, h_step_49406⟩ := aux_sym_2013 X (G g) b J f D' t h_step_44752 h_step_18838 h_step_3477
    (fun i => aux_sym_10705 h_step_47354 (h_step_24339 i)) ht (fun k => aux_sym_10705 h_step_47354 (h_step_51338 k)) w
  have h_step_46176 : 2 ≤ G (G g) := by have := hG.aux_le_lem_2123 (G g); omega
  have h_step_42329 : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have h_step_21006 : 0 < aux_sym_5179 w (X.z.val (aux_sym_7846 (D' ∘ B) τ)) := by
    rcases (aux_sym_4397 w (X.z.val (aux_sym_7846 (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at aux_sym_1538
      norm_num at aux_sym_1538
  have hdmem := ne_zero_of_option_lem_5 h_step_21006
  have hcpos : 0 < aux_sym_5179 w (X.z.val (aux_sym_7846 X.D f)) := h_step_9062 ▸ h_step_22704
  have h_step_22292 := ne_zero_of_option_lem_5 hcpos
  have h_step_49405 : Function.Injective B := by
    intro a a' aux_sym_9233
    by_contra aux_sym_8036
    apply hdmem.2
    unfold aux_sym_7846
    exact Matrix.det_zero_of_row_eq aux_sym_8036
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, aux_sym_9233])
  obtain ⟨B', hB'⟩ := hsplit f D' h_step_18838 B h_step_49405
  have aux_sym_8526 := hB' τ (fun a => (hτ a).1)
  have h_step_28888 : aux_sym_7846 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at aux_sym_8526
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) aux_sym_8526.symm
  have h_step_48457 : aux_sym_9536 (G (G (G (G (G g))))) X.y (aux_sym_7846 D τ) :=
    of_derivation_lem_264 hG aux_sym_8186 aux_sym_1508 (aux_sym_7553 hg2 hX) D (aux_sym_6036 hg2 h_step_39949) τ (hb.trans hg2)
      fun k => (hτ k).2
  have h_step_41423 : aux_sym_9536 (G (G (G g))) X.y (aux_sym_7846 v (f ∘ B')) :=
    of_derivation_lem_264 hG aux_sym_8186 aux_sym_1508 hX v h_step_54807 (f ∘ B') hr fun k => h_step_24339 (B' k)
  have h_step_36365 : aux_sym_7846 D τ ∈ X.z.A := h_step_14730.2.2.2 _ (aux_sym_10705 (hle 5 (by norm_num)) h_step_48457)
  have h_step_33701 : aux_sym_7846 v (f ∘ B') ∈ X.z.A :=
    h_step_14730.2.2.2 _ (aux_sym_10705 (hle 3 (by norm_num)) h_step_41423)
  have h_step_30550 : Δ ∈ X.z.A := h_step_14730.2.2.2 _ (aux_sym_10705 (hle 1 (by norm_num)) h_step_5685)
  have aux_sym_1515 := congrArg X.z.val aux_sym_8526
  have h_step_4067 := X.z.A.mul_mem h_step_30550 h_step_22292.1
  rw [aux_lem_531 X.z (X.z.A.mul_mem h_step_36365 h_step_33701), aux_lem_531 X.z (X.z.A.mul_mem h_step_4067 hdmem.1),
    aux_lem_585 X.z h_step_36365 h_step_33701, aux_lem_585 X.z h_step_4067 hdmem.1, aux_lem_585 X.z h_step_30550 h_step_22292.1] at aux_sym_1515
  have hR := congrArg (optionDef_6 w) aux_sym_1515
  simp only [map_pow, map_mul, eq_of_option_lem_17] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (aux_sym_4397 _ _) (aux_sym_4397 _ _))
    (mul_nonneg (mul_nonneg (aux_sym_4397 _ _) (aux_sym_4397 _ _)) (aux_sym_4397 _ _))).1 hR
  have h_step_48108 : 0 < aux_sym_5179 w (X.z.val Δ) := by simpa using (optionDef_6 w).pos h_step_36501
  have h_step_7688 := log_le_lem_720 h_step_9062 hcpos h_step_48108 h_step_21006 (aux_sym_4397 _ _) (aux_sym_4397 _ _) hR'
    (h_step_21305 (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, h_step_28888, fun k => ⟨(hτ k).1, aux_sym_10705 (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have h_step_40286 : -Real.log (aux_sym_5179 w (X.z.val (aux_sym_7846 (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg aux_sym_1538
    rw [Real.log_mul h_step_42329.ne' h_step_21006.ne'] at h
    linarith
  have h_step_55763 : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos h_step_42329).trans (by linarith)
  have h_step_35115 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.aux_sym_266 (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold logDef_105
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have aux_sym_1386 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, aux_sym_5179 (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have h_step_4308 : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have h_step_41509 : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨h_step_34096, hunit⟩ := h_step_49406 q rfl (by omega)
      have h_step_42921 : 0 ≤ Real.log (aux_sym_5179 (some q) (X.z.val (aux_sym_7846 (D' ∘ B) τ))) := Real.log_nonneg h_step_34096
      by_cases h_step_49614 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [h_step_49614]
        linarith
      · have hfu : ∀ i, aux_sym_5179 (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl h_step_49614
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (aux_le_lem_156 h)
          linarith
        · have : (if ∃ k, aux_sym_5179 (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end aux_sym_5167.V.AuxNs1934.AuxNs5464
