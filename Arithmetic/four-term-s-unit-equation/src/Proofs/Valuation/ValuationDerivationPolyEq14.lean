import Proofs.Valuation.ValuationDerivationPolyEq20

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877


theorem alg_hom_eq_of_valuation_lem_32 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  refine aux_eq_lem_7567 ?_ (hu.1 _) (hu.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero]
  exact hc


theorem alg_hom_ne_zero_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AuxStruct28 D z c) {a : PadicAlgCl p} (ha : AuxStruct101 c a) (b : PadicAlgCl p) :
    H.u a (z - algebraMap (PadicAlgCl p) F b) ≠ 0 ∧
      aux_sym_9748 (H.u a (z - algebraMap (PadicAlgCl p) F b)) = if b = a then 1 else 0 := by
  obtain ⟨aux_sym_7039, h1⟩ := H.place a ha
  have aux_sym_8036 : H.u a (z - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
    intro h0
    rw [h0, aux_eq_zero_lem_718.2] at h1
    exact absurd h1 (by norm_num)
  by_cases hb : b = a
  · subst hb
    simp [aux_sym_8036, h1]
  · have hlt : H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
      refine lt_of_le_of_ne ((aux_iff_lem_583 aux_sym_8036 (aux_sym_7039.1 _)).2 (by rw [h1]; norm_num)) ?_
      intro h
      rw [h, aux_eq_zero_lem_432.2] at h1
      exact absurd h1 (by norm_num)
    have hc : H.u a (algebraMap (PadicAlgCl p) F (a - b)) = 1 :=
      alg_hom_eq_of_valuation_lem_32 aux_sym_7039 (sub_ne_zero.2 (Ne.symm hb))
    have e : z - algebraMap (PadicAlgCl p) F b =
        (z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F (a - b) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hc]; exact hlt), hc, if_neg hb]
    exact ⟨one_ne_zero, aux_eq_zero_lem_432.2⟩


section AuxNs6424
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : AuxStruct20 l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem AuxNs188.aux_decl_282 {c σ : K} (h : AuxNs188 c a ρ true) (h1 : ‖ρ‖ < ‖σ‖) (h2 : ‖σ‖ < 1) : aux_sym_7570 c a σ := by
  have s0 : 0 < ‖σ‖ := (norm_nonneg _).trans_lt h1
  refine ⟨h.1, norm_pos_iff.1 s0, h2, ?_⟩
  rcases h.1 with hi | rfl
  · exact hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using s0)) lt_max_of_lt_left
  · have := h.2.2
    rw [if_pos rfl, norm_zero, max_eq_right (norm_nonneg _)] at this
    exact lt_max_of_lt_right (this.2.trans_lt h1)

theorem AuxNs421.aux_decl_158 (hw : AuxNs421 A j a ρ o w) (h0 : ρ ≠ 0) {g : F} (hg : g ≠ 0) {r x : ℝ} {n : ℤ} (aux_sym_6612 : 0 < r)
    (hr : if o then ‖ρ‖ < r else r < ‖ρ‖)
    (aux_sym_6589 : ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → aux_sym_7570 (A.c j) a τ ∧ aux_sym_6360 ((A.H j).v a τ g) = x + n * Real.log ‖τ‖) :
    aux_sym_6360 (w g) = x + n * Real.log ‖ρ‖ ∧ aux_sym_9748 (w g) = if o then -n else n := by
  obtain ⟨ε, e, hs⟩ := hw g hg
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h0
  have e1 : 1 < Real.exp ε := Real.one_lt_exp_iff.2 e
  cases o
  · have hr : r < ‖ρ‖ := by simpa using hr
    rw [min_eq_left hr.le, max_eq_right hr.le] at aux_sym_6589
    have q0 : 0 < ‖ρ‖ / Real.exp ε := by positivity
    have key : ∀ τ : K, max r (‖ρ‖ / Real.exp ε) < ‖τ‖ → ‖τ‖ < ‖ρ‖ →
        x + n * Real.log ‖τ‖ = aux_sym_6360 (w g) - aux_sym_9748 (w g) * (Real.log ‖ρ‖ - Real.log ‖τ‖) := fun τ t1 t2 => by
      rw [max_lt_iff] at t1
      have l1 := Real.log_lt_log (aux_sym_6612.trans t1.1) t2
      have aux_sym_1247 := Real.log_lt_log q0 t1.2
      rw [Real.log_div p0.ne' (Real.exp_ne_zero _), Real.log_exp] at aux_sym_1247
      rw [← (aux_sym_6589 τ t1.1 t2).2, hs τ (aux_sym_6589 τ t1.1 t2).1 (by simpa using t2) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_neg (by linarith), neg_sub]
    obtain ⟨τ, t1, t2⟩ := norm_lt_of_prime_lem_18 p _ _ (lt_max_of_lt_left aux_sym_6612) (max_lt hr (div_lt_self p0 e1))
    have t0 := (lt_max_of_lt_left aux_sym_6612).trans t1
    obtain ⟨τ', aux_sym_9222, aux_sym_8421⟩ := norm_lt_of_prime_lem_18 p _ _ t0 t2
    have aux_sym_5336 := key τ t1 t2
    have aux_sym_5555 := key τ' (t1.trans aux_sym_9222) aux_sym_8421
    have aux_sym_2187 := Real.log_lt_log t0 aux_sym_9222
    have : (aux_sym_9748 (w g) : ℝ) = n := mul_right_cancel₀ (sub_pos.2 aux_sym_2187).ne' (by linarith)
    exact ⟨by rw [this] at aux_sym_5336; linarith, by simpa using this⟩
  · have hr : ‖ρ‖ < r := by simpa using hr
    rw [min_eq_right hr.le, max_eq_left hr.le] at aux_sym_6589
    have key : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < min r (‖ρ‖ * Real.exp ε) →
        x + n * Real.log ‖τ‖ = aux_sym_6360 (w g) - aux_sym_9748 (w g) * (Real.log ‖τ‖ - Real.log ‖ρ‖) := fun τ t1 t2 => by
      rw [lt_min_iff] at t2
      have l1 := Real.log_lt_log p0 t1
      have aux_sym_1247 := Real.log_lt_log (p0.trans t1) t2.2
      rw [Real.log_mul p0.ne' (Real.exp_ne_zero _), Real.log_exp] at aux_sym_1247
      rw [← (aux_sym_6589 τ t1 t2.1).2, hs τ (aux_sym_6589 τ t1 t2.1).1 (by simpa using t1) (abs_lt.2 ⟨by linarith, by linarith⟩),
        abs_of_pos (by linarith)]
    obtain ⟨τ, t1, t2⟩ := norm_lt_of_prime_lem_18 p _ _ p0 (lt_min hr (lt_mul_of_one_lt_right p0 e1))
    obtain ⟨τ', aux_sym_9222, aux_sym_8421⟩ := norm_lt_of_prime_lem_18 p _ _ p0 t1
    have aux_sym_5336 := key τ t1 t2
    have aux_sym_5555 := key τ' aux_sym_9222 (aux_sym_8421.trans t2)
    have aux_sym_2187 := Real.log_lt_log (p0.trans aux_sym_9222) aux_sym_8421
    have : (aux_sym_9748 (w g) : ℝ) = -n := mul_right_cancel₀ (sub_pos.2 aux_sym_2187).ne' (by linarith)
    exact ⟨by rw [this] at aux_sym_5336; linarith, by rw [if_pos rfl]; exact_mod_cast this⟩
end AuxNs6424

theorem aux_sym_243 (n : ℤ) {x s t : ℝ} (hst : s < t) (h : n ≠ 0 → ∃ u, x + n * u = 0 ∧ (u ≤ s ∨ t ≤ u)) :
    (x + n * s < 0 ∨ (x + n * s = 0 ∧ 0 ≤ -n)) ↔ (x + n * t < 0 ∨ (x + n * t = 0 ∧ 0 ≤ n)) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨u, e, hu⟩ := h hn.ne
    have n0 : (n : ℝ) < 0 := by exact_mod_cast hn
    refine ⟨fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith), fun h' => ?_⟩
    have h1 := h'.resolve_right fun h => absurd h.2 hn.not_ge
    have h2 : u ≤ s := hu.resolve_right fun h => by nlinarith
    exact (show x + n * s ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, by omega⟩
  · simp
  · obtain ⟨u, e, hu⟩ := h hn.ne'
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨fun h' => ?_, fun h' => Or.inl (by rcases h' with h' | ⟨h', -⟩ <;> nlinarith)⟩
    have h1 := h'.resolve_right fun h => absurd h.2 (by omega)
    have h2 : t ≤ u := hu.resolve_left fun h => by nlinarith
    exact (show x + n * t ≤ 0 by nlinarith).lt_or_eq.imp id fun e => ⟨e, hn.le⟩

section AuxNs1774
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem aux_sym_196 (q : K × ℤ) : ∃ r : K, q.1 ≠ 0 → q.2 ≠ 0 → r ≠ 0 ∧ Real.log ‖q.1‖ + q.2 * Real.log ‖r‖ = 0 := by
  obtain ⟨k, n⟩ := q
  by_cases h : n = 0
  · exact ⟨0, fun _ h' => absurd h h'⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq k (Int.natAbs_pos.2 h)
  have e : Real.log ‖k‖ = (n.natAbs : ℤ) * Real.log ‖r‖ := by rw [← hr, norm_pow, Real.log_pow]; simp
  have aux_sym_6612 : k ≠ 0 → r ≠ 0 := fun hk h0 => hk (by rw [← hr, h0, zero_pow (Int.natAbs_ne_zero.2 h)])
  rcases Int.natAbs_eq n with h' | h'
  · exact ⟨r⁻¹, fun hk _ => ⟨inv_ne_zero (aux_sym_6612 hk), by rw [e, ← h', norm_inv, Real.log_inv]; ring⟩⟩
  · refine ⟨r, fun hk _ => ⟨aux_sym_6612 hk, ?_⟩⟩
    rw [e, show (n.natAbs : ℤ) = -n by omega]; push_cast; ring

theorem aux_sym_277 {R : Set K} (hR : R.Finite) {aux_sym_3129 : ℝ} (h : 0 < aux_sym_3129) : ∃ y > 0, y ≤ aux_sym_3129 ∧ ∀ r ∈ R, r ≠ 0 → y ≤ ‖r‖ := by
  induction R, hR using Set.Finite.induction_on with
  | empty => exact ⟨aux_sym_3129, h, le_rfl, by simp⟩
  | @insert r R _ _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    by_cases aux_sym_6612 : r = 0
    · exact ⟨y, h1, h2, fun s hs s0 => h3 s (hs.resolve_left (aux_sym_6612 ▸ s0)) s0⟩
    · exact ⟨min y ‖r‖, lt_min h1 (norm_pos_iff.2 aux_sym_6612), (min_le_left _ _).trans h2, fun s hs s0 =>
        hs.elim (fun e => e ▸ min_le_right _ _) fun hs => (min_le_left _ _).trans (h3 s hs s0)⟩

def aux_sym_4191 {z : F} {c : K} (H : AuxStruct121 l D z c) (a : K) (g : F) : Prop := ∃ (R : Set K) (S : Set (K × ℤ)), R.Finite ∧
  S.Finite ∧ ∀ x y : ℝ, (∀ r ∈ R, ¬ (x < ‖r‖ ∧ ‖r‖ < y)) → ∃ q ∈ S, q.1 ≠ 0 ∧
    (x = 0 → AuxStruct101 c a → aux_sym_9748 (H.u a g) = q.2) ∧ ∀ τ, aux_sym_7570 c a τ → x < ‖τ‖ → ‖τ‖ < y →
      aux_sym_6360 (H.v a τ g) = Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖

theorem aux_sym_9569 {z : F} {c : K} (H : AuxStruct121 l D z c) {a ρ : K} (h : aux_sym_7570 c a ρ) (g : F) (hg : g ≠ 0) : aux_sym_4191 H a g := by
  have m1 : ∀ t : K, t ≠ 0 → aux_sym_4191 H a (ι t) := fun t ht => ⟨∅, {(t, 0)}, Set.finite_empty, Set.finite_singleton _,
    fun x y _ => ⟨_, rfl, ht, fun _ hi => (H.place a hi).1.2 t, fun τ _ _ _ => by simp [H.norm]⟩⟩
  have aux_sym_1112 : ∀ α : K, aux_sym_4191 H a (z - ι α) := fun α => by
    refine ⟨{α - a}, {(1, 1), (α - a, 0)}, Set.finite_singleton _, Set.toFinite _, fun x y hr => ?_⟩
    by_cases hx : ‖α - a‖ ≤ max x 0
    · refine ⟨(1, 1), Or.inl rfl, one_ne_zero, fun e hi => ?_, fun τ s t _ => ?_⟩
      · obtain rfl : α = a := by simpa [e, sub_eq_zero] using hx
        exact (H.place α hi).2
      · rw [aux_lem_1315 H s, if_pos (hx.trans (max_le t.le (norm_nonneg _))), H.norm]; simp
    · rw [not_le, max_lt_iff] at hx
      have h0 := norm_pos_iff.1 hx.2
      refine ⟨(α - a, 0), Or.inr rfl, h0, fun _ hi => ?_, fun τ s _ t => ?_⟩
      · rw [(alg_hom_ne_zero_of_derivation_prime_lem H.toAuxStruct28 hi α).2, if_neg (sub_ne_zero.1 h0)]
      · rw [aux_lem_1315 H s, if_neg fun h' => hr _ rfl ⟨hx.1, h'.trans_lt t⟩, H.norm]; simp
  have aux_sym_3185 : ∀ x y, x ≠ 0 → y ≠ 0 → aux_sym_4191 H a x → aux_sym_4191 H a y → aux_sym_4191 H a (x * y) := by
    rintro f g aux_sym_1305 aux_sym_6713 ⟨R, S, r1, s1, h1⟩ ⟨R', S', r2, s2, h2⟩
    refine ⟨R ∪ R', Set.image2 (fun q q' => (q.1 * q'.1, q.2 + q'.2)) S S', r1.union r2, s1.image2 _ s2,
      fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, aux_sym_6438⟩ := h1 x y fun r h => hr r (Or.inl h)
    obtain ⟨q', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := h2 x y fun r h => hr r (Or.inr h)
    refine ⟨_, Set.mem_image2_of_mem a1 aux_sym_8407, mul_ne_zero a2 aux_sym_6691, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ aux_sym_1305) (ne_zero_of_valuation_lem_20 _ aux_sym_6713)).2, a3 e hi, aux_sym_5404 e hi]
    · rw [map_mul, (aux_eq_lem_15264 (ne_zero_of_valuation_lem_20 _ aux_sym_1305) (ne_zero_of_valuation_lem_20 _ aux_sym_6713)).1, aux_sym_6438 τ s t t', aux_sym_9087 τ s t t', norm_mul,
        Real.log_mul (norm_ne_zero_iff.2 a2) (norm_ne_zero_iff.2 aux_sym_6691)]
      push_cast; ring
  have aux_sym_8362 : ∀ x, x ≠ 0 → aux_sym_4191 H a x → aux_sym_4191 H a x⁻¹ := by
    rintro f aux_sym_1305 ⟨R, S, r1, s1, h1⟩
    refine ⟨R, (fun q => (q.1⁻¹, -q.2)) '' S, r1, s1.image _, fun x y hr => ?_⟩
    obtain ⟨q, a1, a2, a3, aux_sym_6438⟩ := h1 x y hr
    refine ⟨_, Set.mem_image_of_mem _ a1, inv_ne_zero a2, fun e hi => ?_, fun τ s t t' => ?_⟩
    · rw [(aux_eq_lem_10101 _ aux_sym_1305).2, a3 e hi]
    · rw [(aux_eq_lem_10101 _ aux_sym_1305).1, aux_sym_6438 τ s t t', norm_inv, Real.log_inv]
      push_cast; ring
  have ms : ∀ s : Multiset K, (s.map fun α => z - ι α).prod ≠ 0 ∧ aux_sym_4191 H a (s.map fun α => z - ι α).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using m1 1 one_ne_zero
    | cons α s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨mul_ne_zero (aux_sym_2100 H h α) ih.1, aux_sym_3185 _ _ (aux_sym_2100 H h α) ih.1 (aux_sym_1112 α) ih.2⟩
  have mp : ∀ P : Polynomial K, Polynomial.aeval z P ≠ 0 → aux_sym_4191 H a (Polynomial.aeval z P) := fun P hP => by
    have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 fun e => hP (by simp [e])
    rw [poly_alg_hom_lem_16]
    exact aux_sym_3185 _ _ (by simpa using hl) (ms _).1 (m1 _ hl) (ms _).2
  obtain ⟨P, Q, h1, h2⟩ := H.split g hg
  have hx : g * Polynomial.aeval z Q / Polynomial.aeval z P ≠ 0 := fun e => by
    have := h1 a ρ h
    simp [e] at this
  have hP : Polynomial.aeval z P ≠ 0 := fun e => hx (by simp [e])
  have hQ : Polynomial.aeval z Q ≠ 0 := fun e => hx (by simp [e])
  have aux_sym_9946 : aux_sym_4191 H a (g * Polynomial.aeval z Q / Polynomial.aeval z P) := by
    refine ⟨∅, {(1, 0)}, Set.finite_empty, Set.finite_singleton _, fun x y _ =>
      ⟨_, rfl, one_ne_zero, fun _ hi => ?_, fun τ s _ _ => by rw [eq_of_valuation_lem_299 _ (h1 a τ s), aux_eq_zero_lem_432.1]; simp⟩⟩
    obtain ⟨t, ht, hu⟩ := h2 a hi
    have t0 : 1 + t ≠ 0 := fun e => by
      rw [eq_neg_of_add_eq_zero_right e] at ht; simp at ht
    have e1 := alg_hom_eq_of_valuation_lem_32 (H.place a hi).1 t0
    rw [sub_sub, ← map_one ι, ← map_add, ← e1] at hu
    rw [Valuation.map_eq_of_sub_lt _ hu, e1, aux_eq_zero_lem_432.2]
  have := aux_sym_3185 _ _ (mul_ne_zero hx hP) (inv_ne_zero hQ) (aux_sym_3185 _ _ hx hP aux_sym_9946 (mp P hP)) (aux_sym_8362 _ hQ (mp Q hQ))
  rwa [div_mul_cancel₀ _ hP, mul_inv_cancel_right₀ hQ] at this

theorem norm_ne_zero_lem_15 (A : AuxStruct20 l D) (j : A.I) (a : K) (T : Set F) (hT : T.Finite) : ∃ R : Set K, R.Finite ∧
    ∀ σ w', AuxNs188 (A.c j) a σ false → AuxNs421 A j a σ false w' → (∀ ρ w, AuxNs188 (A.c j) a ρ true → AuxNs421 A j a ρ true w →
      ‖ρ‖ < ‖σ‖ → (∀ r ∈ R, ¬ (‖ρ‖ < ‖r‖ ∧ ‖r‖ < ‖σ‖)) → aux_sym_5838 T w w') ∧
    (AuxStruct101 (A.c j) a → (∀ r ∈ R, r ≠ 0 → ‖σ‖ ≤ ‖r‖) → A.valuationDef_6 T (j, a) w') := by
  by_cases ha : AuxStruct101 (A.c j) a ∨ a = 0
  swap
  · exact ⟨∅, Set.finite_empty, fun σ w' d => absurd d.1 ha⟩
  obtain ⟨aux_sym_9724, aux_sym_1323, aux_sym_1492⟩ := norm_lt_of_prime_lem_18 p (max ‖A.c j‖ (1 / 2)) 1 (lt_max_of_lt_right one_half_pos)
    (max_lt (A.H j).thin one_half_lt_one)
  rw [max_lt_iff] at aux_sym_1323
  choose! R S hR hS hP using aux_sym_9569 (A.H j) (a := a)
    ⟨ha, norm_pos_iff.1 (one_half_pos.trans aux_sym_1323.2), aux_sym_1492, lt_max_of_lt_right aux_sym_1323.1⟩
  choose aux_sym_638 aux_sym_1417 using aux_sym_196 (p := p)
  refine ⟨⋃ g ∈ T \ {0}, R g ∪ aux_sym_638 '' S g, (hT.diff).biUnion fun g hg => (hR g hg.2).union ((hS g hg.2).image _),
    fun σ w' d s => ?_⟩
  have s0 : 0 < ‖σ‖ := norm_pos_iff.2 d.2.1
  have s1 : ‖σ‖ ≤ 1 := by have := d.2.2; rw [if_neg Bool.false_ne_true] at this; exact this.1
  refine ⟨fun ρ w d' s' hlt hr => ?_, fun hi hr => ⟨hi, fun g hg => ?_⟩⟩
  · have aux_sym_6612 : 0 < ‖ρ‖ := norm_pos_iff.2 d'.2.1
    have aux_sym_5243 := Real.log_lt_log aux_sym_6612 hlt
    refine ⟨Real.log ‖σ‖ - Real.log ‖ρ‖, sub_pos.2 aux_sym_5243, fun g hg => ?_⟩
    by_cases aux_sym_6713 : g = 0
    · simp [aux_sym_6713, aux_eq_zero_lem_718.1, aux_eq_zero_lem_718.2]
    obtain ⟨q, a1, a2, -, aux_sym_6438⟩ := hP g aux_sym_6713 ‖ρ‖ ‖σ‖ fun r h => hr r (Set.mem_biUnion (x := g) ⟨hg, aux_sym_6713⟩ (Or.inl h))
    have aux_sym_6589 : ∀ τ : K, ‖ρ‖ < ‖τ‖ → ‖τ‖ < ‖σ‖ → aux_sym_7570 (A.c j) a τ ∧ aux_sym_6360 ((A.H j).v a τ g) =
        Real.log ‖q.1‖ + q.2 * Real.log ‖τ‖ := fun τ t t' =>
      ⟨d'.aux_decl_282 t (t'.trans_le s1), aux_sym_6438 τ (d'.aux_decl_282 t (t'.trans_le s1)) t t'⟩
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := s'.aux_decl_158 d'.2.1 aux_sym_6713 s0 hlt (by rwa [min_eq_right hlt.le, max_eq_left hlt.le])
    obtain ⟨c1, c2⟩ := s.aux_decl_158 d.2.1 aux_sym_6713 aux_sym_6612 hlt (by rwa [min_eq_left hlt.le, max_eq_right hlt.le])
    rw [if_pos rfl] at aux_sym_6691
    rw [if_neg Bool.false_ne_true] at c2
    rw [aux_iff_lem_1333 (ne_zero_of_valuation_lem_20 _ aux_sym_6713) one_ne_zero, aux_iff_lem_1333 (ne_zero_of_valuation_lem_20 _ aux_sym_6713) one_ne_zero, aux_sym_8407, aux_sym_6691, c1, c2, aux_eq_zero_lem_432.1, aux_eq_zero_lem_432.2]
    refine ⟨(neg_neg _).symm, by push_cast; ring, aux_sym_243 _ aux_sym_5243 fun n0 => ⟨_, (aux_sym_1417 q a2 n0).2, ?_⟩⟩
    have := hr _ (Set.mem_biUnion (x := g) ⟨hg, aux_sym_6713⟩ (Or.inr ⟨q, a1, rfl⟩))
    rw [not_and_or, not_lt, not_lt] at this
    exact this.imp (Real.log_le_log (norm_pos_iff.2 (aux_sym_1417 q a2 n0).1)) (Real.log_le_log s0)
  have pl := ((A.H j).place a hi).1
  by_cases aux_sym_6713 : g = 0
  · refine ⟨by simp [aux_sym_6713], by simp [aux_sym_6713], fun t t0 h => ?_⟩
    rw [aux_sym_6713, zero_sub, Valuation.map_neg, alg_hom_eq_of_valuation_lem_32 pl t0] at h
    exact absurd h (lt_irrefl _)
  have ad : ∀ τ : K, 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ → aux_sym_7570 (A.c j) a τ := fun τ t t' => ⟨ha, norm_pos_iff.1 t, t'.trans_le s1,
    hi.2.elim (fun e => lt_max_of_lt_right (by simpa [e] using t)) lt_max_of_lt_left⟩
  have aux_sym_3555 : ∀ (f : F) (x : ℝ) (n : ℤ), f ≠ 0 → (∀ τ, aux_sym_7570 (A.c j) a τ → 0 < ‖τ‖ → ‖τ‖ < ‖σ‖ →
      aux_sym_6360 ((A.H j).v a τ f) = x + n * Real.log ‖τ‖) → aux_sym_6360 (w' f) = x + n * Real.log ‖σ‖ ∧ aux_sym_9748 (w' f) = n :=
    fun f x n aux_sym_1305 hf => s.aux_decl_158 d.2.1 aux_sym_1305 (half_pos s0) (half_lt_self s0) fun τ t t' => by
      rw [max_eq_right (half_lt_self s0).le] at t'
      have t0 := (lt_min (half_pos s0) s0).trans t
      exact ⟨ad τ t0 t', hf τ (ad τ t0 t') t0 t'⟩
  obtain ⟨q, a1, a2, a3, aux_sym_6438⟩ := hP g aux_sym_6713 0 ‖σ‖ fun r h h' => absurd h'.2 (not_lt.2
    (hr r (Set.mem_biUnion (x := g) ⟨hg, aux_sym_6713⟩ (Or.inl h)) (norm_pos_iff.1 h'.1)))
  obtain ⟨c1, c2⟩ := aux_sym_3555 g _ _ aux_sym_6713 aux_sym_6438
  refine ⟨c2.trans (a3 rfl hi).symm, fun h => ?_, fun t t0 h => ?_⟩
  · rw [aux_iff_lem_583 (ne_zero_of_valuation_lem_20 _ aux_sym_6713) (pl.1 g), a3 rfl hi]
    rw [aux_iff_lem_1333 (ne_zero_of_valuation_lem_20 _ aux_sym_6713) one_ne_zero, c1, c2, aux_eq_zero_lem_432.1, aux_eq_zero_lem_432.2] at h
    refine h.elim (fun h => not_lt.1 fun n0 => ?_) (·.2)
    obtain ⟨e0, e⟩ := aux_sym_1417 q a2 n0.ne
    have := Real.log_le_log s0 (hr _ (Set.mem_biUnion (x := g) ⟨hg, aux_sym_6713⟩ (Or.inr ⟨q, a1, rfl⟩)) e0)
    have n1 : (q.2 : ℝ) < 0 := by exact_mod_cast n0
    nlinarith
  by_cases gt : g = ι t
  · rw [gt]
  have t1 : ι t ≠ 0 := (map_ne_zero _).2 t0
  have e1 := alg_hom_eq_of_valuation_lem_32 pl t0
  have n0 : q.2 = 0 := by
    rw [← a3 rfl hi, Valuation.map_eq_of_sub_lt _ (e1 ▸ h), e1, aux_eq_zero_lem_432.2]
  have aux_sym_1305 : g / ι t - 1 ≠ 0 := sub_ne_zero.2 fun e => gt ((div_eq_one_iff_eq t1).1 e)
  obtain ⟨y, aux_sym_3129, aux_sym_2778, y2⟩ := aux_sym_277 ((hR _ aux_sym_1305).union ((hS _ aux_sym_1305).image aux_sym_638)) s0
  obtain ⟨q', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := hP _ aux_sym_1305 0 y fun r h h' => absurd h'.2 (not_lt.2
    (y2 r (Or.inl h) (norm_pos_iff.1 h'.1)))
  have n1 : 0 < q'.2 := by
    have hu : (A.H j).u a (g / ι t - 1) < 1 := by rw [div_sub_one t1, map_div₀, e1, div_one]; exact h
    rw [← aux_sym_5404 rfl hi]
    exact lt_of_le_of_ne ((aux_iff_lem_583 (ne_zero_of_valuation_lem_20 _ aux_sym_1305) (pl.1 _)).1 hu.le) fun e =>
      hu.ne (aux_eq_lem_7567 (ne_zero_of_valuation_lem_20 _ aux_sym_1305) (pl.1 _) e.symm)
  obtain ⟨τ, t2, aux_sym_9222⟩ := norm_lt_of_prime_lem_18 p _ _ (half_pos aux_sym_3129) (half_lt_self aux_sym_3129)
  have aux_sym_8421 := (half_pos aux_sym_3129).trans t2
  have aux_sym_9739 := ad τ aux_sym_8421 (aux_sym_9222.trans_le aux_sym_2778)
  obtain ⟨e0, e⟩ := aux_sym_1417 q' aux_sym_6691 n1.ne'
  have l1 := Real.log_lt_log aux_sym_8421 (aux_sym_9222.trans_le (y2 _ (Or.inr ⟨q', aux_sym_8407, rfl⟩) e0))
  have aux_sym_6544 : (0 : ℝ) < q'.2 := by exact_mod_cast n1
  have v1 : (A.H j).v a τ (g / ι t) = 1 := eq_of_valuation_lem_299 _ (by
    rw [← map_one ((A.H j).v a τ), aux_lem_1355 _ aux_sym_1305 one_ne_zero, map_one, aux_eq_zero_lem_432.1, aux_sym_9087 τ aux_sym_9739 aux_sym_8421 aux_sym_9222]; nlinarith)
  rw [map_div₀, div_eq_one_iff_eq (ne_zero_of_valuation_lem_20 _ t1)] at v1
  have x1 := aux_sym_6438 τ aux_sym_9739 aux_sym_8421 (aux_sym_9222.trans_le aux_sym_2778)
  rw [v1, (A.H j).norm, n0] at x1
  obtain ⟨d1, d2⟩ := aux_sym_3555 (ι t) (Real.log ‖t‖) 0 t1 fun τ _ _ _ => by simp [(A.H j).norm]
  rw [aux_eq_lem_8966 _ (ne_zero_of_valuation_lem_20 w' aux_sym_6713), aux_eq_lem_8966 _ (ne_zero_of_valuation_lem_20 w' t1), c1, c2, d1, d2, n0, x1]
  simp
end AuxNs1774

end AuxNs3877

end aux_sym_5167.AuxNs899
