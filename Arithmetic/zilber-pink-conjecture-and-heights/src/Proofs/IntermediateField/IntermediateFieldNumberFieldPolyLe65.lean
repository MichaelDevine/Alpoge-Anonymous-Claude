import Proofs.General.AuxDefs62
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq12
import Proofs.NumberField.NumberFieldMvpolyMatrixLe49
import Proofs.MvPolynomial.MvpolyMatrixFinrankNeZero3

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.R.aux_sym_8053
open Matrix Filter Topology aux_sym_6671 aux_sym_6671.H aux_sym_6671.Z aux_sym_6671.Z.AuxNs34 aux_sym_6671.Z.aux_sym_1601 IntermediateField NumberField
open aux_sym_9078.F (aux_sym_4014 aux_sym_138)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3 ht aux_sym_638 aux_sym_7418 aux_sym_10314 complexDef_221 AuxNs3849 aux_sym_8668)
open Module (finrank)

section
variable {k : AuxStruct297} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem aux_lem_16233 (k : AuxStruct297) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem aux_le_lem_9073 (h : aux_sym_7418 k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (aux_lem_16233 k))
theorem aux_lem_11278 (wt : aux_sym_10314) (h : aux_sym_7418 k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : aux_sym_7418 k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem aux_lem_12440 (wt : aux_sym_10314) (h : aux_sym_7418 k P s) (h' : aux_sym_7418 k Q t) : aux_sym_7418 k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem aux_sym_302 (aux_sym_7769 : intermediateFieldNumberFieldFinrankDef_61) (wt : aux_sym_10314) (f1 : aux_sym_2859.aux_sym_5369) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : AuxStruct297) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → aux_sym_7418 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → AuxNs3849 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : AuxStruct297) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      finrankLogDef_3 k ≤ finrankLogDef_3 K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := aux_sym_7769
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI aux_sym_1319 : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ aux_sym_8668 K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => aux_lem_11278 wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, aux_sym_1319, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (aux_le_lem_9073 hQ)

theorem aux_sym_378 {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (aux_sym_6643 : 0 ≤ w) (aux_sym_1305 : 0 ≤ f) (n0 : 0 ≤ n) (h_step_43083 : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (aux_sym_3389 : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a aux_sym_1305).trans (mul_assoc _ _ _).le)
  have aux_sym_4684 : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq aux_sym_3389 b'
  have aux_sym_7098 := le_mul_of_one_le_right (mul_nonneg e0 aux_sym_6643) (show 1 ≤ R by linarith)
  have aux_sym_9858 := le_mul_of_one_le_right (mul_nonneg aux_sym_1305 n0) (show 1 ≤ R by linarith)
  have aux_sym_4813 := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) aux_sym_1305
  have aux_sym_2697 := mul_le_mul_of_nonneg_right (aux_sym_4684.trans r2) (mul_nonneg e0 aux_sym_1305)
  have aux_sym_6329 : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem aux_sym_4978 (wt : aux_sym_10314) (f1 : aux_sym_2859.aux_sym_5369) (r2 : numberFieldPrimeComplexDef) (ga : AuxNs6879) (fr : complexDef_82) (aux_sym_7769 : intermediateFieldNumberFieldFinrankDef_61) {D : AuxStruct54} (C : D.AuxNs171) {M a : ℕ}
    {𝒜 : Fin a → aux_sym_5046 D.n ℚ} (L : AuxNs5727 M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : AuxStruct297) [NumberField k] (t : ℝ), C.AuxStruct101 k y → aux_sym_7418 k (aux_sym_9380 C y) t →
      ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (C.θ 3 y) (C.θ 3 x) → ∃ (k' : AuxStruct297) (_ : NumberField k'), (∀ c₀ j, aux_sym_36 C M 𝒜 c₀ x j ∈ k') ∧
        finrankLogDef_3 k' + finrank ℚ k' ≤ c * (finrankLogDef_3 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have aux_sym_7414 := aux_sym_162 L
  obtain ⟨N, aux_sym_3759, hN⟩ := fr D C M L.1 aux_sym_7414
  obtain ⟨Δ, hΔ⟩ := aux_lem_184 D L.1
  obtain ⟨c, c0, hc⟩ := aux_sym_302 aux_sym_7769 wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 aux_sym_7414).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 aux_sym_7414).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have aux_sym_5737 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have aux_sym_6360 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := aux_sym_6360 N; have := aux_sym_6360 (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I aux_sym_8494 x m p => ?_⟩
  obtain ⟨k₁, _, l1, aux_sym_7014, d1, aux_sym_8407⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ aux_sym_5737)
    fun O q σ τ qp v aux_sym_8025 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v aux_sym_8025 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.aux_sym_5807 3,
      aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ x (aux_sym_47 γ x) ∧ ∀ c₀ j, σ (aux_sym_36 C M 𝒜 c₀ x j) = aux_sym_36 C M 𝒜 c₀ (aux_sym_47 γ x) j := fun σ s => by
    have aux_sym_10683 := s _ (aux_sym_7014 ())
    have aux_sym_2634 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := aux_lem_12954 C L.1 aux_sym_7414 aux_sym_2634 aux_sym_10683 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (aux_lem_26092 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 aux_sym_7414 aux_sym_10683).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L aux_sym_2634 aux_sym_10683 a1 a2⟩
  obtain ⟨k₂, aux_sym_1319, -, aux_sym_619, d2, aux_sym_6691⟩ := hc k₁ _ (fun j : _ × _ => aux_sym_36 C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => aux_sym_36 C M 𝒜 j.1 (aux_sym_47 δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← aux_eq_lem_13398 C L d3 (aux_sym_3705 d2 m), ← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right])
    (aux_lem_12440 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 aux_sym_8494) ((wt k₁).2.1 N aux_sym_3759)) fun O q σ τ _ _ aux_sym_8025 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := aux_lem_12891 O ((C.base M L.1 aux_sym_7414).1.model.ne x m)
      have aux_sym_3479 := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, aux_sym_9222⟩ => h' (.inl ⟨t, by simpa only [aux_lem_26092 p] using t1, (aux_lem_28682 p t).1 t2,
          by simpa only [aux_lem_26092 p] using aux_sym_9222⟩)) s1 ((of_complex_lem_913 j s).2 s1) fun i => ⟨s2 i, by
            rw [← eq_of_complex_lem_246 j, show τ (aux_sym_138 (C.θ M) s x i) = σ (aux_sym_138 (C.θ M) s x i) from e (s, .inl i)]
            exact aux_sym_8025 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (aux_eq_lem_13398 C L aux_sym_3479 m i.1) i.2)
  exact ⟨k₂, aux_sym_1319, fun c₀ j => aux_sym_619 (c₀, j), aux_sym_378 c0 (Nat.cast_nonneg _) (aux_sym_6360 _) (Nat.cast_nonneg _) (aux_sym_6360 _) (le_of_number_field_lem_77 k) (aux_le_lem_9073 aux_sym_8494) (aux_lem_16233 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 aux_sym_8407 aux_sym_6691⟩

theorem aux_sym_373 {r m R H h u c : ℝ} (aux_sym_6612 : 0 ≤ r) (m0 : 0 ≤ m) (aux_sym_6736 : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) aux_sym_6612
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_6736).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem aux_lem_9430 (lim : aux_sym_2832.AuxNs5132) (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (wt : aux_sym_10314) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (f1 : aux_sym_2859.aux_sym_5369) (r2 : numberFieldPrimeComplexDef) : auxDef_5338 :=
    fun aux_sym_5449 plus aux_sym_5807 ga fr aux_sym_7769 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : aux_sym_3583 D.n ℝ) (k : AuxStruct297) (_ : NumberField k) (ξ : _) (t : ℝ), complexDef_542 C y k ξ ∧ aux_sym_7418 k (aux_sym_9380 C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (finrankLogDef_3 k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k aux_sym_1319 ξ t a b => not_lt.1 fun c => n ⟨y, k, aux_sym_1319, ξ, t, a, b, c⟩⟩
  choose y k aux_sym_1319 η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ aux_sym_4014 (hyperfilter ℕ) (fun m => aux_sym_138 (C.θ 3) c₁ (y m)) aux_lem_22399).1
  obtain ⟨p, hp, p1, rfl⟩ := ne_zero_of_complex_eventually_lem_2 C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, aux_sym_2105, lv, p0, bas, aux_sym_3187⟩ := plus D C p hp c₁ p1
  obtain ⟨x, aux_sym_1247, hx⟩ := aux_sym_1601.lift C lim aux_sym_5807 n hp p1 l aux_sym_2105 lv p0
  obtain ⟨c, c0, hc⟩ := aux_sym_4978 wt f1 r2 ga fr aux_sym_7769 C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : AuxStruct297 // NumberField k'}, (∀ j, aux_sym_36 C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @finrankLogDef_3 k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (finrankLogDef_3 (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', h_step_8102, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', h_step_8102⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m)) ∧
      (@finrankLogDef_3 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m aux_sym_8407 aux_sym_6691
    exact aux_sym_373 (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (le_of_number_field_lem_77 _) (aux_le_lem_9073 (hr m))) (one_le_pow₀ (aux_lem_16233 _))) c0 (hh m)
      ((h0.1 _ (aux_sym_138 (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero aux_sym_6691 aux_sym_6691 (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ aux_sym_6691 _ _).symm).2 aux_sym_8407.2
  have pos : ∀ m, 0 < max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : aux_sym_2832.aux_sym_7288.AuxNs2700 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@le_of_number_field_lem_77 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), aux_sym_36 C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : aux_sym_36 C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have aux_sym_7858 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = aux_sym_138 (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m aux_sym_8407 aux_sym_6691
    exact funext fun i => (congrFun aux_sym_8407 _).symm.trans ((aux_decl_786 C aux_sym_2105 c₀ (x m) i).trans (congrFun aux_sym_6691.2.1 i))
  have key := aux_sym_5449 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (of_eventually_filter_lem_10 aux_sym_1247 hw) bas ⟨c₁, (aux_decl_786 C aux_sym_2105 c₀ p c₁).trans (div_self p1)⟩ aux_sym_3187
    (1 / 2) one_half_pos
  · obtain ⟨m, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (aux_sym_7858.and e2)).exists
    replace aux_sym_8407 : complexDef_631 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (complexDef_631 (aux_sym_138 (C.θ 3) c₁ (y m))) := aux_sym_8407
    rw [aux_sym_6691, max_eq_right aux_sym_5404.1] at aux_sym_8407
    linarith [aux_sym_5404.1]
  refine (aux_sym_7858.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact aux_sym_2116 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem aux_sym_10231 (a : AuxStruct182) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (f1 : aux_sym_2859.aux_sym_5369) (r2 : numberFieldPrimeComplexDef) : auxDef_5338 := aux_lem_9430 a.k.aux_sym_4465 a.h0 a.wt dq f1 r2

end AuxNs1671.R.aux_sym_8053
