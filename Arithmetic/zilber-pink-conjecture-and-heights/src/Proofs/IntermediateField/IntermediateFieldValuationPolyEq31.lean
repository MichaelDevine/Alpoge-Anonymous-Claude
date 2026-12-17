import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3000
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5458 aux_sym_5701 aux_sym_3254 AuxNs4222 AuxNs5212 aux_sym_9369 AuxNs235 auxDef_9 CoprimeStruct2)

theorem complex_eq_of_prime_lem_5 (V : ValuationSubring ℂ) {p d : ℕ} (hp : p.Prime)
    (hV : V.valuation (p : ℂ) < 1) (hd : ¬ p ∣ d) : V.valuation (d : ℂ) = 1 := by
  have hle : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  have hg := Nat.gcd_eq_gcd_ab p d
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have h1 : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p d : ℂ) + (d : ℂ) * (Nat.gcdB p d : ℂ) := by
    exact_mod_cast hg
  have h_step_27260 : V.valuation (d : ℂ) ≤ 1 := by simpa using hle d
  by_contra aux_sym_8036
  have hlt : V.valuation (d : ℂ) < 1 := lt_of_le_of_ne h_step_27260 aux_sym_8036
  have h2 : V.valuation (1 : ℂ) < 1 := by
    rw [h1]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hV
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at h2

theorem mem_of_complex_lem_79 (V : ValuationSubring ℂ) (x : ℂ) (hx : IsIntegral ℤ x) : x ∈ V := by
  have aux_sym_6589 : V.valuation.Integers V :=
    ⟨Subtype.val_injective, fun y => (V.valuation_le_one_iff _).2 y.2,
      fun r h => ⟨⟨r, (V.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  have h := aux_sym_6589.mem_of_integral (IsIntegral.tower_top (A := V) hx)
  exact (V.valuation_le_one_iff _).1 ((Valuation.mem_integer_iff _ _).1 h)

theorem prime_complex_lt_lem_3 (a : ℂ) (ha : a ∈ aux_sym_4014) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → a ∈ V := by
  have hq : IsAlgebraic ℚ a := mem_algebraicClosure_iff.1 ha
  have hz : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hq
  obtain ⟨y, hy0, hyi⟩ := hz.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hpn V hV => ?_⟩
  have hmem : (y : ℂ) * a ∈ V := by
    have := mem_of_complex_lem_79 V _ hyi
    rwa [zsmul_eq_mul] at this
  have hyv : V.valuation (y : ℂ) = 1 := by
    have h := complex_eq_of_prime_lem_5 V hp hV hpn
    rcases Int.natAbs_eq y with hy | hy
    · rw [hy, Int.cast_natCast]; exact h
    · rw [hy, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  have aux_sym_1515 : V.valuation a = V.valuation ((y : ℂ) * a) := by rw [map_mul, hyv, one_mul]
  exact (V.valuation_le_one_iff a).1 (aux_sym_1515 ▸ (V.valuation_le_one_iff _).2 hmem)

theorem of_complex_lem_184 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : aux_sym_3372 P) (hQ : aux_sym_3372 Q) :
    aux_sym_3372 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hpd V hV =>
    ⟨h p hp (fun hd => hpd (Dvd.dvd.mul_right hd _)) V hV,
      h' p hp (fun hd => hpd (Dvd.dvd.mul_left hd _)) V hV⟩⟩

theorem of_complex_lem_688 {ι : Type} [Fintype ι] {P : ι → ℕ → ValuationSubring ℂ → Prop}
    (h : ∀ i, aux_sym_3372 (P i)) : aux_sym_3372 fun p V => ∀ i, P i p V := by
  choose N hN hP using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hpd V hV i =>
    hP i p hp (fun hd => hpd (hd.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem of_complex_lem_588 {K K' : aux_sym_6424} (hle : K ≤ K') (V : ValuationSubring ℂ) (p : ℕ)
    (h : AuxNs4126 K' V p) : AuxNs4126 K V p := fun a ha aux_sym_6589 => h a (hle ha) aux_sym_6589

theorem aux_lem_26922 {ι : Type} [Fintype ι] {P : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_298 (P i)) :
    aux_sym_298 fun p v => ∀ i, P i p v := by
  choose K hK hP using h
  have hfin : ∀ i, FiniteDimensional ℚ (K i) := hK
  obtain ⟨N, hN, hh⟩ := of_complex_lem_688 (P := fun i p V => ∀ h, AuxNs4126 (K i) V p → P i p ⟨V, h⟩) hP
  exact ⟨⨆ i, K i, IntermediateField.finiteDimensional_iSup_of_finite, N, hN,
    fun p hp hpd V hV hl h_step_42239 i => hh p hp hpd V hV i hl (of_complex_lem_588 (le_iSup K i) V p h_step_42239)⟩

theorem aux_lem_20157 {P Q : ∀ p, aux_sym_360 p → Prop} (hP : aux_sym_298 P) (hQ : aux_sym_298 Q) :
    aux_sym_298 fun p v => P p v ∧ Q p v := by
  have := aux_lem_26922 (ι := Bool) (P := fun b => if b then P else Q) (by
    intro b; cases b <;> simpa)
  obtain ⟨K, hK, h⟩ := this
  obtain ⟨N, hN, hh⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs =>
    ⟨by simpa using hh p hp hpd V hV hl hs true, by simpa using hh p hp hpd V hV hl hs false⟩⟩

theorem aux_lem_11679 {P : ∀ p, aux_sym_360 p → Prop} (h : aux_sym_1633 P) : aux_sym_298 P := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨⊥, inferInstance, N, hN, fun p hp hpd V hV hl _ => h p hp hpd V hV hl⟩

theorem of_complex_lem_786 {Q : ℕ → ValuationSubring ℂ → Prop} (h : aux_sym_3372 Q) : aux_sym_1633 fun p v => Q p v.V := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV _ => h p hp hpd V hV⟩

theorem lt_of_complex_sum_lem {n : ℕ} (V : ValuationSubring ℂ) (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ)
    (hc : ∀ i, c i ∈ V) (a : Fin n → ℂ) (hg : ∀ i, V.valuation (∑ e, a e * g i e) < 1) (b : Fin n)
    (hsum : ∑ i, c i • g i = Pi.single b 1) : V.valuation (a b) < 1 := by
  have aux_sym_8526 : a b = ∑ i, c i * ∑ e, a e * g i e := by
    calc a b = ∑ e, a e * (∑ i, c i • g i) e := by rw [hsum]; simp [Pi.single_apply]
      _ = ∑ i, c i * ∑ e, a e * g i e := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [aux_sym_8526]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hc i))) (hg i)

theorem complex_sum_eq_of_submodule_lem {n : ℕ} (W : Set (Fin n → ℂ)) (halg : ∀ ξ ∈ W, ∀ b, ξ b ∈ aux_sym_4014)
    (aux_sym_2720 : Submodule.span ℂ W = ⊤) (b : Fin n) : ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → Fin n → ℂ),
    (∀ i, c i ∈ aux_sym_4014) ∧ (∀ i, g i ∈ W) ∧ ∑ i, c i • g i = Pi.single b 1 := by
  let ι : aux_sym_4014 →+* ℂ := algebraMap aux_sym_4014 ℂ
  let up : (Fin n → aux_sym_4014) → (Fin n → ℂ) := fun η e => ι (η e)
  let W' : Set (Fin n → aux_sym_4014) := {η | up η ∈ W}
  have hmem : (Pi.single b 1 : Fin n → aux_sym_4014) ∈ Submodule.span aux_sym_4014 W' := by
    by_contra hx
    obtain ⟨f, hf, aux_sym_5060⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let F : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ e, v e * ι (f (Pi.single e 1))
        map_add' := by intro v w; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro r v; simp [Finset.mul_sum, mul_assoc] }
    have hF : ∀ η : Fin n → aux_sym_4014, F (up η) = ι (f η) := by
      intro η
      have hf' : f η = ∑ e, η e * f (Pi.single e 1) := by
        rw [LinearMap.pi_apply_eq_sum_univ f η]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [smul_eq_mul]
        congr 2
        ext j; simp [Pi.single_apply, eq_comm]
      show ∑ e, ι (η e) * ι (f (Pi.single e 1)) = ι (f η)
      rw [hf', map_sum]
      simp [map_mul]
    have hW : ∀ ξ ∈ W, F ξ = 0 := by
      intro ξ hξ
      let η : Fin n → aux_sym_4014 := fun e => ⟨ξ e, halg ξ hξ e⟩
      have hη : up η = ξ := rfl
      have h_step_980 : η ∈ W' := by simpa [W', hη] using hξ
      have : f η = 0 := by
        have : f η ∈ (Submodule.span aux_sym_4014 W').map f := Submodule.mem_map_of_mem (Submodule.subset_span h_step_980)
        rw [aux_sym_5060] at this; simpa using this
      rw [← hη, hF, this, map_zero]
    have aux_sym_5181 : Submodule.span ℂ W ≤ LinearMap.ker F := Submodule.span_le.2 fun ξ hξ => hW ξ hξ
    rw [aux_sym_2720] at aux_sym_5181
    have h0 : F (up (Pi.single b 1)) = 0 := aux_sym_5181 Submodule.mem_top
    rw [hF] at h0
    exact hf (by simpa [ι] using h0)
  obtain ⟨l, c, g, hs⟩ := Submodule.mem_span_set'.1 hmem
  refine ⟨l, fun i => ι (c i), fun i => up (g i), fun i => (c i).2, fun i => (g i).2, ?_⟩
  ext e
  have := congrArg (fun v : Fin n → aux_sym_4014 => ι (v e)) hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up, this]
  by_cases h : e = b <;> simp [Pi.single_apply, h]

theorem eq_of_complex_lem_216 {T : aux_sym_6157} (m : T.aux_sym_6412) (s : ℂˣ) (x : T.X) (c : m.κ →₀ ℕ) :
    T.ev (s • x) (m.aux_sym_176 c) = s.1 ^ c.degree * T.ev x (m.aux_sym_176 c) := by
  have hz : ∀ i, T.ev (s • x) (m.z i) = s.1 * T.ev x (m.z i) := fun i => by
    simpa using m.aux_sym_7014 i s x
  simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow, hz, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem eq_of_complex_lem_1100 {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (x : T.X) (s : ℂˣ)
    (h1 : m.aux_sym_3628 V x) (h2 : m.aux_sym_3628 V (s • x)) : V.valuation s.1 = 1 := by
  have key : ∀ (y : T.X) (t : ℂˣ), m.aux_sym_3628 V y → m.aux_sym_3628 V (t • y) → V.valuation t.1 ≤ 1 := by
    intro y t hy h_step_40749
    obtain ⟨c, hc, h_step_8070⟩ := hy.2
    have hint : T.ev (t • y) (m.aux_sym_176 c) ∈ V := by
      simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow]
      exact prod_mem fun i _ => pow_mem (h_step_40749.1 i) _
    have aux_sym_8921 : 0 < c.degree := by rw [m.aux_sym_9719.2 c hc]; exact m.aux_sym_9719.1
    rw [eq_of_complex_lem_216] at hint
    have h := (V.valuation_le_one_iff _).2 hint
    rw [map_mul, map_pow, h_step_8070, mul_one] at h
    by_contra hlt
    exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hlt) aux_sym_8921.ne'))
  refine le_antisymm (key x s h1 h2) ?_
  have h3 : V.valuation (s⁻¹).1 ≤ 1 := key (s • x) s⁻¹ h2 (by rwa [inv_smul_smul])
  calc (1 : _) = V.valuation (s.1 * (s⁻¹).1) := by simp
    _ = V.valuation s.1 * V.valuation (s⁻¹).1 := map_mul _ _ _
    _ ≤ V.valuation s.1 * 1 := by gcongr
    _ = V.valuation s.1 := mul_one _

theorem of_subgroup_complex_lem_12 {T : aux_sym_6157} (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (f : T.R) (h : AuxNs6466 V Δ x f) : AuxNs6466 V Δ (s • x) f := by
  intro η hη t ht
  have := h η hη (t * s) (by rw [Units.val_mul, map_mul, ht, hs, one_mul])
  rwa [T.aux_sym_1126, smul_smul]

theorem of_subgroup_complex_lem_17 {T : aux_sym_6157} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (Δ : Subgroup T.G) (x : T.X) (s : ℂˣ)
    (hs : V.valuation s.1 = 1) (h : aux_sym_10647 m V Δ x) : aux_sym_10647 m V Δ (s • x) := by
  intro a ha
  apply h a
  have := of_subgroup_complex_lem_12 V Δ (s • x) s⁻¹ (by simp [hs]) a.1 ha
  rwa [inv_smul_smul] at this

theorem aux_lem_15162 {T : aux_sym_6157} {a b : ℕ} {f g : T.R} (hf : T.aux_sym_235 a f) (hg : T.aux_sym_235 b g) :
    T.aux_sym_235 (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem aux_lem_11353 {T : aux_sym_6157} {a : ℕ} {f : T.R} (hf : T.aux_sym_235 a f) (k : ℕ) : T.aux_sym_235 (a * k) (f ^ k) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  show T.ev (s • x) (f ^ k) = s.1 ^ (a * k) * T.ev x (f ^ k)
  rw [map_pow, map_pow, h1, mul_pow, pow_mul]

theorem aux_lem_1370 {T : aux_sym_6157} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) {f g P : T.R} {j N : ℕ}
    (hg : T.aux_sym_235 j g) (hg0 : g ≠ 0) (hP : T.aux_sym_235 N P) (he : f * g = P) : T.aux_sym_235 (N - j) f := by
  obtain ⟨L, u, hu, hfu⟩ := T.aux_sym_8744 f
  have key : ∀ i ∈ Finset.range L, i + j ≠ N → u i = 0 := by
    intro i hi aux_sym_8036
    have hz : u i * g = 0 := by
      apply hG
      intro x
      let Q : Polynomial ℂ := (∑ i' ∈ Finset.range L, Polynomial.monomial (i' + j) (T.ev x (u i' * g))) -
        Polynomial.monomial N (T.ev x P)
      have aux_sym_5102 : ∀ s : ℂˣ, Q.eval s.1 = 0 := by
        intro s
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
        have hs : ∀ i', T.ev (s • x) (u i' * g) = s.1 ^ (i' + j) * T.ev x (u i' * g) := fun i' =>
          aux_lem_15162 (hu i') hg s x
        have hsP : T.ev (s • x) P = s.1 ^ N * T.ev x P := hP s x
        have h := congrArg (T.ev (s • x)) he
        rw [hfu, Finset.sum_mul, map_sum, hsP] at h
        simp only [hs] at h
        rw [sub_eq_zero]
        simpa [mul_comm] using h
      have hQ : Q = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine Set.Infinite.mono (s := ({0}ᶜ : Set ℂ)) ?_ (Set.finite_singleton 0).infinite_compl
        intro z hz
        exact aux_sym_5102 (Units.mk0 z hz)
      have hc := congrArg (fun q => Polynomial.coeff q (i + j)) hQ
      simpa [Q, Polynomial.coeff_monomial, Polynomial.finset_sum_coeff, aux_sym_8036.symm, hi] using hc
    exact (mul_eq_zero.1 hz).resolve_right hg0
  intro s x
  show T.ev (s • x) f = s.1 ^ (N - j) * T.ev x f
  by_cases h_step_29609 : j ≤ N ∧ N - j < L
  · have hf' : f = u (N - j) := by
      rw [hfu, Finset.sum_eq_single (N - j)]
      · intro i hi aux_sym_8036; exact key i hi (by omega)
      · intro h; exact absurd (Finset.mem_range.2 h_step_29609.2) h
    rw [hf']; exact hu (N - j) s x
  · have aux_sym_706 : f = 0 := by
      rw [hfu]
      refine Finset.sum_eq_zero fun i hi => key i hi ?_
      intro h; apply h_step_29609; have := Finset.mem_range.1 hi; constructor <;> omega
    rw [aux_sym_706]; simp

theorem aux_lem_8669 {T : aux_sym_6157} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.aux_sym_6412) (I : aux_sym_6119 m) :
    T.aux_sym_235 (T.k * (T.n + 1) + 1) (m.J I) := by
  have ht : ∀ b : Fin T.n, ∃ t : T.F, T.φ t = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) := fun b =>
    (T.aux_sym_1453 _).2 ⟨1, _, _, m.aux_sym_7014 _, m.aux_sym_7014 _, rfl⟩
  choose t ht using ht
  have hj := m.jac I t ht
  obtain ⟨j, f', g', hf', hg', he⟩ :=
    (T.aux_sym_1453 (T.φ ((T.h : T.F) * (Matrix.of fun a b => T.d a (t b)).det ^ T.k))).1 ⟨_, rfl⟩
  have aux_sym_6589 : T.aux_sym_10069 t = T.ι T.ν * (T.ι f' / T.ι g') := by rw [aux_sym_6157.aux_sym_10069, he]
  by_cases hg0 : g' = 0
  · have h0 : T.ι (m.J I) = 0 := by rw [hj, aux_sym_6589, hg0, map_zero, div_zero, mul_zero, mul_zero]
    have aux_sym_5952 : m.J I = 0 := IsFractionRing.injective T.R T.Ω (by rw [h0, map_zero])
    rw [aux_sym_5952]; intro s x; show T.ev (s • x) 0 = _; simp
  · have aux_sym_8036 : T.ι g' ≠ 0 := fun h => hg0 (IsFractionRing.injective T.R T.Ω (by rw [h, map_zero]))
    have hP : m.J I * g' = m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f' := by
      apply IsFractionRing.injective T.R T.Ω
      rw [map_mul, hj, aux_sym_6589]
      simp only [map_mul, map_pow]
      have hc : T.ι f' / T.ι g' * T.ι g' = T.ι f' := div_mul_cancel₀ _ aux_sym_8036
      linear_combination (T.ι (m.z (I 0)) ^ (T.k * (T.n + 1)) * T.ι T.ν) * hc
    have aux_sym_8921 : T.aux_sym_235 (1 * (T.k * (T.n + 1)) + 1 + j) (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν * f') :=
      aux_lem_15162 (aux_lem_15162 (aux_lem_11353 (m.aux_sym_7014 _) _) T.aux_sym_5277.2) hf'
    have := aux_lem_1370 hG hg' hg0 aux_sym_8921 hP
    have aux_sym_5187 : 1 * (T.k * (T.n + 1)) + 1 + j - j = T.k * (T.n + 1) + 1 := by omega
    rwa [aux_sym_5187] at this

theorem aux_lem_25626 {T : aux_sym_6157} (hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0) (m : T.aux_sym_6412)
    (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) : T.aux_sym_235 (c.degree + (1 + (T.k * (T.n + 1) + 1))) (aux_sym_260 m c I) :=
  aux_lem_15162 (fun s x => eq_of_complex_lem_216 m s x c) (aux_lem_15162 (m.aux_sym_7014 _) (aux_lem_8669 hG m I))

theorem ne_zero_of_complex_lem_59 {T : aux_sym_6157} {d : ℕ} {h : T.R} (hd : T.aux_sym_235 d h) (s : ℂˣ) (y : T.X)
    (aux_sym_8036 : T.ev (s • y) h ≠ 0) : T.ev y h ≠ 0 := fun h0 => aux_sym_8036 (by
  have e : T.ev (s • y) h = s.1 ^ d * T.ev y h := hd s y
  rw [e, h0, mul_zero])

theorem of_complex_lem_829 {P Q : ℕ → ValuationSubring ℂ → Prop} (h : aux_sym_3372 P) (hPQ : ∀ p V, P p V → Q p V) :
    aux_sym_3372 Q := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, fun p hp hpd V hV => hPQ p V (h p hp hpd V hV)⟩

theorem aux_lem_11252 {P Q : ∀ p, aux_sym_360 p → Prop} (h : aux_sym_298 P) (hPQ : ∀ p v, P p v → Q p v) : aux_sym_298 Q := by
  obtain ⟨K, hK, N, hN, h⟩ := h
  exact ⟨K, hK, N, hN, fun p hp hpd V hV hl hs => hPQ p ⟨V, hl⟩ (h p hp hpd V hV hl hs)⟩

abbrev auxDef_6672 {D : AuxStruct54} (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) := {U : aux_sym_5898 D.n // finrankDef_2 c 𝔱 U}

theorem aux_lem_6176 : auxDef_9414 := by
  intro h_step_26386 h_step_25191 h_step_27395 h_step_29612 h_step_51194 h_step_1052 h_step_18731 h_step_48327 h_step_28579 h_step_29960 h_step_53583
  intro S hS D c 𝔱 M T o m aux_sym_9862 hM h3 hIs
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_step_25191 T).1
  obtain ⟨h_step_35176, h_step_21607, -⟩ := h_step_18731 D c 𝔱 aux_sym_9862
  have hB := h_step_1052 D (S.C D) M T o m hM h3 hIs
  obtain ⟨x₀, h_step_38206, h_step_50668⟩ := hB.1 c h_step_35176
  have h_step_31711 : c ∈ D.X := h_step_35176.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c :=
    (o.im.2 _ _).1 ((o.sc c h_step_31711).1.trans h_step_38206.symm)
  haveI : Finite (auxDef_6672 c 𝔱) := h_step_21607.to_subtype
  haveI : Fintype (auxDef_6672 c 𝔱) := Fintype.ofFinite _
  obtain ⟨K, hK, N, hN, hL'⟩ := h_step_53583 S hS D c 𝔱 M T o m aux_sym_9862 hM h3 hIs
  refine ⟨K, hK, N, hN, fun r hr hrN aux_sym_8656 hVr hl h_step_42239 => ?_⟩
  have hLr := hL' r hr hrN aux_sym_8656 hVr hl h_step_42239
  choose W h_step_47003 h_step_29748 h_step_2235 h_step_36611 using
    fun (q : auxDef_6672 c 𝔱 × aux_sym_6119 m) => hLr q.1.1 q.1.2 x₀ h_step_38206 h_step_50668 q.2
  have hAI : ∀ q : aux_sym_6119 m × Fin (T.n + 1), aux_sym_3372 fun _ V =>
      Submodule.span ℂ (⋃ u : auxDef_6672 c 𝔱, W (u, q.1)) = ⊤ →
      ∃ (l : ℕ) (a : Fin l → ℂ) (g : Fin l → Fin (T.n + 1) → ℂ), (∀ i, a i ∈ V) ∧
        (∀ i, g i ∈ ⋃ u : auxDef_6672 c 𝔱, W (u, q.1)) ∧ ∑ i, a i • g i = Pi.single q.2 1 := by
    intro q
    by_cases aux_sym_2720 : Submodule.span ℂ (⋃ u : auxDef_6672 c 𝔱, W (u, q.1)) = ⊤
    · obtain ⟨l, a, g, ha, hg, hs⟩ := complex_sum_eq_of_submodule_lem _ (fun ξ hξ => by
          obtain ⟨u, hu⟩ := Set.mem_iUnion.1 hξ
          exact h_step_29748 _ ξ hu) aux_sym_2720 q.2
      have := of_complex_lem_688 (P := fun i _ V => a i ∈ V) fun i => prime_complex_lt_lem_3 (a i) (ha i)
      exact of_complex_lem_829 this fun p V hV _ => ⟨l, a, g, hV, hg, hs⟩
    · exact ⟨1, one_pos, fun p _ _ V _ h => absurd h aux_sym_2720⟩
  have A1 := aux_lem_26922 h_step_36611
  have A2 := aux_lem_11679 hB.2
  have aux_sym_8971 := aux_lem_11679 (h_step_29960 D (S.C D) M T o m hM h3 hIs)
  obtain ⟨N₄, h_step_31784, aux_sym_9466⟩ := hS D D
  have aux_sym_705 : aux_sym_298 fun p v => ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v (S.C D) y → auxDef_8790 v (S.C D) (aux_sym_79 α y) :=
    aux_lem_11679 ⟨N₄, h_step_31784, fun p hp hpd V hV h => (aux_sym_9466 p hp hpd ⟨V, h⟩).2.1⟩
  have aux_sym_8648 := aux_lem_11679 (of_complex_lem_786 ((h_step_26386 T m m).2 x₀ h_step_50668))
  have aux_sym_5345 := aux_lem_11679 (of_complex_lem_786 (of_complex_lem_688 hAI))
  have h_step_43623 : 0 < Nat.card (GL (Fin D.n) (ZMod r)) := by
    haveI : NeZero r := ⟨hr.ne_zero⟩
    exact Nat.card_pos
  have aux_sym_10471 : aux_sym_298 fun p (_ : aux_sym_360 p) => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)) :=
    aux_lem_11679 (of_complex_lem_786 (Q := fun p _ => p ≠ r ∧ ¬ p ∣ r * Nat.card (GL (Fin D.n) (ZMod r)))
      ⟨r * Nat.card (GL (Fin D.n) (ZMod r)), Nat.mul_pos hr.pos h_step_43623, fun p hp hpd V hV =>
        ⟨fun h => hpd (by rw [h]; exact dvd_mul_right _ _), hpd⟩⟩)
  unfold AuxNs313
  refine aux_lem_11252 (aux_lem_20157 A1 (aux_lem_20157 A2 (aux_lem_20157 aux_sym_8971 (aux_lem_20157 aux_sym_705
    (aux_lem_20157 aux_sym_8648 (aux_lem_20157 aux_sym_5345 aux_sym_10471)))))) ?_
  rintro p v ⟨h1, h2, h_step_54981, h4, h5, aux_sym_10106, hpr, hcard⟩ Δ x hΔ hxc h_step_22603
  have h_step_43943 := h2.1
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (h_step_38206.trans hxc.symm)
  have aux_sym_10045 : v.V.valuation s.1 = 1 := eq_of_complex_lem_1100 m v.V x₀ s h5 (hs ▸ h_step_22603)
  rw [hs]
  refine of_subgroup_complex_lem_17 m v.V Δ x₀ s aux_sym_10045 ?_
  obtain ⟨I, τ, h_step_50651⟩ := (h_step_29612 T m v.V p h_step_43943 x₀).1 h5
  have h_step_19372 : aux_sym_7328 m v.V Δ := by
    intro η hη
    obtain ⟨⟨j, hj⟩, -⟩ := (hΔ η).1 hη
    have hcop : Nat.Coprime (r ^ j) p :=
      Nat.Coprime.pow_left j ((Nat.coprime_primes hr h_step_43943.1).2 (Ne.symm hpr))
    have aux_sym_3246 : r ^ j ∈ auxDef_501 D.n p := ⟨pow_pos hr.pos j, fun l hl h_step_42921 => by
      have := (Nat.prime_dvd_prime_iff_eq hl hr).1 (hl.dvd_of_dvd_pow h_step_42921)
      subst this; exact hcard⟩
    exact h_step_54981 h4 (r ^ j) hcop (Or.inl aux_sym_3246) η hj η (Subgroup.mem_zpowers η)
  apply h_step_51194 T m v.V p h_step_43943 Δ x₀ I τ h_step_19372 h_step_50651
  intro j f hfB h_step_9062 hfI h_step_6581 b
  obtain ⟨c', hc', h_step_15449⟩ := h_step_50651.2.1
  have h_step_10306 : T.ev x₀ (aux_sym_260 m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_step_15449; exact zero_ne_one h_step_15449
  have aux_sym_8036 : T.ev (o.sec c) (aux_sym_260 m c' I) ≠ 0 :=
    ne_zero_of_complex_lem_59 (aux_lem_25626 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_step_10306)
  have aux_sym_2720 := h_step_28579 D (S.C D) M T o m hM h3 hIs c 𝔱 aux_sym_9862 c' hc' I aux_sym_8036
  have h_step_33386 : Submodule.span ℂ (⋃ u : auxDef_6672 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← aux_sym_2720, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : auxDef_6672 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (h_step_2235 (⟨U, hU⟩, I) hξ)
  obtain ⟨l, a, g, ha, hg, hsum⟩ := aux_sym_10106 (I, b) h_step_33386
  refine lt_of_complex_sum_lem v.V l a g ha (fun e => coeff (.single e 1) (τ f)) ?_ b hsum
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_step_54303, Δ', -, h_step_49070⟩ := (h_step_48327 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_step_17180 : AuxNs6466 v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have aux_sym_600 : η ∈ Δ := (hΔ η).2 ((h_step_49070 η).1 hη).1
    have := h_step_6581 η aux_sym_600 t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨aux_sym_6713, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j h_step_49070 f hfB f hfB h_step_9062 h_step_9062
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_step_17180
  have h_step_2685 : aux_sym_6713 = f := by simpa using hg0
  subst h_step_2685
  exact hW τ h_step_50651 (g i) hu

end aux_sym_6671.aux_sym_3000
