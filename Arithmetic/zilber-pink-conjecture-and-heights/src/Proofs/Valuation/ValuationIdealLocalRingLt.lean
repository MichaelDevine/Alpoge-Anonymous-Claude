import Proofs.Valuation.ValuationPolyLocalRingEq5

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}
variable {w : ValuationSubring T.Ω} {y : T.X}

theorem lt_of_prime_lem_10 {L : Type} [Field L] (O : ValuationSubring L) (hp : p.Prime) (lt : O.valuation p < 1) {a b : L} (ha : a ∈ O) (hb : b ∈ O)
    {e : ℕ} (h : O.valuation (a ^ p ^ e - b ^ p ^ e) < 1) : O.valuation (a - b) < 1 := by
  have k : ∀ a : O, IsLocalRing.residue O a = 0 ↔ O.valuation (a : L) < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  haveI : CharP (IsLocalRing.ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue O), k]; simpa using lt)
  haveI := Fact.mk hp
  have := (k ((⟨a, ha⟩ : O) ^ p ^ e - (⟨b, hb⟩ : O) ^ p ^ e)).2 h
  rw [map_sub, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub] at this
  exact (k ((⟨a, ha⟩ : O) - ⟨b, hb⟩)).1 (pow_eq_zero_iff (pow_ne_zero e hp.ne_zero) |>.1 this)
theorem aux_sym_7558 (W : aux_sym_7418 m V τ w) {f : T.R} (h : aux_sym_4592 V (τ f)) (u : V.valuation (constantCoeff (τ f)) = 1) : w.valuation (T.ι f) = 1 :=
  (aux_iff_lem_1376 w (W.2 f h).1).2 fun l => u.not_lt ((W.2 f h).2.1 l 0)
theorem aux_lt_lem_652 (W : aux_sym_7418 m V τ w) {f : T.R} (h : aux_sym_10453 V (τ f)) : w.valuation (T.ι f) < 1 := (W.2 f (aux_lem_32659 h)).2.2 h
theorem aux_decl_294 {L : Type} [Field L] (O : ValuationSubring L) (a : T.R →+ L) (h : ∀ j, ∀ f ∈ m.B V A, T.aux_sym_235 j f → O.valuation (a f) < 1) :
    ∀ f ∈ m.B V A, O.valuation (a f) < 1 := fun f r => by
  rw [aux_sym_4924 f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun j _ => h j _ (coeff_mem_lem_5 r j) (coeff_lem_24 f j)
theorem aux_sym_5006 (cn : auxDef_13077) (inj : auxDef_3965) : auxDef_1261 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l aux_sym_4369 cp γ hγ
  obtain ⟨aux_sym_6682, cg⟩ := aux_lem_27345 inj T m V p G e s g Φ x I τ σ Ψ A B F S l aux_sym_4369
  obtain ⟨c, -⟩ := B.aux_sym_2728
  obtain ⟨w, W⟩ := aux_sym_5084 inj T m V p G x I τ c
  obtain ⟨hp, K, π, s', aux_sym_3724, aux_sym_1573⟩ := id G
  obtain ⟨A', le, l'⟩ := m.aux_sym_5843 ((T.up A l.1).2.1 _ (aux_mem_lem_514 l.1 g))
  obtain ⟨ι, _, a, a1, ⟨i₀, a2⟩, a3⟩ := aux_decl_264 (m := m) l.2.1 l'.op
  have cm : ∀ d f, (w.comap (T.ext (T.ρ d).toRingEquiv).toRingHom).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (T.ρ d f)) < 1 := fun d f =>
    (comap_iff_of_ring_hom_lem_10 _ _ _).trans (by rw [show (T.ext (T.ρ d).toRingEquiv).toRingHom (T.ι f) = T.ι (T.ρ d f) from aux_eq_lem_9955 _ _])
  obtain ⟨Q, _, hQ⟩ := W.1.aux_sym_5619 A'
  choose R aux_sym_6736 aux_sym_7689 using fun i => (W.1.aux_sym_254 (mul_mem hγ (l.2.1 (a1 i)))).aux_sym_5619 A'
  obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := R) i₀ i₀ (fun i _ _ _ => aux_sym_6736 i) (I := Q)).1 fun b hb => by
    have n := (hQ (∏ i, ⟨_, l'.aux_sym_472 V (l.2.1 (a1 i)) b.2⟩)).1 (Q.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))
      ((congrArg (· ∈ Q) (Subtype.ext ((m.aux_sym_7997.1 b.2).1 _ a2) : ⟨_, l'.aux_sym_472 V (l.2.1 (a1 i₀)) b.2⟩ = b)).mpr hb))
    rw [SubmonoidClass.coe_finset_prod] at n
    have := (cm _ _).1 (cn T m V K π s' p hp aux_sym_3724 aux_sym_1573 cp A l.1 l.2.1 aux_sym_4369 w _ W.1 (W.1.aux_sym_254 hγ) _ (m.aux_sym_7997.2 ⟨(a3 _ (m.aux_sym_7997.1 b.2).1).2.2,
      (m.aux_sym_7997.1 (prod_mem fun i _ => l'.aux_sym_472 V (l.2.1 (a1 i)) b.2)).2⟩) n)
    by_contra z
    refine this.ne ?_
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_eq_one fun i t => (aux_iff_lem_1376 w (W.1.int (m.aux_sym_7997.1 (l'.aux_sym_472 V hγ (l'.aux_sym_472 V (l.2.1 (a1 i)) b.2))).2)).2 fun v =>
      z (Set.mem_biUnion t ((aux_sym_7689 i b).2 ((cm _ _).2 (aux_eq_lem_12397 γ (a i) b.1 ▸ v))))
  have d0 := mul_mem hγ (l.2.1 (a1 i))
  have st : ∀ n : ℕ, ∀ b ∈ m.B V A', w.valuation (T.ι b) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ n) b)) < 1 := fun n b r v => by
    induction n with
    | zero => simpa using v
    | succ n k => rw [pow_succ', aux_eq_lem_12397]; exact (cm _ _).1 ((aux_sym_7689 i _).1 (hi ((hQ ⟨_, l'.aux_sym_472 V (pow_mem d0 n) r⟩).2 k)))
  have d1 := Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (m.op.2 _ (aux_mem_lem_514 m.op.1 g)) d0 (n := (aux_sym_9982 m m g).factorial)
    fun _ => Nat.dvd_factorial
  have d2 : ((γ * a i) ^ (aux_sym_9982 m m g).factorial)⁻¹ * γ ^ (aux_sym_9982 m m g).factorial ∈ A := by
    haveI := l.2.2
    refine (QuotientGroup.eq (s := A.subgroupOf m.Γ) (a := (⟨_, d0⟩ : m.Γ) ^ (aux_sym_9982 m m g).factorial) (b := (⟨γ, hγ⟩ : m.Γ) ^ (aux_sym_9982 m m g).factorial)).1 ?_
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 (show (⟨_, d0⟩ : m.Γ)⁻¹ * ⟨γ, hγ⟩ ∈ A.subgroupOf m.Γ by
      simpa [Subgroup.mem_subgroupOf] using a1 i)]
  have sf : ∀ f ∈ T.aux_sym_35 A', w.valuation (T.ι f) < 1 → w.valuation (T.ι (T.ρ ((γ * a i) ^ (aux_sym_9982 m m g).factorial) f)) < 1 := fun f r v => by
    obtain ⟨t, t1, u, u1, t2, aux_sym_9222⟩ := aux_sym_1573.aux_decl_367 l'.le W.1 r (aux_sym_4831 _).one_mem one_ne_zero (by simpa using (w.valuation_le_one_iff _).1 v.le)
    obtain ⟨M, M0, -, hM⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (m.op.2 _ l'.op) d1.2
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero M0.ne'
    rw [mul_one] at aux_sym_9222
    have := st (aux_sym_9982 m m g).factorial u u1 (by rwa [← aux_sym_9222, map_mul, map_mul, t2, one_mul])
    rwa [← aux_sym_9222, map_mul, map_mul, map_mul, (aux_iff_lem_1376 w (W.1.int (m.aux_sym_7997.1 (l'.aux_sym_472 V d1.2 t1)).2)).2 fun z => t2.not_lt (by
      have := st ((aux_sym_9982 m m g).factorial * M) _ (l'.aux_sym_472 V d1.2 t1) z
      rwa [← aux_eq_lem_12397, pow_mul, ← pow_succ, (m.aux_sym_7997.1 t1).1 _ hM.1] at this), one_mul] at this
  refine ⟨_, ⟨d1.2, d1.1⟩, d2, ?_⟩
  generalize (γ * a i) ^ (aux_sym_9982 m m g).factorial = d at d1 sf
  obtain ⟨γ', r, k⟩ := (aux_sym_10676 T m A l.1).1 T.R ((T.ρ (g * d * g⁻¹) : T.R →+* T.R).comp Ψ.toRingHom) Ψ.toRingHom _ le_rfl fun f t =>
    m.aux_mem_lem_2490 (V := ⊤) (K := ⊤) (m.aux_sym_4136 (S := (m.A ⊤ ⊤).comap Ψ.toRingHom) (fun c _ => let ⟨_, _, e⟩ := alg_hom_eq_of_ring_hom_complex_lem_4 S.1.1 c
      e.symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.aux_sym_3826 trivial)) (fun j => (S.2.1 j).symm.subst (motive := (· ∈ m.A ⊤ ⊤)) (m.aux_mem_lem_1810 ⊤ j))
      (m.aux_lem_30255 t)) _ d1.1
  replace k : ∀ f ∈ T.aux_sym_35 A, T.ρ (g * d * g⁻¹) (Ψ f) = Ψ (T.ρ γ' f) := k
  have aux_sym_4542 : ∀ {d}, d ∈ m.Γ → ∀ f ∈ m.B V A, T.ι (T.ρ d f) ∈ w := fun r f t => W.1.int (m.aux_sym_7997.1 ((aux_sym_326 l).aux_sym_472 V r t)).2
  let φ (d : T.G) (r : d ∈ m.Γ) := (T.ι.comp ((T.ρ d : T.R →+* T.R).comp (m.B V A).subtype)).codRestrict w fun f => aux_sym_4542 r f.1 f.2
  have := (aux_sym_7513 inj T m V p G A l.1 l.2.1 aux_sym_4369).2 w _ (φ d d1.2) (φ γ' r) (IsLocalRing.maximalIdeal.isMaximal w).ne_top
    (fun f t => Subtype.ext (congrArg T.ι ((m.aux_mem_lem_2490 t _ d1.2).trans (m.aux_mem_lem_2490 t _ r).symm)))
    (c.1.2.imp fun n v => ⟨v.1, fun f t => (w.valuation_eq_one_iff _).2 (by
      change w.valuation (T.ι (T.ρ d f.1)) = 1
      rw [t, m.aux_mem_lem_2490 (m.aux_mem_lem_1651 V (K := ⊤) n) _ d1.2]
      exact aux_sym_7558 W (aux_lem_9251 inj G c (m.aux_mem_lem_1651 V n)) (by rw [c.2.2.1, v.2]))⟩) fun f => (w.valuation_lt_one_iff _).2
    (aux_decl_294 w ((T.ι.comp (T.ρ d : T.R →+* T.R)).toAddMonoidHom - (T.ι.comp (T.ρ γ' : T.R →+* T.R)).toAddMonoidHom) (fun j f t h => by
      have f1 := (m.aux_sym_7997.1 t).1
      have aux_sym_8275 := m.aux_sym_961 (I 0)
      have u := w.valuation.map_sub_lt (aux_lt_lem_652 W ((cg j _ ((aux_sym_326 l).aux_sym_472 V r t) (aux_lem_8148 h)).2 (I 0))) (sf _ (aux_mem_lem_466 le ((aux_sym_4831 _).sub_mem
        ((aux_sym_4831 _).mul_mem ((aux_sym_4831 _).pow_mem (aux_mem_lem_466 (inf_le_left.trans l.2.1) aux_sym_8275) _) (aux_mem_lem_466 inf_le_right
          (aux_sym_10978 B.pb.1 ((S.2.2.1 f).2 f1)))) ((aux_sym_4831 _).mul_mem ((aux_sym_4831 _).pow_mem (aux_mem_lem_466 inf_le_right (aux_sym_10978 B.pb.1 (aux_mem_lem_466 l.2.1 aux_sym_8275))) _)
          ((aux_sym_4831 _).pow_mem (aux_mem_lem_466 inf_le_left f1) _)))) (aux_lt_lem_652 W ((cg j f t h).2 (I 0))))
      simp only [map_sub, map_mul, map_pow, (aux_eq_lem_7260 B.pb.1 d _).trans (congrArg Φ (k f f1)), aux_sym_10978 B.pb.1 aux_sym_8275 d d1.1, aux_sym_8275 _ d1.2] at u
      rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, map_pow, aux_sym_7558 W (B.fr _).1 (by rw [c.2.2.1, aux_eq_lem_12273 B, (aux_eq_lem_11511 G c).2]), one_pow,
        one_mul] at u
      exact lt_of_prime_lem_10 w hp (by simpa using (W.1.alg_hom_complex_iff_lem_2 p).2 (by simpa using aux_sym_1573.aux_sym_4978.1)) (aux_sym_4542 d1.2 f t) (aux_sym_4542 r f t) u) f.1 f.2)
  intro f t
  obtain ⟨n, v⟩ := aux_sym_1573.aux_mem_lem_1027 hp t
  have := aux_injective_lem_259 (congrArg Subtype.val (RingHom.congr_fun this ⟨_, v⟩))
  rw [k f t, show T.ρ d f = T.ρ γ' f by simpa [hp.ne_zero] using this]
theorem aux_eq_lem_12475 (h : m.aux_sym_3628 V y) : ∃ i, V.valuation (T.ev y (m.z i)) = 1 := by
  obtain ⟨c, k, u⟩ := h.2
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.aux_sym_9719.1.ne (by simpa using m.aux_sym_9719.2 _ k))
  obtain ⟨a, e⟩ := (dvd_pow_self (aux_sym_5491 m V i) (Finsupp.mem_support_iff.1 r)).trans (Finset.dvd_prod_of_mem (fun i => aux_sym_5491 m V i ^ c i) r)
  have e' : m.aux_sym_176 c = m.z i * a.1 := by simpa [aux_sym_5491, aux_sym_176, Finsupp.prod] using congrArg Subtype.val e
  rw [e', map_mul, map_mul] at u
  exact ⟨i, eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (h.1 i)) ((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 h.1 _ a.2)) u.ge⟩
theorem of_complex_lem_574 (h : m.aux_sym_3628 V y) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.aux_sym_3628 V (t • y) :=
  ⟨fun i => (m.aux_sym_7014 i t y).symm.subst (motive := (· ∈ V)) (mul_mem (pow_mem ((V.valuation_le_one_iff _).1 u.le) 1) (h.1 i)),
    h.2.imp fun c k => ⟨k.1, (congrArg _ (m.aux_lem_1806 c t y)).trans (by rw [map_mul, map_pow, u, one_pow, one_mul, k.2])⟩⟩
theorem aux_sym_1707 (inj : auxDef_3965) : complexDef_511 := by
  rintro T m V p G e s g Φ x I τ σ Ψ A B F S l aux_sym_4369 w A' y y' W le on pt ⟨ε, e1, e2, aux_sym_7858⟩ mv fr
  obtain ⟨aux_sym_6682, cg⟩ := aux_lem_27345 inj T m V p G e s g Φ x I τ σ Ψ A B F S l aux_sym_4369
  have aux_sym_966 := le.trans inf_le_left
  have aux_sym_3952 := fun i => m.aux_le_lem_1756 l.2.1 (m.aux_mem_lem_1810 V i)
  obtain ⟨θ, t1⟩ := aux_decl_721 (Φ : T.R →ₐ[aux_sym_4014] T.R) ε
  replace t1 : ∀ j f, T.aux_sym_235 j f → θ f = Φ f * ε ^ j := t1
  obtain ⟨i, u⟩ := aux_eq_lem_12475 on.1
  have key : ∀ j, ∀ f ∈ m.B V A, T.aux_sym_235 j f → V.valuation (T.ev y (m.z i) ^ (p ^ e * j) * T.ev (s • g • y) (Ψ f) -
      T.ev (s • g • y) (m.z i) ^ j * T.ev y f ^ p ^ e) < 1 := fun j f t h => by
    have b : Φ (Ψ f) * ε ^ j ∈ m.B V A' := m.aux_sym_7997.2 ⟨(aux_sym_4831 _).mul_mem (aux_mem_lem_466 (le.trans inf_le_right) (aux_sym_10978 B.pb.1
      (m.aux_sym_7997.1 ((aux_sym_6682 f).2 t)).1)) ((aux_sym_4831 _).pow_mem (m.aux_sym_7997.1 e1).1 j), t1 j _ (S.1.2.1 j f h) ▸ m.of_ring_hom_lem_82 (θ : T.R →+* T.R)
      (fun a r => (m.aux_sym_7997.1 (m.aux_sym_4136 (S := (m.B V A').comap (θ : T.R →+* T.R)) (fun c v => (θ.commutes c).symm.subst
        (motive := (· ∈ m.B V A')) (m.aux_le_lem_1756 (aux_sym_966.trans l.2.1) (m.aux_sym_3826 v))) (fun k => ((t1 1 _ (m.aux_sym_7014 k)).trans (by ring)).symm.subst
        (motive := (· ∈ m.B V A')) (aux_sym_7858 k)) r)).2) (m.aux_sym_7997.1 ((aux_sym_6682 f).2 t)).2⟩
    have := on.2 (ε ^ j * (m.z i ^ (p ^ e * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p ^ e)) (by
      convert sub_mem (mul_mem (pow_mem (aux_lem_2089 aux_sym_966 (aux_sym_3952 i)) (p ^ e * j)) b) (mul_mem (pow_mem (aux_sym_7858 i) j) (pow_mem (aux_lem_2089 aux_sym_966 t) (p ^ e))) using 1
      ring) (by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((w.valuation_le_one_iff _).2 (W.1.int (m.aux_sym_7997.1 (pow_mem e1 j)).2)))
        (aux_lt_lem_652 W ((cg j f t h).2 i)))
    rwa [map_mul, map_mul, map_pow, map_pow, e2, one_pow, one_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, B.pb.1,
      B.pb.1] at this
  have u' : V.valuation (T.ev (s • g • y) (m.z i)) = 1 := by
    obtain ⟨k, v⟩ := aux_eq_lem_12475 pt
    have := key 1 _ (aux_sym_3952 k) (m.aux_sym_7014 k)
    rw [Valuation.map_sub_swap, S.2.1, pow_one] at this
    exact eq_one_of_one_le_mul_left ((V.valuation_le_one_iff _).2 (pt.1 i)) ((V.valuation_le_one_iff _).2 (pow_mem (on.1.1 k) (p ^ e)))
      (by rw [← map_mul, aux_eq_lem_214 this (by rw [map_mul, map_pow, u, v, one_pow, one_mul])])
  have n0 : T.ev (s • g • y) (m.z i) ≠ 0 := fun z => by simp [z] at u'
  have aux_sym_5955 : V.valuation (T.ev y (m.z i) ^ p ^ e / T.ev (s • g • y) (m.z i)) = 1 := by rw [map_div₀, map_pow, u, u', one_pow, div_one]
  let t := Units.mk0 _ fun z => zero_ne_one ((map_zero V.valuation).symm.trans (z ▸ aux_sym_5955))
  have aux_sym_2431 := of_complex_lem_574 pt (t := t) aux_sym_5955
  have c : ∀ f ∈ m.B V A, V.valuation (T.ev (t • s • g • y) f - T.ev y' f) < 1 := fun f r => by
    obtain ⟨f, rfl⟩ := Ψ.surjective f
    refine aux_decl_294 V (((T.ev (t • s • g • y) : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom -
      ((T.ev y' : T.R →+* ℂ).comp Ψ.toRingHom).toAddMonoidHom) (fun j f r h => ?_) f ((aux_sym_6682 f).1 r)
    change V.valuation (T.ev (t • s • g • y) (Ψ f) - T.ev y' (Ψ f)) < 1
    rw [mv f (m.aux_sym_7997.1 r).1, ← sub_sub_sub_cancel_right _ _ (T.ev y f ^ p ^ e)]
    refine V.valuation.map_sub_lt (lt_of_eq_of_lt ?_ (key j f r h)) (fr f r)
    rw [← one_mul (V.valuation _), ← one_pow j, ← u', ← map_pow, ← map_mul, show T.ev (t • s • g • y) (Ψ f) = _ from S.1.2.1 j f h t _,
      mul_sub, ← mul_assoc, ← mul_pow, show _ * t.1 = _ from mul_div_cancel₀ _ n0, pow_mul]
  have c' := fun f r => (Valuation.map_sub_swap _ _ _).trans_lt (c f r)
  exact ⟨t * s, mul_smul t s (g • y) ▸ ⟨aux_sym_2431, ⟨fun k => aux_mem_lem_2117 (c' _ (aux_sym_3952 k)) (aux_sym_2431.1 k), aux_sym_2431.2.imp fun d k =>
    ⟨k.1, aux_eq_lem_214 (c' _ (m.aux_le_lem_1756 l.2.1 (m.aux_mem_lem_1651 V d))) k.2⟩⟩, c⟩⟩

end aux_sym_6671.aux_sym_3000.P
