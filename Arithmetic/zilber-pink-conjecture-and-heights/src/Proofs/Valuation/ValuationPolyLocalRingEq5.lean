import Proofs.Polynomial.PolyIdealRingHomLt2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.P
open MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs64.P aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}
open scoped Classical
variable {s : ℂˣ} {g : T.G} {Φ : aux_sym_5908 T} {q : ℕ}

theorem aux_sym_9541 {S : Type} [CommRing S] [Algebra aux_sym_4014 S] (a b : T.R →ₐ[aux_sym_4014] S) (h : ∀ i, a (m.z i) = b (m.z i)) : ∀ f ∈ T.aux_sym_35 m.Γ, a f = b f :=
  fun f s => Algebra.adjoin_le (S := AlgHom.equalizer a b) (Set.range_subset_iff.2 h) ((m.full f).1 s)
theorem aux_sym_752 (x : T.X) (b : aux_sym_5800 s g Φ) (l : m.AuxNs34 A) (hy : ∀ γ ∈ m.Γ, (∀ f ∈ T.aux_sym_35 A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) {k : ℕ}
    {a a' : Fin k → T.R} {μ : T.R} (hb : ∀ i, a' i ∈ T.aux_sym_35 A) (e : ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (a' i) = if γ ∈ A then μ else 0)
    {f : T.R} (hf : f ∈ T.aux_sym_35 A) : ∃ t : Fin k → T.R, (∀ i, t i ∈ T.aux_sym_35 (AuxStruct23 m (aux_sym_5578 m Φ))) ∧ Φ μ * f = ∑ i, t i * Φ (a i) := by
  obtain ⟨ι, _, γ, h1, ⟨i₀, h2⟩, h3⟩ := aux_decl_264 (m := m) (H := AuxStruct23 m (aux_sym_5578 m Φ)) (fun _ a => a.1) ((T.up A l.op).2.1 _ (aux_mem_lem_514 l.op g))
  choose γ' r q using fun i => (aux_sym_10676 T m A l.op).1 T.R (T.ρ (g * γ i * g⁻¹) : T.R →+* T.R) (.id _) _ le_rfl
    (aux_sym_9541 (T.ρ (g * γ i * g⁻¹) : T.R →ₐ[aux_sym_4014] T.R) (.id _ _) fun j => Φ.injective ((aux_eq_lem_7260 b _ _).symm.trans ((h1 i).2 _ ⟨j, rfl⟩)))
  replace q : ∀ i, ∀ f ∈ T.aux_sym_35 A, T.ρ (g * γ i * g⁻¹) f = T.ρ (γ' i) f := q
  have key : ∀ i, ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = if γ' i ∈ A then Φ μ * f else 0 := fun i => by
    have : ∑ j, T.ρ (γ i) (f * Φ (a' j)) * Φ (a j) = T.ρ (γ i) f * Φ (∑ j, a j * T.ρ (γ' i) (a' j)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, aux_eq_lem_7260 b, q i _ (hb j), map_mul]; ring
    rw [this, e _ (r i)]
    split_ifs with c
    · rw [hf _ (hy _ (h1 i).1 fun y t => (q i y t).trans (t _ c)), mul_comm]
    · rw [map_zero, mul_zero]
  have n0 : ((Finset.univ.filter fun i => γ' i ∈ A).card : aux_sym_4014) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, aux_sym_8240 x l.op l.le (r i₀) fun y t => (q i₀ y t).symm.trans (t _ h2.2)⟩⟩)
  refine ⟨fun j => ((Finset.univ.filter fun i => γ' i ∈ A).card : aux_sym_4014)⁻¹ • ∑ i, T.ρ (γ i) (f * Φ (a' j)), fun j => (aux_sym_4831 _).smul_mem
    (h3 _ ((aux_sym_4831 _).mul_mem (aux_mem_lem_466 inf_le_left hf) (aux_mem_lem_466 inf_le_right (aux_sym_10978 b (hb j))))).2.1 _, ?_⟩
  simp only [smul_mul_assoc, Finset.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_filter, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul aux_sym_4014, inv_smul_smul₀ n0]
theorem complex_lem_29 {σ : Type} {c : ℂ} (h : c ∈ V) : aux_sym_4592 V (C c : MvPowerSeries σ ℂ) := iff_of_complex_lem_122.1 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem aux_eq_lem_12273 (B : aux_sym_10325 m V q s g Φ x I τ) (f : T.R) : T.ev x (Φ f) = T.ev x f := by rw [B.pb.1, B.pb.2]
theorem aux_lem_751 (G : AuxStruct77 m V p) (B : aux_sym_10325 m V q s g Φ x I τ) {f : T.R} (h : aux_sym_4592 V (τ f)) : aux_sym_4592 V (τ (Φ f)) := by
  obtain ⟨d, k, n⟩ := aux_ne_zero_lem_220 B.aux_sym_2728.1
  have t := B.aux_sym_2728.1.2.2
  have a : ∀ f, constantCoeff (τ (Φ f)) = T.ev x f := fun f => (t.1 _).trans (aux_eq_lem_12273 B f)
  exact iff_of_complex_lem_122.1 ((aux_sym_60 T m V p G d k x I τ n t _ (τ.comp (Φ : T.R →ₐ[aux_sym_4014] T.R)) a f).symm.subst (motive := (· ∈ subringComplexDef_10 V _))
    (mem_of_complex_lem_46 Subtype.val_injective (fun b => by simp [a]) (fun b => sub_mem (iff_of_complex_lem_122.2 (B.fr _).1) (iff_of_complex_lem_122.2 (complex_lem_29 (B.aux_sym_2728.1.1.1 _))))
      (iff_of_complex_lem_122.2 h)))
theorem aux_sym_5026 (pu : primeCoeffDef_6) (inj : auxDef_3965) : aux_sym_4497 := by
  intro T m V p G s g Φ x I τ A B l hy
  obtain ⟨c, r⟩ := B.aux_sym_2728
  obtain ⟨φ, u, u', h1, h2, h3, h4, -, h5, aux_sym_10106, h7⟩ := aux_decl_441 G c r (aux_eq_lem_12273 B) fun i => (B.fr i).1
  obtain ⟨d, k, un⟩ := c.1.2
  obtain ⟨N, n, dg, a, b, aux_sym_1303, e⟩ := aux_lem_25898 T m A l d k
  obtain ⟨t1, t2, -⟩ := aux_lem_22311 c.2.2
  refine aux_lem_20167 pu G c r l fun f hf => ?_
  choose t u1 aux_sym_8753 using fun o : Option (Fin n) => aux_sym_752 x B.pb.1 (aux_sym_326 l) hy (fun i => (aux_sym_1303 i).2.1) e (f := o.elim f a)
    (by cases o; exacts [(m.aux_sym_7997.1 hf).1, (aux_sym_1303 _).1])
  obtain ⟨μ, v1, v2⟩ := aux_eq_lem_6123 (aux_mem_lem_2175 G c r (aux_lem_751 G B (aux_lem_9251 inj G c (pow_mem (m.aux_mem_lem_1651 V d) N))))
    (by rw [t1, aux_eq_lem_12273 B, map_pow, map_pow, un, one_pow])
  choose j hj using fun i : Option (Fin n) × Fin n => G.2.elim fun _ ⟨_, _, _, aux_sym_1573⟩ => aux_sym_1573.den G.1 (t i.1 i.2)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range j
  have key : ∀ F : MvPowerSeries (Fin T.n) ℂ, p ^ M * F ∈ (map (aux_sym_2693 V)).range → ∀ J, coeff J F ∈ aux_sym_4014 ∧ p ^ M * coeff J F ∈ V := fun F h J => by
    rw [← map_natCast C, ← map_pow] at h
    have aux_sym_3055 := (aux_lem_8092.1 h).1 J
    have aux_sym_2416 := mul_mem (inv_mem (pow_mem (natCast_mem aux_sym_4014 p) M)) ((aux_lem_8092.1 h).2 J)
    rw [coeff_C_mul] at aux_sym_3055 aux_sym_2416
    exact ⟨by rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 G.1.ne_zero))] at aux_sym_2416, aux_sym_3055⟩
  obtain ⟨P, aux_sym_918, aux_sym_3199⟩ := (m.aux_sym_7997.1 hf).2
  refine aux_sym_6114 G.1 (aux_lt_lem_614 G) (fun b => (h1 b).1) (fun b => ⟨(h1 b).2, fun J aux_sym_10016 => ?_⟩) (f := fun o : Option (Fin n) => aux_sym_120 τ (o.elim f a))
    (A := fun o o' => o'.elim 0 fun i => μ * aux_sym_120 τ (t o i) * u' ^ dg i) (fun _ => coeff_mem_lem_15 G c r _) (fun o o' => key _ ?_) (fun o => ?_) none
    ((aux_sym_120 τ).toRingHom.comp (m.A V ⊤).subtype) (fun y => aux_mem_lem_2175 G c r (aux_lem_9251 inj G c y.2))
    ⟨P, aux_sym_918, (Polynomial.hom_eval₂ P _ (aux_sym_120 τ).toRingHom f).symm.trans ((congrArg _ aux_sym_3199).trans (map_zero _))⟩
  · have := aux_lem_2140 (aux_lem_27073 (aux_eq_zero_lem_314 _) (fun b => (aux_lem_8092.1 (aux_mem_lem_1156 _ b)).1) ((B.fr (I b.succ)).2 (I 0))) (aux_lem_8092.1 h2).1
    rw [← aux_eq_lem_9450 (aux_eq_zero_lem_314 _), map_sub, map_mul, map_mul, map_pow, map_pow, sub_mul, mul_right_comm, h7, mul_right_comm, aux_sym_10106, t2,
      ← map_pow C] at this
    replace this := this J
    rw [map_sub, coeff_mul_C, coeff_C_mul, map_add, coeff_C, if_neg (by rintro rfl; simp at aux_sym_10016), zero_add] at this
    have w := V.valuation.map_add_lt this (show V.valuation (T.ev x (m.z (I 0)) * coeff J (aux_sym_120 τ (m.z (I b.succ)) ^ p)) < 1 by
      rw [map_mul, (aux_eq_lem_11511 G c).2, one_mul]; exact coeff_lt_of_prime_lem G.1 (aux_lt_lem_614 G) (aux_lem_8092.1 (aux_mem_lem_2175 G c r (aux_lem_9251 inj G c (m.aux_mem_lem_1810 V _)))).1 aux_sym_10016)
    rwa [sub_add_cancel, map_mul, map_pow, (aux_eq_lem_11511 G c).2, one_pow, mul_one] at w
  · cases o' with
    | none => exact mul_mem (pow_mem (natCast_mem _ p) M) (zero_mem _)
    | some i =>
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le (hM ⟨(o, i), rfl⟩)
      have := aux_mem_lem_2175 G c r (aux_lem_20034 inj G c r (Set.finite_range _) (Set.forall_mem_range.2 fun i => (B.fr i).1)
        ((aux_sym_4831 _).mul_mem (pow_mem (natCast_mem _ p) _) (u1 o i)) (hj (o, i)))
      rw [map_mul, map_pow, map_natCast] at this
      convert mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) D) v1) this) (pow_mem h3 (dg i)) using 1
      simp only [Option.elim]; ring
  · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add]
    rw [← one_mul (aux_sym_120 τ _), ← v2, mul_comm _ μ, mul_assoc, ← map_mul, aux_sym_8753, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h5 _ _ (aux_sym_1303 i).2.2, map_mul, ← mul_one (μ * _), ← one_pow (dg i), ← h4]; ring
theorem aux_decl_721 {S : Type} [CommRing S] [Algebra aux_sym_4014 S] (a : T.R →ₐ[aux_sym_4014] S) (u : S) :
    ∃ σ : T.R →ₐ[aux_sym_4014] S, ∀ j f, T.aux_sym_235 j f → σ f = a f * u ^ j :=
  ⟨(Polynomial.eval₂AlgHom a u fun _ => Commute.all _ _).comp T.aux_sym_9676, fun _ _ d =>
    (congrArg (Polynomial.eval₂ _ u) (aux_eq_lem_15515 d)).trans (Polynomial.eval₂_monomial _ _)⟩
theorem aux_mem_lem_2117 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem ((O.valuation_le_one_iff _).1 h.le) k
theorem aux_eq_lem_214 {L : Type} [Field L] {O : ValuationSubring L} {a b : L} (h : O.valuation (a - b) < 1) (k : O.valuation b = 1) :
    O.valuation a = 1 := (Valuation.map_eq_of_sub_lt _ (h.trans_eq k.symm)).trans k
theorem aux_iff_lem_454 {σ Ψ} (q0 : q ≠ 0) (F : aux_sym_3981 V q σ) (S : aux_sym_8053 m σ Ψ A x) (f : T.R) : Ψ f ∈ m.B V A ↔ f ∈ m.B V A := by
  have i : ∀ Θ : T.R →+* T.R, m.A V ⊤ ≤ (m.A V ⊤).comap Θ → ∀ f, IsIntegral (m.A V ⊤) f → IsIntegral (m.A V ⊤) (Θ f) :=
    fun Θ h f => m.of_ring_hom_lem_82 Θ fun a r => isIntegral_algebraMap (x := (⟨_, h r⟩ : m.A V ⊤))
  rw [m.aux_sym_7997, m.aux_sym_7997, S.2.2.1]
  refine and_congr_right fun _ => ⟨fun h => Ψ.symm_apply_apply f ▸ i Ψ.symm.toRingHom (m.aux_sym_4136 (fun c r => ?_) fun j => ?_) _ h,
    i Ψ.toRingHom (m.aux_sym_4136 (fun c r => ?_) fun j => ?_) f⟩
  · have al := (mem_algebraicClosure_iff.1 c.2).algHom (σ.symm : ℂ →+* ℂ).toRatAlgHom
    obtain ⟨b, e, e'⟩ := alg_hom_eq_of_ring_hom_complex_lem_4 S.1.1 ⟨σ.symm c, mem_algebraicClosure_iff.2 al⟩
    obtain rfl : b = c := Subtype.ext (e.trans (σ.apply_symm_apply _))
    refine (Ψ.symm_apply_eq.2 e'.symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.aux_sym_3826 (by_contra fun n => ?_))
    have l : V.valuation (σ.symm b)⁻¹ < 1 := (aux_sym_236 V).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (F _ ((V.valuation_le_one_iff _).1 l.le) al.inv) (show V.valuation ((σ.symm b)⁻¹ ^ q) < 1 by
      rw [map_pow]; exact pow_lt_one₀ zero_le l q0)
    rw [sub_add_cancel, map_inv₀ σ, σ.apply_symm_apply, aux_sym_236, inv_inv, inv_eq_zero] at this
    exact this.elim (fun z => n (by simp [z])) fun z => z r
  · exact (Ψ.symm_apply_eq.2 (S.2.1 j).symm).symm.subst (motive := (· ∈ m.A V ⊤)) (m.aux_mem_lem_1810 V j)
  · obtain ⟨b, e, e'⟩ := alg_hom_eq_of_ring_hom_complex_lem_4 S.1.1 c
    exact e'.symm.subst (motive := (· ∈ m.A V ⊤)) (m.aux_sym_3826 (e ▸ aux_mem_lem_2117 (F _ r (mem_algebraicClosure_iff.1 c.2)) (pow_mem r q)))
  · exact (S.2.1 j).symm.subst (motive := (· ∈ m.A V ⊤)) (m.aux_mem_lem_1810 V j)
theorem complex_lem_231 {σ : Type} {c : ℂ} (h : V.valuation c < 1) : aux_sym_10453 V (C c : MvPowerSeries σ ℂ) := fun a => by
  rw [coeff_C]; split_ifs; exacts [h, by simp]
theorem aux_lem_27345 (inj : auxDef_3965) : auxDef_8122 := by
  intro T m V p G e s g Φ x I τ σ Ψ A B F S l aux_sym_4369
  have aux_sym_6682 := aux_iff_lem_454 (pow_ne_zero e G.1.ne_zero) F S
  obtain ⟨c, r⟩ := B.aux_sym_2728
  obtain ⟨e1, e2⟩ := aux_sym_7513 inj T m V p G A l.1 l.2.1 aux_sym_4369
  have aux_sym_7635 : ∀ f ∈ m.B V A, aux_sym_4592 V (τ (Φ (Ψ f))) := fun f h => aux_lem_751 G B (e1 x I τ c _ ((aux_sym_6682 f).2 h))
  have aux_sym_7502 := fun i => iff_of_complex_lem_122.2 (aux_lem_9251 inj G c (m.aux_mem_lem_1810 V i))
  have aux_sym_7014 := (aux_eq_lem_11511 G c).2
  have z0 : T.ev x (m.z (I 0)) ^ p ^ e ≠ 0 := pow_ne_zero _ fun z => by simp [z] at aux_sym_7014
  have mv : ∀ f ∈ m.B V A, V.valuation (T.ev x (Ψ f) - T.ev x f ^ p ^ e) < 1 := fun f h => by
    rw [S.2.2.2 f (m.aux_sym_7997.1 h).1]; exact F _ (aux_mem_lem_769 c.1.1 h) (aux_lem_29301 r f)
  obtain ⟨u, u0, u1, aux_sym_8753⟩ : ∃ u ∈ subringComplexDef_10 V _, constantCoeff u = 1 ∧ ∀ i, aux_sym_10453 V (τ (Φ (m.z i)) * u - τ (m.z i) ^ p ^ e) := by
    obtain ⟨h, a1, a2⟩ := aux_eq_lem_6123 (aux_lem_8092.2 ⟨(B.fr (I 0)).1, coeff_mem_lem_16 G c r _⟩) (by rw [c.2.2.1, aux_eq_lem_12273 B, aux_sym_7014])
    have k : V.valuation (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e - 1) < 1 := by
      have := mv _ (m.aux_le_lem_1756 l.2.1 (m.aux_mem_lem_1810 V (I 0)))
      rwa [div_sub_one z0, map_div₀, map_pow, aux_sym_7014, one_pow, div_one, ← congrArg (T.ev x · - _) (S.2.1 _)]
    have k' := complex_lem_29 (σ := Fin (T.n + 1)) (aux_mem_lem_2117 k (one_mem V))
    refine ⟨_, mul_mem (mul_mem (pow_mem (aux_sym_7502 (I 0)) (p ^ e)) (iff_of_complex_lem_122.2 k')) (iff_of_complex_lem_122.2 (aux_lem_8092.1 a1).1), by
      rw [map_mul, map_mul, map_pow, c.2.2.1, constantCoeff_C, mul_div_cancel₀ _ z0, ← aux_eq_lem_12273 B, ← c.2.2.1, ← map_mul, a2, map_one],
      fun i a => ?_⟩
    have := V.valuation.map_add_lt (aux_lem_2140 (aux_lem_2140 ((B.fr i).2 (I 0)) (aux_lem_8092.1 a1).1) k' a)
      (aux_lem_2140 (complex_lem_231 k) (iff_of_complex_lem_122.1 (pow_mem (aux_sym_7502 i) (p ^ e))) a)
    rw [← map_add] at this
    convert this using 3
    simp only [map_sub, map_mul, map_pow, map_one]
    linear_combination τ (m.z i) ^ p ^ e * C (T.ev x (m.z (I 0)) / T.ev x (m.z (I 0)) ^ p ^ e) * a2
  obtain ⟨θ, t1⟩ := aux_decl_721 (τ.comp (Φ : T.R →ₐ[aux_sym_4014] T.R)) u
  replace t1 : ∀ j f, T.aux_sym_235 j f → θ f = τ (Φ f) * u ^ j := t1
  have m1 : ∀ f : m.B V A, θ (Ψ f) ∈ subringComplexDef_10 V _ := fun f => by
    rw [aux_sym_4924 f.1, map_sum, map_sum]
    exact sum_mem fun j _ => t1 j _ (S.1.2.1 j _ (coeff_lem_24 _ j)) ▸ mul_mem (iff_of_complex_lem_122.2 (aux_sym_7635 _ (coeff_mem_lem_5 f.2 j))) (pow_mem u0 j)
  have aux_sym_1112 : ∀ f : m.B V A, τ f ∈ subringComplexDef_10 V _ := fun f => iff_of_complex_lem_122.2 (e1 x I τ c _ f.2)
  have t2 : ∀ f, constantCoeff (θ f) = T.ev x f := fun f => by
    rw [aux_sym_4924 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [t1 j _ (coeff_lem_24 f j), map_mul, map_pow, u1, one_pow, mul_one, c.2.2.1, aux_eq_lem_12273 B]
  haveI := local_ring_of_prime_lem G.1 (aux_lt_lem_614 G)
  haveI := Fact.mk G.1
  haveI := charP_of_injective_ringHom (C_injective (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V)) p
  haveI := NoZeroDivisors.to_isDomain (AuxNs30 T (IsLocalRing.ResidueField V))
  let a₁ := (aux_sym_27 V _).comp (((θ).toRingHom.comp (Ψ.toRingHom.comp (m.B V A).subtype)).codRestrict _ m1)
  let τ' := ((τ).toRingHom.comp (m.B V A).subtype).codRestrict _ aux_sym_1112
  let a₂ := (iterateFrobenius _ p e).comp ((aux_sym_27 V _).comp τ')
  have aux_sym_3724 : ∀ f, a₁ f - a₂ f = aux_sym_27 V _ ((⟨_, m1 f⟩ : subringComplexDef_10 V _) - (⟨_, aux_sym_1112 f⟩ : subringComplexDef_10 V _) ^ p ^ e) := fun f => by rw [map_sub, map_pow]; rfl
  have eqv : ∀ f, a₂ f = a₁ f ↔ aux_sym_10453 V (θ (Ψ f) - τ f ^ p ^ e) := fun f => by rw [eq_comm, ← sub_eq_zero, aux_sym_3724, aux_lem_7964]; rfl
  have := e2 _ (RingHom.ker (constantCoeff (σ := Fin (T.n + 1)) (R := IsLocalRing.ResidueField V))) a₂ a₁ (RingHom.ker_ne_top _) (fun f h => by
      obtain ⟨y, k, q⟩ := m.aux_sym_4136 (S := (a₂.eqLocus a₁).map (m.B V A).subtype) (fun a t => ⟨⟨_, m.aux_le_lem_1756 l.2.1 (m.aux_sym_3826 t)⟩, (eqv _).2 (by
        obtain ⟨b, e, e'⟩ := alg_hom_eq_of_ring_hom_complex_lem_4 S.1.1 a
        change aux_sym_10453 V (θ (Ψ (algebraMap aux_sym_4014 _ a)) - τ (algebraMap aux_sym_4014 _ a) ^ _)
        rw [e', AlgHom.commutes, AlgHom.commutes, aux_lem_8131, aux_lem_8131, ← map_pow, ← map_sub, e]
        exact complex_lem_231 (F _ t (mem_algebraicClosure_iff.1 a.2))), rfl⟩) (fun i => ⟨⟨_, m.aux_le_lem_1756 l.2.1 (m.aux_mem_lem_1810 V i)⟩, (eqv _).2 (by
        change aux_sym_10453 V (θ (Ψ (m.z i)) - _)
        rw [S.2.1, t1 1 _ (m.aux_sym_7014 i), pow_one]; exact aux_sym_8753 i), rfl⟩) h
      exact (Subtype.ext q : y = f) ▸ k)
    (c.1.2.imp fun d k => ⟨k.1, fun f q => by
      obtain ⟨h, a1, a2⟩ := aux_eq_lem_6123 (aux_lem_8092.2 ⟨iff_of_complex_lem_122.1 (aux_sym_1112 f), coeff_mem_lem_16 G c r _⟩) (by rw [c.2.2.1, q, k.2])
      exact ((IsUnit.of_mul_eq_one (a := τ' f) ⟨h, iff_of_complex_lem_122.2 (aux_lem_8092.1 a1).1⟩ (Subtype.ext a2)).map (aux_sym_27 V _)).map (iterateFrobenius _ p e)⟩) fun f => by
      rw [← neg_mem_iff, neg_sub, aux_sym_3724, RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, local_ring_coeff_eq_lem, aux_lem_21176]
      change V.valuation (constantCoeff (θ (Ψ f) - τ f ^ p ^ e)) < 1
      rw [map_sub, map_pow, t2, c.2.2.1]; exact mv _ f.2
  refine ⟨aux_sym_6682, fun j f h d => ⟨aux_sym_7635 f h, fun i => ?_⟩⟩
  have w := (eqv ⟨f, h⟩).1 (RingHom.congr_fun this _)
  rw [t1 j _ (S.1.2.1 j f d)] at w
  have aux_sym_3055 := (aux_lem_7964 (.mk _ (iff_of_complex_lem_122.2 (aux_sym_7635 f h)) * Subtype.mk u u0 ^ j - Subtype.mk _ (aux_sym_1112 ⟨f, h⟩) ^ p ^ e)).2 w
  have aux_sym_2416 := (aux_lem_7964 (.mk _ (iff_of_complex_lem_122.2 (B.fr i).1) * Subtype.mk u u0 - Subtype.mk _ (aux_sym_7502 i) ^ p ^ e)).2 (aux_sym_8753 i)
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (aux_lem_7964 (Subtype.mk _ (aux_sym_7502 i) ^ (p ^ e * j) * Subtype.mk _ (iff_of_complex_lem_122.2 (aux_sym_7635 f h)) -
    Subtype.mk _ (iff_of_complex_lem_122.2 (B.fr i).1) ^ j * Subtype.mk _ (aux_sym_1112 ⟨f, h⟩) ^ p ^ e)).1 ?_
  simp only [map_sub, map_mul, map_pow, sub_eq_zero] at aux_sym_3055 aux_sym_2416 ⊢
  rw [pow_mul, ← aux_sym_2416, ← aux_sym_3055]; ring

end aux_sym_6671.aux_sym_3000.P
