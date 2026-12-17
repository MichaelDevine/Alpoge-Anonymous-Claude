import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq8

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_3000.Q
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs64
open aux_sym_6671.aux_sym_3000.P hiding aux_sym_326
open aux_sym_6671.aux_sym_2902.AuxStruct26 (aux_eq_lem_7136 aux_lem_3805)
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 aux_sym_3395 eq_of_ring_hom_lem_405 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419 aux_sym_10111)
open aux_sym_6671.AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 AuxNs104 aux_sym_6058 aux_decl_38 aux_sym_79 aux_sym_326 auxDef_501 auxDef_8790 aux_sym_5458)
variable {D : AuxStruct54} {p d M N j e : ℕ} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {C : D.AuxNs171} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {g g' : T.G}
  {γ γ' : aux_sym_5527 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ} {E : aux_sym_5046 D.n ℂ} {c y y' : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n}
open aux_sym_6671.AuxNs6498 (AuxStruct76 AuxNs4222 AuxNs5212 aux_sym_9369)

theorem aux_lem_1635 (l : AuxNs34 m A) (a : g ∈ m.Γ) (h : m.aux_sym_2711 V A x x') : m.aux_sym_2711 V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [aux_eq_lem_303, inv_inv] using h.2.2 _ ((P.aux_sym_326 l).aux_sym_472 V (inv_mem a) r)⟩
theorem aux_lem_28250 (n : C.AuxNs1714 σ y y' u) (h : γ ∈ D.aux_sym_5807 3) : C.AuxNs1714 σ (aux_sym_47 γ y) y' fun N => u N * γ⁻¹.1 := ((aux_lem_419 D (auxDef_13783 C) σ y y' u n).2.2.1 γ h).2
theorem aux_lem_12438 (h : auxDef_8790 v C y) : aux_sym_5458 v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem aux_sym_10662 (γ γ' : aux_sym_5527 D.n) (y) : aux_sym_47 (γ * γ') y = aux_sym_47 γ (aux_sym_47 γ' y) := by rw [← aux_eq_lem_2869, ← aux_eq_lem_2869, ← aux_eq_lem_2869, ← aux_lem_12298, ← aux_eq_lem_7136]; rfl
def aux_sym_3305 (C : D.AuxNs171) (o : AuxNs895 T D) (m : T.aux_sym_6412) (v : aux_sym_360 p) : Prop := ∀ N j A, N.Coprime p → auxDef_11428 v o (3 * N) j A → m.aux_sym_9612 v.V A →
  AuxNs5212 v C (3 * N) j ∧ ∀ x x', aux_sym_5458 v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.aux_sym_2711 v.V A (t • x) (t' • x')
structure aux_sym_9184 (C : D.AuxNs171) (o : AuxNs895 T D) (m : T.aux_sym_6412) (E : aux_sym_5046 D.n ℂ) (v : aux_sym_360 p) : Prop where
  is : Is o 1 C 3 m
  P : aux_sym_1158 D E
  i : aux_sym_10993 v E
  G : AuxStruct77 m v.V p
  aux_sym_838 : 3 ∈ auxDef_501 D.n p
  mk' : aux_sym_7954 C o m v
  aux_sym_8675 : aux_sym_3305 C o m v
  pt : ∀ x, auxDef_8790 v C (o.pr x) ↔ ∃ t : ℂˣ, m.aux_sym_3628 v.V (t • x)
  aux_sym_6360 : ∀ N j : ℕ, N.Coprime p → ∃ A, auxDef_11428 v o (3 * N) j A ∧ AuxNs34 m A ∧ (j = 0 → N ∈ auxDef_501 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → aux_sym_10430 D D d (o.mat η) → auxDef_11428 v o (3 * N * d ^ 2) j A' → A' ≤ aux_sym_4629 η A
theorem aux_lem_15457 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_8675 : complexDef_243) (aux_sym_6360 : coprimeDef_10) (mk : coprimeDef_20) (is : Is o 1 C 3 m) :
    ∃ E, aux_sym_1633 fun _ v => aux_sym_9184 C o m E v := let ⟨E, P, h⟩ := aux_sym_3763 aux_sym_2 e2 aux_sym_3795 D
  ⟨E, of_prime_lem_76 (aux_lem_22987 (aux_lem_22987 (aux_lem_22987 h (aux_lem_24926 (aux_mem_lem_972 D.n three_pos))) (aux_sym_8675 D C 3 T o m three_pos dvd_rfl is).2)
    (aux_lem_22987 (aux_sym_6360 D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def ringHomComplexDef_40 (C : D.AuxNs171) (o : AuxNs895 T D) (m : T.aux_sym_6412) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.AuxNs1714 σ (o.pr x) (o.pr x) u) ∧ ringHomComplexDef_15 C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → ringHomComplexDef_15 C o m x' σ
theorem aux_sym_773 (aux_sym_3939 : AuxNs3461) (aux_sym_3081 : AuxNs3633) (is : Is o 1 C 3 m) (r : m.AuxNs243 aux_sym_4014 x) (cm : D.aux_sym_3590 (o.pr x)) :
    (aux_sym_1633 fun _ v => ∀ σ, aux_sym_3981 v.V 1 σ → ringHomComplexDef_40 C o m x σ) ∧ aux_sym_298 fun p v => ∀ σ, aux_sym_3981 v.V p σ → ringHomComplexDef_40 C o m x σ := by
  obtain ⟨K, _, h_step_34346, fx⟩ := aux_sym_3421 is r
  obtain ⟨K', _, fx'⟩ := aux_sym_3081 D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → ringHomComplexDef_40 C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x h_step_34346, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.aux_sym_7014 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_step_34346 i)) (h_step_34346 l))
  exact ⟨of_prime_lem_76 (aux_sym_3939.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    of_prime_lem_42 (aux_lem_18178 (aux_lem_19645 (aux_sym_3939.1 _ inferInstance)) (aux_lem_12906 _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem aux_lem_29073 (aux_sym_1707 : complexDef_511) (ev : aux_sym_9184 C o m E v) {s Φ I τ w A' z} (B : aux_sym_10325 m v.V (p ^ e) s g Φ x I τ) (W : aux_sym_7418 m v.V τ w) (F : aux_sym_3981 v.V (p ^ e) σ)
    (f : ringHomComplexDef_15 C o m x σ) (n₀ : ∃ u, C.AuxNs1714 σ (o.pr x) (o.pr x) u) (rc : aux_sym_491 v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : auxDef_11428 v o (3 * N) j A) (L : AuxNs34 m A) (aux_sym_4369 : m.aux_sym_9612 v.V A) (le : A' ≤ A ⊓ aux_sym_4629 g A) (h : γ ∈ D.aux_sym_5807 3) (q : o.pr z = aux_sym_47 γ y)
    (on : aux_sym_7508 m v.V w A' z) (pt : m.aux_sym_3628 v.V (s • g • z)) (aux_sym_5923 : aux_sym_7723 m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.AuxNs1714 σ y y' u) : ∃ β ∈ D.aux_sym_5807 3,
      aux_sym_5458 v C (3 * N) j (aux_sym_79 (aux_sym_3395 β.1 * o.mat g * aux_sym_3395 γ.1) y) y' ∧ aux_sym_9214 v (3 * N) j (aux_sym_3395 β.1 * o.mat g * aux_sym_3395 γ.1) (aux_sym_3395 (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (lt_of_prime_coprime_lem ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have aux_sym_7014 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, aux_sym_2424, n₂, c⟩ := (auxDef_13783 C).tot _ σ _ _ u₀ aux_sym_7014 (Dvd.intro _ rfl) n₀ _ (aux_sym_3720 z)
  obtain ⟨β, b, rfl, c'⟩ := aux_lt_lem_509 n₂ (q ▸ aux_lem_28250 n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (aux_eq_lem_15743 ev.P ev.i l) z x₂ aux_sym_2424 n₂ c
  obtain ⟨t, cg⟩ := aux_sym_1707 T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (of_prime_coprime_lem_3 ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L aux_sym_4369 w A' z _ W le on
    pt aux_sym_5923 mv fr
  obtain ⟨b', r, r'⟩ := aux_eq_lem_1537 ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.aux_sym_8675 N j A k l aux_sym_4369).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.aux_sym_1126] using aux_lem_1635 L r cg⟩
    rwa [aux_eq_lem_619 r' x₂, o.eqv, o.eqv, q, r', ← aux_eq_lem_2869, ← aux_lem_12298, ← aux_lem_12298] at this
  · have := aux_lem_33238 ev.P ev.i γ h (aux_lem_31853 ev.P ev.i (aux_lem_11856 ev.P ev.i β.1 (rc σ u₀ F n₀)) (aux_eq_lem_7136 β.1 _ ▸ aux_lem_16427 ev.P ev.i (aux_lem_4726
      (aux_lem_30736 (c' _ z0) (aux_sym_6724 aux_sym_6933 (aux_lem_30736 (aux_sym_6375 n₂ _ _ aux_sym_7014 (Dvd.intro_left _ rfl)) (aux_lem_30736 (aux_sym_9260 (Dvd.intro_left _ rfl) c)
        (aux_lem_4726 (aux_sym_6375 n₀ _ _ aux_sym_7014 (Dvd.intro_left _ rfl))))))))))
    rwa [← aux_eq_lem_7136, Units.inv_mul_cancel_right] at this
theorem aux_lem_32664 {k : aux_sym_6424} (r : m.AuxNs243 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((aux_sym_9078.aux_sym_3096.aux_sym_10118 (algebraMap k ℂ)).2 fun O h => m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) O
    (m.aux_sym_4136 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((aux_sym_9078.aux_sym_3096.aux_sym_10118 (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.aux_lem_5776 f))
theorem aux_lem_21797 (h : m.aux_sym_3628 V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.aux_sym_3628 V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, of_complex_lem_574 h (by simp [u]), fun l => (m.aux_sym_7014 l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem aux_lem_6382 (inj : auxDef_3965) (aux_sym_5084 : auxDef_5237) (aux_sym_9282 : auxDef_1029) (aux_sym_1707 : complexDef_511) (ev : aux_sym_9184 C o m E v) (r : m.AuxNs243 aux_sym_4014 x) (pt : m.aux_sym_3628 v.V x)
    (fx : ∀ σ, aux_sym_3981 v.V 1 σ → ringHomComplexDef_40 C o m x σ) (rc : aux_sym_491 v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : auxDef_11428 v o (3 * N) j A) (L : AuxNs34 m A)
    (aux_sym_4369 : m.aux_sym_9612 v.V A) : AuxNs4222 v C N j := by
  intro K σ y u aux_sym_638 aux_sym_8025 aux_sym_6690 n
  have F : aux_sym_3981 v.V 1 σ := fun a h al => by rw [pow_one]; exact aux_sym_8025 a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := aux_sym_5084 T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 aux_sym_6690
  obtain ⟨i, un⟩ := aux_eq_lem_12475 h
  obtain ⟨t', h', q⟩ := aux_lem_21797 h un
  obtain ⟨g, a, on⟩ := aux_sym_9282 T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (aux_iff_lem_387 ev.is).1 a
  have rk : m.AuxNs243 K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, aux_sym_7313, -⟩ := ev.is.aux_sym_7313
    obtain ⟨s, aux_sym_7313⟩ := aux_sym_7313 (t • z)
    rw [← m.aux_sym_961 l g a, T.aux_sym_2867, q, aux_sym_7313, aux_sym_7313, mul_div_mul_left _ _ fun z => by simp [aux_sym_7313, z] at un, ← Finset.prod_div_distrib, aux_lem_7875, eq_of_complex_lem_887]
    exact prod_mem fun _ _ => aux_sym_638 _ _
  obtain ⟨β, d, sp, aux_sym_4870⟩ := aux_lem_29073 aux_sym_1707 ev (aux_lem_26791 inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L aux_sym_4369
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [aux_eq_lem_619 b', eq_of_complex_lem_887, eq_of_complex_lem_887]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.aux_le_lem_1756 L.2.1 (m.aux_mem_lem_1810 _ i)⟩
    (fun f h => by simpa using aux_sym_8025 _ (aux_mem_lem_769 on.1.1 h) (aux_lem_32664 rk f)) n
  rw [map_one, mul_one, ← aux_eq_lem_7136, ← Units.val_mul] at sp aux_sym_4870
  have := (iff_of_prime_lem_12 ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (lt_of_prime_coprime_lem ev.G.1 k)) (aux_sym_6375 n)).1 (aux_lem_31853 ev.P ev.i (aux_lem_13730 ev.P ev.i
    (aux_lem_24451 (((ev.aux_sym_8675 N j A k l aux_sym_4369).1 _ _ (aux_lem_12438 aux_sym_6690)).2 _ (mul_mem d b) (aux_eq_lem_2869 (β * γ) _ ▸ sp)))) aux_sym_4870)
  exact ⟨(aux_lem_11859 (aux_sym_6375 n) (Nat.mul_pos three_pos (lt_of_prime_coprime_lem ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (aux_lem_4726 (of_coprime_lem_14 k (aux_lem_7013
    (Dvd.intro_left _ rfl) this.1))), aux_sym_1308 (n := D.n) ▸ (aux_sym_8342 ev.P ev.i).2 (((aux_sym_8342 ev.P ev.i).1 this.2).aux_sym_191.aux_decl_157 (by noncomm_ring))⟩
theorem aux_lem_22582 {S : aux_sym_10109} (al : AuxNs6498.auxDef_8567 S) (D : AuxStruct54) :
    aux_sym_1633 fun _ v => ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v (S.C D) y → auxDef_8790 v (S.C D) (aux_sym_79 α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem aux_lem_21931 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_12696 := by
  intro _ aux_sym_3795 aux_sym_9439 aux_sym_939 aux_sym_1704 _ inj _ aux_sym_5084 aux_sym_9282 aux_sym_1707 aux_sym_8675 aux_sym_3939 aux_sym_3081 aux_sym_1168 aux_sym_6360 mk rec aux_sym_4428 aux_sym_9957 S al D c 𝔱 aux_sym_7269
  obtain ⟨T, o, m, is⟩ := aux_sym_8097 aux_sym_9439 (S.C D)
  obtain ⟨x, rfl, r⟩ := (aux_sym_8675 D _ 3 T o m three_pos dvd_rfl is).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1
  obtain ⟨E, ev⟩ := aux_lem_15457 aux_sym_2 e2 aux_sym_3795 aux_sym_8675 aux_sym_6360 mk is
  have h := aux_lem_22987 (aux_lem_22987 ev (aux_lem_24926 ((aux_sym_1704 T m m).2 x r))) (aux_sym_773 aux_sym_3939 aux_sym_3081 is r (aux_sym_1168 D _ 𝔱 aux_sym_7269).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ aux_sym_7269
  refine ⟨of_prime_lem_76 (aux_lem_22987 h r1) ?_, of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 r2 (aux_sym_9957 S al D _ 𝔱 3 T o m aux_sym_7269 three_pos dvd_rfl is))
    (aux_lem_19645 (aux_lem_22987 h (aux_lem_22987 (aux_sym_4428 D _ 3 T o m three_pos dvd_rfl is) (aux_lem_22582 al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, aux_sym_9982, -⟩ := ev.aux_sym_6360 M 0 (coprime_of_prime_lem hp a)
    exact aux_lem_6382 inj aux_sym_5084 aux_sym_9282 aux_sym_1707 ev r pt fx (rc _ (aux_lem_24486 ev.aux_sym_838 a)) (coprime_of_prime_lem hp a) l L (aux_sym_939 T m v.V p ev.G A L (aux_sym_9982 rfl a))
  rintro p v hp ⟨⟨rc, aux_sym_4369⟩, ⟨⟨ev, pt⟩, fx⟩, aux_sym_4428, aux_sym_2926⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.aux_sym_6360 M j k
  have aux_sym_5053 := ev.aux_sym_8675 M j A k l (aux_sym_4369 M j A k l)
  refine ⟨aux_sym_5053.1, aux_lem_6382 inj aux_sym_5084 aux_sym_9282 aux_sym_1707 ev r pt fx (rc _ j ((coprime_of_prime_lem hp ev.aux_sym_838).mul_left k)).1 k l L (aux_sym_4369 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have aux_sym_5555 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.aux_sym_6360 _ j aux_sym_5555
  obtain ⟨t, t', cg⟩ := ((ev.aux_sym_8675 _ j A' aux_sym_5555 l' (aux_sym_4369 _ j A' aux_sym_5555 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (aux_sym_4428 aux_sym_2926 d k' (.inr fun N => aux_sym_4369 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (aux_sym_5053.2 _ _).2 ⟨t, t', T.aux_sym_1126 η t z ▸ T.aux_sym_1126 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [aux_eq_lem_303, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.aux_sym_7997.2 ⟨fun a q => by
    rw [← aux_eq_lem_12397, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, aux_eq_lem_12397,
      (m.aux_sym_7997.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.aux_sym_7997.1 ((iso.1 _).1 ((aux_eq_lem_28 η f).symm ▸ aux_lem_2089 bot_le h))).2⟩)
theorem aux_lem_31098 {w A'} (le : A' ≤ A) (h : aux_sym_7508 m V w A' x) : aux_sym_7508 m V w A x := ⟨h.1, fun f r => h.2 f (aux_lem_2089 le r)⟩
theorem aux_mem_lem_2096 (aux_sym_9282 : auxDef_1029) (G : AuxStruct77 m V p) {w} (W : m.AuxNs417 V w) (op : A ∈ T.Op) (pt : m.aux_sym_3628 V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, aux_sym_7508 m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.aux_lem_28116 op
  choose B aux_sym_8407 aux_sym_6691 using fun q : m.aux_sym_3717 A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := aux_sym_9282 T m V p G w W _ (m.i_inf_mem_of_subgroup_lem B aux_sym_8407) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact aux_sym_6691 (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using aux_lem_31098 (inf_le_right.trans (iInf_le B _)) on)
theorem aux_lem_33503 (aux_sym_2 : aux_sym_2962.aux_sym_6966) (e2 : aux_sym_2962.complexEventuallyNhdsDef_17) : auxDef_4577 := by
  rintro _ aux_sym_3795 _ _ _ _ aux_sym_9282 aux_sym_1707 aux_sym_8675 aux_sym_3939 aux_sym_3081 aux_sym_1168 aux_sym_6360 mk rec aux_sym_9957 S al D c 𝔱 _ T o m aux_sym_7269 M0 aux_sym_7414 is rfl
  obtain ⟨x₀, rfl, r⟩ := (aux_sym_8675 D _ 3 T o m M0 aux_sym_7414 is).1 c (aux_sym_1168 D c 𝔱 aux_sym_7269).1
  obtain ⟨E, ev⟩ := aux_lem_15457 aux_sym_2 e2 aux_sym_3795 aux_sym_8675 aux_sym_6360 mk is
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_18178 (rec D (S.C D) _ 𝔱 ⟨S⟩ aux_sym_7269).1.2 (aux_sym_9957 S al D _ 𝔱 3 T o m aux_sym_7269 M0 aux_sym_7414 is))
    (aux_lem_18178 (aux_lem_19645 ev) (aux_sym_773 aux_sym_3939 aux_sym_3081 is r (aux_sym_1168 D _ 𝔱 aux_sym_7269).1).2)) ?_
  rintro p v hp ⟨⟨rc, aux_sym_4369⟩, ev, fx⟩ s δ Φ x I τ w y ty aux_sym_3843 aux_sym_7014 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (aux_mem_lem_514 m.op.1 δ)
  obtain ⟨g, a, k⟩ := aux_mem_lem_2096 aux_sym_9282 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.aux_sym_2867 η, (m.aux_sym_7997.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.aux_sym_6360 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (aux_mem_lem_514 L.1 δ))
  have le : A ⊓ aux_sym_4629 δ A ≤ m.Γ ⊓ aux_sym_4629 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, aux_sym_7858⟩ := h _ (mul_mem b.1 a) (aux_lem_31098 le on)
  obtain ⟨γ, d, d'⟩ := (aux_iff_lem_387 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (aux_iff_lem_387 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : aux_sym_3981 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, aux_sym_4870⟩ := aux_lem_29073 (e := 1) aux_sym_1707 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ aux_sym_3843 aux_sym_7014) (aux_sym_3843 ▸ (fx σ F').2.1)
    (by simpa [aux_sym_3843] using (rc _ j ((coprime_of_prime_lem hp ev.aux_sym_838).mul_left c)).2 _ ty) c l L (aux_sym_4369 M j A c l) le_rfl d (aux_eq_lem_619 d' y) on p1
    ⟨ε, aux_lem_2089 le e1, e2, fun i => aux_lem_2089 le (aux_sym_7858 i)⟩ (fun f h => by simpa using F _ (aux_mem_lem_769 on.1.1 h)) n
  rw [show aux_sym_3395 β.1 * o.mat δ * aux_sym_3395 γ.1 = aux_sym_3395 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, aux_eq_lem_7136, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp aux_sym_4870
  exact ⟨_, mul_mem q f, by rwa [← aux_eq_lem_2869, ← aux_lem_12298], (iff_of_prime_lem_12 ev.P ev.i hp (Nat.mul_pos three_pos (lt_of_prime_coprime_lem hp c)) (aux_sym_6375 n)).1 aux_sym_4870⟩

end aux_sym_6671.aux_sym_3000.Q
