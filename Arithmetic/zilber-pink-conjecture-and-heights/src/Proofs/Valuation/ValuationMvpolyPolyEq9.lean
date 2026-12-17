import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_67.B
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 MvPolynomial aux_sym_6671.aux_sym_7922
open aux_sym_6671.AuxNs6506 (aeval_eq_of_mvpoly_lem_43)
open aux_sym_6671.AuxNs462.T (aux_iff_lem_1376)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_sym_3395 aux_decl_38 aux_sym_360 AuxStruct76 auxDef_8790 aux_sym_5701 aux_sym_5458 aux_sym_326)
variable {T : aux_sym_6157} {D D' : AuxStruct54} {o : AuxNs895 T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.AuxNs171} {m : T.aux_sym_6412} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : aux_sym_360 p} {i : Fin (C.r 3)} {y y' : aux_sym_3583 D'.n ℝ} {F : aux_sym_3583 D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem aux_eq_lem_3670 {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.aux_sym_35 m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    aux_sym_3372 fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.aux_sym_3628 V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.aux_sym_6549 m.op.1 _ (Set.range_subset_iff.2 fx) (aux_sym_4831 _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine of_prime_lem_133 (aux_lem_9917 (of_complex_lem_823 fun I => aux_mem_lem_336 m (fx I)) (of_complex_lem_823 fun c => of_complex_lem_823 fun I => aux_lem_902 m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (aux_eq_lem_15989 (s I) (m.aux_mem_lem_930 z _ (i I))
    ((aux_iff_lem_1376 V (mul_mem (s I) (m.aux_mem_lem_930 z _ (i I)))).2 r)).2⟩).ne this
theorem aux_lem_8508 (sp : auxDef_7853) (m : T.aux_sym_6412) : aux_sym_3372 fun p V => AuxNs64.AuxStruct77 m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; of_prime_lem_133 (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem mvpoly_aeval_eq_lem_51 {f} (k : f ∈ m.A V ⊤) (dg : T.aux_sym_235 j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.aux_sym_4136 (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.aux_sym_176 c) := fun x c r => by
    simp [aeval_monomial, aux_sym_6412.aux_sym_176, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (coeff_sum_eq_of_complex_lem_6 (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.aux_sym_176 c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.aux_sym_176 c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (aeval_eq_of_mvpoly_complex_lem_4 _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.aux_sym_9676 (m.aux_sym_176 c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aux_eq_lem_15515 (m.aux_lem_1806 c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem aeval_of_mvpoly_lem_29 {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : aux_sym_5701 v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← aeval_eq_of_mvpoly_lem_43 k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace aux_sym_1951
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : aux_sym_1951 o α C m v w b) (aux_sym_2620 : complexSumDef_27)
include c
theorem aux_lem_32148 (ta : auxDef_3080) : m.aux_sym_9612 v.V m.Γ := ta T m _ p c.aux_sym_1573 _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.aux_sym_1573.1.not_dvd_one)
theorem aux_eq_lem_13017 (q : aux_sym_5458 v C N j y y') : ∃ x x', aux_sym_283 o α x = y ∧ aux_sym_283 o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.aux_eq_lem_15070 s; let ⟨x', e', _⟩ := c.aux_eq_lem_15070 t; ⟨x, x', e, e'⟩
include aux_sym_2620
theorem aux_sym_10587 (p0 : 0 < N) (t0 : 3 ∣ N) (aux_sym_2926 : aux_sym_5701 v C N i F) {S} (l : subgroupDef_34 o α S A) (s : ∀ γ ∈ S, γ ∈ D'.aux_sym_5807 N) (e : AuxNs34 m v.V p A)
    (k : m.aux_sym_3628 v.V x) (q : AuxStruct76 v C i (aux_sym_283 o α x) ∧ v.V.valuation (F (aux_sym_283 o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.aux_sym_235 j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.aux_sym_3628 v.V x' → m.AuxNs243 aux_sym_4014 x' → v.V.valuation (T.ev x' f) = 1 →
        AuxStruct76 v C i (aux_sym_283 o α x') ∧ v.V.valuation (F (aux_sym_283 o α x')) = 1 :=
  let ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := aux_eq_lem_3218 aux_sym_2620 e (c.aux_sym_262 p0 t0 aux_sym_2926 l fun γ r _ => aux_lem_32661 p0 t0 aux_sym_2926 (s γ r)) k (c.aux_eq_lem_2487 k q.1) q.2
  ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, fun x' r t u => (aux_sym_6145 x' r t u).imp_left (c.aux_lem_24713 r)⟩
theorem aux_decl_176 (fr : auxDef_595) (ta : auxDef_3080) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : AuxNs5727 o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : subgroupDef_34 o α (aux_sym_326 v D' N j) A) (aux_sym_4369 : m.aux_sym_9612 v.V A) : (∀ y y', aux_sym_5458 v C M 0 y y' → ∃ γ ∈ D'.aux_sym_5807 M, aux_sym_5458 v C N j (aux_sym_47 γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.aux_sym_5807 M, aux_sym_5458 v C N j (aux_sym_47 γ y) y → γ ∈ aux_sym_326 v D' N j) ∧ ∀ y y', aux_sym_5458 v C N j y y' → aux_sym_5458 v C M 0 y y' := by
  have le := aux_le_lem_6668 l₀ t l
  have s0 := c.complex_iff_lem_43 p1 t1 aux_sym_2620 (aux_lem_8070 l₀) le_rfl (c.aux_lem_32148 ta)
  have s1 := c.complex_iff_lem_43 p0 (t1.trans t) aux_sym_2620 l le aux_sym_4369
  have op := (c.aux_sym_60 p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.aux_eq_lem_13017 q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.aux_sym_5843 op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.aux_sym_1573 B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => aux_eq_lem_11813 e x ▸ (s1 _ _).2 ⟨s, s', T.aux_sym_1126 g s x ▸ aux_lem_7756 r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.aux_eq_lem_13017 q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (aux_eq_lem_11813 r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := aux_eq_lem_11235 q.1
    have aux_sym_7635 := aux_mem_lem_2293 q (m.aux_le_lem_1756 le (m.aux_mem_lem_1810 _ n))
    have u' := aux_eq_lem_2708 aux_sym_7635 u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (aux_sym_436 u), aux_sym_4673, aux_sym_4673, aux_eq_lem_15914 (m.aux_sym_961 n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := of_complex_lem_11 q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (aux_sym_436 u')]; exact mul_mem (aux_mem_lem_1007 aux_sym_7635 u) (aux_mem_lem_2431 aux_sym_7635.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.aux_sym_1126] at this
    obtain ⟨γ', aux_sym_4725, aux_sym_5959⟩ := (l g).1 ((fr T m _ p c.aux_sym_1573 A).1 op le aux_sym_4369 g z _ this)
    exact aux_eq_lem_1675 c.hk.choose_spec (aux_sym_5959.symm.trans r) ▸ aux_sym_4725
  · obtain ⟨x, x', rfl, rfl⟩ := c.aux_eq_lem_13017 q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => aux_lem_7756 le)
end aux_sym_1951
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : aux_sym_1951 o α C m v 0 fun I => m.z (e.symm I))
include c
theorem aux_sym_2804 (q : AuxStruct76 v C i y) : ∃ x, aux_sym_283 o α x = y ∧ m.aux_sym_3628 v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.aux_eq_lem_15070 q
  have u := c.aux_eq_lem_2487 k q
  exact ⟨(Units.mk0 _ (aux_sym_436 u))⁻¹ • x, aux_sym_2531 _ _, k.aux_sym_303 (by simp [u]), fun I => by
    rw [aux_sym_4673, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (aux_sym_436 u)]⟩
theorem aux_sym_27 (aux_sym_2620 : complexSumDef_27) (ta : auxDef_3080) (l : AuxNs5727 o α 3 m.Γ) (y y') : aux_sym_5458 v C 3 0 y y' ↔ ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have aux_sym_2926 := aeval_of_mvpoly_lem_29 (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => aux_lem_32661 three_pos dvd_rfl aux_sym_2926 k.1
  obtain ⟨x, s, k, z⟩ := aux_sym_2804 c q
  obtain ⟨x', s', k', z'⟩ := aux_sym_2804 c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.aux_sym_1573
  refine s ▸ s' ▸ c.aux_lem_23106 three_pos dvd_rfl aux_sym_2620 (aux_lem_8070 l) le_rfl (c.aux_lem_32148 ta) ⟨k, k', fun f t => (m.aux_sym_4136 (S := (aux_sym_8737 v.V).comap (aux_sym_9551 x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.aux_decl_130 (m.aux_sym_7997.1 t).1 (m.aux_sym_7997.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ aux_sym_8737 v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact aux_mem_lem_2431 u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem aux_sym_8899 {f} (k : f ∈ m.A v.V ⊤) (dg : T.aux_sym_235 j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.aux_sym_3628 v.V x →
    (AuxNs6498.aux_sym_3254 v C h (aux_sym_283 o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, aux_sym_7635, aux_sym_4725⟩ := mvpoly_aeval_eq_lem_51 k dg
  obtain ⟨Q, aux_sym_7167, aux_sym_4350⟩ := aux_sym_10744 v.V (aux_sym_7635.rename_isHomogeneous (f := e))
  refine ⟨_, Q, aux_sym_7167, fun x r => ?_⟩
  have := fun i (q : AuxStruct76 v C i (aux_sym_283 o α x)) => congrArg v.V.valuation (aux_sym_4350 (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← aux_sym_4725, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.aux_eq_lem_2487 r q, one_pow, one_mul], fun u => (c.aux_exists_lem_305 r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.aux_eq_lem_2487 r q, one_pow, mul_one]⟩⟩
end
theorem aux_sym_2103 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_9575 : aux_sym_6671.F.AuxNs4347) (aux_sym_5344 : auxDef_13838) (aux_sym_2620 : complexSumDef_27) (aux_sym_9439 : auxDef_13342) (sp : auxDef_7853) (sr : auxDef_11956) (aux_sym_8407 : primeComplexDef_21)
    (fr : auxDef_595) (ta : auxDef_3080) : aux_sym_3000.complexDef_243 := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := aux_sym_6640 D
  have e : ∀ x, o.pr x = aux_sym_283 (D' := D) o 1 x := fun x => (aux_lem_7875 _).symm
  obtain ⟨T', o', q⟩ := aux_sym_9439 D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', aux_sym_5988, -⟩ := (aux_sym_8407 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := aux_exists_lem_47 aux_sym_5344 h i₃
  obtain ⟨A₃, l₃⟩ := aux_exists_lem_479 (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := aux_lem_20389 h p0 t0 is aux_sym_5344 3 A₃ three_pos dvd_rfl l₃
  simp only [aux_sym_3000.aux_decl_1001, e, Set.mem_setOf_eq]
  refine ⟨fun y k => aux_eq_lem_13436 h p0 t0 is k.1 (aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C p0 t0 k), of_prime_lem_133 (aux_lem_9917 (aux_lem_9917 (aux_lem_8508 sp m) (aux_lem_8508 sp m₃))
    (aux_lem_9917 (aux_eq_lem_3670 (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.aux_sym_5807 g).1 k).imp fun _ => And.imp_left fun s => aux_sym_2902.aux_sym_10111 t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (aux_lem_10371 (o := o) h x)); ⟨_, ((vr x).aux_sym_82 l).2 n⟩)
      (aux_lem_9917 ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ aux_sym_5988.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨aux_sym_1573, aux_sym_8178⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ aux_sym_8178
  have c : aux_sym_1951 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, aux_lem_20389 h p0 t0 is aux_sym_5344, aux_sym_1573, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := aux_eq_lem_13662 h o' (aux_lem_10371 (o := o) h x)
    rw [complex_iff_lem_69 h p0 t0 is, ← r, ← complex_iff_lem_69 h p0 t0 i', ← c₃.aux_sym_6690]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨aux_sym_1573, fun x => (c.aux_sym_6690 x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l aux_sym_4369 => ?_⟩
  · obtain ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := c.aux_sym_10587 aux_sym_2620 three_pos dvd_rfl (aeval_of_mvpoly_lem_29 hP i) (S := D.aux_sym_5807 M) is.aux_sym_5807 (fun _ s => aux_sym_2902.aux_sym_10111 t0 s)
      ⟨aux_sym_1573, m.op.1, le_rfl, c.aux_lem_32148 ta⟩ r s
    exact ⟨j, f, aux_sym_7635, aux_sym_4725, aux_sym_5959, fun x' r t u => ⟨i, aux_sym_6145 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := aux_exists_lem_47 aux_sym_5344 h is
    exact ⟨aux_sym_27 (z p _ aux_sym_1573) aux_sym_2620 ta is.aux_sym_5807, fun _ _ => aux_sym_8899 (z p _ aux_sym_1573)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : subgroupDef_34 o 1 (aux_sym_326 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := aux_le_lem_6668 is.aux_sym_5807 (Dvd.intro _ rfl) l
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := c.aux_decl_176 aux_sym_2620 fr ta p0 t0 is.aux_sym_5807 p1 (Dvd.intro _ rfl) l aux_sym_4369
  obtain ⟨aux_sym_7167, aux_sym_4350, -⟩ := c₃.aux_decl_176 aux_sym_2620 fr ta three_pos dvd_rfl i₃.aux_sym_5807 p0 t0 (aux_lem_8070 l') (ta _ _ _ _ aux_sym_8178 _ aux_sym_5988 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => aux_sym_4725 y γ (aux_sym_4350 y γ k (aux_sym_5959 _ _ s)).1 s⟩, c.complex_iff_lem_43 p1 (t0.mul_right _) aux_sym_2620 l le aux_sym_4369, fun i F aux_sym_2926 x =>
    c.aux_sym_10587 aux_sym_2620 (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) aux_sym_2926 l (fun _ s => aux_sym_2902.aux_sym_10111 (mul_dvd_mul_right t0 N) s.1)
      ⟨aux_sym_1573, (c.aux_sym_60 p1 l).2.1, le, aux_sym_4369⟩⟩
  obtain ⟨γ, k, s⟩ := aux_sym_7167 _ _ s
  obtain ⟨γ', k', s⟩ := aux_sym_7635 _ _ s
  exact ⟨γ' * γ, mul_mem (aux_sym_2902.aux_sym_10111 t0 k') k, (aux_sym_122.aux_sym_10662 γ' γ y).symm ▸ s⟩

end aux_sym_6671.aux_sym_67.B
