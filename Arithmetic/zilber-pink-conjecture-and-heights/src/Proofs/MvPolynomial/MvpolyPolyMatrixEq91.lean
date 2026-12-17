import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.MvPolynomial.MvpolyPolyMatrixNeZero10
import Proofs.General.AuxLemmas1636

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.M.AuxNs2110
open MvPolynomial Matrix K K.P AuxNs924 aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.AuxNs6506
open scoped aux_sym_6671.aux_sym_4702.aux_sym_9577
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {ξ : T.X} {F : ℕ → ℕ}
theorem aeval_lem_16 (x : T.X) (P : MvPolynomial m.κ aux_sym_4014) : aeval (aux_sym_6799 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ _).symm
theorem spec (h : AuxStruct27 ξ) (w) (u : w ∈ Set.range (aux_sym_6799 m)) (P : MvPolynomial m.κ aux_sym_4014) (z : aeval (aux_sym_6799 m ξ) P = 0) : aeval w P = 0 := by
  obtain ⟨x, rfl⟩ := u
  rw [aeval_lem_16, (map_eq_zero_iff _ h).1 ((aeval_lem_16 ξ P).symm.trans z), map_zero]
theorem aux_lem_27147 (m : T.aux_sym_6412) : (aeval (R := aux_sym_4014) m.z).toRingHom.IsIntegral := fun a => by
  obtain ⟨P, p, q, r⟩ := m.aux_decl_124 a
  obtain ⟨Q, rfl, -, k⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts
    (f := (aeval (R := aux_sym_4014) m.z).toRingHom) P).2 fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
  exact ⟨Q, k, (Polynomial.eval_map _ _).symm.trans q⟩
variable (g : AuxStruct114 F)
include g
theorem val (id : auxDef_9569) : auxDef_663 (aux_sym_8270 F) := fun T m R h ξ x f d gen fx n r => by
  let s := aux_sym_6872 g h.1
  have : aux_sym_2733 s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have lc := aux_decl_367 (s := s) (τ := Unit) (c := fun _ => T.ev ξ f / T.ev ξ d) g id (aux_sym_5 s _ _) (aux_sym_5 s _ _) (aux_lem_13039 h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen)
    fun _ => (r ()).imp fun _ q => ⟨aux_sym_2248 q.1 (s.up (i := 0)), q.2⟩
  have n' : T.ev ξ d ≠ 0 := fun z => n (by rw [(map_eq_zero_iff _ gen).1 z, map_zero])
  have := fun Q : {Q // AuxNs30 (s.aux_sym_326 12) Q ∧ eval (Sum.elim (aux_sym_6799 m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0} => (aux_sym_360.aux_decl_157 (s := s) (complex_eval_of_mvpoly_lem_9 Q.2.1)).comp
  refine aux_sym_7314 (s := s) g (fun w => ∀ Q : {Q // AuxNs30 (s.aux_sym_326 12) Q ∧ eval (Sum.elim (aux_sym_6799 m ξ) fun _ : Unit => T.ev ξ f / T.ev ξ d) Q = 0},
    eval (Sum.elim w.1 fun _ => w.2) Q.1 = 0) 99 (fun ⟨_, a, z⟩ => ?_) (Set.Finite.countable ?_)
  · obtain ⟨Q, rfl⟩ := lift a
    obtain ⟨u, N, e⟩ := aux_sym_4111 (L := ℂ) m.z f d Q
    refine (eval_map _ _ _).trans ((e _ n).trans ?_)
    rw [(map_eq_zero_iff _ gen).1 ((div_eq_zero_iff.1 ((e _ n').symm.trans ((eval_map _ _ _).symm.trans z))).resolve_right
      (pow_ne_zero _ n')), map_zero, zero_div]
  obtain ⟨p, p1, p2⟩ := aux_lem_27147 m f
  obtain ⟨H, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 fx)
  have e : ∀ (x : T.X) (y : ℂ), aeval (Sum.elim (aux_sym_6799 m x) fun _ : Unit => y) (p.eval₂ (rename .inl).toRingHom (rename .inl H * X (.inr ()))) =
      p.eval₂ ((T.ev x).toRingHom.comp (aeval m.z).toRingHom) (T.ev x (aeval m.z H) * y) := fun x y =>
    (Polynomial.hom_eval₂ _ _ (aeval (R := aux_sym_4014) (Sum.elim (aux_sym_6799 m x) fun _ : Unit => y)).toRingHom _).trans (congrArg₂ (p.eval₂ · ·)
      (RingHom.ext fun P => (aeval_rename _ _ _).trans (aeval_lem_16 x P))
      ((map_mul _ _ _).trans (congrArg₂ _ ((aeval_rename _ _ _).trans (aeval_lem_16 x H)) (aeval_X _ _))))
  have z := lc _ ((e ξ _).trans ((congrArg (p.eval₂ _) (mul_div_cancel₀ (T.ev ξ f) n')).trans
    ((Polynomial.hom_eval₂ _ _ (T.ev ξ).toRingHom f).symm.trans (by rw [p2, map_zero]))))
  exact ((Polynomial.finite_setOf_isRoot (p1.map _).ne_zero).preimage (mul_right_injective₀ n).injOn).subset fun y u =>
    (Polynomial.eval_map _ _).trans ((e x y).symm.trans ((eval_map _ _ _).symm.trans ((Ideal.span_le (I := RingHom.ker
      (eval (Sum.elim (aux_sym_6799 m x) fun _ => y)))).2 (fun Q v => u ⟨Q, v⟩) z)))
omit g in
theorem aux_lem_6263 {x I τ} (n : T.ev x (m.z (I 0) * m.J I) ≠ 0) (t : aux_sym_3296 m x I τ) (f : T.R) :
    IsAlgebraic (Algebra.adjoin aux_sym_4014 (Set.range (m.z ∘ I))) f := by
  obtain ⟨-, -, -, -, k⟩ := aux_sym_9577.aux_sym_7565 m I fun z => n (by rw [z, map_zero])
  refine aux_lem_11204 T.ι aux_injective_lem_259 (algebraicIndependent_iff.2 fun P z => map_injective _ (algebraMap aux_sym_4014 ℂ).injective
    (MvPolynomial.funext fun w => ?_)) fun D d z => ?_
  · have : ((coeToMvPowerSeries.algHom ℂ).restrictScalars aux_sym_4014).comp (aeval fun b => C (aux_sym_6799 m x (I b)) + X b) = τ.comp (aeval (m.z ∘ I)) :=
      MvPolynomial.algHom_ext fun b => by simp [t.2, aux_sym_6799]
    have := congrArg ((aeval fun b => w b - aux_sym_6799 m x (I b)).restrictScalars aux_sym_4014) 
      (show aeval (fun b => C (aux_sym_6799 m x (I b)) + X b) P = 0 by simpa [z] using AlgHom.congr_fun this P)
    rw [comp_aeval_apply] at this
    simpa [aeval_def] using this
  · have d' : aux_sym_1806 T.ι (D ∘ T.ι) := ⟨fun a b => (congrArg D (map_add _ a b)).trans (d.1 _ _), fun a b => (congrArg D (map_mul _ a b)).trans (d.2 _ _)⟩
    obtain ⟨ψ, e⟩ := d'.hom
    exact d'.aux_sym_299 (A := m.A ⊤ ⊤) aux_injective_lem_259 (fun a => (e _).2.symm.trans (congrArg TrivSqZeroExt.snd (m.aux_sym_4136
      (S := ψ.eqLocus ((TrivSqZeroExt.inlHom _ _).comp T.ι)) (fun c _ => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (aux_sym_9577.alg_hom_eq_zero_of_ring_hom_lem d c)))
      (fun i => TrivSqZeroExt.ext (e _).1 ((e _).2.trans (k D d z i))) a.2))) (m.aux_lem_5776 f).isAlgebraic
theorem aux_sym_8814 (aux_sym_9531 : auxDef_4192 F) (aux_sym_6188 : complexDef_352 F) (aux_sym_3407 : auxDef_6583 F) : auxDef_11301 (aux_sym_8270 F) := fun T m R h x I τ f b xs n t sf => by
  classical
  let s := aux_sym_6872 g h.1
  have : aux_sym_2733 s (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have : aux_sym_2733 s T.n 0 := ⟨h.2.2.2.1⟩
  have := aux_sym_3597 (s := s) g
  obtain ⟨ξ, gen⟩ := (aux_sym_9531 T m R h).2.1
  have := (aux_sym_7622.aux_decl_157 (s := s) (R := s.aux_sym_326 1) (aux_sym_3407 T m R h Unit (fun _ => f) (aux_sym_5 s _ 0) fun _ => sf)).comp
  obtain ⟨P, p1, p2, y, aux_sym_838⟩ := aux_sym_7314 (s := s) g (fun w : (Fin (T.n + 1) → ℂ) × ℂ => ∃ v : m.κ → ℂ,
    (v, fun _ : Unit => w.2) ∈ Set.range (fun x => (aux_sym_6799 m x, fun _ : Unit => T.ev x f)) ∧ v ∘ I = w.1) 20 ⟨_, ⟨ξ, rfl⟩, rfl⟩
    ((aux_sym_347 (aux_lem_6263 n t f) gen).countable.mono (by
      rintro y ⟨v, ⟨x, e⟩, u⟩
      obtain rfl : aux_sym_6799 m x = v := congrArg Prod.fst e
      exact ⟨T.ev x, fun a v => AlgHom.eqOn_adjoin_iff.2 (by rintro _ ⟨i, rfl⟩; exact congrFun u i) v, congrFun (congrArg Prod.snd e) ()⟩)) (by decide) ()
  refine aux_sym_3864 (s := s) g (aux_sym_5 s _ _) (y := aux_sym_6799 m x ∘ I) (fun i => aux_sym_8505 (xs (I i.1, ())) (s.up (i := 0))) (t.1 f ▸ complex_lem_368 (s := s) (j := 1) g
    (fun i => aux_sym_8505 (xs i) (s.up (i := 0))) (((aux_sym_6188 T m R h f).2 sf).1 x)) p1 aux_sym_838 ?_ (b, ())
  obtain ⟨P, rfl⟩ := lift p1
  have : aeval (Sum.elim (fun i => m.z (I i.1)) fun _ => f) P = 0 := (map_eq_zero_iff _ gen).1 ((comp_aeval_apply _ _ _).trans
    ((congrArg (aeval · P) (funext (by rintro (_ | _) <;> rfl))).trans ((eval_map _ _ _).symm.trans p2)))
  rw [aeval_map_algebraMap, ← map_zero τ, ← this, comp_aeval_apply]
  exact congrArg (aeval · P) (funext (Sum.rec (fun i => (t.2 _).symm) fun _ => rfl))
theorem aux_sym_1508 (id : auxDef_9569) (aux_sym_638 : complexDef_498 F) : auxDef_13631 (aux_sym_8270 F) := fun T m R h ξ e t t' gen he r => by
  classical
  let s := aux_sym_6872 g h.1
  by_cases d0 : (of fun a b => T.d a (t b)).det = 0
  · unfold aux_sym_6157.aux_sym_10069
    rw [d0, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, div_zero, map_zero]
    exact fun _ => ⟨X (.inr ()), aux_sym_10128 (aux_sym_105 (s.aux_sym_8675 99)) _, eval_X _, 1, (eval_X _).trans_ne one_ne_zero⟩
  have : aux_sym_2733 s (Fintype.card m.κ) 1 := ⟨h.2.1.trans (s.up (i := 0))⟩
  have : aux_sym_2733 s T.n 0 := ⟨h.2.2.2.1⟩
  have : aux_sym_2733 s T.k 0 := ⟨h.2.2.2.2.1⟩
  have := aux_sym_3597 (s := s) g
  let E : T.Ω →ₐ[aux_sym_4014] ℂ := ⟨e, fun c => (he _).trans ((T.ev ξ).commutes c)⟩
  let c : m.κ ⊕ Fin T.n ⊕ Fin T.n → T.Ω := Sum.elim (T.ι ∘ m.z) (T.φ ∘ Sum.elim t t')
  have r' : ∀ j, aux_sym_9152 ℂ (s.aux_sym_326 j) (aux_sym_6799 m ξ) fun l => e (c (.inr l)) := fun j => by
    rintro ⟨b | b, -⟩
    exacts [(r (b, .inl ())).imp fun _ q => ⟨aux_sym_2248 q.1 (s.up (i := 0)), q.2⟩, (r (b, .inr ())).imp fun _ q => ⟨aux_sym_2248 q.1 (s.up (i := 0)), q.2⟩]
  have aux_sym_4538 : ∀ P : MvPolynomial _ aux_sym_4014, eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) (map (algebraMap aux_sym_4014 ℂ) P) = E (aeval c P) := fun P =>
    (eval_map _ _ _).trans ((congrArg (aeval · P) (funext (Sum.rec (fun i => (he _).symm) fun _ => rfl))).trans
      (comp_aeval_apply _ E P).symm)
  have lc := aux_decl_367 (s := s) g id (aux_sym_5 s _ _) (aux_sym_5 s _ _) (aux_lem_13039 h.2.2.2.2.2 (s.up (i := 0))) ⟨ξ, rfl⟩ (spec gen) (r' 1)
  generalize hN : (of fun a b => T.d a (t b)) = N at d0
  have ex : ∀ a, ∃ D, aux_sym_1806 (RingHom.id _) D ∧ ∀ y, D (T.φ y) = T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y) := fun a => by
    obtain ⟨ψ, p⟩ := aux_sym_1806.hom (i := T.φ) (δ := fun y => T.φ (N⁻¹ a ⬝ᵥ fun l => T.d l y))
      ⟨fun u v => by simp [dotProduct, mul_add, Finset.sum_add_distrib], fun u v => by
        simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]⟩
    exact (aux_eq_lem_16258 T.φ.injective ψ fun y => (p y).1).imp fun D q => ⟨q.1, fun y => (q.2 y).trans (p y).2⟩
  choose D d1 d2 using ex
  have := fun (Q : {Q // AuxNs30 (s.aux_sym_326 12) Q ∧ eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) Q = 0}) l =>
    (aux_sym_360.aux_decl_157 (s := s) (complex_eval_of_mvpoly_lem_9 (aux_lem_17191 Q.2.1 l))).comp
  have aux_sym_5630 : ∀ a (Q : {Q // AuxNs30 (s.aux_sym_326 12) Q ∧ eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) Q = 0}),
      ∑ l, e (D a (c l)) * eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) (pderiv l Q.1) = 0 := fun a ⟨_, u, z⟩ => by
    obtain ⟨Q, rfl⟩ := lift u
    have := congrArg e (aux_decl_49 (d1 a) (aux_sym_9577.alg_hom_eq_zero_of_ring_hom_lem (d1 a)) c Q)
    rw [(map_eq_zero E).1 ((aux_sym_4538 Q).symm.trans z), (d1 a).aux_sym_256, map_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun l _ => by rw [pderiv_map, aux_sym_4538, map_mul]; rfl).trans this.symm
  have t1 : ∀ a b, e (D a (c (.inr (.inl b)))) = (1 : Matrix _ _ ℂ) a b := fun a b => by
    have := congrFun₂ (nonsing_inv_mul N (Ne.isUnit d0)) a b
    rw [show c (.inr (.inl b)) = T.φ (t b) from rfl, d2, show (N⁻¹ a ⬝ᵥ fun l => T.d l (t b)) = (N⁻¹ * N) a b by rw [← hN]; rfl, this]
    simp [one_apply, apply_ite]
  refine aux_sym_638 _ _ (s.aux_sym_326 98) (s.aux_sym_8675 _) (aux_sym_5 s _ _) (aux_sym_5 s _ _) _ _ _ (r' 98) (aux_sym_7314 (s := s) g
    (fun w : ((m.κ → ℂ) × (Fin T.n ⊕ Fin T.n → ℂ)) × ℂ => ∃ V : Fin T.n → m.κ ⊕ Fin T.n ⊕ Fin T.n → ℂ,
      (∀ a (Q : {Q // AuxNs30 (s.aux_sym_326 12) Q ∧ eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) Q = 0}),
        ∑ l, V a l * eval (Sum.elim w.1.1 w.1.2) (pderiv l Q.1) = 0) ∧ (∀ a b, V a (.inr (.inl b)) = (1 : Matrix _ _ ℂ) a b) ∧
      w.2 = (of fun a b => V a (.inr (.inr b))).det ^ T.k) 98 ⟨fun a l => e (D a (c l)), aux_sym_5630, t1, ?_⟩
    ((Set.countable_singleton ((of fun a b => e (D a (c (.inr (.inr b))))).det ^ T.k)).mono ?_))
  · rw [aux_sym_6157.aux_sym_10069, aux_sym_6157.aux_sym_10069, hN, mul_div_mul_left _ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 T.aux_sym_5277.1), ← map_div₀, mul_div_mul_left _ _ T.h.ne_zero,
      ← div_pow, div_eq_inv_mul, ← Ring.inverse_eq_inv, ← det_nonsing_inv, ← det_mul, map_pow, map_pow, RingHom.map_det, RingHom.map_det]
    exact congrArg (·.det ^ _) (Matrix.ext fun a b => congrArg e (d2 a (t' b)).symm)
  · rintro _ ⟨V, v1, v2, rfl⟩
    refine congrArg (·.det ^ _) (Matrix.ext fun a b => sub_eq_zero.1 (aux_sym_3390 E c (fun l => V a l - e (D a (c l))) (fun P z => ?_) (.inr (.inr b))
      fun D' d k => aux_sym_9577.aux_decl_178 (hN ▸ d0 :) d (fun b => k (.inr (.inl b)) (sub_eq_zero.2 ((v2 a b).trans (t1 a b).symm))) _))
    simp only [← aux_sym_4538, ← pderiv_map]
    have := lc P ((eval_map _ _ _).symm.trans ((aux_sym_4538 P).trans (by rw [z, map_zero])))
    generalize map (algebraMap aux_sym_4014 ℂ) P = Q at this
    refine And.right (a := eval (Sum.elim (aux_sym_6799 m ξ) fun l => e (c (.inr l))) Q = 0) ?_
    induction this using Submodule.span_induction with
    | mem Q u => exact ⟨u.2, by simp only [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 ((v1 a ⟨Q, u⟩).trans (aux_sym_5630 a ⟨Q, u⟩).symm)⟩
    | zero => simp
    | add _ _ _ _ p q => simp only [map_add, mul_add, Finset.sum_add_distrib, p.1, p.2, q.1, q.2, add_zero, and_self]
    | smul u _ _ p => simp only [smul_eq_mul, pderiv_mul, map_add, map_mul, p.1, mul_zero, zero_add, mul_left_comm _ (eval _ u),
        ← Finset.mul_sum, p.2, and_self]
theorem aux_lem_15305 : auxDef_663 (aux_sym_8270 F) := val g AuxNs366.aux_sym_407
theorem aux_lem_6670 (aux_sym_638 : complexDef_498 F) : auxDef_13631 (aux_sym_8270 F) := aux_sym_1508 g AuxNs366.aux_sym_407 aux_sym_638

end aux_sym_4729.M.AuxNs2110
