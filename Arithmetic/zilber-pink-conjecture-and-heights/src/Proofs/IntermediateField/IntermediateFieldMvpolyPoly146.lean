import Proofs.MvPolynomial.MvpolyPolyMatrix237
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly170
import Proofs.General.AuxModule161
import Proofs.MvPolynomial.MvpolyPolyMatrix110

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.M.AuxNs1728
open aux_sym_6671 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_4729.K aux_sym_4729.K.R aux_sym_4729.K.P AuxNs924 MvPolynomial Function
open aux_sym_4702 (aux_sym_6157)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem aux_sym_407 : auxDef_9569 := AuxNs3201.aux_sym_407 AuxNs366.aux_sym_8293 AuxNs366.aux_sym_4696 AuxNs366.aux_sym_8548 AuxNs366.aux_lem_10622 AuxNs366.aux_lem_6471
theorem aux_le_lem_1868 (g : AuxStruct114 F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ aux_sym_8270 F R := aux_sym_4136 g (n := 99) h R
theorem aux_sym_9023 (x : T.X) (P : MvPolynomial m.κ aux_sym_4014) : aeval (aux_sym_6799 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem aux_lem_29261 (h : aux_sym_5458 m n f) (l : n ≤ R) : aux_sym_5458 m R f := h.imp fun _ q => ⟨aux_sym_2248 q.1 l, q.2⟩
theorem aux_lem_33003 (h : AuxNs367 m n f) (l : n ≤ R) : AuxNs367 m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => aux_lem_29261 (q.2.2.1 i) l, q.2.2.2⟩
theorem aux_lem_25968 (h : aux_sym_67 m n) (l : n ≤ R) : aux_sym_67 m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_sym_4120 (h : aux_sym_67 m R) (j : ℕ) : aux_sym_67 m (A j R) := aux_lem_25968 h (aux_sym_5606 j le_rfl)
theorem mvpoly_aeval_lem_63 : f ∈ T.aux_sym_35 m.Γ ↔ ∃ P : MvPolynomial m.κ aux_sym_4014, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem aux_sym_4565 {Q : Polynomial T.R} {p : MvPolynomial m.κ aux_sym_4014 → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ aux_sym_4014), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[aux_sym_4014] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem aux_sym_1498 {σ : Type} (h : 1 ≤ n) : AuxNs30 n (0 : MvPolynomial σ aux_sym_4014) := C_0 (σ := σ) (R := aux_sym_4014) ▸ mvpoly_lem_295 (aux_sym_738 h)
theorem of_alg_hom_lem_144 {L : Type} [CommRing L] [Nontrivial L] [Algebra aux_sym_4014 L] (h : AuxNs367 m n f) (ψ : T.R →ₐ[aux_sym_4014] L) : aux_sym_8586 n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := aux_sym_4565 c (aux_sym_1498 ((c 0).elim fun _ u => aux_lem_863 (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((alg_hom_aeval_eq_of_mvpoly_lem_11 ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (alg_hom_aeval_eq_of_mvpoly_lem_11 ..).2.trans_ne (a.map _).ne_zero⟩
theorem aux_lem_2825 (m : T.aux_sym_6412) : ∃ ξ : T.X, AuxStruct27 ξ := by
  have : Algebra.FiniteType aux_sym_4014 (aeval m.z : _ →ₐ[aux_sym_4014] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := aux_sym_8372 (k := aux_sym_4014) (B := (aeval m.z : _ →ₐ[aux_sym_4014] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ aux_sym_4014, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt aux_lem_25856 T.aux_sym_5277.1)
  obtain ⟨c, u, v⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.aux_sym_8060 w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.aux_decl_124 f
  obtain ⟨q, -, -, rfl⟩ := aux_sym_4565 (p := fun _ => True) (fun i => (mvpoly_aeval_lem_63.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using aux_sym_1285 (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (alg_hom_aeval_eq_of_mvpoly_lem_11 ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem aeval_of_mvpoly_lem_79 {P : MvPolynomial m.κ aux_sym_4014} (h : P.IsHomogeneous j) : T.aux_sym_235 j (aeval m.z P) := fun s x => by
  simp only [← aux_sym_9023, show aux_sym_6799 m (s • x) = s.1 • aux_sym_6799 m x from funext fun i => (m.aux_sym_7014 i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem coeff_aeval_eq_of_mvpoly_lem_2 (P : MvPolynomial m.κ aux_sym_4014) (j : ℕ) : (T.aux_sym_9676 (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, aux_eq_lem_15515 (aeval_of_mvpoly_lem_79 (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem aux_sym_2097 (h : aux_sym_8586 n m.z f) : (T.aux_sym_9676 f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (aux_iff_lem_2065 (ψ := T.aux_sym_9676) (LeftInverse.injective eval_eq_lem_118)).2 h
  refine poly_le_of_coeff_eval_lem o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.aux_sym_9676 ∘ m.z) : _ →ₐ[aux_sym_4014] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, coeff_aeval_eq_of_mvpoly_lem_2,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem aux_mem_lem_361 (h : aux_sym_5458 m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.aux_sym_3826 ((AuxNs366.aux_sym_1298 R _ (aux_sym_2284 (algebraMap aux_sym_4014 ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.aux_mem_lem_1810 V i) _)
theorem aux_mem_lem_364 (h : AuxNs367 m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.aux_sym_7997.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, AuxNs462.T.of_poly_subring_lem _ q (fun i => aux_mem_lem_361 (c i) p a b V v) e⟩
theorem aux_sym_676 (h : aux_sym_8586 n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, aux_sym_8586 n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[aux_sym_4014] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[aux_sym_4014] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (alg_hom_aeval_eq_of_mvpoly_lem_11 (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.aux_sym_961 i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem aux_sym_5190 (h : aux_sym_8586 n m.z f) : ∃ A, aux_sym_3000.AuxNs34 m A ∧ f ∈ T.aux_sym_35 A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := aux_sym_676 h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (aux_eq_lem_12397 ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.aux_lem_22754 fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem finset_sum_mem_of_complex_lem_5 {σ τ : Type} [Fintype σ] [Fintype τ] (b : aux_sym_6058 R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, aux_sym_9152 ℂ R a (c x)) (k : ℕ) : aux_sym_8586 (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨s⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨t⟩
  have : aux_sym_2733 (aux_sym_10768 b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (aux_sym_5 (aux_sym_10768 b) _ 1)⟩
  exact complex_lem_306 (aux_lem_26579 b (complex_le_of_card_lem s) (complex_le_of_card_lem t) (aux_sym_5 (aux_sym_10768 b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (aux_sym_68 (aux_sym_10768 b) 8)
    fun x => h x.1 ()) ()
variable (h : aux_sym_67 m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, aux_sym_8586 R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) aux_sym_4014) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | AuxNs30 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := aux_lem_2825 m
  have e : ∀ P : MvPolynomial _ aux_sym_4014, aeval (Sum.elim (aux_sym_6799 m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := aux_decl_367 h.1 h.2.1 aux_sym_407 c h.2.2.2.2.2 (a := aux_sym_6799 m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [aux_sym_9023, map_eq_zero_iff _ g] at y; rw [aux_sym_9023, y, map_zero]) (fun i => (aux_iff_lem_2065 g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem aux_mem_lem_2667 : aux_sym_7604 (A 25 R) (· ∈ Set.range fun x => (aux_sym_6799 m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨h.2.1⟩
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨c⟩
  have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ aux_sym_4014 // AuxNs30 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (aux_sym_360.aux_decl_157 (s := aux_sym_10768 b) (complex_aeval_of_mvpoly_lem_3 Q.2.1)).comp
  have : aux_sym_7604 (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (aux_sym_6799 m) ∧
    ∀ Q : {Q : MvPolynomial _ aux_sym_4014 // AuxNs30 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := aux_sym_10488 (aux_sym_10768 b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.aux_lem_22754 u
  obtain ⟨x', e⟩ := m.aux_sym_9066 (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := aux_sym_4831 B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.aux_sym_961 i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval aux_sym_4014 (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[aux_sym_4014] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.aux_sym_8060 _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [aux_sym_6799] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem mvpoly_aeval_eq_lem_45 (r : aux_sym_8586 R m.z f) (a : f ∈ T.aux_sym_35 m.Γ) :
    ∃ P : MvPolynomial m.κ aux_sym_4014, AuxNs30 (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.aux_sym_235 j f → P.IsHomogeneous j := by
  have b := h.1
  have : aux_sym_2733 (aux_sym_10768 b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := mvpoly_aeval_lem_63.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.aux_sym_9676 f).support, homogeneousComponent j P) := by
    refine (eval_eq_lem_118 f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← coeff_aeval_eq_of_mvpoly_lem_2, e]; rfl
  have D := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 b) (aux_mem_lem_2667 h (u := fun _ : Unit => f) (aux_sym_5 (aux_sym_10768 b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .aux_decl_151))
  obtain ⟨Q, s, t, v⟩ := rep (aux_sym_5053 b 27) (aux_sym_5606 _ h.2.1) (aux_sym_10488 (aux_sym_10768 b) 27 (h := D)) (P := map (algebraMap aux_sym_4014 ℂ) _) (aux_sym_5606 _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (aux_sym_2097 r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, aux_sym_9023, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, aux_sym_2248 s (aux_sym_7019 19 27 R).le, aux_eq_lem_11073 fun x => (v (_, _) ⟨x, rfl⟩).trans (aux_sym_9023 ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [aux_eq_lem_15515 d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem aux_lem_16567 (r : aux_sym_8586 R m.z f) : AuxNs367 m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := aux_sym_676 r
  obtain ⟨ξ, g⟩ := aux_lem_2825 m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (aux_sym_5606 _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, aux_sym_1498 (aux_sym_105 (aux_sym_5053 h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : aux_sym_8586 (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact finset_sum_mem_of_complex_lem_5 (aux_sym_5053 h.1 11) (aux_sym_5606 11 h.2.1) (aux_sym_5606 11 d) (c := fun x : s => T.ev ξ x) (fun x => complex_lem_130 h.1 h.2.1 ((aux_iff_lem_2065 g).2 (q _ x.2))) _
  rw [aux_iff_lem_2065 g, aux_sym_7019] at k
  obtain ⟨P, u, v, -⟩ := mvpoly_aeval_eq_lem_45 (aux_sym_4120 h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [aux_sym_7019] at u
  exact ⟨P, u, v⟩
omit h
variable (g : AuxStruct114 F)
include g
theorem aux_sym_2917 : complexDef_498 (aux_sym_8270 F) := fun _ _ _ _ R b p q _ _ _ u v => complex_lem_224 (K.R.aux_sym_2917 b p q (aux_sym_5 (aux_sym_10768 b) _ 0) u v) (aux_le_lem_1868 g R 18)
theorem aux_lem_18 : cardDef F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.aux_lem_18 b s AuxNs366.flat t h p a (((aux_le_lem_9120 (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem aux_sym_3407 : auxDef_6583 (aux_sym_8270 F) := fun _ _ R h _ _ _ c r => aux_lem_13039 (aux_mem_lem_2667 h c fun i => of_alg_hom_lem_144 (r i) (.id _ _)) (aux_le_lem_1868 g R 25)
theorem aux_sym_6188 : complexDef_352 (aux_sym_8270 F) := fun _ _ R h _ => ⟨fun _ a r => aux_lem_33003 (aux_lem_16567 h ((aux_iff_lem_2065 a).1 (complex_lem_306 r ()))) (aux_le_lem_1868 g R 75), fun s =>
  ⟨fun _ => complex_lem_224 (complex_lem_130 h.1 h.2.1 (of_alg_hom_lem_144 s _)) (aux_le_lem_1868 g R 11), aux_mem_lem_364 s, fun _ _ _ a => (mvpoly_aeval_eq_lem_45 h (of_alg_hom_lem_144 s (.id _ _)) a).imp fun _ u =>
    ⟨aux_sym_2248 u.1 (aux_le_lem_1868 g R 46), u.2.1⟩, aux_sym_5190 (of_alg_hom_lem_144 s (.id _ _))⟩⟩

end aux_sym_4729.M.AuxNs1728
