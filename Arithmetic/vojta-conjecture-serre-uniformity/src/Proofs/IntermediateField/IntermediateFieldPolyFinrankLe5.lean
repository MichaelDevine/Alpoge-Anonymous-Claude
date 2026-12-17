module
public import Proofs.IntermediateField.IntermediateFieldFinrankSubmoduleExists

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_lem_6352 {D E : aux_sym_4569 k F} (hD : D ≤ E) : D.degree - aux_sym_284 D ≤ E.degree - aux_sym_284 E := by
  have := aux_le_lem_5832 E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_mem_lem_2248 (f : F) : aux_sym_3308 k f ∈ submoduleDef_46 k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_lem_24751 {D : aux_sym_4569 k F} (hD : 0 < aux_sym_284 D) : ∃ f ∈ aux_sym_2217 D, f ≠ 0 :=
  (aux_sym_2217 D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [aux_sym_284, e, finrank_bot] at hD
    exact hD.false

theorem aux_eq_zero_lem_1999 {D : aux_sym_4569 k F} (hD : 0 < aux_sym_284 D) :
    ∃ A : aux_sym_4569 k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, aux_sym_284 (E + A) = aux_sym_284 E := by
  obtain ⟨f, f1, aux_sym_1305⟩ := aux_lem_24751 hD
  exact ⟨aux_sym_3308 k f, aux_lem_19154 f, add_comm D _ ▸ (aux_iff_lem_1617 aux_sym_1305).1 f1, aux_eq_lem_2015 (aux_mem_lem_2248 f)⟩

theorem aux_le_lem_9124 (f : F) : ∃ E : aux_sym_4569 k F, 0 ≤ E ∧ f ∈ aux_sym_2217 E := by
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-aux_sym_3308 k f ⊔ 0, le_sup_right, aux_le_lem_9854 le_sup_left ((aux_iff_lem_1617 aux_sym_1305).2 (by simp))⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_mem_lem_1086 {H : aux_sym_4569 k F} {t : F} (hH : t ∈ aux_sym_2217 H) (i : ℕ) : t ^ i ∈ aux_sym_2217 (i • H) := by
  induction i with
  | zero => exact exp_iff_lem_10.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact aux_mem_lem_1376 ih hH

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem lin_indep_lem_75 {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem aux_le_lem_2471 {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (aux_sym_3308 k t)⁻).degree - aux_sym_284 (n • (aux_sym_3308 k t)⁻) ≤ M := by
  have := aux_lem_9664 h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ aux_sym_2217 (aux_sym_3308 k t)⁻ := (aux_iff_lem_1617 t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (aux_sym_3308 k t))]
    exact posPart_nonneg _)
  have hd := finrank_eq_lem_58 h
  have H0 := negPart_nonneg (aux_sym_3308 k t)
  generalize (aux_sym_3308 k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E aux_sym_5432 aux_sym_10280 using fun j => aux_le_lem_9124 (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => aux_sym_5432 j
  refine ⟨(∑ j, E j).degree, fun n => (aux_lem_6352 (le_add_of_nonneg_right s0)).trans ?_⟩
  have aux_sym_1247 : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((lin_indep_lem_75 h).comp _ Fin.val_injective)
  have aux_sym_2187 := linearIndependent_smul aux_sym_1247 e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ aux_sym_2217 (n • H + ∑ j, E j) := fun q =>
    aux_mem_lem_1376 (aux_le_lem_9854 (nsmul_le_nsmul_left H0 q.1.2.le) (aux_mem_lem_1086 hH _))
      (aux_le_lem_9854 (Finset.single_le_sum (fun j _ => aux_sym_5432 j) (Finset.mem_univ _)) (aux_sym_10280 q.2))
  have aux_sym_3490 := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : aux_sym_2217 _)) (aux_sym_2217 _).subtype
    aux_sym_2187).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at aux_sym_3490
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, aux_sym_284]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (aux_sym_2217 (n • H + ∑ j, E j)) := by exact_mod_cast aux_sym_3490
  omega

theorem aux_le_lem_5967 : ∃ M : ℤ, ∀ D : aux_sym_4569 k F, D.degree - aux_sym_284 D ≤ M := by
  obtain ⟨t, h, _⟩ := aux_sym_6047.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := aux_le_lem_2471 h
  have hd := finrank_eq_lem_58 h
  generalize (aux_sym_3308 k t)⁻ = H at hM hd
  refine ⟨M, fun D => (aux_lem_6352 (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := aux_le_lem_5832 (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := aux_eq_zero_lem_1999 (D := n • H - D ⊔ 0) (by omega)
  have h4 := aux_lem_6352 (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem aux_exists_lem_400 : ∃ g, AuxNs3968 k F g := by
  obtain ⟨M, hM⟩ := aux_le_lem_5967 (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : aux_sym_4569 k F, D.degree - aux_sym_284 D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : aux_sym_4569 k F => h _ ⟨D, rfl⟩
  have aux_sym_5270 := h 0
  have aux_sym_5336 := aux_lem_3523 (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at aux_sym_5270 aux_sym_5336
  refine ⟨(D₀.degree - aux_sym_284 D₀ + 1).toNat, D₀.degree + (D₀.degree - aux_sym_284 D₀ + 1), fun D hD => ?_⟩
  have aux_sym_5555 := h (D - D₀)
  rw [map_sub] at aux_sym_5555
  obtain ⟨A, a1, a2, a3⟩ := aux_eq_zero_lem_1999 (D := D - D₀) (by omega)
  have aux_sym_3657 := aux_lem_6352 (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have aux_sym_9236 := h D
  rw [a3, map_add, a1] at aux_sym_3657
  omega

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem exp_le_lem_2 {P : aux_sym_360 k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem exp_eq_lem_103 {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {f : F} (h : f ∈ aux_sym_2217 D) (h' : f ∉ aux_sym_2217 (D - aux_sym_283 P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (exp_iff_lem_10.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact exp_le_lem_2 (lt_of_le_of_ne (exp_iff_lem_10.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact exp_iff_lem_10.1 h v

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem of_exp_lem_9 {D : aux_sym_4569 k F} {P : aux_sym_360 k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ aux_sym_2217 (D - aux_sym_283 P) := fun c => by
  have := exp_iff_lem_10.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [aux_sym_6047 k F] in
theorem exp_eq_of_submodule_finset_lem {A : aux_sym_4569 k F} {W : Submodule k F} (hW : W ≤ aux_sym_2217 A) (S : Finset (aux_sym_360 k F))
    (h : ∀ P ∈ S, ¬ W ≤ aux_sym_2217 (A - aux_sym_283 P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (aux_sym_2217 (A - aux_sym_283 P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => exp_eq_lem_103 (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem eq_of_exp_lem_5 {P : aux_sym_360 k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.aux_sym_61 f = -n := by
  rw [aux_sym_360.aux_sym_61, h, WithZero.log_exp]

theorem aux_lem_13607 : AuxNs3968 k F (aux_sym_2928 k F) := by
  rw [aux_sym_2928, dif_pos aux_exists_lem_400]
  exact aux_exists_lem_400.choose_spec

theorem AuxNs3968.eq {g : ℕ} (h : AuxNs3968 k F g) : g = aux_sym_2928 k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := aux_lem_13607 (k := k) (F := F)
  obtain ⟨P⟩ := (h_step_27901 (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem aux_sym_2536 (D : aux_sym_4569 k F) : D.degree + 1 ≤ (aux_sym_284 D : ℤ) + aux_sym_2928 k F := by
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := F)
  obtain ⟨P⟩ := (h_step_27901 (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := aux_lem_6352 (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem aux_eq_lem_5549 {D E : aux_sym_4569 k F} (h : D ≤ E) (hD : (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1) :
    (aux_sym_284 E : ℤ) + aux_sym_2928 k F = E.degree + 1 := by
  have := aux_lem_6352 h
  have := aux_sym_2536 E
  omega

theorem aux_sym_105 {A : aux_sym_4569 k F} (L : Submodule k F) (hL : L ≤ aux_sym_2217 A)
    (hb : ∀ P : aux_sym_360 k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : aux_sym_360 k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (h_step_27901 (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := exp_eq_of_submodule_finset_lem hL (A + aux_sym_3308 k s).support fun P _ c =>
    (hb P).elim fun j hj => of_exp_lem_9 hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + aux_sym_3308 k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, aux_eq_lem_1001] at c
    exact .inl (by rw [P.aux_eq_lem_12141 s0, show -P.aux_sym_61 s = A P by omega])

theorem exp_le_lem_21 : ∃ N : ℕ, (∀ D : aux_sym_4569 k F, (N : ℤ) ≤ D.degree →
    (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1) ∧ ∀ A : aux_sym_4569 k F, (N : ℤ) ≤ A.degree →
      ∀ P : aux_sym_360 k F, ∃ s ∈ aux_sym_2217 A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - aux_sym_283 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : aux_sym_2217 A ≤ aux_sym_2217 (A - aux_sym_283 P) => by
    have a : aux_sym_284 _ ≤ aux_sym_284 _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, exp_eq_lem_103 s1 s2⟩

theorem aux_lem_10713 (o : aux_sym_360 k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ aux_sym_2217 (n • aux_sym_283 o) ∧
    b ∈ aux_sym_2217 (n • aux_sym_283 o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, aux_sym_5432, hE⟩ := aux_le_lem_9124 (k := k) f
  let n := (E.degree + aux_sym_2928 k F).toNat
  have r := aux_sym_2536 (n • aux_sym_283 o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, aux_sym_3389⟩ := aux_lem_24751 (D := n • aux_sym_283 o - E) (by omega)
  refine ⟨n, f * b, b, ?_, aux_le_lem_9854 (sub_le_self _ aux_sym_5432) hb, aux_sym_3389, (mul_div_cancel_right₀ f aux_sym_3389).symm⟩
  simpa using aux_mem_lem_1376 hE hb

theorem aux_eq_zero_lem_772 {t : F} (ht : k⟮t⟯ = ⊤) : aux_sym_2928 k F = 0 := by
  obtain ⟨e, e1, e2⟩ := alg_hom_option_eq_lem_2 ht
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := F)
  have tr : Transcendental k t := alg_hom_iff_lem_7.2 (by
    rintro ⟨a, rfl⟩
    rw [aux_sym_360.alg_hom_eq_zero_lem_20] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ aux_sym_2217 (aux_sym_283 (e none)) := (aux_iff_lem_1617 t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ aux_sym_2217 (N.toNat • aux_sym_283 (e none)) := fun i =>
    aux_le_lem_9854 (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (aux_mem_lem_1086 hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : aux_sym_2217 _)) (aux_sym_2217 _).subtype
    ((lin_indep_lem_75 tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • aux_sym_283 (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • aux_sym_283 (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [aux_sym_284] at this
  omega

end aux_sym_6463.V

end
