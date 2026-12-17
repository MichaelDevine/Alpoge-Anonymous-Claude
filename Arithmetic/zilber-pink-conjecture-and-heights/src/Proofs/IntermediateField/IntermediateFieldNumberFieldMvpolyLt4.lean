import Proofs.General.AuxDefs62
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq21
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq6
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq15
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq54
import Proofs.NumberField.NumberFieldPolyFinrankLe33
import Proofs.MvPolynomial.MvpolyMatrixSubmodule40

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.aux_sym_6599
open Filter MvPolynomial Height aux_sym_6671 aux_sym_6671.Z.AuxNs34 aux_sym_6671.Z.aux_sym_1601
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 aux_sym_638 ht complexDef_221 auxDef_6 eq_of_complex_lem_200 of_complex_lem_926 eq_of_ring_hom_complex_lem_67 aux_sym_6339)
open aux_sym_2832.aux_sym_7288.aux_sym_2880 (aux_sym_9766 aux_le_lem_3373 eq_of_number_field_complex_lem aux_le_lem_1191)
variable {κ : Type} [Fintype κ]

section
variable {k : AuxStruct297} [NumberField k] (x y : k)
theorem aux_decl_271 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem aux_lem_10365 : aux_sym_9766 (x * y) ≤ aux_sym_9766 x + aux_sym_9766 y := (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) aux_decl_271.le).trans_eq (add_div _ _ _)
theorem aux_le_lem_5560 : aux_sym_9766 (x / y) ≤ aux_sym_9766 x + aux_sym_9766 y := by
  rw [div_eq_mul_inv]
  exact (aux_lem_10365 _ _).trans_eq (by simp only [aux_sym_9766, logHeight₁_inv])
theorem log_le_lem_330 : aux_sym_9766 (x + y) ≤ Real.log 2 + aux_sym_9766 x + aux_sym_9766 y := (div_le_div_of_nonneg_right (logHeight₁_add_le x y) aux_decl_271.le).trans_eq (by
  rw [NumberField.totalWeight_eq_finrank, add_div, add_div, mul_div_cancel_left₀ _ aux_decl_271.ne']; rfl)
end
theorem aeval_le_of_mvpoly_lem_11 (h0 : auxDef_6) (P : MvPolynomial κ ℚ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (k : AuxStruct297) [NumberField k] (w : κ → k),
    aux_sym_9766 (aeval w P) ≤ c * (ht w + 1) := by
  have l := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C q =>
    haveI : NumberField (⊥ : AuxStruct297) := {}
    refine ⟨aux_sym_9766 (q : (⊥ : AuxStruct297)), aux_le_lem_3373 _, fun k _ w => (eq_of_number_field_complex_lem h0 (by simp)).trans_le (le_mul_of_one_le_right (aux_le_lem_3373 _) ?_)⟩
    linarith [aux_sym_6339 w]
  | add p q hp hq =>
    obtain ⟨⟨c, c0, hp⟩, c', c1, hq⟩ := And.intro hp hq
    refine ⟨Real.log 2 + c + c', by linarith, fun k _ w => ?_⟩
    rw [map_add]
    nlinarith [log_le_lem_330 (aeval w p) (aeval w q), hp k w, hq k w, aux_sym_6339 w]
  | mul_X p i hp =>
    obtain ⟨c, c0, hp⟩ := hp
    refine ⟨c + 1, by linarith, fun k _ w => ?_⟩
    rw [map_mul, aeval_X]
    linarith [aux_lem_10365 (aeval w p) (w i), hp k w, aux_le_lem_1191 w i]
theorem number_field_finset_ne_zero_of_mvpoly_lem (h0 : auxDef_6) (A : ℕ → MvPolynomial κ ℚ) (n : ℕ) : ∃ c : ℝ, ∀ (k : AuxStruct297) [NumberField k] (w : κ → k) (x : k),
    aeval w (A n) ≠ 0 → ∑ i ∈ Finset.range (n + 1), aeval w (A i) * x ^ i = 0 → aux_sym_9766 x ≤ c * (ht w + 1) := by
  choose c c0 hc using fun i => aeval_le_of_mvpoly_lem_11 h0 (A i)
  cases n with
  | zero => exact ⟨0, fun k _ w x a b => (a (by simpa using b)).elim⟩
  | succ n =>
    refine ⟨n * Real.log 2 + ∑ i ∈ Finset.range (n + 1), (c i + c (n + 1)), fun k _ w x a b => ?_⟩
    have := div_le_div_of_nonneg_right (aux_sym_2832.aux_sym_7288.K.finrank_log_le_of_number_field_lem_30 (x := x) (n := n) (c := fun i => aeval w (A i) / aeval w (A (n + 1))) (by
      rw [Finset.sum_range_succ] at b
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left b, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (aux_decl_271 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ aux_decl_271.ne', Finset.sum_div] at this
    rw [add_mul, Finset.sum_mul]
    exact this.trans (add_le_add (le_mul_of_one_le_right (mul_nonneg n.cast_nonneg (Real.log_nonneg one_le_two))
      (by linarith [aux_sym_6339 w])) (Finset.sum_le_sum fun i _ => (aux_le_lem_5560 _ _).trans
        ((add_le_add (hc i k w) (hc _ k w)).trans_eq (add_mul _ _ _).symm)))

theorem mem_of_ring_hom_lem_14 (G : aux_sym_2832.AuxStruct184) (k : AuxStruct297) [NumberField k] {t : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → σ t = t) : t ∈ k := by
  have al : ∀ a ∈ k, IsAlgebraic ℚ a := fun a m => IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : k))
  have a1 : IsAlgebraic k t := (G.f.fld_2850 k.toSubfield (aux_sym_9078.aux_sym_6397.of_subfield_complex_lem_3 _ al)).2.1 t
    ((Set.countable_singleton t).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have a2 : ∀ _ : Unit, IsAlgebraic ℚ t := fun _ => a1.restrictScalars ℚ
  have := aux_sym_2832.aux_sym_7288.intermediate_field_number_field_of_complex_lem k a2
  have a3 := aux_sym_2832.aux_sym_7288.aux_lem_17749 (aux_sym_9078.aux_sym_6397.aux_lem_11536 G.f.fld_1436) k a2 (c := 1) ((Set.ncard_le_ncard (t := {fun _ => t})
    (by rintro _ ⟨σ, s, e⟩; exact e.trans (funext fun _ => h σ s))).trans_eq (Set.ncard_singleton _))
  exact (IntermediateField.eq_of_le_of_finrank_le le_sup_left (a3.trans_eq (one_mul _))).ge (aux_sym_2832.aux_sym_7288.aux_lem_16176 k _ ())

variable {D : AuxStruct54} (C : D.AuxNs171) {M : ℕ} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
include aux_sym_7414 in
theorem aux_sym_10111 : D.aux_sym_5807 M ≤ D.aux_sym_5807 3 := fun _ g => aux_lem_26490 g fun i j => (Int.natCast_dvd_natCast.2 aux_sym_7414).trans (aux_sym_8451 g i j)
include M0 aux_sym_7414
theorem aux_decl_44 {σ : ℂ ≃+* ℂ} (aux_sym_2634 : σ (C.ζ 3) = C.ζ 3) (aux_sym_10683 : σ (C.ζ M) = C.ζ M) {y y' : aux_sym_3583 D.n ℝ} (m : y ∈ D.X) (m' : y' ∈ D.X)
    (e : aux_sym_638 (C.θ M y') = fun i => σ (aux_sym_638 (C.θ M y) i)) : aux_sym_638 (C.θ 3 y') = fun i => σ (aux_sym_638 (C.θ 3 y) i) := by
  obtain ⟨x, u, a, b⟩ := (C.ex M σ M0 aux_sym_7414 aux_sym_10683).1 y m
  have c := (C.ex M σ M0 aux_sym_7414 aux_sym_10683).2 _ _ _ a b
  have B := (C.base M M0 aux_sym_7414).1
  obtain ⟨γ, g, rfl⟩ := (B.sep x c.2.1 y' m').1 (of_complex_lem_926 (B.model.ne x c.2.1) (e.trans (eq_of_ring_hom_complex_lem_67 c).symm))
  rw [eq_of_complex_lem_200 (aux_lem_1605 (aux_sym_5404 C) (aux_sym_10111 aux_sym_7414 g) c.2.1), eq_of_ring_hom_complex_lem_67 ((C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1)]

theorem number_field_complex_le_lem (a : AuxStruct182) (b : AuxStruct44) (aux_sym_5807 : Z.AuxNs4880) : ∃ c : ℝ, ∀ y (k : AuxStruct297) [NumberField k] (η : Fin (C.r M) × Fin (C.r M) → k) ξ,
    (∀ i, (η i : ℂ) = aux_sym_638 (C.θ M y) i) → complexDef_542 C y k ξ → ht η ≤ c * (ht ξ + 1) := by
  classical
  by_contra h
  simp only [not_exists, not_forall] at h
  choose y k aux_sym_1319 η ξ hη hξ h using fun m : ℕ => h m
  have B := (C.base M M0 aux_sym_7414).1
  have m := fun m => (hξ m).1.1
  obtain ⟨⟨c₀, c₁, T⟩, n⟩ := Ultrafilter.eventually_exists_iff.1 (show ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      ∃ p : _ × _ × _, C.θ M (y j) p.1 ≠ 0 ∧ C.θ 3 (y j) p.2.1 ≠ 0 ∧ p.2.2 ∈ C.𝒯 M ∧ ∏ i ∈ p.2.2, C.θ M (y j) i ≠ 0 from
    .of_forall fun j =>
      let ⟨c₀, u⟩ := Function.ne_iff.1 (B.model.ne _ (m j))
      let ⟨c₁, v⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne _ (m j))
      let ⟨T, w⟩ := B.model.aux_sym_4076 _ (m j)
      ⟨(c₀, c₁, T), u, v, w⟩)
  obtain ⟨s, Q, hQ⟩ := aux_sym_9078.AuxNs20.mvpoly_complex_iff_lem_9 {P : MvPolynomial (Fin (C.r M) ⊕ Fin (C.r 3)) ℂ | ∀ e, (∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧
    e ∘ .inl = aux_sym_138 (C.θ M) c₀ x ∧ e ∘ .inr = aux_sym_138 (C.θ 3) c₁ (H.aux_sym_192 D 1 x)) → eval e P = 0}
  obtain ⟨z, l⟩ := (a.k.aux_sym_4465 _ (Subfield.closure (Set.range fun p : _ × _ => (Q p.1).coeff p.2)) (hyperfilter ℕ)
    (fun j => Sum.elim (aux_sym_138 (C.θ M) c₀ (y j)) (aux_sym_138 (C.θ 3) c₁ (y j))) (Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.countable_range _).le_aleph0 le_rfl)))).1
  have zc := (hQ z).1 fun i => (l _ fun d => Subfield.subset_closure ⟨(i, d), rfl⟩).2 (n.mono fun j u =>
    (hQ _).2 (fun P v => v _ ⟨_, m j, u.1, rfl, by rw [aux_sym_1759]; rfl⟩) i)
  obtain ⟨p, p1, p2, aux_sym_838⟩ := aux_lem_18162 B (c₀ := c₀) (aux_sym_1100.map zc .inl fun e ⟨x, u1, aux_sym_8753, aux_sym_10939, _⟩ => ⟨x, u1, aux_sym_8753, aux_sym_10939⟩)
    ⟨T, n.exists.elim fun _ u => u.2.2.1, (prod_lem_103 l T .inl).2 (n.mono fun j u => Finset.prod_ne_zero_iff.2 fun i hi =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 u.2.2.2 i hi) u.1)⟩
  have aux_sym_2364 := eq_of_complex_lem_720 b.cone (b.aux_sym_6753 D).choose aux_lem_20394 (fun γ g => ⟨γ, aux_sym_10111 aux_sym_7414 g, by rw [one_mul, mul_one]⟩) C M0 aux_sym_7414 zc p1 p2 aux_sym_838
  rw [aux_sym_1759] at aux_sym_2364
  have aux_sym_7726 : C.θ 3 p c₁ ≠ 0 := fun e => by
    simpa [aux_sym_138, e] using (congrFun aux_sym_2364 c₁).symm.trans ((aux_lem_14744 l (.inr c₁)).2 (n.mono fun j u => div_self u.2.1))
  choose c hc using fun j => show ∃ c : ℝ, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), aux_sym_9766 (η i (j, c₀)) ≤ c * (ht (ξ i) + 1) by
    obtain ⟨P, P0, e⟩ := (aux_sym_5807 D C M 0 Fin.elim0 c₀ ⟨M0, ⟨1, by simpa using aux_sym_7414, fun i => i.elim0⟩, fun i => i.elim0⟩ p p1 p2).2
      c₁ (.inl j) aux_sym_7726
    choose A hA using fun i => (Algebra.adjoin_range_eq_range_aeval ℚ _).le (P.coeff i).2
    replace hA : ∀ i, aeval (z ∘ .inr) (A i) = P.coeff i := fun i => (congrArg (aeval · _) aux_sym_2364).trans (hA i)
    have l' := fun R : MvPolynomial _ ℚ => aux_sym_5142.1 l (map (algebraMap ℚ _) R)
    simp only [aeval_map_algebraMap] at l'
    obtain ⟨c, hc⟩ := number_field_finset_ne_zero_of_mvpoly_lem a.h0 (fun i => rename (·, c₁) (A i)) P.natDegree
    have ev : ∀ i t, ((aeval (ξ i) (rename (·, c₁) (A t)) : k i) : ℂ) = aeval (aux_sym_138 (C.θ 3) c₁ (y i)) (A t) := fun i t => by
      rw [aeval_rename]
      exact (comp_aeval_apply _ (k i).val _).trans (congrArg (aeval · _) (funext fun u => (hξ i).2 _))
    refine ⟨c, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.2 (mt (l' (rename .inr (A P.natDegree))).2 (by
      rw [aeval_rename, hA]; exact fun u => P0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext u)))),
      (l' (∑ t ∈ Finset.range (P.natDegree + 1), rename .inr (A t) * X (.inl j) ^ t)).1 (by
        simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, hA]
        rw [Polynomial.aeval_eq_sum_range] at e
        exact (congrFun aux_sym_838 j).symm.subst (motive := fun u => ∑ t ∈ _, (P.coeff t : ℂ) * u ^ t = 0) e)] with i u v
    refine hc _ _ _ (fun w => u ?_) (Subtype.ext ?_)
    · rw [aeval_rename, Sum.elim_comp_inr, ← ev, w]
      rfl
    · simp only [map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_comp_inr, ← ev, Sum.elim_inl,
        show aux_sym_138 (C.θ M) c₀ (y i) j = aux_sym_638 (C.θ M (y i)) (j, c₀) from rfl] at v
      push_cast
      simpa only [hη, aeval_rename] using v
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ e : Fin (C.r M) × Fin (C.r M), (c e.1 + c e.2))
  obtain ⟨i, u, v, w⟩ := ((eventually_all.2 hc).and (n.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)))).exists
  refine h i (le_trans ?_ (mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.2 w)) (by linarith [aux_sym_6339 (ξ i)])))
  rw [aux_sym_2832.aux_sym_7288.aux_sym_2880.aux_sym_8026, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [show η i e = η i (e.1, c₀) / η i (e.2, c₀) from Subtype.ext (by
    push_cast; rw [hη, hη, hη]; exact (div_div_div_cancel_right₀ v.1 _ _).symm), add_mul]
  exact (aux_le_lem_5560 _ _).trans (add_le_add (u _) (u _))

omit M0 aux_sym_7414 in
theorem aux_sym_806 (a : AuxStruct182) (b : AuxStruct44) (aux_sym_5807 : Z.AuxNs4880) (aux_sym_2410 : Z.complexDef_82) : complexDef_158 := fun D C M M0 aux_sym_7414 => by
  obtain ⟨c, hc⟩ := number_field_complex_le_lem C M0 aux_sym_7414 a b aux_sym_5807
  obtain ⟨N, aux_sym_3759, hN⟩ := aux_sym_2410 D C M M0 aux_sym_7414
  haveI : NumberField (⊥ : AuxStruct297) := {}
  have := aux_sym_2832.aux_sym_7288.intermediate_field_number_field_of_complex_lem ⊥ (η := ![C.ζ 3, C.ζ M]) (Fin.forall_fin_two.2 ⟨(C.base 3 three_pos dvd_rfl).2, (C.base M M0 aux_sym_7414).2⟩)
  obtain ⟨N', aux_sym_10678, aux_sym_4763⟩ := aux_sym_2832.aux_sym_7288.AuxNs444.aux_sym_4763 (⊥ ⊔ IntermediateField.adjoin ℚ (Set.range ![C.ζ 3, C.ζ M]))
  refine ⟨c, N * N', Nat.mul_pos aux_sym_3759 aux_sym_10678, fun y m k _ η aux_sym_2634 aux_sym_10683 hη => ⟨?_, fun y' m' O v ⟨σ, s, e⟩ => ⟨⟨σ, s, aux_decl_44 C M0 aux_sym_7414
    (aux_sym_4763 O σ (complex_eq_lem_146 O (dvd_mul_left _ _) v) s _ (aux_sym_2832.aux_sym_7288.aux_lem_16176 _ _ 0))
    (aux_sym_4763 O σ (complex_eq_lem_146 O (dvd_mul_left _ _) v) s _ (aux_sym_2832.aux_sym_7288.aux_lem_16176 _ _ 1)) m m' e⟩, ?_⟩⟩⟩
  · have u : ∀ i, aux_sym_638 (C.θ 3 y) i ∈ k := fun i => mem_of_ring_hom_lem_14 a.G k fun σ s => (congrFun (aux_decl_44 C M0 aux_sym_7414 (s _ aux_sym_2634) (s _ aux_sym_10683) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    have w : complexDef_542 C y k fun i => ⟨_, u i⟩ := ⟨⟨m, inferInstance, aux_sym_2634, fun i j => u (i, j)⟩, fun _ => rfl⟩
    exact ⟨_, w, hc y k η _ hη w⟩
  rintro nb ⟨γ, g, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := aux_lem_12891 O ((C.base M M0 aux_sym_7414).1.model.ne x m)
  refine ⟨γ, hN x m γ g O t (complex_eq_lem_146 O (dvd_mul_right _ _) v) nb t1 (fun u => ?_) fun i => ⟨t2 i, ?_⟩, x, rfl, rfl⟩
  · simpa [aux_sym_638, u, t1] using congrFun e (t, t)
  · rw [show aux_sym_138 (C.θ M) t (aux_sym_47 γ x) i = _ from congrFun e (i, t)]
    exact s _ (hη (i, t) ▸ IntermediateField.isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)

end AuxNs1671.aux_sym_6599
