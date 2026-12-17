module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe5

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (k F) in
def aux_sym_4330 : Submodule F (aux_sym_360 k F → F) where
  carrier := {α | ∃ D, α ∈ aux_sym_7833 D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - aux_sym_3308 k f, fun P => by
        simpa [P.aux_eq_lem_12141 h, aux_eq_lem_1001, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_lem_9395 {D E : aux_sym_4569 k F} {f : F} {α} (hf : f ∈ aux_sym_2217 D) (h : α ∈ aux_sym_7833 E) : f • α ∈ aux_sym_7833 (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [aux_sym_6047 k F] in
theorem aux_le_lem_10698 {D E : aux_sym_4569 k F} (h : D ≤ E) : aux_sym_7833 D ≤ aux_sym_7833 E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem aux_mem_lem_2040 (f : F) : (fun _ => f) ∈ aux_sym_4330 k F := by
  simpa [Pi.smul_def] using (aux_sym_4330 k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def aux_sym_6430 (D : aux_sym_4569 k F) : Submodule k (aux_sym_4330 k F) :=
  (aux_sym_7833 D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((aux_sym_4330 k F).subtype.restrictScalars k)

theorem aux_sym_1025 {D : aux_sym_4569 k F} {α : aux_sym_4330 k F} : α ∈ aux_sym_6430 D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ aux_sym_7833 D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem aux_eq_lem_1165 (D : aux_sym_4569 k F) (P : aux_sym_360 k F) : ∃ e, aux_sym_6430 (D + aux_sym_283 P) = aux_sym_6430 D ⊔ k ∙ e ∧
    aux_sym_284 (D + aux_sym_283 P) = aux_sym_284 D + (if e ∈ aux_sym_6430 D then 1 else 0) := by
  classical
  have aux_sym_6589 : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.exp_ne_zero_lem_2.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ aux_sym_7833 (D + aux_sym_283 P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, aux_sym_6589]
      simp
    · simp [c]
  have sp : ∀ α ∈ aux_sym_7833 (D + aux_sym_283 P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : aux_sym_360 k F → F) ∈ aux_sym_7833 D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.exp_ne_zero_lem_2.2.2
        have := Q.aux_lem_12156 (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, aux_sym_6589, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, aux_sym_6589, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + aux_sym_283 P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (aux_le_lem_10698 le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (aux_sym_1025.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := aux_sym_1025.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (aux_sym_1025.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := aux_le_lem_4985 (D + aux_sym_283 P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := aux_sym_1025.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (aux_le_lem_9854 le) fun e => ?_))
    have : (fun _ => f) ∈ aux_sym_7833 D := e.ge (by simpa using sub_mem he (aux_le_lem_10698 le hf) : (fun _ => f) ∈ aux_sym_7833 (D + aux_sym_283 P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ aux_sym_7833 D) P
    rw [Pi.single_eq_same, aux_sym_6589, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ aux_sym_7833 D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (aux_sym_1025.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem aux_eq_lem_14638 {D : aux_sym_4569 k F} (h : (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1) : aux_sym_6430 D = ⊤ := by
  have a : ∀ (l : Multiset (aux_sym_360 k F)), 0 ≤ (l.map aux_sym_283).sum ∧ aux_sym_6430 (D + (l.map aux_sym_283).sum) = aux_sym_6430 D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : aux_sym_4569 k F) ≤ aux_sym_283 P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (aux_sym_283 P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := aux_eq_lem_1165 (D + (l.map aux_sym_283).sum) P
      have b := aux_eq_lem_5549 (le_add_of_nonneg_right ih.1) h
      have c := aux_eq_lem_5549 ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (aux_sym_283 P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := finsupp_sum_eq_lem_5 n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine aux_sym_1025.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (aux_sym_283 ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using aux_le_lem_10698 le_sup_right hE

theorem finrank_eq_lem_68 (D : aux_sym_4569 k F) : FiniteDimensional k (aux_sym_6430 D).dualAnnihilator ∧
    (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1 + finrank k (aux_sym_6430 D).dualAnnihilator := by
  suffices h : FiniteDimensional k (aux_sym_4330 k F ⧸ aux_sym_6430 D) ∧
      (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1 + finrank k (aux_sym_4330 k F ⧸ aux_sym_6430 D) by
    have := h.1
    have e := (aux_sym_6430 D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (aux_sym_360 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [aux_eq_lem_14638 this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + aux_sym_283 P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := aux_eq_lem_1165 D P
    have q := Submodule.quotientQuotientEquivQuotientSup (aux_sym_6430 D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (aux_sym_6430 D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (aux_sym_6430 D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def aux_sym_9080 (ω : Dual k (aux_sym_4330 k F)) : F →ₗ[k] Dual k (aux_sym_4330 k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem aux_eq_lem_8922 (ω : Dual k (aux_sym_4330 k F)) (f : F) (α) : aux_sym_9080 ω f α = ω (f • α) := rfl

theorem aux_iff_lem_663 {ω : Dual k (aux_sym_4330 k F)} {D : aux_sym_4569 k F} : ω ∈ (aux_sym_6430 D).dualAnnihilator ↔
    (∀ f, ω ⟨_, aux_mem_lem_2040 f⟩ = 0) ∧ ∀ α : aux_sym_4330 k F, α.1 ∈ aux_sym_7833 D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (aux_sym_1025.2 ⟨f, by simp⟩), fun α a =>
    h _ (aux_sym_1025.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := aux_sym_1025.1 a
  simpa [h.1] using h.2 (α - ⟨_, aux_mem_lem_2040 f⟩) hf

theorem aux_mem_lem_1997 {ω : Dual k (aux_sym_4330 k F)} {D B : aux_sym_4569 k F} (h : ω ∈ (aux_sym_6430 D).dualAnnihilator) {f : F}
    (hf : f ∈ aux_sym_2217 B) : aux_sym_9080 ω f ∈ (aux_sym_6430 (D - B)).dualAnnihilator :=
  aux_iff_lem_663.2 ⟨fun g => (aux_iff_lem_663.1 h).1 (f * g), fun α a => (aux_iff_lem_663.1 h).2 _
    (by simpa using aux_lem_9395 hf a)⟩

theorem aux_injective_lem_371 {ω : Dual k (aux_sym_4330 k F)} (h : ω ≠ 0) : Function.Injective (aux_sym_9080 ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [aux_eq_lem_8922, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem aux_eq_lem_13656 {ω ω' : Dual k (aux_sym_4330 k F)} {D : aux_sym_4569 k F} (h : ω ∈ (aux_sym_6430 D).dualAnnihilator)
    (h' : ω' ∈ (aux_sym_6430 D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, aux_sym_9080 ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (aux_sym_360 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * aux_sym_2928 k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((aux_sym_9080 ω ∘ₗ (aux_sym_2217 B).subtype).coprod (aux_sym_9080 ω' ∘ₗ (aux_sym_2217 B).subtype)).codRestrict
    (aux_sym_6430 (D - B)).dualAnnihilator fun x => add_mem (aux_mem_lem_1997 h x.1.2) (aux_mem_lem_1997 h' x.2.2)
  obtain ⟨_, a⟩ := finrank_eq_lem_68 (D - B)
  have b := aux_sym_2536 B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [aux_sym_284, aux_eq_lem_15831 (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, aux_sym_284] at a b ⊢
    omega))
  replace x₁ : aux_sym_9080 ω x.1 + aux_sym_9080 ω' x.2 = 0 := congrArg Subtype.val x₁
  have aux_sym_6713 : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (aux_injective_lem_371 h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, aux_eq_lem_8922, smul_inv_smul₀ aux_sym_6713, smul_smul, LinearMap.zero_apply] at this
  rw [aux_eq_lem_8922, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem linear_map_lem_14 : ∃ (ω : (aux_sym_360 k F → F) →ₗ[k] k) (W : aux_sym_4569 k F), AuxNs688 ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (aux_sym_360 k F) := inferInstance
  obtain ⟨_, a⟩ := finrank_eq_lem_68 (Finsupp.single P (-2) : aux_sym_4569 k F)
  rw [aux_sym_284, aux_eq_lem_15831 (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (aux_sym_6430 (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, aux_sym_4537⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : aux_sym_4569 k F, ω ∈ (aux_sym_6430 D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [aux_eq_lem_14638 (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (aux_sym_4330 k F).restrictScalars k) ω
  have e' : ∀ α : aux_sym_4330 k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, aux_mem_lem_2040 f⟩).trans ((aux_iff_lem_663.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((aux_iff_lem_663.1 hW).2 _ (aux_le_lem_10698 h a))⟩⟩
  refine le_sup_left.trans (aux_eq_lem_13734 le_sup_right (aux_sym_4537 _ ⟨_, aux_iff_lem_663.2 ⟨(aux_iff_lem_663.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ aux_sym_7833 D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (aux_iff_lem_663.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem AuxNs688.aux_decl_273 {ω : (aux_sym_360 k F → F) →ₗ[k] k} {W : aux_sym_4569 k F} (h : AuxNs688 ω W) : AuxNs171 W := fun D => by
  let ω' : Dual k (aux_sym_4330 k F) := ω ∘ₗ (aux_sym_4330 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (aux_sym_6430 E).dualAnnihilator ↔ E ≤ W := fun E => aux_iff_lem_663.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (aux_sym_360 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + aux_sym_283 P)).1 (z ▸ zero_mem _) P
  rw [(finrank_eq_lem_68 D).2, aux_sym_284, (Submodule.equivMapOfInjective _ (aux_injective_lem_371 n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := aux_eq_lem_13656 ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (aux_le_lem_10698 (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · exact zero_mem _
    have := aux_mem_lem_1997 a ((aux_iff_lem_1617 (D := aux_sym_3308 k f) (inv_ne_zero aux_sym_1305)).2 (by
      rw [← aux_lem_28156 (inv_ne_zero aux_sym_1305) aux_sym_1305, inv_mul_cancel₀ aux_sym_1305, alg_hom_iff_lem_55.2 ⟨1, map_one _⟩]))
    rw [show aux_sym_9080 (aux_sym_9080 ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [aux_eq_lem_8922, aux_sym_1305], m] at this
    rw [aux_iff_lem_1617 aux_sym_1305, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using aux_mem_lem_1997 ((m W).2 le_rfl) hf

theorem AuxNs171.aux_sym_377 {W : aux_sym_4569 k F} (h : AuxNs171 W) :
    W.degree = 2 * (aux_sym_2928 k F : ℤ) - 2 ∧ aux_sym_284 W = aux_sym_2928 k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, aux_eq_lem_10696, map_zero] at a
  rw [sub_self, aux_eq_lem_10696] at b
  omega

end aux_sym_6463.V

end
