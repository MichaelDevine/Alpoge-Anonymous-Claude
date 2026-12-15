module
public import Proofs.MatrixLinear.VArtinGaloisMem

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace ArtinGaloisNs1868.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (k F) in
def submoduleDef_132 : Submodule F (CoreArithmeticNs226 k F → F) where
  carrier := {α | ∃ D, α ∈ MatrixLinearNs2008 D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - val_iff_lem_160 k f, fun P => by
        simpa [P.sum_eq_zero_lem_206 h, supp_eq_lem_4, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_le_lem_990 {D E : CoreArithmeticNs1746 k F} {f : F} {α} (hf : f ∈ matrixDef_200 D) (h : α ∈ MatrixLinearNs2008 E) : f • α ∈ MatrixLinearNs2008 (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [CoreArithmeticNs2252 k F] in
theorem artin_galois_le_lem_3802 {D E : CoreArithmeticNs1746 k F} (h : D ≤ E) : MatrixLinearNs2008 D ≤ MatrixLinearNs2008 E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem artin_galois_mem_lem_1016 (f : F) : (fun _ => f) ∈ submoduleDef_132 k F := by
  simpa [Pi.smul_def] using (submoduleDef_132 k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def IsSubmoduleIffPred36 (D : CoreArithmeticNs1746 k F) : Submodule k (submoduleDef_132 k F) :=
  (MatrixLinearNs2008 D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((submoduleDef_132 k F).subtype.restrictScalars k)

theorem submodule_exists_lem_2 {D : CoreArithmeticNs1746 k F} {α : submoduleDef_132 k F} : α ∈ IsSubmoduleIffPred36 D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ MatrixLinearNs2008 D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem artin_galois_exists_lem_70 (D : CoreArithmeticNs1746 k F) (P : CoreArithmeticNs226 k F) : ∃ e, IsSubmoduleIffPred36 (D + IsConvexMeasureExistsPred2 P) = IsSubmoduleIffPred36 D ⊔ k ∙ e ∧
    tensorLiouvilleDef_12 (D + IsConvexMeasureExistsPred2 P) = tensorLiouvilleDef_12 D + (if e ∈ IsSubmoduleIffPred36 D then 1 else 0) := by
  classical
  have core_arithmetic_eq_lem_15176 : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ MatrixLinearNs2008 (D + IsConvexMeasureExistsPred2 P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, core_arithmetic_eq_lem_15176]
      simp
    · simp [c]
  have sp : ∀ α ∈ MatrixLinearNs2008 (D + IsConvexMeasureExistsPred2 P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : CoreArithmeticNs226 k F → F) ∈ MatrixLinearNs2008 D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.artin_galois_ne_zero_lem_570.2.2
        have := Q.schemes_curves_le_lem_178 (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, core_arithmetic_eq_lem_15176, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, core_arithmetic_eq_lem_15176, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + IsConvexMeasureExistsPred2 P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (artin_galois_le_lem_3802 le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (submodule_exists_lem_2.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := submodule_exists_lem_2.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (submodule_exists_lem_2.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := matrix_linear_le_lem_1152 (D + IsConvexMeasureExistsPred2 P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := submodule_exists_lem_2.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (artin_galois_le_lem_3462 le) fun e => ?_))
    have : (fun _ => f) ∈ MatrixLinearNs2008 D := e.ge (by simpa using sub_mem he (artin_galois_le_lem_3802 le hf) : (fun _ => f) ∈ MatrixLinearNs2008 (D + IsConvexMeasureExistsPred2 P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ MatrixLinearNs2008 D) P
    rw [Pi.single_eq_same, core_arithmetic_eq_lem_15176, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ MatrixLinearNs2008 D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (submodule_exists_lem_2.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem artin_galois_le_of_deg_lem_2 {D : CoreArithmeticNs1746 k F} (h : (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1) : IsSubmoduleIffPred36 D = ⊤ := by
  have a : ∀ (l : Multiset (CoreArithmeticNs226 k F)), 0 ≤ (l.map IsConvexMeasureExistsPred2).sum ∧ IsSubmoduleIffPred36 (D + (l.map IsConvexMeasureExistsPred2).sum) = IsSubmoduleIffPred36 D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : CoreArithmeticNs1746 k F) ≤ IsConvexMeasureExistsPred2 P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (IsConvexMeasureExistsPred2 P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := artin_galois_exists_lem_70 (D + (l.map IsConvexMeasureExistsPred2).sum) P
      have b := deg_eq_lem_38 (le_add_of_nonneg_right ih.1) h
      have c := deg_eq_lem_38 ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (IsConvexMeasureExistsPred2 P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := sum_eq_of_deg_lem n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine submodule_exists_lem_2.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (IsConvexMeasureExistsPred2 ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using artin_galois_le_lem_3802 le_sup_right hE

theorem finrank_deg_eq_lem_4 (D : CoreArithmeticNs1746 k F) : FiniteDimensional k (IsSubmoduleIffPred36 D).dualAnnihilator ∧
    (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1 + finrank k (IsSubmoduleIffPred36 D).dualAnnihilator := by
  suffices h : FiniteDimensional k (submoduleDef_132 k F ⧸ IsSubmoduleIffPred36 D) ∧
      (tensorLiouvilleDef_12 D : ℤ) + genus k F = D.degree + 1 + finrank k (submoduleDef_132 k F ⧸ IsSubmoduleIffPred36 D) by
    have := h.1
    have e := (IsSubmoduleIffPred36 D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (CoreArithmeticNs226 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [artin_galois_le_of_deg_lem_2 this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + IsConvexMeasureExistsPred2 P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := artin_galois_exists_lem_70 D P
    have q := Submodule.quotientQuotientEquivQuotientSup (IsSubmoduleIffPred36 D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (IsSubmoduleIffPred36 D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (IsSubmoduleIffPred36 D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def IsCoreArithmeticEqPred2478 (ω : Dual k (submoduleDef_132 k F)) : F →ₗ[k] Dual k (submoduleDef_132 k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem artin_galois_iff_lem_446 (ω : Dual k (submoduleDef_132 k F)) (f : F) (α) : IsCoreArithmeticEqPred2478 ω f α = ω (f • α) := rfl

theorem artin_galois_eq_zero_lem_260 {ω : Dual k (submoduleDef_132 k F)} {D : CoreArithmeticNs1746 k F} : ω ∈ (IsSubmoduleIffPred36 D).dualAnnihilator ↔
    (∀ f, ω ⟨_, artin_galois_mem_lem_1016 f⟩ = 0) ∧ ∀ α : submoduleDef_132 k F, α.1 ∈ MatrixLinearNs2008 D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (submodule_exists_lem_2.2 ⟨f, by simp⟩), fun α a =>
    h _ (submodule_exists_lem_2.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := submodule_exists_lem_2.1 a
  simpa [h.1] using h.2 (α - ⟨_, artin_galois_mem_lem_1016 f⟩) hf

theorem artin_galois_mem_lem_986 {ω : Dual k (submoduleDef_132 k F)} {D B : CoreArithmeticNs1746 k F} (h : ω ∈ (IsSubmoduleIffPred36 D).dualAnnihilator) {f : F}
    (hf : f ∈ matrixDef_200 B) : IsCoreArithmeticEqPred2478 ω f ∈ (IsSubmoduleIffPred36 (D - B)).dualAnnihilator :=
  artin_galois_eq_zero_lem_260.2 ⟨fun g => (artin_galois_eq_zero_lem_260.1 h).1 (f * g), fun α a => (artin_galois_eq_zero_lem_260.1 h).2 _
    (by simpa using artin_galois_le_lem_990 hf a)⟩

theorem inj_exists_lem_52 {ω : Dual k (submoduleDef_132 k F)} (h : ω ≠ 0) : Function.Injective (IsCoreArithmeticEqPred2478 ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [artin_galois_iff_lem_446, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem artin_galois_exists_lem_858 {ω ω' : Dual k (submoduleDef_132 k F)} {D : CoreArithmeticNs1746 k F} (h : ω ∈ (IsSubmoduleIffPred36 D).dualAnnihilator)
    (h' : ω' ∈ (IsSubmoduleIffPred36 D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, IsCoreArithmeticEqPred2478 ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (CoreArithmeticNs226 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * genus k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((IsCoreArithmeticEqPred2478 ω ∘ₗ (matrixDef_200 B).subtype).coprod (IsCoreArithmeticEqPred2478 ω' ∘ₗ (matrixDef_200 B).subtype)).codRestrict
    (IsSubmoduleIffPred36 (D - B)).dualAnnihilator fun x => add_mem (artin_galois_mem_lem_986 h x.1.2) (artin_galois_mem_lem_986 h' x.2.2)
  obtain ⟨_, a⟩ := finrank_deg_eq_lem_4 (D - B)
  have b := schemes_curves_prop_lem_330 B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, tensorLiouvilleDef_12] at a b ⊢
    omega))
  replace x₁ : IsCoreArithmeticEqPred2478 ω x.1 + IsCoreArithmeticEqPred2478 ω' x.2 = 0 := congrArg Subtype.val x₁
  have matrixLinearDef_936 : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (inj_exists_lem_52 h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, artin_galois_iff_lem_446, smul_inv_smul₀ matrixLinearDef_936, smul_smul, LinearMap.zero_apply] at this
  rw [artin_galois_iff_lem_446, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem artin_galois_mem_lem_860 : ∃ (ω : (CoreArithmeticNs226 k F → F) →ₗ[k] k) (W : CoreArithmeticNs1746 k F), ArtinGaloisNs196 ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (CoreArithmeticNs226 k F) := inferInstance
  obtain ⟨_, a⟩ := finrank_deg_eq_lem_4 (Finsupp.single P (-2) : CoreArithmeticNs1746 k F)
  rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (IsSubmoduleIffPred36 (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := matrix_linear_eq_lem_5728 (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, IsMatrixLinearLePred76⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : CoreArithmeticNs1746 k F, ω ∈ (IsSubmoduleIffPred36 D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [artin_galois_le_of_deg_lem_2 (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (submoduleDef_132 k F).restrictScalars k) ω
  have e' : ∀ α : submoduleDef_132 k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, artin_galois_mem_lem_1016 f⟩).trans ((artin_galois_eq_zero_lem_260.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((artin_galois_eq_zero_lem_260.1 hW).2 _ (artin_galois_le_lem_3802 h a))⟩⟩
  refine le_sup_left.trans (artin_galois_eq_of_deg_lem_12 le_sup_right (IsMatrixLinearLePred76 _ ⟨_, artin_galois_eq_zero_lem_260.2 ⟨(artin_galois_eq_zero_lem_260.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ MatrixLinearNs2008 D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (artin_galois_eq_zero_lem_260.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem ArtinGaloisNs196.abelianHeightsDef_12 {ω : (CoreArithmeticNs226 k F → F) →ₗ[k] k} {W : CoreArithmeticNs1746 k F} (h : ArtinGaloisNs196 ω W) : LinearRecurrenceNs6 W := fun D => by
  let ω' : Dual k (submoduleDef_132 k F) := ω ∘ₗ (submoduleDef_132 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (IsSubmoduleIffPred36 E).dualAnnihilator ↔ E ≤ W := fun E => artin_galois_eq_zero_lem_260.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (CoreArithmeticNs226 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + IsConvexMeasureExistsPred2 P)).1 (z ▸ zero_mem _) P
  rw [(finrank_deg_eq_lem_4 D).2, tensorLiouvilleDef_12, (Submodule.equivMapOfInjective _ (inj_exists_lem_52 n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := artin_galois_exists_lem_858 ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (artin_galois_le_lem_3802 (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
    · exact zero_mem _
    have := artin_galois_mem_lem_986 a ((artin_galois_iff_lem_658 (D := val_iff_lem_160 k f) (inv_ne_zero linear_recurrence_eq_lem_96)).2 (by
      rw [← witt_subspace_ne_zero_lem_262 (inv_ne_zero linear_recurrence_eq_lem_96) linear_recurrence_eq_lem_96, inv_mul_cancel₀ linear_recurrence_eq_lem_96, artin_galois_iff_lem_718.2 ⟨1, map_one _⟩]))
    rw [show IsCoreArithmeticEqPred2478 (IsCoreArithmeticEqPred2478 ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [artin_galois_iff_lem_446, linear_recurrence_eq_lem_96], m] at this
    rw [artin_galois_iff_lem_658 linear_recurrence_eq_lem_96, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using artin_galois_mem_lem_986 ((m W).2 le_rfl) hf

theorem LinearRecurrenceNs6.deg_ne_lem {W : CoreArithmeticNs1746 k F} (h : LinearRecurrenceNs6 W) :
    W.degree = 2 * (genus k F : ℤ) - 2 ∧ tensorLiouvilleDef_12 W = genus k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, artin_galois_eq_lem_6714, map_zero] at a
  rw [sub_self, artin_galois_eq_lem_6714] at b
  omega

end ArtinGaloisNs1868.V

end
