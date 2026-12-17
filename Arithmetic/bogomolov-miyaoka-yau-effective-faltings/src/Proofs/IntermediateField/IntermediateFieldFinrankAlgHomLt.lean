import Proofs.Finsupp.ExpFinsuppIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2651
open aux_sym_6463.V aux_sym_6463.V.IntermediateFieldValuationNs10 IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [aux_sym_6047 k F]

theorem alg_hom_finset_lt_lem_2 (hH : AuxNs99.auxDef_13867) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : aux_sym_360 k F, P.1 (x - algebraMap k F a) < 1 → P.aux_sym_61 (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have h_step_31037 : Transcendental k (x - algebraMap k F a) := (aux_lem_11301 (AuxNs4528.mk hx) a).tr
  have aux_sym_3129 : x - algebraMap k F a ≠ 0 := fun e => h_step_31037 (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : aux_sym_360 k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((aux_lem_573 x0).subset fun P h => ne_of_gt h).union (aux_lem_6398 hx T.finite_toSet)
  have hZ' : ∀ P : aux_sym_360 k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.aux_sym_4299, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.aux_eq_zero_lem_1553 c)
    simpa [e] using P.aux_lem_12156 this
  set Z := (aux_sym_3308 k (x - algebraMap k F a))⁺.support
  have aux_sym_5944 : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, aux_eq_lem_1001, Finsupp.zero_apply,
      ← P.aux_lem_281 aux_sym_3129]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, aux_sym_5944, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [aux_sym_5944, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.aux_eq_zero_lem_1553 h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have aux_sym_6010 : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.aux_sym_61 (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have aux_sym_1112 : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [aux_decl_76 m1 aux_sym_1112, ← finrank_eq_lem_89 h_step_31037]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, aux_eq_lem_1001, Finsupp.zero_apply]
    have := (P.aux_lem_281 aux_sym_3129).2 ((aux_sym_5944 P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.aux_sym_61 (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, aux_sym_6010, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.aux_lem_281 aux_sym_3129).2 ((aux_sym_5944 Q).1 hQ); omega).1 h1 P ((aux_sym_5944 P).2 hP)
  omega

end aux_sym_5167.AuxNs99.AuxNs2651
