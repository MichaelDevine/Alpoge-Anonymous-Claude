import Proofs.Metric.ZmodDistSqrt2

noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.aux_sym_1256

private def finsetDef_380 (I : Finset aux_sym_247) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) (ω : aux_sym_1797) :
    aux_sym_1797 :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem eq_of_finset_lem_445 {I : Finset aux_sym_247} {t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))}
    {ω : aux_sym_1797} (h : aux_sym_9859 I ω = t) : finsetDef_380 I t ω = ω := by
  subst h
  funext n
  unfold finsetDef_380
  split_ifs <;> rfl

private theorem of_finset_lem_359 {Γ : Type} {E : aux_sym_1797 → Γ} {I K : Finset aux_sym_247}
    (hE : DependsOn E ((I ∪ K : Finset aux_sym_247) : Set aux_sym_247))
    (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    DependsOn (fun ω => E (finsetDef_380 I t ω)) (K : Set aux_sym_247) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold finsetDef_380
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem lt_of_finset_lem_9 (I : Finset aux_sym_247) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    0 < aux_sym_297 (fun ω => aux_sym_9859 I ω = t) :=
  aux_sym_1069.aux_lt_lem_964 ((aux_sym_1069.of_finset_lem_390 I).comp (· = t)) (ω := aux_sym_383 I t)
    (aux_sym_1069.eq_of_finset_lem_205 I t)

theorem aux_lem_3848 : finsetDef_47 := by
  intro Γ E I K K' g h_step_5758 h_step_48209 h_step_32633 hex hind
  classical
  have hIK : Disjoint I K := h_step_5758.mono_right Finset.subset_union_left
  have h_step_13974 : aux_decl_574 g (aux_sym_9859 I) = aux_sym_9859 I :=
    Renaming.eq_of_finset_lem_117 (AuxNs4454.renaming hex).1 h_step_5758.symm (aux_sym_1069.of_finset_lem_354 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      DependsOn (fun ω => E (finsetDef_380 I t ω) = b) (K : Set aux_sym_247) := fun b t =>
    aux_sym_1069.aux_lem_12682 (of_finset_lem_359 h_step_32633 t)
      (aux_sym_1069.aux_lem_24822 _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      DependsOn (aux_decl_574 g fun ω => E (finsetDef_380 I t ω) = a) (K' : Set aux_sym_247) := fun a t => by
    simpa using AuxNs4454.finset_lem hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (finsetDef_380 I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (AuxClass.size (n : aux_sym_247)),
      DependsOn (fun ω => aux_sym_9859 I ω = t) (I : Set aux_sym_247) := fun t =>
    aux_sym_1069.aux_lem_12682 (aux_sym_1069.of_finset_lem_354 I)
      (aux_sym_1069.aux_lem_24822 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      aux_sym_297 (fun ω => E (finsetDef_380 I t ω) = b) = aux_sym_297 (fun ω => E ω = b) := fun b t => by
    have h : aux_sym_297 (fun ω => E ω = b ∧ aux_sym_9859 I ω = t) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t) * aux_sym_297 (fun ω => E (finsetDef_380 I t ω) = b) := by
      rw [← aux_sym_1069.eq_of_finset_lem_208 (hT t) (hB b t) hIK]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [eq_of_finset_lem_445 x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [eq_of_finset_lem_445 x] at e, x⟩⟩
    exact mul_left_cancel₀ (lt_of_finset_lem_9 I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t) * (aux_sym_297 (fun ω => E ω = a) * aux_sym_297 (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (finsetDef_380 I t ω) = b ∧
        aux_decl_574 g (fun ω => E (finsetDef_380 I t ω) = a) ω) ((K ∪ K' : Finset aux_sym_247) : Set aux_sym_247) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have aux_sym_4698 : aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧
          (E (finsetDef_380 I t ω) = b ∧ aux_decl_574 g (fun ω => E (finsetDef_380 I t ω) = a) ω)) := by
      refine aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_right fun x => ?_
      have x' : aux_sym_9859 I (g.1.symm ω) = t := (congrFun h_step_13974 ω).trans x
      have hg : (aux_decl_574 g E ω = a) ↔ aux_decl_574 g (fun ω => E (finsetDef_380 I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (finsetDef_380 I t (g.1.symm ω)) = a
        rw [eq_of_finset_lem_445 x']
      rw [hg, eq_of_finset_lem_445 x, and_comm]
    rw [aux_sym_4698, aux_sym_1069.eq_of_finset_lem_208 (hT t) hKK' h_step_5758,
      aux_sym_1069.eq_of_finset_lem_208 (hB b t) (hgB a t) h_step_48209.symm,
      aux_eq_lem_7317 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (aux_sym_297 fun ω => E ω = b)]
  have aux_sym_9001 : ∀ a b : Γ, aux_sym_297 (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) =
      aux_sym_297 (fun ω => E ω = a) * aux_sym_297 (fun ω => E ω = b) := fun a b => by
    have h_step_46249 : Loc (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) :=
      ((hind.1.aux_decl_574 g).aux_sym_352 hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← aux_sym_1069.sum_eq_of_finset_lem_43 (aux_sym_1069.of_finset_lem_390 I) h_step_46249 (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      aux_sym_1069.sum_eq_lem_669 (aux_sym_1069.of_finset_lem_390 I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, aux_sym_297 (fun ω => aux_decl_574 g E ω = a) = aux_sym_297 (fun ω => E ω = a) := fun a =>
    aux_eq_lem_7317 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.aux_decl_574 g, hind.1, fun a b => by rw [aux_sym_9001, law]⟩,
    (hind.1.aux_decl_574 g).aux_sym_352 hind.1, aux_sym_1069.of_finset_lem_390 I, fun ⟨a, b⟩ t => ?_⟩
  have h_step_16059 : aux_sym_297 (fun ω => aux_sym_352 (aux_decl_574 g E) E ω = (a, b) ∧ aux_sym_9859 I ω = t) =
      aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => by rw [Prod.ext_iff, and_comm]
  have h_step_35505 : aux_sym_297 (fun ω => aux_sym_352 (aux_decl_574 g E) E ω = (a, b)) =
      aux_sym_297 (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => Prod.ext_iff
  rw [h_step_16059, h_step_35505, triple, aux_sym_9001, mul_comm]

theorem aux_lem_6849 : distDef_22 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : AuxNs2429 (aux_decl_574 g E) (aux_decl_574 g' E) := fun c =>
    (aux_sym_1069.aux_lem_28442 h1.2.1 g c).trans (aux_sym_1069.aux_lem_28442 h1.2.1 g' c).symm
  obtain ⟨γ, hγ, h_step_26225⟩ := aux_sym_1069.aux_lem_2523 (h1.1.aux_sym_352 h1.2.1) (h2.1.aux_sym_352 h2.2.1)
    (aux_sym_1069.aux_lem_3397 h1 h2 law fun _ => rfl)
  have hk : aux_decl_574 (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have h_step_9361 : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ h_step_26225, h_step_9361]

end aux_sym_4781.AuxNs114
