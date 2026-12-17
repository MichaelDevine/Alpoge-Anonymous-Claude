import Proofs.General.AuxLemmas1392

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.Indep
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_5167.E.AuxNs96

def aux_sym_7916 (I : Finset aux_sym_247) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) (ω : aux_sym_1797) : aux_sym_1797 :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

theorem eq_of_finset_lem_118 (I : Finset aux_sym_247) (ω : aux_sym_1797) : aux_sym_7916 I (aux_sym_9859 I ω) ω = ω :=
  funext fun n => by
    unfold aux_sym_7916
    split_ifs with h
    · rfl
    · rfl

theorem eq_of_finset_lem_55 {I : Finset aux_sym_247} {t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))} {ω : aux_sym_1797}
    (h : aux_sym_9859 I ω = t) :
    aux_sym_7916 I t ω = ω := h ▸ eq_of_finset_lem_118 I ω

theorem of_finset_lem_161 {Γ : Type} {E : aux_sym_1797 → Γ} {I K : Finset aux_sym_247}
    (hE : DependsOn E ((I ∪ K : Finset aux_sym_247) : Set aux_sym_247))
    (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    DependsOn (fun ω => E (aux_sym_7916 I t ω)) (K : Set aux_sym_247) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold aux_sym_7916
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

theorem lt_of_finset_lem_22 (I : Finset aux_sym_247) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))) :
    0 < aux_sym_297 (fun ω => aux_sym_9859 I ω = t) :=
  aux_sym_1069.aux_lt_lem_964 ((aux_sym_1069.of_finset_lem_390 I).comp (· = t)) (ω := aux_sym_383 I t)
      (aux_sym_1069.eq_of_finset_lem_205 I t)

theorem aux_lem_18341 : finsetDef_385 := by
  intro Γ E I K K' g h_step_5758 h_step_48209 h_step_32633 hex hind
  classical
  have hIK : Disjoint I K := h_step_5758.mono_right Finset.subset_union_left
  have h_step_22154 : aux_decl_574 g (aux_sym_9859 I) = aux_sym_9859 I :=
    aux_sym_1256.Renaming.eq_of_finset_lem_117 (aux_sym_1256.AuxNs4454.renaming hex).1 h_step_5758.symm
        (aux_sym_1069.of_finset_lem_354 I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      DependsOn (fun ω => E (aux_sym_7916 I t ω) = b) (K : Set aux_sym_247) := fun b t =>
    aux_sym_1069.aux_lem_12682 (of_finset_lem_161 h_step_32633 t) (aux_sym_1069.aux_lem_24822 _ (· = b))
  have h_step_47838 : ∀ (a : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      DependsOn (aux_decl_574 g fun ω => E (aux_sym_7916 I t ω) = a) (K' : Set aux_sym_247) := fun a t => by
    have := aux_sym_1256.AuxNs4454.finset_lem hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (aux_sym_7916 I t ω) = a) (by rw [Finset.empty_union]; exact hB a t)
    rw [Finset.empty_union] at this
    exact this
  have h_step_10031 : ∀ t : (n : I) → Fin (AuxClass.size (n : aux_sym_247)),
      DependsOn (fun ω => aux_sym_9859 I ω = t) (I : Set aux_sym_247) := fun t =>
    aux_sym_1069.aux_lem_12682 (aux_sym_1069.of_finset_lem_354 I)
        (aux_sym_1069.aux_lem_24822 _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      aux_sym_297 (fun ω => E (aux_sym_7916 I t ω) = b) = aux_sym_297 (fun ω => E ω = b) := fun b t => by
    have h1 : aux_sym_297 (fun ω => E ω = b ∧ aux_sym_9859 I ω = t) =
        aux_sym_297 (fun ω => E ω = b) * aux_sym_297 (fun ω => aux_sym_9859 I ω = t) :=
      hind.2.2 b t
    have h2 : aux_sym_297 (fun ω => E ω = b ∧ aux_sym_9859 I ω = t) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t) * aux_sym_297 (fun ω => E (aux_sym_7916 I t ω) = b) := by
      rw [← aux_sym_1069.eq_of_finset_lem_208 (h_step_10031 t) (hB b t) hIK]
      exact aux_sym_1069.aux_eq_lem_4678 fun ω => ⟨fun ⟨e, x⟩ => ⟨x, by rw [eq_of_finset_lem_55 x]; exact e⟩,
        fun ⟨x, e⟩ => ⟨by rw [eq_of_finset_lem_55 x] at e; exact e, x⟩⟩
    exact mul_left_cancel₀ (lt_of_finset_lem_22 I t).ne' (h2.symm.trans (h1.trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (AuxClass.size (n : aux_sym_247))),
      aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t) * (aux_sym_297 (fun ω => E ω = a) * aux_sym_297 (fun ω => E ω = b)) :=
                 fun a b t => by
    have h_step_24653 : DependsOn (fun ω => E (aux_sym_7916 I t ω) = b ∧ aux_decl_574 g (fun ω => E (aux_sym_7916 I t ω) = a) ω)
        ((K ∪ K' : Finset aux_sym_247) : Set aux_sym_247) := fun ω ω' e =>
      congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
        (h_step_47838 a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have e1 : aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) =
        aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (E (aux_sym_7916 I t ω) = b ∧ aux_decl_574 g (fun ω => E (aux_sym_7916 I t ω) = a) ω)) := by
      refine aux_sym_1069.aux_eq_lem_4678 fun ω => and_congr_right fun x => ?_
      have x' : aux_sym_9859 I (g.1.symm ω) = t := (congrFun h_step_22154 ω).trans x
      have s1 : (aux_decl_574 g E ω = a) ↔ aux_decl_574 g (fun ω => E (aux_sym_7916 I t ω) = a) ω := by
        show E (g.1.symm ω) = a ↔ E (aux_sym_7916 I t (g.1.symm ω)) = a
        rw [eq_of_finset_lem_55 x']
      rw [s1, eq_of_finset_lem_55 x, and_comm]
    rw [e1, aux_sym_1069.eq_of_finset_lem_208 (h_step_10031 t) h_step_24653 h_step_5758,
      aux_sym_1069.eq_of_finset_lem_208 (hB b t) (h_step_47838 a t) h_step_48209.symm,
      aux_eq_lem_7317 g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (aux_sym_297 fun ω => E ω = b)]
  have h_step_46249 : ∀ a b : Γ, Loc (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) := fun a b =>
    ((hind.1.aux_decl_574 g).aux_sym_352 hind.1).comp fun x => x.1 = a ∧ x.2 = b
  have aux_sym_9001 : ∀ a b : Γ, aux_sym_297 (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) =
      aux_sym_297 (fun ω => E ω = a) * aux_sym_297 (fun ω => E ω = b) := fun a b => by
    rw [← aux_sym_1069.sum_eq_of_finset_lem_43 (aux_sym_1069.of_finset_lem_390 I) (h_step_46249 a b)
        (s := Finset.univ) fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      aux_sym_1069.sum_eq_lem_669 (aux_sym_1069.of_finset_lem_390 I) fun _ => Finset.mem_univ _, one_mul]
  have aux_sym_6909 : ∀ a : Γ, aux_sym_297 (fun ω => aux_decl_574 g E ω = a) = aux_sym_297 (fun ω => E ω = a) := fun a =>
    aux_eq_lem_7317 g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.aux_decl_574 g, hind.1, fun a b => by rw [aux_sym_9001, aux_sym_6909]⟩,
    (hind.1.aux_decl_574 g).aux_sym_352 hind.1, aux_sym_1069.of_finset_lem_390 I, fun c t => ?_⟩
  obtain ⟨a, b⟩ := c
  have e2 : aux_sym_297 (fun ω => aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E ω = (a, b) ∧ aux_sym_9859 I ω = t) =
      aux_sym_297 (fun ω => aux_sym_9859 I ω = t ∧ (aux_decl_574 g E ω = a ∧ E ω = b)) :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => by rw [Prod.ext_iff, and_comm]
  have aux_sym_7858 : aux_sym_297 (fun ω => aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E ω = (a, b)) =
      aux_sym_297 (fun ω => aux_decl_574 g E ω = a ∧ E ω = b) :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => Prod.ext_iff
  rw [e2, aux_sym_7858, triple, aux_sym_9001, mul_comm]

theorem aux_lem_10865 : distDef_14 := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have l : AuxNs2429 (aux_decl_574 g E) (aux_decl_574 g' E) := fun c =>
    (aux_sym_1069.aux_lem_28442 h1.2.1 g c).trans (aux_sym_1069.aux_lem_28442 h1.2.1 g' c).symm
  obtain ⟨γ, h_step_33313, h_step_49831⟩ := aux_sym_1069.aux_lem_2523 (h1.1.aux_sym_352 h1.2.1) (h2.1.aux_sym_352 h2.2.1)
    (aux_sym_1069.aux_lem_3397 h1 h2 l fun _ => rfl)
  have hw : γ • w = w := hfix γ h_step_49831
  have hk : aux_decl_574 (g'⁻¹ * γ * g) E = E := by
    funext ω
    have := congrFun h_step_33313 (g'.1 ω)
    show E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine this.trans ?_
    show E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hk' : (g'⁻¹ * γ * g) • w = w := hfix _ hk
  have h_step_9361 : γ • (g • w) = g' • w := by
    have := congrArg (g' • ·) hk'
    simpa [mul_smul] using this
  calc dist w (g • w) = dist (γ • w) (γ • (g • w)) := (dist_smul γ w (g • w)).symm
    _ = dist w (g' • w) := by rw [hw, h_step_9361]

theorem aux_lem_16655 : auxDef_10735 := fun _ _ => aux_lem_18341

theorem aux_lem_30763 : auxDef_13549 := fun _ _ => aux_lem_10865

end aux_sym_5167.E.AuxNs96.aux_sym_8188.Indep
