module

public import Proofs.Measure.MeasureFinsetCard2

import Proofs.Finset.FinsetIff3
import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I : Set aux_sym_247))
    (hl : AuxNs2429 Z Z') : ∃ g : auxDef_4947, Renaming g.1 I ∧ aux_decl_574 g Z = Z' := by
  classical
  obtain ⟨g, hg, h_step_25692⟩ :=
    aux_lem_28708 I Z Z' (iff_of_finset_lem_54.1 h) (iff_of_finset_lem_54.1 h') fun c => by
    have h := (aux_sym_1069.aux_sym_4601 h (· = c)).symm.trans
      ((hl c).trans (aux_sym_1069.aux_sym_4601 h' (· = c)))
    rw [aux_sym_10343.aux_sym_297, aux_sym_10343.aux_sym_297, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (h_step_25692 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : aux_sym_1797 → Γ} (h : Loc Z) (h' : Loc Z') (hl : AuxNs2429 Z Z') :
    ∃ g : auxDef_4947, aux_decl_574 g Z = Z' :=
  (aux_sym_1069.finset_exists_lem_9 h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace aux_sym_1069

theorem aux_lem_2523 {Z Y : aux_sym_1797 → Γ} {Z' Y' : aux_sym_1797 → Δ} (h : Loc (aux_sym_352 Z Z')) (h' : Loc (aux_sym_352 Y Y'))
    (hl : AuxNs2429 (aux_sym_352 Z Z') (aux_sym_352 Y Y')) : ∃ g : auxDef_4947, aux_decl_574 g Z = Y ∧ aux_decl_574 g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem aux_ne_lem_247 {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    aux_sym_10343.aux_sym_297 (fun x => f x ≠ f' (e x)) = aux_sym_10343.aux_sym_297 (fun x => f x ∈ A) - aux_sym_10343.aux_sym_297 fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← aux_eq_lem_14022 e (fun x => f' x ∈ f '' _)]
  simp only [aux_sym_10343.aux_sym_297, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end aux_sym_1069

theorem le_of_finset_lem_128 {Z Z' : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I : Set aux_sym_247)) {ε : ℝ}
    (hl : ∀ A : Set Γ, aux_sym_297 (fun ω => Z ω ∈ A) - aux_sym_297 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : auxDef_4947, Renaming g.1 I ∧ aux_sym_297 (fun ω => aux_decl_574 g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := aux_sym_1069.aux_ne_lem_247
    (fun b : aux_sym_1069.finsetDef_426 I => Z (aux_sym_383 I b)) (fun b => Z' (aux_sym_383 I b))
  obtain ⟨g, hg, aux_sym_1561⟩ := aux_eq_lem_11958 I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have h_step_45446 : ∀ ω, aux_sym_9859 I (g.symm ω) = e.symm (aux_sym_9859 I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (aux_sym_1561 _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (aux_sym_297 fun ω => aux_decl_574 ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      aux_sym_297 fun ω => Z (aux_sym_383 I (e.symm (aux_sym_9859 I ω))) ≠ Z' (aux_sym_383 I (aux_sym_9859 I ω)) :=
    aux_sym_1069.aux_eq_lem_4678 fun ω => by
      rw [← h_step_45446, aux_sym_1069.eq_of_finset_lem_437 h, aux_sym_1069.eq_of_finset_lem_437 h']
      exact Iff.rfl
  have hA := hl A
  rw [aux_sym_1069.aux_sym_4601 h (· ∈ A), aux_sym_1069.aux_sym_4601 h' (· ∈ A), ← he,
    ← aux_sym_1069.aux_eq_lem_14022 e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, aux_sym_1069.aux_eq_lem_2616 (of_finset_lem_335 I)
    (fun b => Z (aux_sym_383 I (e.symm b)) ≠ Z' (aux_sym_383 I b))]

theorem aux_lem_23983 [Fintype Γ] {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hE : AuxNs2909 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : auxDef_4947, aux_decl_574 g E = (fun ω => e (Z ω) (E ω)) ∧ aux_decl_574 g Z = Z :=
  let ⟨h_step_42058, h_step_43620⟩ := Indep.aux_sym_4519 hE h e
  aux_sym_1069.aux_lem_2523 (Loc.aux_sym_352 h.1 h.2.1) (Loc.aux_sym_352 h_step_43620.1 h_step_43620.2.1)
    (aux_sym_1069.aux_lem_3397 h h_step_43620 (aux_sym_1069.aux_lem_22646 hE h_step_42058) fun _ => rfl)

theorem Renaming.eq_of_finset_lem_117 {g : auxDef_4947} {I J : Finset aux_sym_247} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z (J : Set aux_sym_247)) : aux_decl_574 g Z = Z :=
  funext fun ω => aux_sym_5944 fun n hn =>
    congrFun (show _ = _ from h.aux_decl_130.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace aux_sym_1069

theorem aux_eq_lem_13566 (τ : ℕ → Equiv.Perm ℕ) (ω : aux_sym_1797) (n : aux_sym_247) :
    (auxDef_4104 τ).symm ω n = ω (auxDef_1269 τ n) := rfl

theorem aux_eq_lem_7160 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n) :
    (auxDef_4104 τ).symm = auxDef_4104 τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [aux_eq_lem_13566]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : aux_sym_247))).symm).symm

theorem of_finset_lem_79 {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, auxDef_1269 τ (auxDef_1269 τ n) = n)
    {S : Finset aux_sym_247} (fix : ∀ n ∉ S, auxDef_1269 τ n = n) : Renaming (auxDef_4104 τ) S := by
  rw [← aux_eq_lem_7160 inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold aux_sym_4249.aux_sym_90
    rw [Setoid.ker_def]
    funext n
    rw [aux_eq_lem_13566]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold aux_sym_4249.aux_sym_3124 at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : auxDef_1269 τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [aux_eq_lem_13566, aux_eq_lem_13566]
    exact congrFun h ⟨_, hmem⟩

end aux_sym_1069

private theorem aux_sym_385 (I : Finset aux_sym_247) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : aux_sym_247 => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : aux_sym_247 => n.2) hn)⟩

private noncomputable def finsetDef_132 (I : Finset aux_sym_247) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem exists_of_finset_lem_7 (I : Finset aux_sym_247) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : auxDef_4947, AuxNs4454 g I (I.image (fun n : aux_sym_247 => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (finsetDef_132 I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [finsetDef_132, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [finsetDef_132, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : aux_sym_247, auxDef_1269 τ (auxDef_1269 τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : aux_sym_247 => (n.1, n.2 + d)) → auxDef_1269 τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show finsetDef_132 I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [finsetDef_132, show ((n.1, n.2) : aux_sym_247) ∉ I from h1, h3, ite_false]
  refine ⟨⟨auxDef_4104 τ, ⟨_, aux_sym_1069.of_finset_lem_79 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show finsetDef_132 I d n.1 n.2 = n.2 + d
  simp only [finsetDef_132, show ((n.1, n.2) : aux_sym_247) ∈ I from hn, ite_true]

theorem AuxNs4454.renaming {g : auxDef_4947} {I I' : Finset aux_sym_247} (h : AuxNs4454 g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ aux_sym_1069.of_finset_lem_79 hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    aux_sym_1069.aux_eq_lem_7160 hτ]

theorem finset_exists_lem_3 (I J : Finset aux_sym_247) :
    ∃ (g : auxDef_4947) (I' : Finset aux_sym_247), Disjoint I' (I ∪ J) ∧ AuxNs4454 g I I' := by
  obtain ⟨N, -, hlt⟩ := aux_sym_385 (I ∪ J)
  obtain ⟨g, hg⟩ := exists_of_finset_lem_7 I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem AuxNs4454.finset_lem {g : auxDef_4947} {I I' J : Finset aux_sym_247} (h : AuxNs4454 g I I') (aux_sym_5952 : Disjoint J (I ∪ I'))
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z ((J ∪ I : Finset aux_sym_247) : Set aux_sym_247)) :
    DependsOn (aux_decl_574 g Z) ((J ∪ I' : Finset aux_sym_247) : Set aux_sym_247) := by
  obtain ⟨τ, hg, -, h_step_5657, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine aux_sym_5944 fun n hn => ?_
  rw [aux_sym_1069.aux_eq_lem_13566, aux_sym_1069.aux_eq_lem_13566]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 aux_sym_5952 hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (h_step_5657 ▸ Finset.mem_image_of_mem _ hn)

private theorem of_finset_lem_97 {g : auxDef_4947} {I I' : Finset aux_sym_247} (h : AuxNs4454 g I I')
    {Z : aux_sym_1797 → Γ} (aux_sym_5944 : DependsOn Z ↑I) : DependsOn (aux_decl_574 g Z) ↑I' := by
  simpa using AuxNs4454.finset_lem h (J := ∅) (by simp) (by simpa using aux_sym_5944)

theorem aux_sym_1069.finset_exists_lem_12 {Z : aux_sym_1797 → Γ} (h : Loc Z) (J : Finset aux_sym_247) :
    ∃ (g : auxDef_4947) (I' : Finset aux_sym_247), Disjoint J I' ∧ DependsOn (aux_decl_574 g Z) (I' : Set aux_sym_247) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := finset_exists_lem_3 I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    of_finset_lem_97 hg hI⟩

theorem AuxNs2970.aux_lem_24768 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α}
    (h : AuxNs2970 Z) : ∃ (g : auxDef_4947) (I : σ → Finset aux_sym_247), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (aux_decl_574 g (Z α)) (I α : Set aux_sym_247) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := aux_sym_385 (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset aux_sym_247 := fun α =>
    (Finset.univ.biUnion K).image fun n : aux_sym_247 => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => exists_of_finset_lem_7 (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have h_step_32633 : ∀ α, DependsOn (aux_decl_574 (g' α) (Z α)) ↑(I α) := fun α => of_finset_lem_97 (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β aux_sym_8036 =>
    Finset.disjoint_left.2 fun x hα hβ => aux_sym_8036 (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := aux_sym_1069.of_finset_lem_367 h_step_32633 hdisj
  have h_step_44515 : AuxNs2429 (fun ω α => Z α ω) (fun ω α => aux_decl_574 (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => aux_sym_1069.aux_lem_28442 (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.aux_decl_151 h.1) (Loc.aux_decl_151 hindep.1) h_step_44515
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : aux_decl_574 g (Z α) = aux_decl_574 (g' α) (Z α)) ▸ h_step_32633 α⟩

end aux_sym_4249.aux_sym_1256
