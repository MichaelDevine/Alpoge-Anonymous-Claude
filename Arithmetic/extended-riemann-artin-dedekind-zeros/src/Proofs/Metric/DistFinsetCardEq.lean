module
public import Proofs.Finset.FinsetDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs207.AuxNs1194
open aux_sym_4249 aux_sym_4249.aux_sym_1256

section Metric

variable {X : Type} [MetricSpace X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]

theorem dist_eq_lem_146 (c : auxDef_4947) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem dist_le_lem_232 (ς b : auxDef_4947) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, dist_eq_lem_146]; ring

theorem dist_le_lem_50 (π c : auxDef_4947) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, dist_eq_lem_146]; ring

end Metric

section AuxNs1531

def top (F : Finset aux_sym_247) : ℕ := F.sup (fun m : aux_sym_247 => m.2) + 1

theorem of_finset_lem_277 {F : Finset aux_sym_247} {n : aux_sym_247} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : aux_sym_247 => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def aux_sym_3546 (F : Finset aux_sym_247) (s : ℕ) (α : G) : aux_sym_247 := (s, top F + (Fintype.equivFin G α : ℕ))

def finsetDef_342 (G : Type) [Fintype G] (F : Finset aux_sym_247) (s : ℕ) : Finset aux_sym_247 :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : aux_sym_247)

def aux_sym_5829 (F : Finset aux_sym_247) (n : aux_sym_247) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem eq_of_finset_lem_82 (F : Finset aux_sym_247) (s : ℕ) (α : G) : aux_sym_5829 F (aux_sym_3546 F s α) = α := by
  unfold aux_sym_5829 aux_sym_3546
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem mem_of_finset_lem_116 (F : Finset aux_sym_247) (s : ℕ) (α : G) : aux_sym_3546 F s α ∈ finsetDef_342 G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem of_finset_lem_300 (F : Finset aux_sym_247) (s : ℕ) (α : G) : aux_sym_3546 F s α ∉ F :=
  of_finset_lem_277 (by simp [aux_sym_3546])

omit [AddCommGroup G] in
theorem eq_of_finset_lem_9 {F : Finset aux_sym_247} {s : ℕ} {n : aux_sym_247} (h : n ∈ finsetDef_342 G F s) : ∃ α : G, aux_sym_3546 F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem of_finset_lem_127 {F : Finset aux_sym_247} {s : ℕ} {n : aux_sym_247} (h : n ∈ finsetDef_342 G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := eq_of_finset_lem_9 h
  exact of_finset_lem_300 F s α

omit [AddCommGroup G] in
theorem eq_of_finset_lem_331 {F : Finset aux_sym_247} {s : ℕ} {n : aux_sym_247} (h : n ∈ finsetDef_342 G F s) : AuxClass.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := eq_of_finset_lem_9 h
  rfl

end AuxNs1531

section AuxNs972

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset aux_sym_247) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def auxDef_4477 (n : aux_sym_247) (hn : AuxClass.size n = s + 2) : Fin (AuxClass.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def aux_sym_5124 (ω : aux_sym_1797) (α : G) : Q := auxDef_4477 s hs (aux_sym_3546 F s α) rfl (ω (aux_sym_3546 F s α))

def aux_sym_777 (x : G) (n : aux_sym_247) : Equiv.Perm (Fin (AuxClass.size n)) :=
  if h : n ∈ finsetDef_342 G F s then (auxDef_4477 s hs n (eq_of_finset_lem_331 h)).symm.permCongr (Equiv.mulRight (hf (x - aux_sym_5829 F n)))
  else 1

theorem aux_eq_lem_7302 (x : G) {n : aux_sym_247} (h : n ∉ finsetDef_342 G F s) : aux_sym_777 F s hs hf x n = 1 := dif_neg h

def aux_sym_4519 (a : aux_sym_1797 → G) (ha : ∀ ω ω', (∀ n ∉ finsetDef_342 G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm aux_sym_1797 :=
  aux_sym_4323 (finsetDef_342 G F s) (fun ω => aux_sym_777 F s hs hf (a ω)) (fun _ _ hn => aux_eq_lem_7302 F s hs hf _ hn)
    (fun ω ω' h => congrArg (aux_sym_777 F s hs hf) (ha ω ω' h))

variable {a : aux_sym_1797 → G} {ha : ∀ ω ω', (∀ n ∉ finsetDef_342 G F s, ω n = ω' n) → a ω = a ω'}

theorem aux_eq_lem_3516 (ω : aux_sym_1797) (n : aux_sym_247) : aux_sym_4519 F s hs hf a ha ω n = aux_sym_777 F s hs hf (a ω) n (ω n) := rfl

theorem aux_eq_lem_636 (ω : aux_sym_1797) (n : aux_sym_247) :
    (aux_sym_4519 F s hs hf a ha).symm ω n = (aux_sym_777 F s hs hf (a ω) n).symm (ω n) := rfl

theorem aux_eq_lem_16615 (ω : aux_sym_1797) {n : aux_sym_247} (h : n ∉ finsetDef_342 G F s) : aux_sym_4519 F s hs hf a ha ω n = ω n :=
  aux_eq_lem_6747 ω h

theorem aux_eq_lem_15388 (ω : aux_sym_1797) (α : G) :
    aux_sym_5124 F s hs (aux_sym_4519 F s hs hf a ha ω) α = aux_sym_5124 F s hs ω α * hf (a ω - α) := by
  simp only [aux_sym_5124, aux_eq_lem_3516, aux_sym_777, dif_pos (mem_of_finset_lem_116 F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, eq_of_finset_lem_82]

theorem aux_eq_lem_15861 {ω ω' : aux_sym_1797} (h : ∀ n ∈ finsetDef_342 G F s, ω n = ω' n) : aux_sym_5124 (G := G) F s hs ω = aux_sym_5124 F s hs ω' := by
  funext α
  unfold aux_sym_5124
  rw [h _ (mem_of_finset_lem_116 F s α)]

end AuxNs972

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem aux_eq_lem_93 {I J I' : Finset aux_sym_247} (hIJ : Disjoint I J) (h_step_336 : Disjoint I I') (h_step_51763 : Disjoint J I')
    {T : aux_sym_1797 → Γ} (hT : (aux_sym_788.aux_decl_51 I).Is T) {A : aux_sym_1797 → G} (h_step_37372 : DependsOn A (J : Set aux_sym_247)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : auxDef_4947} (h_step_43546 : Renaming ς.1 (I ∪ J))
    (h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (T ω)) {g : auxDef_4947} (hg : AuxNs3957 g I I') :
    ∃ π b : auxDef_4947, (∃ S : Finset aux_sym_247, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset aux_sym_247, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (finsetDef_96 I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (finsetDef_96 I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.aux_eq_lem_14396, Subsingleton.elim (aux_sym_5108 hg ω) 1]
      exact eq_of_finset_lem_255 I' ω
    refine ⟨1, 1, ⟨∅, Renaming.aux_sym_62 _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.aux_sym_62 _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (finsetDef_96 I')) :=
    ⟨Fintype.card (Equiv.Perm (finsetDef_96 I')) - 2, by omega⟩
  set F : Finset aux_sym_247 := I ∪ J ∪ I'
  set K : Finset aux_sym_247 := finsetDef_342 G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => of_finset_lem_127 hn (by simp [F, h])
  have h_step_24797 : ∀ n ∈ K, n ∉ J := fun n hn h => of_finset_lem_127 hn (by simp [F, h])
  have h_step_18270 : ∀ n ∈ K, n ∉ I' := fun n hn h => of_finset_lem_127 hn (by simp [F, h])
  have h_step_45446 : DependsOn T (I : Set aux_sym_247) := aux_sym_1069.aux_sym_10659 hT
  have aux_sym_5181 : Setoid.ker T = aux_sym_3124 I := aux_sym_1069.iff_of_finset_lem_31.1 hT
  let hf : G → Equiv.Perm (finsetDef_96 I') := fun x => if h : ∃ ω, ι (T ω) = x then aux_sym_5108 hg h.choose else 1
  have aux_sym_6982 : ∀ ω, hf (ι (T ω)) = aux_sym_5108 hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.aux_eq_lem_8920
    have e : T hex.choose = T ω := hι hex.choose_spec
    have aux_sym_875 : (aux_sym_3124 I) hex.choose ω := by
      rw [← aux_sym_5181]
      exact e
    exact aux_iff_lem_2007.1 aux_sym_875
  have h_step_37854 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    h_step_37372 fun i hi => h i fun hk => h_step_24797 i hk hi
  let a₁ : aux_sym_1797 → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [h_step_37854 ω ω' h, h_step_45446 fun i hi => h i fun hk => hKI i hk hi]
  let β := aux_sym_4519 F s hs hf A h_step_37854
  let β' := aux_sym_4519 F s hs hf a₁ hA1
  let Φ : aux_sym_1797 → Equiv.Perm (finsetDef_96 I') := fun ω => aux_sym_5124 F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [aux_eq_lem_15861 F s hs fun n hn => h n (h_step_18270 n hn), h_step_37372 fun i hi => h i fun hk => Finset.disjoint_left.1 h_step_51763 hi hk]
  let π := aux_decl_96 I' Φ hΦ
  have h_step_37646 : Renaming β (J ∪ K) :=
    of_finset_lem_160 Finset.subset_union_right fun ω ω' h =>
      congrArg (aux_sym_777 F s hs hf) (h_step_37372 fun i hi => h i (Finset.mem_union_left _ hi))
  have h_step_54064 : Renaming π (J ∪ K ∪ I') := by
    refine of_finset_lem_216 Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [aux_eq_lem_15861 F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      h_step_37372 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : auxDef_4947 := ⟨β, J ∪ K, h_step_37646⟩
  let h_step_51278 : auxDef_4947 := ⟨π, J ∪ K ∪ I', h_step_54064⟩
  have h_step_34510 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : aux_sym_1797) (k : aux_sym_247), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => aux_sym_8342.1 (h_step_43546.1 x) k hk
    have h_step_18213 : ∀ (x : aux_sym_1797) (k : aux_sym_247), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      aux_sym_8342.1 (h_step_43546.aux_decl_130.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have h_step_53006 : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact h_step_24797 n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply aux_eq_lem_16615
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact h_step_24797 k hk' h
      rw [aux_iff_lem_2007.1 (h_step_43546.2 _ _ (aux_iff_lem_2007.2 e1)) n hn, Equiv.apply_symm_apply, aux_eq_lem_16615 _ _ _ _ _ h_step_53006]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun h_step_42955 ω
      rw [hoff _ n hn, aux_eq_lem_3516, aux_eq_lem_3516, hA', h_step_18213 ω n hn]
  have h_step_33896 : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => aux_eq_lem_16615 _ _ _ _ ω hn
    have h_step_50050 : A (β' ω) = A ω := h_step_37854 _ _ h1
    have aux_sym_9572 : T (β' ω) = T ω := h_step_45446 fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : aux_sym_9859 I' (β' ω) = aux_sym_9859 I' ω := funext fun m => h1 m.1 fun hk => h_step_18270 m.1 hk m.2
    have aux_sym_8118 : aux_sym_5124 F s hs (β' ω) (A ω) = aux_sym_5124 F s hs ω (A ω) * aux_sym_5108 hg ω := by
      rw [aux_eq_lem_15388]
      simp only [a₁, add_sub_cancel_left, aux_sym_6982]
    have h2 : π (β' ω) = aux_sym_229 I' (β' ω) ((aux_sym_5124 F s hs ω (A ω) * aux_sym_5108 hg ω) (aux_sym_9859 I' ω)) := by
      show aux_sym_229 I' (β' ω) (aux_sym_5124 F s hs (β' ω) (A (β' ω)) (aux_sym_9859 I' (β' ω))) = _
      rw [h_step_50050, aux_sym_8118, hx1]
    have h3 : β'.symm (π (β' ω)) = aux_sym_229 I' ω ((aux_sym_5124 F s hs ω (A ω) * aux_sym_5108 hg ω) (aux_sym_9859 I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, h_step_37372 fun i hi => eq_of_finset_lem_209 _ _ fun h => Finset.disjoint_left.1 h_step_51763 hi h,
          h_step_45446 fun i hi => eq_of_finset_lem_209 _ _ fun h => Finset.disjoint_left.1 h_step_336 hi h]
      funext n
      rw [aux_eq_lem_636, ha]
      by_cases h_step_50172 : n ∈ I'
      · have h_step_53006 : n ∉ K := fun hk => h_step_18270 n hk h_step_50172
        rw [aux_eq_lem_7302 F s hs hf _ h_step_53006, h2, eq_of_finset_lem_138 _ _ h_step_50172, eq_of_finset_lem_138 _ _ h_step_50172]
        rfl
      · rw [h2, eq_of_finset_lem_209 _ _ h_step_50172, eq_of_finset_lem_209 _ _ h_step_50172, aux_eq_lem_3516, Equiv.symm_apply_apply]
    rw [h3, hg.aux_eq_lem_14396]
    show aux_sym_229 I' (aux_sym_229 I' ω _) ((aux_sym_5124 F s hs (aux_sym_229 I' ω _) (A (aux_sym_229 I' ω _))).symm (aux_sym_9859 I' (aux_sym_229 I' ω _))) = _
    rw [aux_eq_lem_15861 F s hs (fun n hn => eq_of_finset_lem_209 _ _ fun h => h_step_18270 n hn h),
      h_step_37372 fun i hi => eq_of_finset_lem_209 _ _ fun h => Finset.disjoint_left.1 h_step_51763 hi h, eq_of_finset_lem_398, eq_of_finset_lem_302,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨h_step_51278, b, ⟨J ∪ K ∪ I', h_step_54064, Finset.disjoint_union_right.2 ⟨h_step_34510, h_step_336⟩⟩, ⟨J ∪ K, h_step_37646, h_step_34510⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (h_step_33896 ω).symm

theorem dist_le_of_finset_lem_8 {X : Type} [MetricSpace X] [MulAction auxDef_4947 X] [IsIsometricSMul auxDef_4947 X]
    {I J I' : Finset aux_sym_247} (hIJ : Disjoint I J) (h_step_336 : Disjoint I I') (h_step_51763 : Disjoint J I')
    {T : aux_sym_1797 → Γ} (hT : (aux_sym_788.aux_decl_51 I).Is T) {A : aux_sym_1797 → G} (h_step_37372 : DependsOn A (J : Set aux_sym_247)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : auxDef_4947} (h_step_43546 : Renaming ς.1 (I ∪ J))
    (h_step_42955 : aux_decl_574 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : AuxNs6681 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : auxDef_4947} (hg : AuxNs3957 g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', h_step_380⟩, rfl⟩ := aux_eq_lem_93 hIJ h_step_336 h_step_51763 hT h_step_37372 hι h_step_43546 h_step_42955 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' h_step_380
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        dist_le_lem_50 π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact dist_le_lem_232 ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end aux_sym_10207.AuxNs207.AuxNs1194
