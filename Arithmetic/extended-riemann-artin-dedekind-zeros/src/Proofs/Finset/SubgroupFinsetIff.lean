module

public import Proofs.General.AuxModule58
@[expose] public section
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811
variable {Γ Δ : Type}
theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {ω ω' : aux_sym_1797} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [aux_sym_3124, Setoid.ker_def, funext_iff, Subtype.forall]
theorem aux_sym_8342 {I : Finset aux_sym_247} {ω ω' : aux_sym_1797} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [aux_sym_90, Setoid.ker_def, funext_iff, Subtype.forall]
theorem iff_of_finset_lem_51 {g : Equiv.Perm aux_sym_1797} {I : Finset aux_sym_247} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, aux_sym_8342, aux_iff_lem_2007]
theorem aux_eq_lem_8772 (g h : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * h) Z = aux_decl_574 g (aux_decl_574 h Z) := rfl
theorem aux_eq_lem_11966 (Z : aux_sym_1797 → Γ) : aux_decl_574 1 Z = Z := rfl
theorem aux_eq_lem_7773 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z :=
  funext fun _ => by simp [aux_decl_574, Equiv.Perm.inv_def]
theorem aux_eq_lem_9694 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) :
    aux_decl_574 g (aux_sym_352 Z Z') = aux_sym_352 (aux_decl_574 g Z) (aux_decl_574 g Z') := rfl
theorem aux_eq_lem_15845 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z') {g : auxDef_4947}
    (hg : aux_decl_574 g Z' = Z') : aux_decl_574 g Z = Z := funext fun _ => aux_sym_5944 _ _ (congrFun hg _)
theorem aux_lem_31701 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) :
    auxDef_10189 Z (aux_sym_9859 I) := fun _ _ hω => aux_sym_5944 fun n hn => congrFun hω ⟨n, hn⟩
theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n n.2
theorem aux_lem_20517 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z') {I : Set aux_sym_247}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => aux_sym_5944 _ _ (h hω)
theorem aux_lem_1273 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247}
    (h : DependsOn Z (I : Set aux_sym_247)) (h' : DependsOn Z' (I' : Set aux_sym_247)) :
    DependsOn (aux_sym_352 Z Z') ((I ∪ I' : Finset aux_sym_247) : Set aux_sym_247) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem eq_of_finset_lem_342 {g h : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [iff_of_finset_lem_51] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def auxDef_12988 (Y Y' : aux_sym_384 aux_sym_247) (g : auxDef_4947) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem iff_of_finset_lem_56 {I : Finset aux_sym_247} {g : auxDef_4947} :
    auxDef_12988 (aux_sym_3124 I) (aux_sym_90 I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [auxDef_12988, aux_iff_lem_2007, aux_sym_8342]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, aux_sym_5952⟩ := g.2; rw [iff_of_finset_lem_51] at aux_sym_5952
    refine ⟨J \ I, iff_of_finset_lem_51.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, aux_sym_5952.1 ω n fun h_step_15334 => hn (Finset.mem_sdiff.2 ⟨h_step_15334, hnI⟩)]
    obtain ⟨h_step_15334, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : aux_sym_1797 := fun m => if m ∈ I then ω m else ω' m
    rw [← aux_sym_5952.2 ν ω (fun m hm => ?_) n h_step_15334]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with h_step_24723
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, h_step_24723⟩)).symm]
  rw [iff_of_finset_lem_51] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem aux_iff_lem_153 {Y : aux_sym_384 aux_sym_247} {k : Equiv.Perm aux_sym_1797} {a b : aux_sym_1797} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem aux_iff_lem_1382 {Y Y' : aux_sym_384 aux_sym_247} (k g : auxDef_4947) :
    auxDef_12988 (Y.move k.1) (Y'.move k.1) g ↔ auxDef_12988 Y Y' (k⁻¹ * g * k) := by
  simp only [auxDef_12988, aux_iff_lem_153, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem aux_lem_32196 {σ g : auxDef_4947} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = auxDef_4104 τ) {I' I'' : Finset aux_sym_247}
    (hI : ∀ n, n ∈ I'' ↔ auxDef_1269 τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [iff_of_finset_lem_51] at hg ⊢
  have hc : ∀ (ω : aux_sym_1797) n, (σ⁻¹ * g * σ).1 ω n = g.1 (auxDef_4104 τ ω) (auxDef_1269 τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : aux_sym_1797) n, auxDef_4104 τ ω (auxDef_1269 τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, auxDef_1269 τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem exists_of_finset_lem_9 {σ g : auxDef_4947} {J J' : Finset aux_sym_247} (hσ : AuxNs4454 σ J J') {I' : Finset aux_sym_247}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, aux_sym_5952, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (auxDef_1269 τ) ↔ auxDef_1269 τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, aux_lem_32196 hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn h_step_15334 =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (aux_sym_5952 ▸ Finset.mem_image_of_mem _ h_step_15334),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end aux_sym_4249.aux_sym_1256.AuxNs811
