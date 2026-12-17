module

public import Proofs.General.AuxModule58

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs811

variable {Γ Δ : Type}

theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {ω ω' : aux_sym_1797} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem aux_sym_8342 {I : Finset aux_sym_247} {ω ω' : aux_sym_1797} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem iff_of_finset_lem_51 {g : Equiv.Perm aux_sym_1797} {I : Finset aux_sym_247} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, aux_iff_lem_2007, aux_sym_8342]

theorem aux_eq_lem_8772 (g h : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 (g * h) Z = aux_decl_574 g (aux_decl_574 h Z) := rfl

theorem aux_eq_lem_11966 (Z : aux_sym_1797 → Γ) : aux_decl_574 1 Z = Z := rfl

theorem aux_eq_lem_7773 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) : aux_decl_574 g⁻¹ (aux_decl_574 g Z) = Z := by
  rw [← aux_eq_lem_8772, inv_mul_cancel, aux_eq_lem_11966]

theorem aux_eq_lem_9694 (g : auxDef_4947) (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : aux_decl_574 g (aux_sym_352 Z Z') = aux_sym_352 (aux_decl_574 g Z) (aux_decl_574 g Z') := rfl

theorem aux_eq_lem_15845 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z') {g : auxDef_4947} (hg : aux_decl_574 g Z' = Z') :
    aux_decl_574 g Z = Z := funext fun ω => aux_sym_5944 _ _ (congrFun hg ω)

theorem aux_lem_31701 {Z : aux_sym_1797 → Γ} {I : Finset aux_sym_247} (aux_sym_5944 : DependsOn Z (I : Set aux_sym_247)) : auxDef_10189 Z (aux_sym_9859 I) :=
  fun _ _ h => aux_sym_5944 fun n hn => congrFun h ⟨n, hn⟩

theorem of_finset_lem_354 (I : Finset aux_sym_247) : DependsOn (aux_sym_9859 I) (I : Set aux_sym_247) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem aux_lem_20517 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : auxDef_10189 Z Z') {I : Set aux_sym_247} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => aux_sym_5944 _ _ (h e)

theorem aux_lem_1273 {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} {I I' : Finset aux_sym_247} (h : DependsOn Z (I : Set aux_sym_247))
    (h' : DependsOn Z' (I' : Set aux_sym_247)) : DependsOn (aux_sym_352 Z Z') ((I ∪ I' : Finset aux_sym_247) : Set aux_sym_247) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem eq_of_finset_lem_342 {g h : auxDef_4947} {I I' : Finset aux_sym_247} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := iff_of_finset_lem_51.1 hg
  obtain ⟨h₁, h₂⟩ := iff_of_finset_lem_51.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def auxDef_12988 (Y Y' : aux_sym_384 aux_sym_247) (g : auxDef_4947) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem iff_of_finset_lem_56 {I : Finset aux_sym_247} {g : auxDef_4947} :
    auxDef_12988 (aux_sym_3124 I) (aux_sym_90 I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [auxDef_12988, aux_iff_lem_2007, aux_sym_8342]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, aux_sym_5952⟩ := g.2
    obtain ⟨g₁, g₂⟩ := iff_of_finset_lem_51.1 aux_sym_5952
    refine ⟨J \ I, iff_of_finset_lem_51.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨h_step_15334, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : aux_sym_1797 := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n h_step_15334
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := iff_of_finset_lem_51.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem aux_iff_lem_1382 {Y Y' : aux_sym_384 aux_sym_247} (k g : auxDef_4947) :
    auxDef_12988 (Y.move k.1) (Y'.move k.1) g ↔ auxDef_12988 Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem aux_lem_32196 {σ g : auxDef_4947} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = auxDef_4104 τ) {I' I'' : Finset aux_sym_247}
    (hI : ∀ n, n ∈ I'' ↔ auxDef_1269 τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := iff_of_finset_lem_51.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (auxDef_4104 τ ω) (auxDef_1269 τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine iff_of_finset_lem_51.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((auxDef_4104 τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : auxDef_1269 τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem exists_of_finset_lem_9 {σ g : auxDef_4947} {J J' : Finset aux_sym_247} (hσ : AuxNs4454 σ J J') {I' : Finset aux_sym_247} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (auxDef_1269 τ) ↔ auxDef_1269 τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, aux_lem_32196 hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn aux_sym_5952 => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ aux_sym_5952
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have aux_sym_5952 := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n aux_sym_5952.1 aux_sym_5952.2 ▸ (mem n).1 hn'

end aux_sym_4249.aux_sym_1256.AuxNs811
