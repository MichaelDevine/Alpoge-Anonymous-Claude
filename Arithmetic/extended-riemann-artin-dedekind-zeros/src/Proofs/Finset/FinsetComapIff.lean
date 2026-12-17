module
public import Proofs.Measure.MeasureSubgroupFilter6
public import Proofs.Finset.FinsetMod37
public import Proofs.Finset.FinsetCard39
public import Proofs.Measure.MeasureEventuallyFilterEq6
public import Proofs.Measure.MeasureMatrixSubmoduleDefs6

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.FinsetComapNs

open aux_sym_4249

universe u

section AuxNs4832

theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {a b : auxDef_77 aux_sym_247} : aux_sym_3124 I a b ↔ ∀ n ∈ I, a n = b n := by
  unfold aux_sym_3124
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem aux_sym_8342 {I : Finset aux_sym_247} {a b : auxDef_77 aux_sym_247} : aux_sym_90 I a b ↔ ∀ n ∉ I, a n = b n := by
  unfold aux_sym_90
  rw [Setoid.ker_def]
  exact ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

variable {σ : Equiv.Perm aux_sym_247} {s : Equiv.Perm (auxDef_77 aux_sym_247)}

theorem aux_eq_lem_15183 (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s ω (σ n) : ℕ) = ω n) (ω : auxDef_77 aux_sym_247) (n : aux_sym_247) :
    (s.symm ω n : ℕ) = ω (σ n) := by
  have := hs (s.symm ω) n
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

theorem aux_eq_lem_46 (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s ω (σ n) : ℕ) = ω n) (ω : auxDef_77 aux_sym_247) (m : aux_sym_247) :
    (s ω m : ℕ) = ω (σ.symm m) :=
  (AuxNs1985.aux_eq_lem_4963 (s ω) (σ.apply_symm_apply m)).symm.trans (hs ω (σ.symm m))

theorem eq_of_finset_lem_75 {I : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I)
    (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) :
    x.aux_decl_2 0 = x.move s := by
  have h_step_20624 : ∀ ω : auxDef_77 aux_sym_247, aux_sym_3124 I (s.symm ω) (aux_sym_247.aux_sym_81 0 ω) := fun ω =>
    aux_iff_lem_2007.2 fun n hn => Fin.ext ((aux_eq_lem_15183 hs ω n).trans (AuxNs1985.aux_eq_lem_4963 ω (hσ n hn)))
  have hoff : ∀ ω ω' : auxDef_77 aux_sym_247,
      aux_sym_90 I (s.symm ω) (s.symm ω') ↔ ∀ m ∉ I.image (aux_sym_247.aux_sym_240 0), ω m = ω' m := by
    intro ω ω'
    rw [aux_sym_8342]
    constructor
    · intro h m hm
      have hn : σ.symm m ∉ I := fun hn =>
        hm (Finset.mem_image.2 ⟨_, hn, by rw [← hσ _ hn, σ.apply_symm_apply]⟩)
      have e := congrArg Fin.val (h _ hn)
      rw [aux_eq_lem_15183 hs, aux_eq_lem_15183 hs] at e
      exact Fin.ext ((AuxNs1985.aux_eq_lem_4963 ω (σ.apply_symm_apply m)).symm.trans
        (e.trans (AuxNs1985.aux_eq_lem_4963 ω' (σ.apply_symm_apply m))))
    · intro h n hn
      have hm : σ n ∉ I.image (aux_sym_247.aux_sym_240 0) := by
        intro hm
        obtain ⟨k, hk, aux_sym_8524⟩ := Finset.mem_image.1 hm
        rw [← hσ k hk] at aux_sym_8524
        obtain rfl := σ.injective aux_sym_8524
        exact hn hk
      exact Fin.ext ((aux_eq_lem_15183 hs ω n).trans ((congrArg Fin.val (h _ hm)).trans (aux_eq_lem_15183 hs ω' n).symm))
  have h_step_17527 : ∀ ω ω' : auxDef_77 aux_sym_247, (aux_sym_90 I (aux_sym_247.aux_sym_81 0 ω) (aux_sym_247.aux_sym_81 0 ω') ∧ aux_sym_247.auxDef_7979 0 ω ω') ↔
      ∀ m ∉ I.image (aux_sym_247.aux_sym_240 0), ω m = ω' m := by
    intro ω ω'
    rw [aux_sym_8342]
    unfold aux_sym_247.auxDef_7979
    rw [Setoid.ker_def]
    constructor
    · rintro ⟨h, h'⟩ m hm
      by_cases hc : ∃ k, aux_sym_247.aux_sym_240 0 k = m
      · obtain ⟨k, rfl⟩ := hc
        exact h k fun hk => hm (Finset.mem_image_of_mem _ hk)
      · push_neg at hc
        exact congrFun h' ⟨m, hc⟩
    · intro h
      refine ⟨fun n hn => h _ fun hm => hn ?_, funext fun m => h _ fun hm => ?_⟩
      · obtain ⟨k, hk, aux_sym_8524⟩ := Finset.mem_image.1 hm
        rw [(aux_sym_247.aux_lem_20930 aux_sym_8524).2] at hk
        exact hk
      · obtain ⟨k, -, aux_sym_8524⟩ := Finset.mem_image.1 hm
        exact m.2 k aux_sym_8524
  funext t
  by_cases ht : t ≤ 0
  · have hY : aux_sym_384.aux_sym_7508 (x.aux_decl_158 I t) I := by
      show aux_sym_3124 I ≤ x t ⊔ aux_sym_3124 I
      exact le_sup_right
    simp only [aux_sym_1917.aux_decl_2, aux_sym_1917.move, if_pos ht]
    rw [hx.neg t ht, show ∀ Y : aux_sym_384 aux_sym_247, aux_sym_384.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.inf_iff_and, Setoid.comap_rel]
    rw [← AuxNs1985.aux_iff_lem_860 hY (h_step_20624 ω) (h_step_20624 ω'), hoff, and_assoc, h_step_17527]
  · have hY : aux_sym_384.aux_sym_7508 (x t) I := hx.pos t (not_le.1 ht)
    simp only [aux_sym_1917.aux_decl_2, aux_sym_1917.move, if_neg ht]
    rw [show ∀ Y : aux_sym_384 aux_sym_247, aux_sym_384.move s Y = Setoid.comap s.symm Y from fun _ => rfl]
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.comap_rel]
    exact (AuxNs1985.aux_iff_lem_860 hY (h_step_20624 ω) (h_step_20624 ω')).symm

theorem of_finset_lem_32 {I S₀ S₁ : Finset aux_sym_247} {σ' : Equiv.Perm aux_sym_247} {s' : Equiv.Perm (auxDef_77 aux_sym_247)}
    (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s ω (σ n) : ℕ) = ω n)
    (hs' : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s' ω (σ' n) : ℕ) = ω n) (hI : ∀ n ∈ I, σ' n = σ n)
    (h_step_11691 : ∀ n ∉ S₀, σ n = n) (hS₁ : ∀ n ∉ S₁, σ' n = n) : Renaming (s⁻¹ * s') ((S₀ ∪ S₁) \ I) := by
  have aux_sym_1515 : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (((s⁻¹ * s') ω) n : ℕ) = ω (σ'.symm (σ n)) := fun ω n =>
    (aux_eq_lem_15183 hs (s' ω) n).trans (aux_eq_lem_46 hs' ω (σ n))
  have hπ : ∀ n ∉ (S₀ ∪ S₁) \ I, σ'.symm (σ n) = n := by
    intro n hn
    by_cases hnI : n ∈ I
    · rw [← hI n hnI, Equiv.symm_apply_apply]
    · have hn' : n ∉ S₀ ∪ S₁ := fun h => hn (Finset.mem_sdiff.2 ⟨h, hnI⟩)
      rw [h_step_11691 n (fun h => hn' (Finset.mem_union_left _ h)), Equiv.symm_apply_eq,
        hS₁ n (fun h => hn' (Finset.mem_union_right _ h))]
  have hinj : Function.Injective fun n => σ'.symm (σ n) := fun a b h => σ.injective (σ'.symm.injective h)
  refine ⟨fun ω => aux_sym_8342.2 fun n hn => Fin.ext ((aux_sym_1515 ω n).trans (AuxNs1985.aux_eq_lem_4963 ω (hπ n hn))),
    fun ω ω' h => aux_iff_lem_2007.2 fun n hn => ?_⟩
  have aux_sym_5952 : σ'.symm (σ n) ∈ (S₀ ∪ S₁) \ I := by
    by_contra hc
    have e : σ'.symm (σ n) = n := hinj (hπ _ hc)
    rw [e] at hc
    exact hc hn
  exact Fin.ext ((aux_sym_1515 ω n).trans ((congrArg Fin.val (aux_iff_lem_2007.1 h _ aux_sym_5952)).trans (aux_sym_1515 ω' n).symm))

theorem aux_lem_32196 {I' : Finset aux_sym_247} {g : Equiv.Perm (auxDef_77 aux_sym_247)}
    (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s ω (σ n) : ℕ) = ω n) (hg : Renaming g I') :
    Renaming (s⁻¹ * g * s) (I'.image σ.symm) := by
  have aux_sym_1515 : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (((s⁻¹ * g * s) ω) n : ℕ) = g (s ω) (σ n) := fun ω n =>
    aux_eq_lem_15183 hs (g (s ω)) n
  refine ⟨fun ω => aux_sym_8342.2 fun n hn => Fin.ext ?_, fun ω ω' h => aux_iff_lem_2007.2 fun n hn => Fin.ext ?_⟩
  · have h_step_11397 : σ n ∉ I' := fun h => hn (Finset.mem_image.2 ⟨σ n, h, σ.symm_apply_apply n⟩)
    rw [aux_sym_1515, aux_sym_8342.1 (hg.1 (s ω)) _ h_step_11397, hs]
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h_step_46620 : aux_sym_3124 I' (s ω) (s ω') := aux_iff_lem_2007.2 fun k hk => Fin.ext (by
      rw [aux_eq_lem_46 hs, aux_eq_lem_46 hs]
      exact congrArg Fin.val (aux_iff_lem_2007.1 h _ (Finset.mem_image_of_mem _ hk)))
    rw [aux_sym_1515, aux_sym_1515, σ.apply_symm_apply, aux_iff_lem_2007.1 (hg.2 _ _ h_step_46620) m hm]

end AuxNs4832

theorem aux_lem_10155 {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {𝒰 𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ 𝒱)
    {ι : Type} [Fintype ι] {S : M.Sub ι} (hS : AuxStruct26.AuxNs457 𝒰 ι S) : AuxStruct26.AuxNs457 𝒱 ι S := by
  induction hS with
  | gen hU => exact AuxStruct26.AuxNs457.gen (h hU)
  | bot ι => exact AuxStruct26.AuxNs457.bot ι
  | inf _ _ h_step_34693 h_step_53008 => exact AuxStruct26.AuxNs457.inf h_step_34693 h_step_53008
  | sup _ _ h_step_34693 h_step_53008 => exact AuxStruct26.AuxNs457.sup h_step_34693 h_step_53008
  | map t _ ih => exact AuxStruct26.AuxNs457.map t ih
  | comap t _ ih => exact AuxStruct26.AuxNs457.comap t ih

theorem finset_eq_lem_77 (I : Finset aux_sym_247) : ∃ (σ : Equiv.Perm aux_sym_247) (s : aux_sym_4202 aux_sym_247) (S : Finset aux_sym_247),
    (∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) ∧ (∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) ∧
      ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, S, hl, hI, hS⟩ := AuxNs1985.finset_eq_lem_33 I (aux_sym_247.aux_sym_240 0)
    (fun a _ b _ h => (aux_sym_247.aux_lem_20930 h).2) (fun n _ => rfl)
  have hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n := fun n => by
    show (σ n).1 + 2 = n.1 + 2
    rw [hl n]
  exact ⟨σ, ⟨AuxNs1985.auxDef_7825 σ hσ, (⟨S, AuxNs1985.of_finset_lem_139 hσ hS⟩ : AuxNs4763 (AuxNs1985.auxDef_7825 σ hσ))⟩, S,
    AuxNs1985.aux_eq_lem_13134 hσ, hI, hS⟩

end aux_sym_10207.AuxNs1824.FinsetComapNs
