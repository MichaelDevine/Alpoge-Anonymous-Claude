module

public import Proofs.Matrix.MatrixFilterExp3
public import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898
variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505}

theorem aux_lem_32080 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) : Renaming g.symm I := by
  classical
  have hoff (ω : auxDef_77 auxDef_9505) n (hn : n ∉ I) : g.symm ω n = ω n := by
    simpa using (AuxNs2836.aux_sym_8342.1 (hg.1 (g.symm ω)) n hn).symm
  refine ⟨fun ω => AuxNs2836.aux_sym_8342.2 fun n hn => hoff ω n hn,
    fun ω ω' h => AuxNs2836.aux_iff_lem_2007.2 fun n hn => ?_⟩
  let η : auxDef_77 auxDef_9505 := fun m => if m ∈ I then g.symm ω' m else g.symm ω m
  have hη : g η = ω := funext fun m => by
    by_cases hm : m ∈ I
    · have h1 := AuxNs2836.aux_iff_lem_2007.1 (hg.2 η (g.symm ω')
        (AuxNs2836.aux_iff_lem_2007.2 fun k hk => by simp [η, hk])) m hm
      rw [h1, Equiv.apply_symm_apply, AuxNs2836.aux_iff_lem_2007.1 h m hm]
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 η) m hm]
      simp [η, hm, hoff ω m hm]
  rw [← show η = g.symm ω by simp [← hη]]
  simp [η, hn]

theorem aux_lem_9797 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → aux_sym_384.aux_sym_7508 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : AuxNs2717 I x := by
  have hon : x.AuxNs6217 I := by
    refine ⟨mono, finite, fun t => ?_, ⟨0, neg 0 le_rfl⟩, high, pos, fun t ht => ?_⟩
    · rcases lt_or_ge 0 t with ht | ht
      · exact left t ht
      · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · classical
      refine (neg t ht).trans (le_antisymm bot_le fun a b hab => ?_)
      rw [aux_sym_1917.aux_decl_158, neg t ht, bot_sup_eq, Setoid.inf_iff_and, AuxNs2836.aux_iff_lem_2007, AuxNs2836.aux_sym_8342] at hab
      rw [Setoid.bot_def]
      exact funext fun n => if hn : n ∈ I then hab.1 n hn else hab.2 n hn
  exact ⟨⟨⟨I, hon⟩, neg⟩, hon⟩

theorem aux_lem_9189 (h : AuxNs2717 I x) (hI : I ⊆ I') : AuxNs2717 I' x := ⟨h.1, AuxNs2836.aux_lem_14577 h.2 hI⟩

theorem of_finset_lem_146 (I : Finset auxDef_9505) : AuxNs2717 I aux_sym_1917.aux_sym_256 :=
  ⟨⟨⟨∅, AuxNs2836.aux_lem_14245⟩, fun t ht => by simp [AuxNs2836.aux_sym_24, ht]⟩,
    AuxNs2836.aux_lem_14577 AuxNs2836.aux_lem_14245 (Finset.empty_subset I)⟩

theorem aux_lem_22115 (h : AuxNs2717 I x) {y : ℝ} (hy : 0 < y) : AuxNs2717 I (x.aux_sym_226 y) := by
  refine aux_lem_9797 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (Set.range_comp_subset_range (· / y) x)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy))
    (fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le))
  · obtain ⟨ε, hε, hc⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => hc _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [sub_lt_comm, ← sub_div, div_lt_iff₀ hy]
    linarith [hs.1]
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by simp [aux_sym_1917.aux_sym_226, hy.ne', ht]⟩

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := by simp [aux_decl_870]

theorem aux_lem_3610 (h : AuxNs2717 I x) (y : ℝ) : AuxNs2717 I (aux_decl_870 x y) := by
  unfold aux_decl_870; split_ifs with hy
  exacts [of_finset_lem_146 I, aux_lem_22115 h (not_le.1 hy)]

theorem aux_lem_3494 (h : x.AuxNs423) (y : ℝ) : (aux_decl_870 x y).AuxNs423 :=
  let ⟨_, hI⟩ := h.1; (aux_lem_3610 ⟨h, hI⟩ y).1

private theorem aux_lem_27775 (h : AuxNs2717 I x) (h' : AuxNs2717 I x') : AuxNs2717 I (x.add x') := by
  have e : x.add x' = fun t => x t ⊓ x' t := funext fun t => by
    unfold aux_sym_1917.add; split_ifs with ht
    exacts [by simp [h.1.2 t ht, h'.1.2 t ht], rfl]
  rw [e]
  refine aux_lem_9797 (fun s t hst => inf_le_inf (h.2.mono hst) (h'.2.mono hst))
    ((h.2.finite.image2 (· ⊓ ·) h'.2.finite).subset ?_) (fun t _ => ?_) ?_
    (fun t ht => le_inf (h.2.pos t ht) (h'.2.pos t ht))
    (fun t ht => by simp [h.1.2 t ht, h'.1.2 t ht])
  · rintro _ ⟨t, rfl⟩; exact Set.mem_image2_of_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · obtain ⟨a, ha, hc⟩ := h.2.left t
    obtain ⟨b, hb, hc'⟩ := h'.2.left t
    refine ⟨min a b, lt_min ha hb, fun s hs => ?_⟩
    simp only [hc s ⟨by linarith [hs.1, min_le_left a b], hs.2⟩,
      hc' s ⟨by linarith [hs.1, min_le_right a b], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    exact ⟨max a b, eq_top_iff.2 (le_inf (ha.symm.trans_le (h.2.mono (le_max_left a b)))
      (hb.symm.trans_le (h'.2.mono (le_max_right a b))))⟩

theorem aux_lem_10582 (h : AuxNs2717 I x) (h' : AuxNs2717 I' x') : AuxNs2717 (I ∪ I') (x.add x') :=
  aux_lem_27775 (aux_lem_9189 h Finset.subset_union_left) (aux_lem_9189 h' Finset.subset_union_right)

theorem aux_lem_3909 (h : AuxNs2717 I x) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    AuxNs2717 I (x.move g) := by
  have hon := AuxNs2836.aux_lem_29760 h.2 hg (aux_lem_32080 hg)
  refine ⟨⟨⟨I, hon⟩, fun t ht => ?_⟩, hon⟩
  show AuxNs2836.auxDef_9082 g (x t) = ⊥
  rw [h.1.2 t ht, map_bot]

theorem aux_eq_lem_168 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x ∧ aux_sym_1917.aux_sym_256.add x = x := by
  constructor <;> funext t <;> unfold aux_sym_1917.add <;> split_ifs <;> simp [AuxNs2836.aux_sym_24, *]

theorem aux_sym_10017 (g : Equiv.Perm (auxDef_77 auxDef_9505)) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 auxDef_9505).move g = aux_sym_1917.aux_sym_256 := by
  funext t
  show AuxNs2836.auxDef_9082 g _ = _
  rw [AuxNs2836.aux_sym_24]
  split_ifs <;> simp

theorem aux_eq_lem_4107 (x : aux_sym_1917 auxDef_9505) (g : Equiv.Perm (auxDef_77 auxDef_9505)) (y : ℝ) :
    aux_decl_870 (x.move g) y = (aux_decl_870 x y).move g := by
  unfold aux_decl_870; split_ifs
  exacts [(aux_sym_10017 g).symm, rfl]

theorem aux_sym_8125 (x x' : aux_sym_1917 auxDef_9505) (y : ℝ) : aux_decl_870 (x.add x') y = (aux_decl_870 x y).add (aux_decl_870 x' y) := by
  unfold aux_decl_870; split_ifs with hy
  · exact (aux_eq_lem_168 _).1.symm
  · funext t
    simp [aux_sym_1917.add, aux_sym_1917.aux_sym_226, div_le_iff₀ (not_le.1 hy)]

theorem aux_lem_15274 (h : x.AuxNs6217 I) : aux_sym_1917.AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun hst => sup_le_sup_right (h.mono hst) _)
    (fun aux_sym_1270 => sup_le_sup_right (h.mono aux_sym_1270) _)⟩

theorem aux_sym_4642 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : 0 ≤ aux_sym_1917.aux_sym_4755 I x x := by
  refine intervalIntegral.integral_nonneg (Finset.expect_nonneg fun a _ => ?_)
    fun _ _ => mul_self_nonneg _
  exact neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

end aux_sym_4249.AuxNs65.AuxNs6898
