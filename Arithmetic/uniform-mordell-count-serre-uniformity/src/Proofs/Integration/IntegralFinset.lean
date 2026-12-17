module

public import Proofs.Matrix.MatrixFilterExp
public import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6898
variable {I I' : Finset auxDef_9505} {x x' : aux_sym_1917 auxDef_9505}

theorem aux_lem_32080 {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, aux_sym_90 I (g.symm ω) ω := fun ω => (aux_sym_90 I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : auxDef_77 auxDef_9505 := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : aux_sym_3124 I η (g.symm ω') := AuxNs2836.aux_iff_lem_2007.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [AuxNs2836.aux_iff_lem_2007.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (AuxNs2836.aux_iff_lem_2007.1 e n hn).symm
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 η) n hn, ← AuxNs2836.aux_sym_8342.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem aux_eq_lem_15359 (I : Finset auxDef_9505) : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [AuxNs2836.aux_iff_lem_2007.1 e.1 n hn, AuxNs2836.aux_sym_8342.1 e.2 n hn]

theorem aux_lem_9797 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → aux_sym_384.aux_sym_7508 (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : AuxNs2717 I x := by
  have on : x.AuxNs6217 I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [aux_sym_1917.aux_decl_158, neg t ht, bot_sup_eq, aux_eq_lem_15359] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem aux_lem_9189 (h : AuxNs2717 I x) (hI : I ⊆ I') : AuxNs2717 I' x := ⟨h.1, AuxNs2836.aux_lem_14577 h.2 hI⟩

theorem of_finset_lem_146 (I : Finset auxDef_9505) : AuxNs2717 I aux_sym_1917.aux_sym_256 :=
  aux_lem_9189 ⟨⟨⟨∅, AuxNs2836.aux_lem_14245⟩, fun t ht => by rw [AuxNs2836.aux_sym_24, ite_eq_left ht]⟩, AuxNs2836.aux_lem_14245⟩
    (Finset.empty_subset I)

theorem aux_lem_22115 (h : AuxNs2717 I x) {y : ℝ} (hy : 0 < y) : AuxNs2717 I (x.aux_sym_226 y) := by
  refine aux_lem_9797 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [aux_sym_1917.aux_sym_226, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := ite_eq_left le_rfl

theorem aux_lem_3610 (h : AuxNs2717 I x) (y : ℝ) : AuxNs2717 I (aux_decl_870 x y) := by
  unfold aux_decl_870
  split_ifs with hy
  exacts [of_finset_lem_146 I, aux_lem_22115 h (not_le.1 hy)]

theorem aux_lem_3494 (h : x.AuxNs423) (y : ℝ) : (aux_decl_870 x y).AuxNs423 :=
  let ⟨_, on⟩ := h.1
  (aux_lem_3610 ⟨h, on⟩ y).1

private theorem aux_lem_27775 (h : AuxNs2717 I x) (h' : AuxNs2717 I x') : AuxNs2717 I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [aux_sym_1917.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine aux_lem_9797 (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have aux_sym_3679 := hs.1
    simp only [sub_lt_comm, lt_min_iff] at aux_sym_3679
    rw [pos s (by linarith [aux_sym_3679.1]), pos t ht, eq s ⟨by linarith [aux_sym_3679.2.1], hs.2⟩,
      eq' s ⟨by linarith [aux_sym_3679.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem aux_lem_10582 (h : AuxNs2717 I x) (h' : AuxNs2717 I' x') : AuxNs2717 (I ∪ I') (x.add x') :=
  aux_lem_27775 (aux_lem_9189 h Finset.subset_union_left) (aux_lem_9189 h' Finset.subset_union_right)

theorem aux_lem_3909 (h : AuxNs2717 I x) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) : AuxNs2717 I (x.move g) := by
  have on := AuxNs2836.aux_lem_29760 h.2 hg (aux_lem_32080 hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [aux_sym_1917.move, h.1.2 t ht]
  exact (AuxNs2836.auxDef_9082 g).map_bot

theorem aux_eq_lem_168 (x : aux_sym_1917 auxDef_9505) : x.add aux_sym_1917.aux_sym_256 = x ∧ aux_sym_1917.aux_sym_256.add x = x := by
  constructor <;> funext t <;> rw [aux_sym_1917.add, AuxNs2836.aux_sym_24] <;> split_ifs <;> simp

theorem aux_sym_10017 (g : Equiv.Perm (auxDef_77 auxDef_9505)) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 auxDef_9505).move g = aux_sym_1917.aux_sym_256 := by
  funext t
  rw [aux_sym_1917.move, AuxNs2836.aux_sym_24]
  split_ifs
  exacts [(AuxNs2836.auxDef_9082 g).map_bot, (AuxNs2836.auxDef_9082 g).map_top]

theorem aux_eq_lem_4107 (x : aux_sym_1917 auxDef_9505) (g : Equiv.Perm (auxDef_77 auxDef_9505)) (y : ℝ) : aux_decl_870 (x.move g) y = (aux_decl_870 x y).move g := by
  unfold aux_decl_870
  split_ifs
  exacts [(aux_sym_10017 g).symm, rfl]

theorem aux_sym_8125 (x x' : aux_sym_1917 auxDef_9505) (y : ℝ) : aux_decl_870 (x.add x') y = (aux_decl_870 x y).add (aux_decl_870 x' y) := by
  unfold aux_decl_870
  split_ifs with hy
  · exact (aux_eq_lem_168 _).1.symm
  · funext t
    simp only [aux_sym_1917.add, aux_sym_1917.aux_sym_226, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem aux_lem_15274 (h : x.AuxNs6217 I) : aux_sym_1917.AuxNs6159 I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem le_of_finset_lem_73 (I : Finset auxDef_9505) (Y : aux_sym_384 auxDef_9505) : 0 ≤ aux_sym_6188 I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem aux_sym_4642 (I : Finset auxDef_9505) (x : aux_sym_1917 auxDef_9505) : 0 ≤ aux_sym_1917.aux_sym_4755 I x x :=
  intervalIntegral.integral_nonneg (le_of_finset_lem_73 I _) fun _ _ => mul_self_nonneg _

end aux_sym_4249.AuxNs65.AuxNs6898
