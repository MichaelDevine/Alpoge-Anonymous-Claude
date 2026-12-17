module
public import Proofs.Finset.FinsetMod30
public import Proofs.Finset.FinsetComapIff
public import Proofs.Measure.MeasureMatrixFilterDefs8
public import Proofs.Measure.MeasureFilterEnnrealEq11
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureEventuallyFilterEq6
public import Proofs.Matrix.MatrixEnnrealOptionEq
public import Proofs.Measure.MeasureTendstoEventuallyLe10

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_1256
open aux_sym_10207.AuxNs1824.FinsetComapNs

variable {K : Type} [Field K] (W : AuxStruct53 K)

def AuxNs1935 (I : Finset aux_sym_247) {κ : Type} [Fintype κ] (S : W.M.Sub κ) : Prop :=
  AuxStruct26.AuxNs457 {U | ∃ (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs6217 I ∧ U = (W.F x).step a} κ S

def auxDef_3687 : Prop :=
  ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.AuxNs457 S' ∧ AuxStruct315.aux_decl_247 S S' < ε

theorem of_finset_lem_322 {I J : Finset aux_sym_247} (hIJ : I ⊆ J) {κ : Type} [Fintype κ] {S : W.M.Sub κ}
    (hS : AuxNs1935 W I S) : AuxNs1935 W J S := by
  unfold AuxNs1935 at hS ⊢
  refine aux_lem_10155 ?_ hS
  rintro _ ⟨x, a, hx, hU⟩
  exact ⟨x, a, hx.aux_lem_256 hIJ, hU⟩

theorem aux_exists_lem_394 {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.AuxNs457 S) : ∃ I, AuxNs1935 W I S := by
  unfold AuxStruct53.AuxNs457 at hS
  induction hS with
  | gen hU =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := hU
    exact ⟨I, AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩⟩
  | bot ι => exact ⟨∅, AuxStruct26.AuxNs457.bot ι⟩
  | inf _ _ h_step_34693 h_step_53008 =>
    obtain ⟨I, hA⟩ := h_step_34693
    obtain ⟨J, hB⟩ := h_step_53008
    exact ⟨I ∪ J, AuxStruct26.AuxNs457.inf (of_finset_lem_322 W Finset.subset_union_left hA)
      (of_finset_lem_322 W Finset.subset_union_right hB)⟩
  | sup _ _ h_step_34693 h_step_53008 =>
    obtain ⟨I, hA⟩ := h_step_34693
    obtain ⟨J, hB⟩ := h_step_53008
    exact ⟨I ∪ J, AuxStruct26.AuxNs457.sup (of_finset_lem_322 W Finset.subset_union_left hA)
      (of_finset_lem_322 W Finset.subset_union_right hB)⟩
  | map t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, AuxStruct26.AuxNs457.map t hA⟩
  | comap t _ ih =>
    obtain ⟨I, hA⟩ := ih
    exact ⟨I, AuxStruct26.AuxNs457.comap t hA⟩

theorem of_finset_lem_377 {I : Finset aux_sym_247} {g : aux_sym_4202 aux_sym_247} (hg : Renaming g.1 I) {κ : Type} [Fintype κ]
    {S : W.M.Sub κ} (hS : AuxNs1935 W I S) : AuxNs1935 W I ((W.act.hom g).app κ S) := by
  unfold AuxNs1935 at hS ⊢
  induction hS with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [W.aux_sym_9433 g x a ⟨I, hx⟩]
    exact AuxStruct26.AuxNs457.gen ⟨x.move g.1, a, hx.move (Renaming.eq_of_finset_lem_403 hg).1 (Renaming.eq_of_finset_lem_403 hg).2, rfl⟩
  | bot ι => rw [BotHomClass.map_bot]; exact AuxStruct26.AuxNs457.bot ι
  | inf _ _ h_step_34693 h_step_53008 => rw [InfHomClass.map_inf]; exact AuxStruct26.AuxNs457.inf h_step_34693 h_step_53008
  | sup _ _ h_step_34693 h_step_53008 => rw [SupHomClass.map_sup]; exact AuxStruct26.AuxNs457.sup h_step_34693 h_step_53008
  | map t _ ih => rw [(W.act.hom g).aux_sym_2216]; exact AuxStruct26.AuxNs457.map t ih
  | comap t _ ih => rw [(W.act.hom g).matrix_fld_24]; exact AuxStruct26.AuxNs457.comap t ih

abbrev auxDef_2748 : Type := {p : aux_sym_1917 aux_sym_247 × ℝ // p.1.AuxNs392}

def aux_decl_945 (o : Option auxDef_2748) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F p.1.1).step p.1.2

def optionDef_115 (o : Option auxDef_2748) : W.M.Sub Unit := o.elim ⊤ fun p => (W.F (p.1.1.aux_decl_2 0)).step p.1.2

theorem eq_of_option_lem_16 {ι : Type} [Finite ι] (a : ι → Option auxDef_2748) :
    ∃ s : aux_sym_4202 aux_sym_247, ∀ i, optionDef_115 W (a i) = (W.act.hom s).app Unit (aux_decl_945 W (a i)) := by
  obtain ⟨I, hI⟩ := aux_sym_1917.aux_lem_6477 (fun i => (a i).elim aux_sym_1917.aux_sym_256 fun p => p.1.1) (fun i => by
    show ((a i).elim aux_sym_1917.aux_sym_256 fun p => p.1.1).AuxNs392
    cases a i with
    | none => exact ⟨∅, aux_sym_1917.aux_lem_14245⟩
    | some p => exact p.2)
  obtain ⟨σ, s, -, hs, hσ, -⟩ := finset_eq_lem_77 I
  refine ⟨s, fun i => ?_⟩
  have hx : ((a i).elim aux_sym_1917.aux_sym_256 fun p => p.1.1).AuxNs6217 I := hI i
  revert hx
  cases a i with
  | none =>
    intro _
    show (⊤ : W.M.Sub Unit) = (W.act.hom s).app Unit ⊤
    exact (TopHomClass.map_top _).symm
  | some p =>
    intro hx
    change p.1.1.AuxNs6217 I at hx
    show (W.F (p.1.1.aux_decl_2 0)).step p.1.2 = (W.act.hom s).app Unit ((W.F p.1.1).step p.1.2)
    rw [W.aux_sym_9433 s p.1.1 p.1.2 p.2, eq_of_finset_lem_75 hx hs hσ]

theorem i_sup_of_matrix_option_lem {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option auxDef_2748) (t : Matrix κ ι K) :
    aux_sym_3844.aux_sym_6360 (M := W.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (aux_decl_945 W (a i))) =
      aux_sym_3844.aux_sym_6360 (M := W.M) (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (optionDef_115 W (a i))) := by
  obtain ⟨s, hs⟩ := eq_of_option_lem_16 W a
  have hk : aux_sym_3844.AuxNs2400 (W.act.hom s) := fun ι _ S => W.fld_1840 s ι S
  have e : (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (optionDef_115 W (a i)) : W.M.Sub κ) =
      (W.act.hom s).app κ (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => t k i) (aux_decl_945 W (a i))) := by
    rw [hk.i_sup_eq_lem_71]
    refine iSup_congr fun i => ?_
    rw [hs i]
    exact ((W.act.hom s).aux_sym_2216 _ _).symm
  rw [e, W.fld_1840]

theorem aux_eq_lem_7791 {κ : Type} [Fintype κ] {f f' : W.M.Sub κ → W.M.Sub κ}
    (hf : ∀ a b, AuxStruct315.aux_decl_247 (f a) (f b) = AuxStruct315.aux_decl_247 a b) (hf' : ∀ a b, AuxStruct315.aux_decl_247 (f' a) (f' b) = AuxStruct315.aux_decl_247 a b)
    {D : Set (W.M.Sub κ)} (hD : ∀ a, ∀ ε > 0, ∃ b ∈ D, AuxStruct315.aux_decl_247 a b < ε) (h : ∀ b ∈ D, f b = f' b)
    (a : W.M.Sub κ) : f a = f' a := by
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨b, hb, hab⟩ := hD a (ε / 2) (half_pos hε)
  calc AuxStruct315.aux_decl_247 (f a) (f' a) ≤ AuxStruct315.aux_decl_247 (f a) (f b) + AuxStruct315.aux_decl_247 (f b) (f' a) := AuxStruct315.aux_le_lem_7107 _ _ _
    _ = AuxStruct315.aux_decl_247 a b + AuxStruct315.aux_decl_247 a b := by rw [hf, h b hb, hf', AuxStruct315.aux_eq_lem_10867 b a]
    _ < 0 + ε := by linarith

theorem eq_of_finset_lem_392 (χ : W.M.toAuxStruct26.Hom W.M.toAuxStruct26)
    (hχ : ∀ (I : Finset aux_sym_247) (s : aux_sym_4202 aux_sym_247) (σ : Equiv.Perm aux_sym_247),
      (∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), AuxNs1935 W I S → χ.app κ S = (W.act.hom s).app κ S)
    (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] {S : W.M.Sub κ} (hS : W.AuxNs457 S) :
    χ.app κ ((W.act.hom g).app κ S) = (W.act.hom (aux_sym_240 g)).app κ (χ.app κ S) := by
  obtain ⟨I, hI⟩ := aux_exists_lem_394 W hS
  obtain ⟨J, aux_sym_5952⟩ := g.2
  obtain ⟨σ, s, -, hs, hσ, -⟩ := finset_eq_lem_77 (I ∪ J)
  have hg : Renaming g.1 (I ∪ J) := aux_sym_5952.mono Finset.subset_union_right
  have hS' : AuxNs1935 W (I ∪ J) S := of_finset_lem_322 W Finset.subset_union_left hI
  rw [hχ _ s σ hs hσ _ (of_finset_lem_377 W hg hS'), hχ _ s σ hs hσ _ hS', ← W.act.mul, ← W.act.mul,
    ← eq_of_finset_lem_267 hg σ s hs hσ, inv_mul_cancel_right]

theorem finset_eq_lem_166 (hd : auxDef_3687 W) :
    ∃ cp : W.M.toAuxStruct26.Hom W.M.toAuxStruct26, aux_sym_3844.AuxNs2400 cp ∧
      (∀ (I : Finset aux_sym_247) (s : aux_sym_4202 aux_sym_247) (σ : Equiv.Perm aux_sym_247),
        (∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) →
        ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), AuxNs1935 W I S → cp.app κ S = (W.act.hom s).app κ S) ∧
      ∀ (g : aux_sym_4202 aux_sym_247) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
        cp.app κ ((W.act.hom g).app κ S) = (W.act.hom (aux_sym_240 g)).app κ (cp.app κ S) := by
  have hgen : ∀ (ι : Type) [Fintype ι],
      AuxStruct315.aux_decl_224 (L := W.M.Sub ι) {A | AuxStruct26.AuxNs457 (Set.range (aux_decl_945 W)) ι A} = Set.univ := by
    intro ι _
    refine Set.eq_univ_of_forall fun S => ?_
    simp only [AuxStruct315.aux_decl_224, Set.mem_setOf_eq]
    intro ε hε
    obtain ⟨S', hS', hd'⟩ := hd ι S ε hε
    refine ⟨S', aux_lem_10155 ?_ hS', hd'⟩
    rintro _ ⟨x, a, hx, rfl⟩
    exact ⟨some ⟨(x, a), hx⟩, rfl⟩
  obtain ⟨χ, hχ, hk⟩ := aux_sym_3844.aux_eq_lem_14672 (M := W.M) (N := W.M) (U := aux_decl_945 W) (V := optionDef_115 W)
    rfl rfl (fun a t => i_sup_of_matrix_option_lem W a t) hgen
  have h2 : ∀ (I : Finset aux_sym_247) (s : aux_sym_4202 aux_sym_247) (σ : Equiv.Perm aux_sym_247),
      (∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) → (∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) →
      ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), AuxNs1935 W I S → χ.app κ S = (W.act.hom s).app κ S := by
    intro I s σ hs hσ κ _ S hS
    unfold AuxNs1935 at hS
    induction hS with
    | gen hU =>
      obtain ⟨x, a, hx, rfl⟩ := hU
      have e : χ.app Unit ((W.F x).step a) = (W.F (x.aux_decl_2 0)).step a := hχ (some ⟨(x, a), ⟨I, hx⟩⟩)
      rw [e, W.aux_sym_9433 s x a ⟨I, hx⟩, eq_of_finset_lem_75 hx hs hσ]
    | bot ι => rw [BotHomClass.map_bot, BotHomClass.map_bot]
    | inf _ _ h_step_34693 h_step_53008 => rw [InfHomClass.map_inf, InfHomClass.map_inf, h_step_34693, h_step_53008]
    | sup _ _ h_step_34693 h_step_53008 => rw [SupHomClass.map_sup, SupHomClass.map_sup, h_step_34693, h_step_53008]
    | map t _ ih => rw [χ.aux_sym_2216, (W.act.hom s).aux_sym_2216, ih]
    | comap t _ ih => rw [χ.matrix_fld_24, (W.act.hom s).matrix_fld_24, ih]
  refine ⟨χ, hk, h2, fun g κ _ S => ?_⟩
  have hg : aux_sym_3844.AuxNs2400 (W.act.hom g) := fun ι _ S => W.fld_1840 g ι S
  have hg' : aux_sym_3844.AuxNs2400 (W.act.hom (aux_sym_240 g)) := fun ι _ S => W.fld_1840 (aux_sym_240 g) ι S
  exact aux_eq_lem_7791 W (f := fun S => χ.app κ ((W.act.hom g).app κ S))
    (f' := fun S => (W.act.hom (aux_sym_240 g)).app κ (χ.app κ S))
    (fun a b => by simp only [hk.aux_decl_247, hg.aux_decl_247]) (fun a b => by simp only [hk.aux_decl_247, hg'.aux_decl_247])
    (D := {S | W.AuxNs457 S}) (fun a ε hε => hd κ a ε hε) (fun b hb => eq_of_finset_lem_392 W χ h2 g hb) S

variable {W} (hd : auxDef_3687 W)

def aux_decl_406 : W.M.toAuxStruct26.Hom W.M.toAuxStruct26 := (finset_eq_lem_166 W hd).choose

theorem aux_lem_32529 : aux_sym_3844.AuxNs2400 (aux_decl_406 hd) := (finset_eq_lem_166 W hd).choose_spec.1

def auxDef_12312 (y : W.M.F) : W.M.F := aux_sym_3844.aux_decl_926 (aux_decl_406 hd) (fun A => aux_lem_32529 hd Unit A) y

theorem eq_of_finset_lem_391 {I S₀ : Finset aux_sym_247} {σ : Equiv.Perm aux_sym_247} {s : aux_sym_4202 aux_sym_247}
    (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n)
    (h_step_11691 : ∀ n ∉ S₀, σ n = n) {y : W.M.F} (hy : AuxNs6681 I y) : auxDef_12312 hd y = s • y := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [auxDef_12312, aux_sym_3844.aux_eq_lem_13902, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406]
  have hfix : ∀ (h : aux_sym_4202 aux_sym_247) (J : Finset aux_sym_247), Renaming h.1 J → Disjoint I J →
      (W.act.hom h).app Unit (y.step a) = y.step a := fun h J hh aux_sym_5952 => by
    have e := congrArg (fun z : W.M.F => z.step a) (hy h J hh aux_sym_5952)
    simpa only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406] using e
  refine AuxStruct315.aux_eq_lem_553 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (AuxStruct315.aux_le_lem_7355 _ _))
  obtain ⟨S', hS', hZS⟩ := hd Unit (y.step a) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'⟩ := aux_exists_lem_394 W hS'
  obtain ⟨σ', s', S₁, hs', hσ', hS₁⟩ := finset_eq_lem_77 (K' ∪ I)
  have hcp : (aux_decl_406 hd).app Unit S' = (W.act.hom s').app Unit S' :=
    (finset_eq_lem_166 W hd).choose_spec.2.1 (K' ∪ I) s' σ' hs' hσ' S' (of_finset_lem_322 W Finset.subset_union_left hK')
  have aux_sym_5952 : Renaming (s⁻¹ * s').1 ((S₀ ∪ S₁) \ I) :=
    of_finset_lem_32 hs hs' (fun n hn => (hσ' n (Finset.mem_union_right _ hn)).trans (hσ n hn).symm) h_step_11691 hS₁
  have hss : (W.act.hom s').app Unit (y.step a) = (W.act.hom s).app Unit (y.step a) := by
    calc (W.act.hom s').app Unit (y.step a) = (W.act.hom (s * (s⁻¹ * s'))).app Unit (y.step a) := by
          rw [mul_inv_cancel_left]
      _ = (W.act.hom s).app Unit (y.step a) := by rw [W.act.mul, hfix _ _ aux_sym_5952 Finset.disjoint_sdiff]
  have hka : aux_sym_3844.AuxNs2400 (W.act.hom s') := fun ι _ S => W.fld_1840 s' ι S
  calc AuxStruct315.aux_decl_247 ((aux_decl_406 hd).app Unit (y.step a)) ((W.act.hom s).app Unit (y.step a))
      ≤ AuxStruct315.aux_decl_247 ((aux_decl_406 hd).app Unit (y.step a)) ((aux_decl_406 hd).app Unit S') +
        AuxStruct315.aux_decl_247 ((aux_decl_406 hd).app Unit S') ((W.act.hom s).app Unit (y.step a)) := AuxStruct315.aux_le_lem_7107 _ _ _
    _ = AuxStruct315.aux_decl_247 (y.step a) S' + AuxStruct315.aux_decl_247 S' (y.step a) := by
        rw [(aux_lem_32529 hd).aux_decl_247, hcp, ← hss, hka.aux_decl_247]
    _ < 0 + ε := by rw [AuxStruct315.aux_eq_lem_10867 S']; linarith

theorem eq_of_finset_lem_406 (I : Finset aux_sym_247) : ∃ g : aux_sym_4202 aux_sym_247, ∀ y : W.M.F, AuxNs6681 I y → auxDef_12312 hd y = g • y := by
  obtain ⟨σ, s, S₀, hs, hσ, h_step_11691⟩ := finset_eq_lem_77 I
  exact ⟨s, fun y hy => eq_of_finset_lem_391 hd hs hσ h_step_11691 hy⟩

theorem aux_eq_lem_10108 (g : aux_sym_4202 aux_sym_247) (y : W.M.F) : auxDef_12312 hd (g • y) = aux_sym_240 g • auxDef_12312 hd y := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [auxDef_12312, aux_sym_3844.aux_eq_lem_13902, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_sym_4406]
  exact (finset_eq_lem_166 W hd).choose_spec.2.2 g (y.step a)

theorem of_finset_lem_69 {I : Finset aux_sym_247} {y : W.M.F} (hy : AuxNs6681 I y) :
    AuxNs6681 (I.image (aux_sym_247.aux_sym_240 0)) (auxDef_12312 hd y) := by
  obtain ⟨σ, s, S₀, hs, hσ, h_step_11691⟩ := finset_eq_lem_77 I
  rw [eq_of_finset_lem_391 hd hs hσ h_step_11691 hy]
  intro g I' hg hd'
  have hk : Renaming (s⁻¹ * g * s).1 (I'.image σ.symm) := aux_lem_32196 hs hg
  have hdisj : Disjoint I (I'.image σ.symm) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn'
    exact Finset.disjoint_left.1 hd' (Finset.mem_image_of_mem (aux_sym_247.aux_sym_240 0) hn)
      (by rw [← hσ _ hn, σ.apply_symm_apply]; exact hm)
  calc g • s • y = s • (s⁻¹ * g * s) • y := by
        rw [smul_smul, smul_smul]
        congr 1
        group
    _ = s • y := by rw [hy _ _ hk hdisj]

end aux_sym_10207.AuxNs1824
