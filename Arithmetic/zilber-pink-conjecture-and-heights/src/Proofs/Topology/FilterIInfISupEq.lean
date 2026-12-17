module

public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs1048
open aux_sym_4249.aux_sym_1256
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section AuxNs1889
variable {e f g : aux_sym_340 M} {A B : M.Sub Unit}

theorem aux_eq_lem_9277 (he : e * e = e) (h : A ≤ aux_decl_375 e) : A.linearMapDef_4 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((AuxStruct26.Sub.aux_iff_lem_651 he).1 (h hx))
  exact le_antisymm (AuxStruct26.Sub.aux_iff_lem_1027.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem aux_iff_lem_1684 : A ≤ AuxStruct26.Sub.linearMapComapDef_2 f ⊥ ↔ A.linearMapDef_4 f = ⊥ :=
  (AuxStruct26.Sub.aux_lem_23800 f A ⊥).symm.trans le_bot_iff

theorem aux_le_lem_9718 (f : aux_sym_340 M) (A B : M.Sub Unit) :
    AuxStruct315.aux_decl_247 (L := M.Sub Unit) (A.linearMapDef_4 f) (B.linearMapDef_4 f) ≤ AuxStruct315.aux_decl_247 A B := by
  have key : ∀ A B : M.Sub Unit, AuxStruct315.rel (A.linearMapDef_4 f) (B.linearMapDef_4 f) ≤ AuxStruct315.rel A B :=
    fun A B => by
      rw [AuxStruct315.aux_eq_lem_12754, AuxStruct315.aux_eq_lem_12754, ← AuxStruct26.Sub.aux_eq_lem_12968]
      exact aux_sym_3844.aux_le_lem_4961 f le_sup_right
  rw [AuxStruct315.aux_eq_lem_3486, AuxStruct315.aux_eq_lem_3486]
  exact add_le_add (key A B) (key B A)

theorem aux_le_lem_4192 (A B : M.Sub Unit) : AuxStruct315.rel A B ≤ AuxStruct315.aux_decl_247 A B := by
  rw [AuxStruct315.aux_eq_lem_3486]
  linarith [AuxStruct315.aux_le_lem_9282 B A]

theorem aux_le_lem_7815 (h : B.linearMapDef_4 g = ⊥) (A : M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (M := M) (A.linearMapDef_4 g) ≤ AuxStruct315.rel A B := by
  have h₁ := aux_sym_3844.aux_eq_lem_3533 g A
  have h₂ := aux_sym_3844.aux_le_lem_1915 (inf_le_inf_left A (aux_iff_lem_1684.2 h))
  show _ ≤ aux_sym_3844.aux_sym_6360 A - aux_sym_3844.aux_sym_6360 (A ⊓ B)
  linarith

theorem aux_le_lem_8555 (he : e * e = e) (f : aux_sym_340 M) :
    aux_sym_3844.aux_sym_332 (f - e) ≤ AuxStruct315.rel (aux_decl_375 f) (aux_decl_375 e) + AuxStruct315.rel (aux_decl_375 (1 - f)) (aux_decl_375 (1 - e)) := by
  have aux_sym_7719 : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (aux_sym_3844.aux_le_lem_8422 _ _).trans ?_
  rw [aux_sym_3844.aux_eq_lem_9558, ← aux_lem_28019, ← aux_lem_28019, aux_eq_lem_10447, aux_eq_lem_10447]
  exact add_le_add (aux_le_lem_7815 (by rw [← aux_eq_lem_10447, aux_sym_7719.one_sub_mul_self, aux_iff_lem_715]) _)
    (aux_le_lem_7815 (by rw [← aux_eq_lem_10447, aux_sym_7719.mul_one_sub_self, aux_iff_lem_715]) _)

theorem aux_le_lem_8062 (f g h : aux_sym_340 M) : aux_sym_3844.aux_sym_332 (f - h) ≤ aux_sym_3844.aux_sym_332 (f - g) + aux_sym_3844.aux_sym_332 (g - h) := by
  have := aux_sym_3844.aux_le_lem_8422 (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem aux_eq_lem_13888 (f g : aux_sym_340 M) : aux_sym_3844.aux_sym_332 (f - g) = aux_sym_3844.aux_sym_332 (g - f) := by
  rw [← neg_sub, aux_sym_3844.aux_eq_lem_9558]

theorem aux_le_lem_1681 (c : K) (f : aux_sym_340 M) : aux_sym_3844.aux_sym_332 (c • f) ≤ aux_sym_3844.aux_sym_332 f :=
  aux_sym_3844.aux_le_lem_1915 (AuxStruct26.Sub.aux_le_lem_2718 c f ⊤)
end AuxNs1889

variable (G : AuxStruct56 M) {φ ψ : aux_sym_340 M} {S T : M.Sub Unit}

def auxDef_5989 (φ : aux_sym_340 M) : aux_sym_340 M := (G.aux_lem_233 fun i => G.π i * φ).choose

theorem aux_eq_lem_15661 (φ : aux_sym_340 M) (i : ℤ) : auxDef_5989 G φ * G.π i = G.π i * φ * G.π i :=
  (G.aux_lem_233 fun i => G.π i * φ).choose_spec i

theorem aux_eq_lem_2321 : auxDef_5989 G 1 = 1 :=
  G.aux_eq_lem_1357 fun i => by simp [aux_eq_lem_15661, G.idem]

theorem aux_eq_zero_lem_1946 : auxDef_5989 G 0 = 0 :=
  G.aux_eq_lem_1357 fun i => by simp [aux_eq_lem_15661]

theorem aux_eq_lem_3231 (φ ψ : aux_sym_340 M) : auxDef_5989 G (φ + ψ) = auxDef_5989 G φ + auxDef_5989 G ψ :=
  G.aux_eq_lem_1357 fun i => by simp [aux_eq_lem_15661, add_mul, mul_add]

theorem aux_eq_lem_15712 (φ ψ : aux_sym_340 M) : auxDef_5989 G (φ - ψ) = auxDef_5989 G φ - auxDef_5989 G ψ :=
  G.aux_eq_lem_1357 fun i => by simp [aux_eq_lem_15661, sub_mul, mul_sub]

theorem aux_eq_lem_15368 (c : K) (φ : aux_sym_340 M) : auxDef_5989 G (c • φ) = c • auxDef_5989 G φ :=
  G.aux_eq_lem_1357 fun i => by simp [aux_eq_lem_15661, smul_mul_assoc, mul_smul_comm]

theorem aux_eq_zero_lem_441 (i : ℤ) : G.π i * G.aux_sym_297 (Set.Ici (i + 1)) = 0 :=
  G.aux_eq_lem_1357 fun j => by
    rw [mul_assoc, G.aux_eq_lem_15655, zero_mul]
    split_ifs with h
    · exact G.aux_sym_8686 _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem aux_eq_lem_16037 (i : ℤ) : G.aux_sym_297 (Set.Ici i) = G.π i + G.aux_sym_297 (Set.Ici (i + 1)) := by
  rw [← G.aux_eq_lem_9134, sub_add_cancel]

variable {G} in
theorem aux_eq_lem_949 (h : ∀ i, Stab φ (G.aux_decl_218 i)) (i : ℤ) :
    G.π i * φ * G.aux_sym_297 (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.aux_sym_297 (Set.Ici (i + 1)) * (φ * G.aux_sym_297 (Set.Ici (i + 1))) =
      φ * G.aux_sym_297 (Set.Ici (i + 1)) := by
    rw [← aux_iff_lem_514 (G.aux_sym_617 _), aux_eq_lem_10447, ← G.aux_eq_lem_6705]
    exact h _
  rw [aux_eq_lem_16037, mul_add, mul_assoc _ φ (G.aux_sym_297 _), ← fix, ← mul_assoc, ← mul_assoc,
    aux_eq_zero_lem_441, zero_mul, zero_mul, add_zero]

variable {G} in
theorem aux_eq_lem_10391 (h : ∀ i, Stab φ (G.aux_decl_218 i)) (h' : ∀ i, Stab ψ (G.aux_decl_218 i)) :
    auxDef_5989 G (φ * ψ) = auxDef_5989 G φ * auxDef_5989 G ψ :=
  G.aux_eq_lem_1357 fun i => by
    have fix : G.aux_sym_297 (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← aux_iff_lem_514 (G.aux_sym_617 _), aux_eq_lem_10447, ← G.aux_eq_lem_6705]
      exact (AuxStruct26.Sub.aux_le_lem_3456 ψ (G.aux_le_lem_8385 le_rfl)).trans (h' i)
    rw [mul_assoc, aux_eq_lem_15661, aux_eq_lem_15661]
    simp only [← mul_assoc]
    rw [aux_eq_lem_15661, ← aux_eq_lem_949 h]
    simp only [mul_assoc, fix]

def aux_sym_2433 (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.aux_decl_218 i).linearMapDef_4 (G.π i)
def iSupDef (S : M.Sub Unit) : M.Sub Unit := ⨆ i, aux_sym_2433 G S i

theorem aux_le_lem_9523 (h : S ≤ T) : iSupDef G S ≤ iSupDef G T :=
  iSup_mono fun _ => AuxStruct26.Sub.aux_le_lem_3456 _ (inf_le_inf_right _ h)

theorem aux_eq_lem_4244 (i : ℤ) : G.aux_decl_218 i ⊓ AuxStruct26.Sub.linearMapComapDef_2 (G.π i) ⊥ = G.aux_decl_218 (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.aux_lem_16256 (by omega)) (aux_iff_lem_1684.2 ?_))
  · have hA : (G.aux_decl_218 i ⊓ AuxStruct26.Sub.linearMapComapDef_2 (G.π i) ⊥).linearMapDef_4 (G.π i) = ⊥ := aux_iff_lem_1684.1 inf_le_right
    refine (aux_eq_lem_9277 (G.aux_sym_617 _) (inf_le_left.trans (G.aux_eq_lem_6705 i).le)).ge.trans ?_
    rw [aux_eq_lem_16037, G.aux_eq_lem_6705 (i + 1)]
    exact (AuxStruct26.Sub.aux_le_lem_6401 _ _ _).trans (sup_le (hA.le.trans bot_le) (aux_le_lem_3203 _ _))
  · rw [G.aux_eq_lem_6705, ← aux_eq_lem_10447, aux_eq_zero_lem_441, aux_iff_lem_715]

theorem aux_lem_10467 (S : M.Sub Unit) (i : ℤ) :
    aux_sym_3844.aux_sym_6360 (aux_sym_2433 G S i) = aux_sym_3844.aux_sym_6360 (S ⊓ G.aux_decl_218 i) - aux_sym_3844.aux_sym_6360 (S ⊓ G.aux_decl_218 (i + 1)) := by
  have := aux_sym_3844.aux_eq_lem_3533 (G.π i) (S ⊓ G.aux_decl_218 i)
  rw [inf_assoc, aux_eq_lem_4244] at this
  unfold aux_sym_2433
  linarith

theorem i_sup_eq_lem_48 (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    aux_sym_3844.aux_sym_6360 (⨆ i ∈ Set.Ico a b, aux_sym_2433 G S i) = aux_sym_3844.aux_sym_6360 (S ⊓ G.aux_decl_218 a) - aux_sym_3844.aux_sym_6360 (S ⊓ G.aux_decl_218 b) := by
  induction b, h using Int.leInduction with
  | base => simp [aux_sym_3844.aux_eq_zero_lem_1398]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : aux_sym_2433 G S b ⊓ (⨆ i ∈ Set.Ico a b, aux_sym_2433 G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((aux_le_lem_3203 _ _).trans (G.aux_le_lem_8385 le_rfl))
        (iSup₂_le fun i hi => (aux_le_lem_3203 _ _).trans (G.aux_le_lem_8084 hi.2))).trans
        (G.aux_lem_330 b).inf_eq_bot.le)
    have := aux_sym_3844.aux_eq_lem_14465 (aux_sym_2433 G S b) (⨆ i ∈ Set.Ico a b, aux_sym_2433 G S i)
    rw [hd, aux_sym_3844.aux_eq_zero_lem_1398, aux_lem_10467, ih] at this
    rw [e, iSup_insert]
    linarith

theorem aux_eq_lem_5365 (S : M.Sub Unit) : aux_sym_3844.aux_sym_6360 (iSupDef G S) = aux_sym_3844.aux_sym_6360 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, aux_sym_2433 G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, aux_sym_2433 G S i = iSupDef G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (aux_sym_2433 G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => aux_sym_2433 G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.aux_decl_218 (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.i_sup_eq_lem_58.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.aux_lem_16256 (by omega))))
  have bot : ⨅ n : ℕ, G.aux_decl_218 n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.aux_lem_16256 (by omega)) :
      ⨅ n : ℕ, G.aux_decl_218 n ≤ ⨅ i : ℤ, G.aux_decl_218 i).trans G.i_inf_eq_lem_24.le)
  have dir : Monotone fun n : ℕ => G.aux_decl_218 (-(n : ℤ)) := fun m n h => G.aux_lem_16256 (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.aux_decl_218 (-(n : ℤ)) = S := by
    rw [← aux_sym_7861.i_sup_eq_lem_11 dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.aux_decl_218 n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := aux_sym_7861.tendsto_nhds_lem_146 mono
  have t₂ := aux_sym_7861.tendsto_nhds_lem_146 (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.aux_decl_218 (-(n : ℤ)))
  have t₃ := aux_sym_7861.tendsto_nhds_lem_204 (fun m n h => inf_le_inf_left S (G.aux_lem_16256 (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.aux_decl_218 n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (i_sup_eq_lem_48 G S (by omega)).symm)
  change aux_sym_3844.aux_sym_6360 _ = aux_sym_3844.aux_sym_6360 S - aux_sym_3844.aux_sym_6360 ⊥ at this
  rwa [aux_sym_3844.aux_eq_zero_lem_1398, sub_zero] at this

variable {G} in
theorem aux_eq_lem_14000 (h : ∀ i, Stab (G.π i) S) : iSupDef G S = S :=
  aux_sym_3844.aux_eq_lem_8229 (iSup_le fun i => (AuxStruct26.Sub.aux_le_lem_3456 _ inf_le_left).trans (h i))
    (aux_eq_lem_5365 G S).ge

variable {G} in
theorem aux_le_lem_599 (h : ∀ i, Stab φ (G.aux_decl_218 i)) (S : M.Sub Unit) :
    (iSupDef G S).linearMapDef_4 (auxDef_5989 G φ) ≤ iSupDef G (S.linearMapDef_4 φ) := by
  unfold iSupDef
  rw [aux_sym_3844.i_sup_eq_lem_75]
  refine iSup_mono fun i => ?_
  have fix := aux_eq_lem_9277 (G.aux_sym_617 (Set.Ici i))
    (inf_le_right.trans (G.aux_eq_lem_6705 i).le : S ⊓ G.aux_decl_218 i ≤ _)
  simp only [aux_sym_2433]
  rw [← AuxStruct26.Sub.aux_eq_lem_2636, aux_eq_lem_15661, ← aux_eq_lem_949 h, AuxStruct26.Sub.aux_eq_lem_2636, fix, AuxStruct26.Sub.aux_eq_lem_2636]
  exact AuxStruct26.Sub.aux_le_lem_3456 _
    (le_inf (AuxStruct26.Sub.aux_le_lem_3456 _ inf_le_left) ((AuxStruct26.Sub.aux_le_lem_3456 _ inf_le_right).trans (h i)))

variable {G} in
theorem aux_le_lem_7762 (h : ∀ i, Stab φ (G.aux_decl_218 i)) : aux_decl_375 (auxDef_5989 G φ) ≤ iSupDef G (aux_decl_375 φ) := by
  have := aux_le_lem_599 h ⊤
  rwa [aux_eq_lem_14000 (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem aux_le_lem_3708 (h : ∀ i, Stab φ (G.aux_decl_218 i)) : aux_sym_3844.aux_sym_332 (auxDef_5989 G φ) ≤ aux_sym_3844.aux_sym_332 φ :=
  (aux_sym_3844.aux_le_lem_1915 (aux_le_lem_7762 h)).trans (aux_eq_lem_5365 G _).le

variable {G} in
theorem aux_eq_lem_8691 {u : (aux_sym_340 M)ˣ} (h : ∀ i, Stab u.1 (G.aux_decl_218 i))
    (h' : ∀ i, Stab u⁻¹.1 (G.aux_decl_218 i)) (S : M.Sub Unit) :
    (iSupDef G S).linearMapDef_4 (auxDef_5989 G u.1) = iSupDef G (S.linearMapDef_4 u.1) := by
  let v : (aux_sym_340 M)ˣ := ⟨auxDef_5989 G u.1, auxDef_5989 G u⁻¹.1,
    by rw [← aux_eq_lem_10391 h h', u.mul_inv, aux_eq_lem_2321], by rw [← aux_eq_lem_10391 h' h, u.inv_mul, aux_eq_lem_2321]⟩
  refine aux_sym_3844.aux_eq_lem_8229 (aux_le_lem_599 h S) ?_
  rw [aux_eq_lem_5365, aux_eq_lem_3998 u, ← aux_eq_lem_5365 G S]
  exact (aux_eq_lem_3998 v _).ge

end aux_sym_4249.AuxNs4096.AuxNs1048
