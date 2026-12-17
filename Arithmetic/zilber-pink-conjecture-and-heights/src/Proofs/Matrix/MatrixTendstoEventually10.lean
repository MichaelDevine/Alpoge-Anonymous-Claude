module

public import Proofs.Matrix.MatrixTendstoEventuallyEq5

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs113

variable {F F' : Flat} {I I' : Finset auxDef_9505} {r : aux_sym_9784 (auxDef_200 I × auxDef_200 I') (auxDef_200 I × auxDef_200 I')}

abbrev AuxNs1181 (F F' : Flat) (I I' : Finset auxDef_9505) (r : aux_sym_9784 (auxDef_200 I × auxDef_200 I') (auxDef_200 I × auxDef_200 I')) :
    Prop :=
  AuxNs1708 F (aux_sym_6262 : Filter (ℕ × AuxNs29)) 1 (fun c z => (finsetDef_212 F' I c.1 z).mul (finsetDef_212 F' I' c.2 z))
    (fun k z => (aux_sym_425 F I k.1 z).mul (aux_sym_425 F I' k.2 z)) r

theorem of_filter_lem_4 {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, aux_sym_340 (𝒜 σ)} {u' : C' → ∀ σ, aux_sym_340 (ℬ σ)} (h : AuxNs641 𝒰 u) (h' : AuxNs641 𝒰 u') :
    AuxNs641 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [aux_sym_340.aux_eq_lem_9183, max_self] using (h c.1).max (h' c.2)

theorem exists_of_finset_lem_8 (hm : AuxNs563 F F') (hF : F.AuxNs5223) (hF' : F'.AuxNs5223) (I I' : Finset auxDef_9505) :
    ∃ r, AuxNs1181 F F' I I' r ∧ r.AuxNs4561 :=
  exists_of_eventually_filter_lem_4 F aux_sym_6262 one_pos _ _ (of_filter_lem_4 filter_lem_17 filter_lem_17)
    (of_filter_lem_4 filter_lem_24 filter_lem_24) fun c k => by
      obtain ⟨B, hB⟩ := eventually_filter_le_lem_15 hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := eventually_filter_le_lem_15 hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [aux_eq_lem_7883]
      exact mul_le_mul hz.1 hz.2 (aux_sym_10314.aux_le_lem_863 ..) ((aux_sym_10314.aux_le_lem_863 ..).trans hz.1)

theorem AuxNs1181.aux_sym_159 (hm : AuxNs563 F F') (h : AuxNs1181 F F' I I' r) :
    AuxNs1181 F' F I I' r.aux_sym_159 := by
  intro ι κ _ _ b a m
  have h' := AuxNs1708.aux_sym_159 hm @h b a m
  simp only [aux_eq_lem_4558, aux_eq_lem_9812] at h'
  exact h'

theorem AuxNs1181.aux_sym_5770 (hF : F.AuxNs5223) (h : AuxNs1181 F F' I I' r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x)
    (hσ : 0 < aux_sym_9948 I x) (b : ℝ) (k : auxDef_200 I') :
    r.AuxNs1667 (finsetDef_108 I x b, k) (auxDef_13900 I aux_sym_1917.aux_sym_256, k) :=
  AuxNs1708.aux_sym_5770 F one_pos @h filter_lem_24 (.of_forall fun z => (aux_lem_33198 z).2)
    (by rw [aux_eq_lem_15993 hx hσ]; exact eventually_filter_le_lem_33 hF _) k

theorem AuxNs1181.aux_sym_9144 (hF : F.AuxNs5223) (h : AuxNs1181 F F' I I' r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I' x)
    (hσ : 0 < aux_sym_9948 I' x) (b : ℝ) (k : auxDef_200 I) :
    r.AuxNs1667 (k, finsetDef_108 I' x b) (k, auxDef_13900 I' aux_sym_1917.aux_sym_256) :=
  AuxNs1708.aux_sym_9144 F one_pos @h filter_lem_24 (.of_forall fun z => (aux_lem_33198 z).2)
    (by rw [aux_eq_lem_15993 hx hσ]; exact eventually_filter_le_lem_33 hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)}
  {a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)}

def matrixFinsetDef (F : Flat) (I I' : Finset auxDef_9505) (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (aux_sym_5631 1 (fun k => (aux_sym_10296 (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (aux_sym_10296 (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def matrixFinsetDef_5 (F : Flat) (I I' : Finset auxDef_9505) (b : κ → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505))
    (a : ι → Tag (aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (aux_sym_5631 1 (fun k => ((aux_sym_10296 I j (b k).c.1).mul (aux_sym_10296 I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((aux_sym_10296 I j (a i).c.1).mul (aux_sym_10296 I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, AuxNs2717 I (b k).c.1 ∧ AuxNs2717 I' (b k).c.2)
  (ha : ∀ i, AuxNs2717 I (a i).c.1 ∧ AuxNs2717 I' (a i).c.2)
include hb ha

theorem tendsto_nhds_lem_275 {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h₀ : AuxNs2945 F r₀) :
    Tendsto (matrixFinsetDef F I I' b a m) aux_sym_265
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505 => p.1.add p.2) ∘ b)
    (Tag.map (fun p : aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505 => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem AuxNs1181.tendsto_nhds_lem_135 (h : AuxNs1181 F F' I I' r) :
    Tendsto (fun z : ℕ × AuxNs29 => matrixFinsetDef_5 F I I' b a m z.2.2.2) aux_sym_6262
      (𝓝 (r.N (Tag.map (Prod.map (auxDef_13900 I) (auxDef_13900 I')) ∘ b)
        (Tag.map (Prod.map (auxDef_13900 I) (auxDef_13900 I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => eq_of_matrix_lem_440 one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, aux_eq_lem_4673 (hb k).1, aux_eq_lem_4673 (hb k).2]
    exact aux_lem_25646 _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact aux_lem_10157 (aux_lem_2003 (aux_lem_11760 (ha i).1 z) (aux_lem_11760 (ha i).2 z)) _

theorem eventually_filter_le_lem_35 (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    matrixFinsetDef F I I' b a m j ≤ η * matrixFinsetDef_5 F I I' b a m j ∧
      matrixFinsetDef_5 F I I' b a m j ≤ η * matrixFinsetDef F I I' b a m j :=
  eventually_filter_of_matrix_lem F hd b a m hb ha hη

theorem AuxNs1181.aux_decl_353 {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (h : AuxNs1181 F F' I I' r)
    (h₀ : AuxNs2945 F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (auxDef_13900 I) (auxDef_13900 I')) ∘ b) (Tag.map (Prod.map (auxDef_13900 I) (auxDef_13900 I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.tendsto_nhds_lem_135 m hb ha
  have hY := (tendsto_nhds_lem_275 m hb ha h₀).comp tendsto_lem_6
  have aux_sym_398 := fun {η : ℝ} (hη : 1 < η) =>
    tendsto_filter_lem_13.eventually (eventually_filter_le_lem_35 (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((aux_sym_398 hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((aux_sym_398 hη).mono fun _ h => h.1)

end cover

theorem AuxStruct10.aux_nonempty_lem_84 {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} (S : AuxStruct10 F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (MatrixFinsetStruct r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := exists_of_finset_lem_13 S.mirror S.aux_sym_5556 S.fld_2743 I
  obtain ⟨r₂, h₂, s₂⟩ := exists_of_finset_lem_13 S.mirror S.aux_sym_5556 S.fld_2743 I'
  obtain ⟨r, h, s⟩ := exists_of_finset_lem_8 S.mirror S.aux_sym_5556 S.fld_2743 I I'
  have aux_sym_8036 : ∀ᶠ z in (aux_sym_6262 : Filter (ℕ × AuxNs29)),
      Nonempty (aux_sym_8238 I z.2.2.2) ∧ Nonempty (aux_sym_8238 I' z.2.2.2) :=
    ((eventually_filter_le_of_finset_lem I).and (eventually_filter_le_of_finset_lem I')).mono fun _ h =>
      ⟨aux_sym_8238.aux_nonempty_lem h.1, aux_sym_8238.aux_nonempty_lem h.2⟩
  exact ⟨{
    A := S.aux_sym_37 h₁ s₁
    B := S.aux_sym_37 h₂ s₂
    r := r
    aux_sym_595 := s
    mul := AuxNs1708.mul F one_pos @h₁ @h₂ @h filter_lem_17 filter_lem_24 filter_lem_17
      filter_lem_24 aux_sym_8036
    agree := fun b a m hb ha => AuxNs1181.aux_decl_353 m hb ha @h S.fld_1168 hd
    aux_sym_3814 := fun x b u' hx hσ => AuxNs1445.AuxNs1667.aux_lem_29622
      (AuxNs1181.aux_sym_5770 S.fld_2743 (AuxNs1181.aux_sym_159 S.mirror @h) hx hσ (-b) u')
    aux_sym_6785 := fun x b u hx hσ => AuxNs1445.AuxNs1667.aux_lem_29622
      (AuxNs1181.aux_sym_9144 S.fld_2743 (AuxNs1181.aux_sym_159 S.mirror @h) hx hσ (-b) u)
    aux_sym_5770 := fun x b τ' hx hσ => AuxNs1181.aux_sym_5770 S.aux_sym_5556 @h hx hσ b τ'
    aux_sym_9144 := fun x b τ hx hσ => AuxNs1181.aux_sym_9144 S.aux_sym_5556 @h hx hσ b τ }⟩

end aux_sym_4249.AuxNs65.AuxNs113
