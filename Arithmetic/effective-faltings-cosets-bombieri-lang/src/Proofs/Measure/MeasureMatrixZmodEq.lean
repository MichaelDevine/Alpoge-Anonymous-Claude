module

public import Proofs.Measure.MeasureZmodPrime52
public import Proofs.Topology.TendstoNhdsFilter4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

section Products
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, aux_sym_1797 → Γ α} {x y V : σ → W.M.F}
theorem finset_eq_of_nnreal_lem_10 (h : AuxNs2970 Z) (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) (hV : ∀ α, AuxNs3846 (V α) ∧ aux_sym_34 (Z α) (V α))
    (hs : ∀ α, AuxNs3846 (x α ⊞₂ V α)) (t : ℝ≥0) :
    aux_sym_4518 Finset.univ x ⊞₂ t • aux_sym_4518 Finset.univ V = aux_sym_4518 Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := aux_lem_9289 Unit (Loc.aux_decl_151 h.1)
  rw [aux_sym_670]
  refine (dist_finset_eq_lem_9 h ind.symm (fun α => (nnreal_eq_lem_69 (x α) (V α)).aux_lem_24856) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (aux_lem_5172 Z').1.zero (aux_lem_5172 Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨aux_lem_1820 (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.aux_sym_6021 ((hx α).2.aux_sym_6757 (h.1 α)) hu,
      (hV α).1.aux_sym_6021 ((hV α).2.aux_sym_6757 (h.1 α)) hu⟩) a b,
    (aux_lem_5172 _).1.box _ ((aux_lem_5172 _).1.smul a _ (hx α).2) _ ((aux_lem_5172 _).1.smul b _ (hV α).2)⟩

theorem aux_lem_32133 (h : AuxNs2970 Z) (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α)) (hy : ∀ α, AuxNs3846 (y α) ∧ aux_sym_34 (Z α) (y α))
    (hV : ∀ α, AuxNs3846 (V α) ∧ aux_sym_34 (Z α) (V α)) (aux_sym_10903 : ∀ α, AuxNs3846 (x α ⊞₂ V α)) (aux_sym_4960 : ∀ α, AuxNs3846 (y α ⊞₂ V α))
    (aux_sym_3679 : ∀ α, aux_sym_7087 (V α) (x α) (y α)) : aux_sym_7087 (aux_sym_4518 Finset.univ V) (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ y) := by
  refine tendsto_nhds_iff_lem_2.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => tendsto_nhds_iff_lem_2.1 (aux_sym_3679 α)))
  rw [finset_eq_of_nnreal_lem_10 h hx hV aux_sym_10903, finset_eq_of_nnreal_lem_10 h hy hV aux_sym_4960]
  exact dist_sum_le_of_finset_lem_2 _ _ _

theorem aux_eq_lem_16358 {Δ Θ : Type} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : AuxNs3846 V)
    (hV : aux_sym_34 Y V) (h_step_53136 : aux_sym_34 Y' Ξ) (hx : aux_sym_34 Y' x) (hy : aux_sym_34 Y' y) : distNnrealIInfDef (V ⊞₂ Ξ) x y = distNnrealIInfDef Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (aux_lem_5172 Y).1.smul t _ hV
  have h_step_53136 := (aux_lem_5172 Y').1.smul t _ h_step_53136
  have split : ∀ z : W.M.F, aux_sym_34 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [aux_sym_7451, aux_sym_7494 z, aux_sym_7494 z, (dist_eq_lem_62 h hN hV h_step_53136 hz).2]
  rw [split x hx, split y hy, (dist_eq_lem_62 h hN hV ((aux_lem_5172 Y').1.box _ hx _ h_step_53136) ((aux_lem_5172 Y').1.box _ hy _ h_step_53136)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem of_zmod_lem_9 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_6141 W n E) ∧ aux_sym_34 E (aux_sym_6141 W n E) := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  exact (nnreal_of_zmod_lem_9 (D := D) hE hB).2.1

theorem eq_of_zmod_lem_366 {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : aux_sym_34 (fun ω β => E (i β) ω) x) (hy : aux_sym_34 (fun ω β => E (i β) ω) y) :
    distNnrealIInfDef (zmodFinsetDef_2 W n E) x y = distNnrealIInfDef (zmodFinsetDef_2 W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D hE
  have aux_sym_6817 := fun α => of_zmod_lem_9 (W := W) ((aux_iff_lem_1763.1 hE).1 α)
  have split : zmodFinsetDef_2 W n E = (aux_sym_4518 (Finset.univ.map i)ᶜ fun α => aux_sym_6141 W n (E α)) ⊞₂ zmodFinsetDef_2 W n (E ∘ i) := by
    rw [zmodFinsetDef_2, zmodFinsetDef_2, ← Finset.union_compl (Finset.univ.map i), h.flat.eq_of_finset_lem_148 disjoint_compl_right fun α _ => h.aux_sym_6817 α,
      h.flat.eq_of_finset_lem_98 i fun β _ => h.aux_sym_6817 _, aux_sym_7494]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    aux_lem_4968 hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact aux_eq_lem_16358 ind (h.aux_sym_3123 _ (h.flat.aux_mem_lem_868 fun α _ => h.aux_sym_6817 α))
    ((aux_lem_5172 _).1.aux_sym_4518 fun α hα => (aux_sym_6817 α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((aux_lem_5172 _).1.aux_sym_4518 fun β _ => (aux_sym_6817 (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem aux_sym_2044 {E L : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) (hL : AuxNs6494 E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, aux_sym_5666 p (γ α i)) (t : ℝ≥0) :
    (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • zmodFinsetDef_2 W n E =
      aux_sym_4518 Finset.univ fun α => aux_sym_4518 (Finset.range n) fun i =>
        D.aux_sym_2265 (γ α i) (aux_sym_1611 p i ∘ L α) ⊞₂ t • aux_sym_9505 W (zmodDef_18 i E) := by
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D (hL.aux_sym_4795 hE)
  have low : ∀ i ∈ Finset.range n, t • aux_sym_9505 W (zmodDef_18 i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.aux_eq_lem_10333 (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← nnreal_card_eq_of_finset_lem, finset_eq_lem_114 hE, aux_sym_670,
    ← h.flat.aux_sym_8544 (fun α _ => h.nnreal_aux_3 (hγ α) α) fun _ _ => h.flat.aux_mem_lem_868 low]
  exact aux_eq_lem_11186 fun α _ => (h.flat.aux_sym_8544 (fun i hi => h.aux_sym_2265 (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem finset_of_matrix_zmod_lem_4 {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, aux_sym_5666 p (γ α i)) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))
      (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (zmodDef_46 (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have aux_sym_1626 := of_matrix_zmod_lem_7 E hg
  refine aux_sym_10229 (t := Fintype.card σ * t) ?_
  rw [aux_sym_2044 hE (of_matrix_zmod_lem_5 E hg) hγ, aux_sym_2044 hE aux_sym_1626 hγ]
  refine aux_eq_lem_11186 fun α _ => aux_eq_lem_11186 fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := zmod_sum_eq_lem_14 hi (g α)
  have ind : Indep (aux_sym_1611 p i ∘ zmodDef_46 (g α) E) (zmodDef_18 i E) := (aux_lem_16523 (aux_sym_1626.aux_sym_4795 hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((aux_sym_1626 i hi.le ω ω').2 (congrFun e))
  rw [← eq_of_nnreal_lem_301 (D.eqv _ (hγ α i)) (D.aux_sym_10656 (hγ α i) (ht α i hi))
    ((aux_iff_lem_1763.1 (aux_sym_8692 (aux_sym_1626.aux_sym_4795 hE))).1 (α, ⟨i, hi⟩)) ind κ, eq_of_zmod_lem_117 _ _ hi]
  exact congrArg (fun e => D.aux_sym_2265 (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem finset_of_matrix_zmod_lem_2 {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, aux_sym_5666 p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, aux_sym_34 (aux_sym_378 (g α) E) (x α))
    (h : ∀ α, aux_sym_7087 (aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) (x α) (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))) (hp : 3 ≤ p) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ x)
      (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (zmodDef_46 (g α) E)) := by
  obtain ⟨aux_sym_4795, ind⟩ := aux_iff_lem_1763.1 ((of_matrix_zmod_lem_5 E hg).aux_sym_4795 hE)
  have aux_sym_8270 := fun α => ((h α).aux_sym_1611 (aux_sym_4795 α) hp (hγ α)).1
  have ny := fun α => ((aux_sym_7087.aux_sym_169 _ (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))).aux_sym_1611 (aux_sym_4795 α) hp (hγ α)).1
  have := aux_lem_32133 ind (fun α => ⟨by simpa using aux_sym_8270 α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (of_nnreal_lem_153 (hγ α)).eqv.aux_sym_35 (aux_sym_4795 α)⟩) (fun α => of_zmod_lem_9 (aux_sym_4795 α))
    (fun α => by simpa using aux_sym_8270 α 1) (fun α => by simpa using ny α 1) h
  refine aux_sym_7087.trans ?_ (finset_of_matrix_zmod_lem_4 hE hg hγ)
  rwa [← (of_matrix_zmod_lem_5 E hg).aux_sym_3289 hE]

end aux_sym_4249.aux_sym_1256
