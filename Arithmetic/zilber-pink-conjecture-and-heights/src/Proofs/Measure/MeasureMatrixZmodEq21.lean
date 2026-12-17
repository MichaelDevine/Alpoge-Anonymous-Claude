module

public import Proofs.Measure.MeasureZmodPrime161

public import Proofs.Topology.TendstoNhdsFilter25

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_eq_lem_2827)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_6757)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
export _root_.aux_sym_4249.aux_sym_1256.AuxNs3846 (aux_sym_6021)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
export _root_.aux_sym_4249.aux_sym_1256.Loc (aux_decl_151)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_lem_17258)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_sum_le_of_finset_lem_2 distNnrealIInfDef aux_le_lem_8617 zmod_sum_eq_lem_14 nnreal_eq_lem_69 aux_lem_1820)
export _root_.aux_sym_4249.aux_sym_1256 (eq_of_nnreal_lem_301 aux_sym_670 tendsto_nhds_lem_101)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

section Products

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} {x y V : σ → W.M.F}

theorem finset_eq_of_nnreal_lem_10 (h : AuxNs2970 Z) (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α))
    (hV : ∀ α, AuxNs3846 (V α) ∧ aux_sym_34 (Z α) (V α)) (hs : ∀ α, AuxNs3846 (x α ⊞₂ V α)) (t : ℝ≥0) :
    aux_sym_4518 Finset.univ x ⊞₂ t • aux_sym_4518 Finset.univ V = aux_sym_4518 Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), aux_sym_6945 q → aux_sym_6129 (x α) q = 0 ∧ aux_sym_6129 (V α) q = 0 := fun α q hq =>
    ⟨AuxNs3846.aux_sym_6021 (hx α).1 (aux_sym_34.aux_sym_6757 (hx α).2 (h.1 α)) hq,
      AuxNs3846.aux_sym_6021 (hV α).1 (aux_sym_34.aux_sym_6757 (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : aux_sym_1797 => ()) := by
    refine ⟨Loc.aux_decl_151 h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [aux_sym_1069.aux_eq_lem_2827 (fun _ => trivial : ∀ _ : aux_sym_1797, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, AuxNs3846 y ∧ aux_sym_34 (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨aux_lem_1820 (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (aux_lem_5172 _).1.box _ ((aux_lem_5172 _).1.smul a _ (hx α).2) _ ((aux_lem_5172 _).1.smul b _ (hV α).2)⟩
  rw [aux_sym_670]
  exact (dist_finset_eq_lem_9 h hind (fun α => let hf := nnreal_eq_lem_69 (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, aux_sym_10020.zero_smul', aux_sym_4274]⟩)
    (fun α => ⟨0, t, by rw [aux_sym_10020.zero_smul', aux_sym_3680]⟩) (aux_lem_5172 _).1.zero
    (aux_lem_5172 _).1.zero).2.2.2

theorem aux_lem_32133 (h : AuxNs2970 Z) (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (Z α) (x α))
    (hy : ∀ α, AuxNs3846 (y α) ∧ aux_sym_34 (Z α) (y α)) (hV : ∀ α, AuxNs3846 (V α) ∧ aux_sym_34 (Z α) (V α))
    (aux_sym_10903 : ∀ α, AuxNs3846 (x α ⊞₂ V α)) (aux_sym_4960 : ∀ α, AuxNs3846 (y α ⊞₂ V α)) (aux_sym_3679 : ∀ α, aux_sym_7087 (V α) (x α) (y α)) :
    aux_sym_7087 (aux_sym_4518 Finset.univ V) (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => aux_sym_3679 α]
    exact tendsto_finsetSum Finset.univ fun α _ => tendsto_nhds_lem_101 (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_nhds_lem_101 _ _ _) hsum fun t => ?_)
    (aux_le_lem_8617 _ _ _)
  rw [finset_eq_of_nnreal_lem_10 h hx hV aux_sym_10903 t, finset_eq_of_nnreal_lem_10 h hy hV aux_sym_4960 t]
  exact dist_sum_le_of_finset_lem_2 _ _ _

theorem aux_eq_lem_16358 {Δ Θ : Type} {Y : aux_sym_1797 → Δ} {Y' : aux_sym_1797 → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : AuxNs3846 V) (hV : aux_sym_34 Y V) (h_step_53136 : aux_sym_34 Y' Ξ) (hx : aux_sym_34 Y' x) (hy : aux_sym_34 Y' y) :
    distNnrealIInfDef (V ⊞₂ Ξ) x y = distNnrealIInfDef Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : aux_sym_34 Y' a) (hb : aux_sym_34 Y' b) =>
    dist_eq_lem_62 h (hN.smul t) ((aux_lem_5172 Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, aux_sym_34 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [aux_sym_7451, aux_sym_7494 z, ← (hc t ((aux_lem_5172 Y').1.smul t _ h_step_53136) hz).2, aux_sym_7494 (t • Ξ)]
  unfold distNnrealIInfDef
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((aux_lem_5172 Y').1.box _ hx _ ((aux_lem_5172 Y').1.smul t _ h_step_53136))
    ((aux_lem_5172 Y').1.box _ hy _ ((aux_lem_5172 Y').1.smul t _ h_step_53136))).1

end Products

private theorem nnreal_finset_lem_2 {K : Type} [Field K] {M : aux_sym_3844 K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : AuxNs938 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((aux_sym_4518 Finset.univ fun α => aux_sym_4518 s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • aux_sym_4518 s F)) =
      aux_sym_4518 Finset.univ fun α => aux_sym_4518 s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.aux_mem_lem_868 hF)
  simp only [h.aux_sym_8544 (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← aux_sym_670]
  rw [h.aux_sym_8544 (fun α _ => h.aux_mem_lem_868 (ha α)) fun _ _ => hS, nnreal_card_eq_of_finset_lem, Finset.card_univ,
    mul_smul]

private theorem of_zmod_prime_lem_4 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))}
    (hE : AuxNs2909 fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {ϱ : ℝ≥0} (h_step_2350 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : AuxNs2909 (aux_sym_623 i a E)) :
    D.aux_sym_2265 γ (aux_sym_1611 p i ∘ aux_sym_378 a E) ⊞₂ ϱ • aux_sym_9505 W (zmodDef_18 i E) =
      D.aux_sym_2265 γ (aux_sym_623 i a E) ⊞₂ ϱ • aux_sym_9505 W (zmodDef_18 i E) := by
  obtain ⟨κ, hκ⟩ := zmod_sum_eq_lem_14 hi a
  have e : aux_sym_1611 p i ∘ aux_sym_378 a E = fun ω => aux_sym_623 i a E ω + κ (zmodDef_18 i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (aux_sym_623 i a E) (zmodDef_18 i E) :=
    aux_lem_4968 (aux_sym_8692 hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (iff_of_zmod_lem_8 hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact eq_of_nnreal_lem_301 (D.eqv γ hγ) (AuxNs413.aux_sym_10656 D hγ h_step_2350) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem of_zmod_lem_9 {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (aux_sym_6141 W n E) ∧ aux_sym_34 E (aux_sym_6141 W n E) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hE (of_finset_lem_76 (Z' := fun _ : aux_sym_1797 => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (nnreal_of_zmod_lem_9 (D := D) hE hB).2.1

theorem eq_of_zmod_lem_366 {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : aux_sym_34 (fun ω β => E (i β) ω) x)
    (hy : aux_sym_34 (fun ω β => E (i β) ω) y) :
    distNnrealIInfDef (zmodFinsetDef_2 W n E) x y = distNnrealIInfDef (zmodFinsetDef_2 W n (E ∘ i)) x y := by
  classical
  have hu := (aux_iff_lem_1763.1 hE).1
  obtain ⟨𝒦, h_step_11735, hm, hN⟩ := aux_mem_lem_1470 (W := W) (aux_iff_lem_1763.1 hE).2 fun α => of_zmod_lem_9 (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := aux_sym_4518 s fun α => aux_sym_6141 W n (E α)
  have hV : V ∈ 𝒦 := h_step_11735.aux_mem_lem_868 fun α _ => hm α
  have h_step_53136 : zmodFinsetDef_2 W n (E ∘ i) ∈ 𝒦 := h_step_11735.aux_mem_lem_868 fun β _ => hm (i β)
  have hsplit : zmodFinsetDef_2 W n E = V ⊞₂ zmodFinsetDef_2 W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [zmodFinsetDef_2, zmodFinsetDef_2, hu, h_step_11735.eq_of_finset_lem_148 (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, h_step_11735.eq_of_finset_lem_98 i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, aux_eq_lem_16358 (Y := Y) (aux_lem_4968 hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (aux_lem_5172 _).1.aux_sym_4518 fun α hα =>
      aux_sym_34.mono (of_zmod_lem_9 (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (aux_lem_5172 _).1.aux_sym_4518 fun β _ => aux_sym_34.mono (of_zmod_lem_9 (hu (i β))).2 fun _ _ e => congrFun e β

theorem finset_of_matrix_zmod_lem_4 {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, aux_sym_5666 p (γ α i)) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))
      (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (zmodDef_46 (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have h_step_2350 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → aux_sym_1797 → ZMod (p ^ (n + 1)), AuxNs6494 E L →
      ((aux_sym_4518 Finset.univ fun α => aux_sym_4518 (Finset.range (n + 1)) fun i =>
          D.aux_sym_2265 (γ α i) (aux_sym_1611 p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • aux_sym_4518 (Finset.range (n + 1)) fun i => aux_sym_9505 W (zmodDef_18 i E))) =
      aux_sym_4518 Finset.univ fun α => aux_sym_4518 (Finset.range (n + 1)) fun i =>
        D.aux_sym_2265 (γ α i) (aux_sym_1611 p i ∘ L α) ⊞₂ ϱ • aux_sym_9505 W (zmodDef_18 i E) := fun L hL => by
    obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D (AuxNs6494.aux_sym_4795 hL hE)
    exact nnreal_finset_lem_2 h_step_11735.flat _ (F := fun i => aux_sym_9505 W (zmodDef_18 i E))
      (fun α i hi => h_step_11735.aux_sym_2265 (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.aux_eq_lem_10333 (Finset.mem_range.1 hi).le]; exact h_step_11735.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := aux_sym_8692 (AuxNs6494.aux_sym_4795 (of_matrix_zmod_lem_7 E hg) hE)
  refine aux_sym_10229 (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [finset_eq_lem_114 hE]
  refine (mk _ (of_matrix_zmod_lem_5 E hg)).trans ((aux_eq_lem_11186 fun α _ => aux_eq_lem_11186 fun i hi => ?_).trans
    (mk _ (of_matrix_zmod_lem_7 E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : AuxNs2909 (aux_sym_623 i (g α) E) := by
    rw [← eq_of_zmod_lem_117 (g α) E hi']; exact (aux_iff_lem_1763.1 hu').1 (α, ⟨i, hi'⟩)
  rw [eq_of_zmod_lem_117 (g α) E hi']
  exact of_zmod_prime_lem_4 hE (g α) hi' (hγ α i) (h_step_2350 α i hi) hu

theorem finset_of_matrix_zmod_lem_2 {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, aux_sym_5666 p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, aux_sym_34 (aux_sym_378 (g α) E) (x α))
    (h : ∀ α, aux_sym_7087 (aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) (x α) (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E)))
    (hp : 3 ≤ p) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ x)
      (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D (n + 1) (γ α) (zmodDef_46 (g α) E)) := by
  have hL : AuxNs2909 fun ω α => aux_sym_378 (g α) E ω := AuxNs6494.aux_sym_4795 (of_matrix_zmod_lem_5 E hg) hE
  have h_step_43449 := (aux_iff_lem_1763.1 hL).1
  have h_step_24235 := fun α => aux_sym_7087.aux_sym_1611 (h_step_43449 α) hp (hγ α) (h α)
  have aux_sym_6294 := fun α => aux_sym_7087.aux_sym_1611 (D := D) (h_step_43449 α) hp (hγ α) (aux_sym_10229 (t := 0) rfl)
  have hy : ∀ α, AuxNs3846 (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E)) ∧
      aux_sym_34 (aux_sym_378 (g α) E) (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E)) := fun α => by
    obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D (E := fun (_ : Unit) => aux_sym_378 (g α) E)
      (aux_sym_1069.aux_lem_17925 (h_step_43449 α) (Equiv.funUnique Unit _).symm)
    have hm := AuxNs2004.nnreal_aux_3 h_step_11735 (hγ α) ()
    exact ⟨h_step_11735.aux_sym_3123 _ hm, aux_sym_34.mono (h_step_11735.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := aux_lem_32133 (Z := fun α => aux_sym_378 (g α) E) (x := x)
    (y := fun α => nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E))
    (V := fun α => aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) (aux_iff_lem_1763.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', aux_sym_4274] using (h_step_24235 α).1 0, hx α⟩) hy
    (fun α => of_zmod_lem_9 (h_step_43449 α)) (fun α => by simpa only [one_smul] using (h_step_24235 α).1 1)
    (fun α => by simpa only [one_smul] using (aux_sym_6294 α).1 1) h
  rw [show (aux_sym_4518 Finset.univ fun α => aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) = zmodFinsetDef_2 W (n + 1) E from
    AuxNs6494.aux_sym_3289 (of_matrix_zmod_lem_5 E hg) hE] at hA
  exact hA.trans (finset_of_matrix_zmod_lem_4 hE hg hγ)

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
