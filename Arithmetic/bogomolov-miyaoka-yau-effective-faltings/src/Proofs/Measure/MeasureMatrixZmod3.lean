module

public import Proofs.Measure.MeasureZmodPrime6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355

section Seq
variable {Γ : Type} [Fintype Γ]
def AuxNs1144 (E : ℕ → aux_sym_1797 → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), AuxNs2909 fun ω α => E (i α) ω
variable {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E)
include hE
theorem AuxNs1144.aux_sym_352 {a b : ℕ} (h : a ≠ b) : AuxNs2909 (aux_sym_352 (E a) (E b)) :=
  aux_lem_17925 (hE (Fin 2) ⟨![a, b], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩) (finTwoArrowEquiv Γ)
theorem AuxNs1144.aux_lem_412 : ∃ g, AuxStruct139 (E 0) (fun i => E (i + 1)) g := by
  choose g hg using fun i : ℕ =>
    aux_lem_28708 (hE.aux_sym_352 (a := 0) (b := 1) (by simp)) (hE.aux_sym_352 (a := 0) (b := i + 1) (by simp))
  refine ⟨g, fun i => congrArg (Prod.fst ∘ ·) (hg i), fun i => congrArg (Prod.snd ∘ ·) (hg i), fun i => ?_⟩
  refine (aux_lem_14674 (E := fun α : Fin (i + 2) => E α) (hE _ Fin.valEmbedding) (Fin.last _)).mono (fun _ _ e => e)
    fun _ _ e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, (Fin.last_pos).ne⟩
  · exact congrFun e ⟨⟨l + 1, by omega⟩, by simp [Fin.ext_iff]; omega⟩
end Seq

section AuxNs3089
variable {K : Type} [Field K] {W : AuxStruct53 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
omit [AddCommGroup Γ] in
theorem AuxNs1144.tendsto_nhds_lem_151 {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E) {z : (aux_sym_1797 → Γ) → (aux_sym_1797 → Γ) → W.M.F}
    (hz : ∀ (g : auxDef_4947) L L', AuxNs2909 (aux_sym_1256.aux_sym_352 L L') → g • z L L' = z (aux_decl_574 g L) (aux_decl_574 g L')) :
    Tendsto (aux_sym_2528 fun i => z (E 0) (E (i + 1))) atTop (𝓝 (aux_decl_921 (E 0) (z (E 0) (E 1)))) := by
  obtain ⟨g, hg⟩ := hE.aux_lem_412
  have aux_sym_3145 := hE.aux_sym_352 (a := 0) (b := 1) (by simp)
  have fix : aux_sym_34 (aux_sym_1256.aux_sym_352 (E 0) (E (0 + 1))) (z (E 0) (E 1)) := fun g e => by
    rw [hz g _ _ aux_sym_3145, show aux_decl_574 g (E 0) = E 0 from congrArg (Prod.fst ∘ ·) e,
      show aux_decl_574 g (E 1) = E 1 from congrArg (Prod.snd ∘ ·) e]
  have := (tendsto_nhds_le_lem_16 hg fix).2
  simp only [hz _ _ _ aux_sym_3145, hg.keep] at this
  exact this.congr fun N => aux_eq_lem_10742 fun i _ => congrArg _ (hg.move i)
def auxDef_2135 (c : ℝ≥0) (y : (aux_sym_1797 → Γ) → W.M.F) (L L' : aux_sym_1797 → Γ) : W.M.F := y L' ⊞₂ c • aux_sym_9505 W fun ω => L ω + L' ω
theorem eq_of_nnreal_lem_427 {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : auxDef_4947) (L L' : aux_sym_1797 → Γ) (h : AuxNs2909 (aux_sym_352 L L')) :
    g • auxDef_2135 c y L L' = auxDef_2135 c y (aux_decl_574 g L) (aux_decl_574 g L') := by
  rw [auxDef_2135, aux_sym_5795, smul_comm, hy g _ (aux_sym_10511 h), aux_sym_7913 g (aux_sym_10511 (aux_lem_3356 h)).1]
  rfl
theorem AuxNs1144.tendsto_nhds_of_nnreal_lem_2 {E : ℕ → aux_sym_1797 → Γ} (hE : AuxNs1144 E) {y : (aux_sym_1797 → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) :
    Tendsto (aux_sym_2528 fun i => auxDef_2135 c y (E 0) (E (i + 1))) atTop (𝓝 (aux_decl_243 W c y (E 0))) := by
  rw [eq_of_nnreal_lem_159 hy c (hE.aux_sym_352 (a := 0) (b := 1) (by simp))]
  exact hE.tendsto_nhds_lem_151 (eq_of_nnreal_lem_427 hy c)
end AuxNs3089

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n : ℕ}
theorem zmod_eq_zero_lem_7 : aux_sym_1611 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [aux_sym_1611]
theorem zmod_eq_lem_245 : aux_sym_1611 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt⟩
  simp [aux_sym_1611, ZMod.val_one]
def zmodNnrealDef_35 (D : AuxNs413 W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : aux_sym_1797 → ZMod (p ^ n)) : W.M.F :=
  aux_sym_8216 D β (zmodPrimeDef_23 p n ∘ L') ⊞₂ aux_sym_8216 D (fun _ _ => c) fun ω => zmodPrimeDef_23 p n (L ω) + zmodPrimeDef_23 p n (L' ω)

variable [W.IsDense] (D : AuxNs413 W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, aux_sym_5666 p (β i))
omit [W.IsDense] in
theorem aux_sym_8692 {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 (aux_sym_352 (zmodPrimeDef_23 p n ∘ L) (zmodPrimeDef_23 p n ∘ L')) := aux_lem_17925 h ((zmodPrimeDef_23 p n).prodCongr (zmodPrimeDef_23 p n))
omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_67 (β : ℕ → ℝ → ℝ≥0) (L : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_8216 D β (zmodPrimeDef_23 p n ∘ L) = nnreal_aux_3 D n β L := by
  rw [aux_sym_8216, ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
omit [W.IsDense] in
theorem finset_of_zmod_nnreal_lem_3 (β : ℕ → ℝ → ℝ≥0) (L L' : aux_sym_1797 → ZMod (p ^ n)) : zmodNnrealDef_35 D c β L L' =
    aux_sym_4518 (Finset.range n) (fun i => D.aux_sym_2265 (β i) (aux_sym_1611 p i ∘ L')) ⊞₂
      aux_sym_4518 (Finset.range n) fun i => D.aux_sym_2265 (fun _ => c) fun ω => aux_sym_1611 p i (L ω) + aux_sym_1611 p i (L' ω) := by
  rw [zmodNnrealDef_35, eq_of_zmod_nnreal_lem_67]
  exact congrArg _ (finset_eq_of_zmod_lem D fun _ => rfl)
include hβ
theorem eq_of_zmod_lem_106 (g : auxDef_4947) (L L' : aux_sym_1797 → ZMod (p ^ n)) (h : AuxNs2909 (aux_sym_352 L L')) :
    g • zmodNnrealDef_35 D c β L L' = zmodNnrealDef_35 D c β (aux_decl_574 g L) (aux_decl_574 g L') := by
  rw [zmodNnrealDef_35, aux_sym_5795]
  exact congrArg₂ _ ((aux_lem_16717 D hβ).eqv g _ (aux_sym_10511 (aux_sym_8692 h)))
    ((aux_lem_16717 D fun _ => aux_sym_5666.const c).eqv g _ (aux_sym_10511 (aux_lem_3356 (aux_sym_8692 h))))
theorem eq_of_zmod_nnreal_lem_63 {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, β i μ ≤ ϱ) {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L')) :
    aux_decl_921 L (zmodNnrealDef_35 D c β L L') = nnreal_aux_3 D n ((fun _ _ => c) ⊓ β) L := by
  rw [← eq_of_zmod_nnreal_lem_67, ← eq_of_nnreal_lem_282 D hβ (fun _ => aux_sym_5666.const c) h0 h_step_2350 (aux_sym_8692 h)]
  exact aux_eq_lem_9214 (fun _ _ e => (zmodPrimeDef_23 p n).injective e) (fun _ _ e => congrArg (zmodPrimeDef_23 p n) e) _

theorem of_zmod_lem_64 (hp : 3 ≤ p) {x : aux_sym_6687 W (n + 1)} (hx : Eqv x)
    (aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (n + 1) L) (x L) (nnreal_aux_3 D (n + 1) β L)) {L L' : aux_sym_1797 → ZMod (p ^ (n + 1))}
    (h : AuxNs2909 (aux_sym_352 L L')) : aux_sym_7087 (zmodFinsetDef_2 W (n + 1) ![L, L']) (auxDef_2135 c x L L') (zmodNnrealDef_35 D c β L L') := by
  have hE : AuxNs2909 fun ω α => ![L, L'] α ω := by
    convert aux_lem_17925 h (finTwoArrowEquiv _).symm using 1
    funext ω α
    fin_cases α <;> rfl
  have hS := aux_sym_10511 (aux_lem_3356 h)
  have e₀ : aux_sym_378 (!![0, 1; 1, 1] 0) ![L, L'] = L' := by funext ω; simp [aux_sym_378]
  have e₁ : aux_sym_378 (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [aux_sym_378]
  have := aux_sym_7565 (D := D) hE !![0, 1; 1, 1] (by simp [Matrix.isUnit_iff_isUnit_det]) ![β, fun _ _ => c]
    (Fin.forall_fin_two.2 ⟨hβ, fun _ => aux_sym_5666.const c⟩) ![x L', c • aux_sym_9505 W fun ω => L ω + L' ω]
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ hx.aux_sym_35 (aux_sym_10511 h), e₁.symm ▸ (aux_lem_5172 _).1.smul c _ (aux_sym_9660 hS.1)⟩)
    (Fin.forall_fin_two.2 ⟨e₀.symm ▸ aux_sym_3679 L' (aux_sym_10511 h), e₁.symm ▸ aux_sym_10229 (t := 0) ?_⟩) hp
  · rw [finset_eq_lem_94, finset_eq_lem_94] at this
    have d₀ : ∀ i, aux_sym_623 i (!![0, 1; 1, 1] 0) ![L, L'] = aux_sym_1611 p i ∘ L' := fun i => by
      funext ω
      simp [aux_sym_623, aux_sym_378, zmod_eq_zero_lem_7, zmod_eq_lem_245]
    have d₁ : ∀ i, aux_sym_623 i (!![0, 1; 1, 1] 1) ![L, L'] = fun ω => aux_sym_1611 p i (L ω) + aux_sym_1611 p i (L' ω) := fun i => by
      funext ω
      simp [aux_sym_623, aux_sym_378, zmod_eq_lem_245]
    simp only [d₀, d₁] at this
    rw [finset_of_zmod_nnreal_lem_3]
    exact this
  · have const : (fun _ _ => c : ℕ → ℝ → ℝ≥0) = c • fun _ => 1 := by
      funext i μ
      simp
    change (c • aux_sym_9505 W _) ⊞₂ _ = nnreal_aux_3 D _ (fun _ _ => c) _ ⊞₂ _
    rw [const, (integral_finset_eq_of_zmod_lem (γ := fun _ => 1) (fun _ => aux_sym_5666.const 1) hβ c hS).2.1, aux_sym_10185 hS]

omit [W.IsDense] in
theorem of_zmod_lem_87 {Ξ h_step_14826 : W.M.F} (aux_sym_2786 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {L L' : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 L L'))
    (aux_sym_10934 : ∀ i < n, ∀ y, aux_sym_34 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) y → aux_sym_6440.AuxNs5301 Ξ h_step_14826 y) :
    aux_sym_6440.AuxNs5301 Ξ h_step_14826 (zmodNnrealDef_35 D c β L L') := by
  have cone := (aux_lem_1103 W.mass aux_sym_2786).cone
  have aux_sym_4795 : ∀ i < n, AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ L) (aux_sym_1611 p i ∘ L')) := fun i hi => aux_sym_3104.2
    ⟨(aux_sym_9113 h).comp (zmod_lem_154 hi), (aux_sym_10511 h).comp (zmod_lem_154 hi),
      (aux_lem_29603 h).mono (fun _ _ e => congrArg (aux_sym_1611 p i) e) fun _ _ e => congrArg (aux_sym_1611 p i) e⟩
  rw [finset_of_zmod_nnreal_lem_3]
  refine cone.box _ (cone.aux_sym_4518 fun i hi => ?_) _ (cone.aux_sym_4518 fun i hi => ?_) <;> rw [Finset.mem_range] at hi
  · exact aux_sym_10934 i hi _ (((D.eqv _ (hβ i)).aux_sym_35 (aux_sym_10511 (aux_sym_4795 i hi))).mono fun _ _ e => congrArg Prod.snd e)
  · exact aux_sym_10934 i hi _ (((D.eqv _ (aux_sym_5666.const c)).aux_sym_35 (aux_sym_10511 (aux_lem_3356 (aux_sym_4795 i hi)))).mono
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem eq_of_zmod_lem_212 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : aux_sym_34 (E a) x) (hy : aux_sym_34 (E a) y) :
    distNnrealIInfDef (zmodFinsetDef_2 W n E) x y = distNnrealIInfDef (aux_sym_6141 W n (E a)) x y := by
  obtain ⟨aux_sym_4795, ind⟩ := aux_iff_lem_1763.1 hE
  have basic : ∀ α, AuxNs3846 (aux_sym_6141 W n (E α)) ∧ aux_sym_34 (E α) (aux_sym_6141 W n (E α)) := fun α => by
    obtain ⟨Z, -, aux_sym_5944⟩ := aux_lem_9289 Unit (aux_sym_4795 α).1
    obtain ⟨B, hB, -⟩ := (aux_sym_4795 α).aux_lem_17258 aux_sym_5944.symm
    exact (nnreal_of_zmod_lem_9 (D := D) (aux_sym_4795 α) hB).2.1
  obtain ⟨𝒦, flat, mem, aux_sym_3123⟩ := aux_mem_lem_1470 ind basic
  rw [zmodFinsetDef_2, ← Finset.insert_erase (Finset.mem_univ a), eq_of_finset_lem_289 flat (Finset.notMem_erase a _) fun α _ => mem α]
  refine aux_eq_lem_16358 (aux_lem_14674 hE a).symm (aux_sym_3123 _ ((aux_lem_28937 flat).aux_sym_4518 fun α _ => mem α))
    ((aux_lem_5172 _).1.aux_sym_4518 fun α hα => (basic α).2.mono fun _ _ e => ?_) (basic a).2 hx hy
  exact congrFun e ⟨α, (Finset.mem_erase.1 hα).1⟩

theorem aux_decl_293 (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (h_step_2350 : ∀ i μ, β i μ ≤ ϱ) {x : aux_sym_6687 W (n + 1)} (hx : Eqv x)
    (aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (n + 1) L) (x L) (nnreal_aux_3 D (n + 1) β L))
    {E : ℕ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs1144 E) :
    aux_sym_2804 (aux_decl_243 W c x (E 0)) ^ 2 +
      distNnrealIInfDef (aux_sym_6141 W (n + 1) (E 0)) (aux_decl_243 W c x (E 0)) (nnreal_aux_3 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        aux_sym_2804 (nnreal_aux_3 D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have aux_sym_3145 := hE.aux_sym_352 (a := 0) (b := 1) (by simp)
  have lim := hE.tendsto_nhds_lem_151 (eq_of_zmod_lem_106 D c hβ)
  rw [eq_of_zmod_nnreal_lem_63 D c hβ h0 h_step_2350 aux_sym_3145] at lim
  refine le_of_tendsto_nhds_lem_9 (hE.tendsto_nhds_of_nnreal_lem_2 hx c) lim fun N => ?_
  have hN : AuxNs2909 fun ω (α : Fin (N + 2)) => E α ω := hE _ Fin.valEmbedding
  obtain ⟨Z, -, aux_sym_5944⟩ := aux_lem_9289 Unit hN.1
  obtain ⟨B, hB, -⟩ := hN.aux_lem_17258 aux_sym_5944.symm
  obtain ⟨h_step_14826, aux_sym_2786, -, -, -, aux_sym_10934⟩ := lt_of_zmod_lem_11 (W := W) (E := fun α : Fin (N + 2) => E α) hN hB
  refine ⟨_, h_step_14826, aux_sym_2786, fun i hi => ⟨?_, ?_⟩, (eq_of_zmod_lem_212 D hN 0 ((of_nnreal_lem_163 hx c).aux_sym_35 (aux_sym_9113 aux_sym_3145))
    ((of_nnreal_lem_153 fun i => (aux_sym_5666.const c).min (hβ i).1).eqv.aux_sym_35 (aux_sym_9113 aux_sym_3145))).ge⟩
  · exact of_zmod_lem_87 D c hβ aux_sym_2786 (hE.aux_sym_352 (by simp)) fun m hm y hy => aux_sym_10934 m hm y
      (hy.mono fun _ _ e => Prod.ext (congrFun e 0) (congrFun e ⟨i + 1, by omega⟩))
  · have h := hE.aux_sym_352 (a := 0) (b := i + 1) (by simp)
    let ι : Fin 2 ↪ Fin (N + 2) := ⟨![0, ⟨i + 1, by omega⟩], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]⟩
    have fix : ∀ z : (aux_sym_1797 → ZMod (p ^ (n + 1))) → (aux_sym_1797 → ZMod (p ^ (n + 1))) → W.M.F,
        (∀ (g : auxDef_4947) L L', AuxNs2909 (aux_sym_352 L L') → g • z L L' = z (aux_decl_574 g L) (aux_decl_574 g L')) →
        aux_sym_34 (fun ω b => E (ι b) ω) (z (E 0) (E (i + 1))) := fun z hz g e => by
      rw [hz g _ _ h, show aux_decl_574 g (E 0) = E 0 from congrArg (fun f ω => f ω 0) e,
        show aux_decl_574 g (E (i + 1)) = E (i + 1) from congrArg (fun f ω => f ω 1) e]
    refine (iff_of_zmod_lem_17 (E := fun α : Fin (N + 2) => E α) hN ι (fix _ (eq_of_nnreal_lem_427 hx c)) (fix _ (eq_of_zmod_lem_106 D c hβ))).2 ?_
    convert of_zmod_lem_64 D c hβ hp hx aux_sym_3679 h using 2
    funext b
    fin_cases b <;> rfl

end aux_sym_4249.aux_sym_1256.AuxNs1266
