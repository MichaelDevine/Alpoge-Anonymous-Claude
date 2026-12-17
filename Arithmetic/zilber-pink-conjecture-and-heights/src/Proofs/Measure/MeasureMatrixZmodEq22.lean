module

public import Proofs.ZMod.ZmodPrimeNnreal39

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
export _root_.aux_sym_4249.aux_sym_1256.Loc (aux_decl_151)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Loc
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_7087 (aux_sym_169)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_7087
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

theorem finset_sum_eq_lem_153 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {σ : Type} [Fintype σ]
    {Γ : σ → Type} {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) {𝒦 : σ → Set W.M.F}
    (flat : ∀ α, AuxNs938 (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) :
    ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => Z α ω) x) ∧
      ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ α, aux_sym_6129 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := aux_lem_9289 Unit (Loc.aux_decl_151 h.1)
  have z₀ : aux_sym_34 Z' (0 : W.M.F) := (aux_lem_5172 Z').1.zero
  have P := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    dist_finset_eq_lem_9 h ind.symm (fun α => (flat α).aux_lem_24856) hN hx hx' z₀ z₀
  simp only [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at P
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = aux_sym_4518 Finset.univ x},
    ⟨⟨fun _ => 0, fun α => (flat α).zero, (aux_eq_zero_lem_1626 fun _ _ => rfl).symm⟩, ?_, ?_, ?_⟩,
    fun α x hx => ?_, ?_, fun x x' hx hx' => (P hx hx').2.2.1⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), aux_sym_670 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (P hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(P hx hx').2.2.2, (P hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (P hz hx).2.2.1,
      (P hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · exact (((flat α).aux_eq_lem_3505 (Finset.mem_univ α) (by simpa using hx)
        fun β _ e => if_neg e).trans (if_pos rfl)).symm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(P hx hx).1, (aux_lem_5172 _).1.aux_sym_4518 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e =>
      congrFun e α⟩
namespace AuxNs4970
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, AuxNs218 D n η l) {σ : Type} [Fintype σ]

def aux_sym_113 (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  aux_sym_4518 Finset.univ fun α => nnrealFinsetDef_7 T (fun q => a (α, q)) (E α)

theorem eq_of_zmod_nnreal_lem_22 (E : aux_sym_1797 → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    aux_sym_113 T (fun _ : Unit => E) a = nnrealFinsetDef_7 T (fun q => a ((), q)) E := by
  simp [aux_sym_113, aux_sym_4518, Finset.univ_unique]
variable [DecidableEq σ] [W.IsDense] (h : AuxNs5211 p η Λ) {E : σ → aux_sym_1797 → ZMod (p ^ n)}
  (hE : AuxNs2909 fun ω α => E α ω)
include h hE

theorem sum_eq_lem_258 : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α a, nnrealFinsetDef_7 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
    ∀ a b, aux_sym_6129 (aux_sym_113 T E a) (aux_sym_113 T E b) = ∑ α, aux_sym_6129 (nnrealFinsetDef_7 T (fun q => a (α, q)) (E α))
      (nnrealFinsetDef_7 T (fun q => b (α, q)) (E α)) := by
  have hU := (aux_iff_lem_1763.1 hE).1
  obtain ⟨ℒ, fl, sub, hN, hip⟩ := finset_sum_eq_lem_153 (aux_iff_lem_1763.1 hE).2
    (fun α => aux_lem_1612 T (hU α) h) fun α _ hx => aux_lem_25958 (hU α) h hx
  exact ⟨ℒ, fl, fun α a => sub α (aux_mem_lem_47 T (E α) a), hN, fun a b =>
    hip _ _ (fun α => aux_mem_lem_47 T (E α) _) fun α => aux_mem_lem_47 T (E α) _⟩
theorem aux_eq_lem_7198 (a b : σ × Λ × Fin n → ℝ≥0) : aux_sym_113 T E (a + b) = aux_sym_113 T E a ⊞₂ aux_sym_113 T E b := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_eq_lem_258 T h hE
  unfold aux_sym_113
  rw [← fl.aux_sym_8544 (fun α _ => mem α _) fun α _ => mem α _]
  exact aux_eq_lem_11186 fun α _ => aux_sym_10549 T ((aux_iff_lem_1763.1 hE).1 α) h _ _
theorem sum_of_nnreal_lem_7 (a b : σ × Λ × Fin n → ℝ≥0) : aux_sym_6129 (aux_sym_113 T E a) (aux_sym_113 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η := by
  obtain ⟨-, -, -, -, hip⟩ := sum_eq_lem_258 T h hE
  rw [hip]
  exact Finset.sum_congr rfl fun α _ => sum_of_nnreal_lem_9 T ((aux_iff_lem_1763.1 hE).1 α) h _ _
theorem eq_of_nnreal_lem_283 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) :
    aux_sym_113 T E a = aux_sym_113 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_eq_lem_258 T h hE
  refine fl.finset_eq_lem_158 i (fun α => mem α _) fun α hα => ?_
  rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα]
  exact aux_sym_6338 T (E α)
theorem of_nnreal_lem_335 (a : σ × Λ × Fin n → ℝ≥0) :
    AuxNs3846 (aux_sym_113 T E a) ∧ aux_sym_34 (fun ω α => E α ω) (aux_sym_113 T E a) := by
  obtain ⟨ℒ, fl, mem, hN, -⟩ := sum_eq_lem_258 T h hE
  exact hN _ (fl.aux_mem_lem_868 fun α _ => mem α _)
theorem of_nnreal_lem_101 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : aux_sym_113 T E a =
    (nnrealFinsetDef_7 T (fun q => a (α, q)) (E α) ⊞₂ nnrealFinsetDef_7 T (fun q => a (γ, q)) (E γ)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase γ) fun δ => nnrealFinsetDef_7 T (fun q => a (δ, q)) (E δ) := by
  obtain ⟨ℒ, fl, mem, -⟩ := sum_eq_lem_258 T h hE
  exact fl.finset_eq_lem_94 e fun δ => mem δ _
omit h [W.IsDense] in
theorem aux_lem_21941 {α γ : σ} (e : α ≠ γ) : AuxNs2909 (aux_sym_352 (E α) (E γ)) :=
  aux_sym_7945.aux_lem_21941 hE e
omit h [W.IsDense] in
theorem aux_lem_19530 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    AuxNs2909 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun c => Function.update c α (β * c α + κ * c γ)
      invFun := fun c => Function.update c α (↑β⁻¹ * (c α - κ * c γ))
      left_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ]
      right_inv := fun c => funext fun δ => by
        by_cases hδ : δ = α <;> simp [Function.update_apply, e.symm, hδ] }
  convert hE.comp (aux_lem_18682 f) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [f, Function.update_apply, hδ]
theorem zmod_lem_109 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n))
    (i : Fin 2) (e : α ≠ γ)
    (ha : ∀ l m, aux_decl_195 (fun q => a (α, q)) l (m + i) ≤ aux_decl_195 (fun q => a (γ, q)) l m) :
    aux_sym_113 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a =
      aux_sym_113 T E a := by
  have hp2 : AuxNs2909 (aux_sym_352 (fun ω => β * E α ω) (E γ)) := by
    simpa using aux_lem_15142 (aux_sym_7945.aux_lem_21941 hE e) β 0
  have sh := zmod_of_nnreal_lem_25 T h i χ ha _ _ hp2
  rw [eq_of_zmod_nnreal_lem_54 T _ β ((aux_iff_lem_1763.1 hE).1 α)] at sh
  rw [of_nnreal_lem_101 T h (aux_lem_19530 hE e β _) e, of_nnreal_lem_101 T h hE e, Function.update_self,
    Function.update_of_ne e.symm, sh]
  congr 1
  exact aux_eq_lem_11186 fun δ hδ => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]
theorem of_nnreal_lem_284 {Δ : Type} {Z : aux_sym_1797 → Δ} (ind : Indep (fun ω α => E α ω) Z)
    (a b : σ × Λ × Fin n → ℝ≥0) {y y' : W.M.F} (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') :
    dist (aux_sym_113 T E a ⊞₂ y) (aux_sym_113 T E b ⊞₂ y') ^ 2 =
      dist (aux_sym_113 T E a) (aux_sym_113 T E b) ^ 2 + dist y y' ^ 2 := by
  have hU := (aux_iff_lem_1763.1 hE).1
  have d := fun {y y' : W.M.F} (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') => (dist_finset_eq_lem_9 (aux_iff_lem_1763.1 hE).2 ind
    (fun α => (aux_lem_1612 T (hU α) h).aux_lem_24856) (fun α _ hx => aux_lem_25958 (hU α) h hx)
    (fun α => aux_mem_lem_47 T (E α) fun q => a (α, q)) (fun α => aux_mem_lem_47 T (E α) fun q => b (α, q))
    hy hy').2.1
  have d₀ := d (aux_lem_5172 Z).1.zero (aux_lem_5172 Z).1.zero
  simp only [aux_sym_4274, dist_self] at d₀
  unfold aux_sym_113
  rw [d hy hy', d₀]
  ring
private theorem nnreal_finset_exists_lem_2 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) :
    ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0), (∀ α i, aux_sym_5666 p (γ α i)) ∧
      aux_sym_7087 Ξ (aux_sym_113 T E a) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (γ α) (E α)) := by
  rcases n with _ | m
  ·
    exact ⟨0, 0, fun _ _ => aux_lem_25878, by simp [aux_sym_113, nnrealFinsetDef_7, nnreal_aux_3, aux_sym_4518, aux_sym_7087.aux_sym_169]⟩
  have hU := (aux_iff_lem_1763.1 hE).1
  have hγ : ∀ α i, aux_sym_5666 p (∑ q : Λ × Fin (m + 1),
      if i ≤ (q.2 : ℕ) then a (α, q) • aux_sym_6937 η q.1 else 0) := fun α i =>
    sum_mem_of_nnreal_finset_lem_2 fun q _ => by split_ifs; exacts [(aux_sym_9561 η q.1).smul _, aux_lem_25878]
  have one : ∀ α, aux_sym_378 ((1 : Matrix σ σ _) α) E = E α := fun α =>
    funext fun ω => by simp [aux_sym_378, Matrix.one_apply]
  have digit : ∀ α i, aux_sym_623 i ((1 : Matrix σ σ _) α) E = aux_sym_1611 p i ∘ E α :=
    fun α i => funext fun ω => by
      simp [aux_sym_623, aux_sym_378, Matrix.one_apply, apply_ite (aux_sym_1611 p 0 : ZMod (p ^ (m + 1)) → ZMod p),
        AuxNs3348.eq_of_zmod_lem_220]
  have aux_sym_3679 := aux_sym_7565 (D := D) hE 1 isUnit_one _ hγ (fun α => nnrealFinsetDef_7 T (fun q => a (α, q)) (E α))
    (by simpa only [one] using fun α => (aux_lem_25958 (hU α) h (aux_mem_lem_47 T (E α) _)).2)
    (by simpa only [one] using fun α => sum_le_of_nnreal_lem_14 T (hU α) h fun q => a (α, q)) hp
  simp only [digit] at aux_sym_3679
  exact ⟨_, _, hγ, aux_sym_3679⟩
theorem aux_lem_18253 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : AuxNs3858 (aux_sym_113 T E a) := by
  obtain ⟨Ξ, γ, hγ, hn⟩ := nnreal_finset_exists_lem_2 T h hE hp a
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (AuxNs4970.aux_sym_8692 hE)
  rw [AuxNs3858, hn.aux_decl_3.1, hn.aux_decl_3.2.1]
  simp only [nnreal_aux_3, Function.comp_def]
  rw [aux_eq_lem_11186 fun α _ =>
    flat.finset_eq_lem_163 (w := fun i => D.aux_sym_2265 (γ α i) fun ω => aux_sym_1611 p i (E α ω)) fun i hi =>
      mem _ (α, ⟨i, hi⟩) (hγ α i), ← flat.finset_eq_lem_2 fun q => mem _ q (hγ q.1 q.2)]
  exact D.aux_sym_11003 hp (AuxNs4970.aux_sym_8692 hE) (fun q => γ q.1 q.2) fun q => hγ q.1 q.2
end AuxNs4970
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
