module

public import Proofs.ZMod.ZmodPrimeNnreal14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

theorem finset_sum_eq_lem_153 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, aux_sym_1797 → Γ α} (h : AuxNs2970 Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, AuxNs938 (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, AuxNs3846 x ∧ aux_sym_34 (Z α) x) : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        aux_sym_6129 (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') = ∑ α, aux_sym_6129 (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := aux_lem_9289 Unit (Loc.aux_decl_151 h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    dist_finset_eq_lem_9 h ind.symm (fun α => (flat α).aux_lem_24856) hN hx hx' (aux_lem_5172 Z').1.zero (aux_lem_5172 Z').1.zero
  simp only [aux_sym_4274, aux_eq_zero_lem_1076, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = aux_sym_4518 Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (aux_eq_zero_lem_1626 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), aux_sym_670 c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).aux_eq_lem_3505 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (aux_lem_5172 _).1.aux_sym_4518 fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace AuxNs4970
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, AuxNs218 D n η l) {σ : Type} [Fintype σ]

def aux_sym_113 (E : σ → aux_sym_1797 → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  aux_sym_4518 Finset.univ fun α => nnrealFinsetDef_7 T (fun q => a (α, q)) (E α)

theorem eq_of_zmod_nnreal_lem_22 (E : aux_sym_1797 → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    aux_sym_113 T (fun _ : Unit => E) a = nnrealFinsetDef_7 T (fun q => a ((), q)) E := by
  rw [aux_sym_113, Finset.univ_unique, aux_eq_lem_1467]

variable [DecidableEq σ] [W.IsDense] (h : AuxNs5211 p η Λ) {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
include h hE

theorem sum_eq_lem_258 : ∃ ℒ : Set W.M.F, AuxNs938 ℒ ∧ (∀ α a, nnrealFinsetDef_7 T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x) ∧
    ∀ a b, aux_sym_6129 (aux_sym_113 T E a) (aux_sym_113 T E b) = ∑ α, aux_sym_6129 (nnrealFinsetDef_7 T (fun q => a (α, q)) (E α))
      (nnrealFinsetDef_7 T (fun q => b (α, q)) (E α)) := by
  obtain ⟨aux_sym_4795, ind⟩ := aux_iff_lem_1763.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    finset_sum_eq_lem_153 ind (fun α => aux_lem_1612 T (aux_sym_4795 α) h) fun α x hx => aux_lem_25958 (aux_sym_4795 α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (aux_mem_lem_47 T _ a), hN, fun a b =>
    prod _ _ (fun α => aux_mem_lem_47 T _ _) fun α => aux_mem_lem_47 T _ _⟩

theorem aux_eq_lem_7198 (a b : σ × Λ × Fin n → ℝ≥0) : aux_sym_113 T E (a + b) = aux_sym_113 T E a ⊞₂ aux_sym_113 T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := sum_eq_lem_258 T h hE
  rw [aux_sym_113, aux_sym_113, aux_sym_113, ← flat.aux_sym_8544 (fun α _ => mem α _) fun α _ => mem α _]
  exact aux_eq_lem_11186 fun α _ => aux_sym_10549 T ((aux_iff_lem_1763.1 hE).1 α) h _ _

theorem sum_of_nnreal_lem_7 (a b : σ × Λ × Fin n → ℝ≥0) : aux_sym_6129 (aux_sym_113 T E a) (aux_sym_113 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * aux_sym_197 η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := sum_eq_lem_258 T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => sum_of_nnreal_lem_9 T ((aux_iff_lem_1763.1 hE).1 α) h _ _

theorem eq_of_nnreal_lem_283 {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : aux_sym_113 T E a = aux_sym_113 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := sum_eq_lem_258 T h hE
  exact flat.finset_eq_lem_158 i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, aux_sym_6338]

theorem of_nnreal_lem_335 (a : σ × Λ × Fin n → ℝ≥0) : AuxNs3846 (aux_sym_113 T E a) ∧ aux_sym_34 (fun ω α => E α ω) (aux_sym_113 T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := sum_eq_lem_258 T h hE
  hN _ (flat.aux_mem_lem_868 fun α _ => mem α _)

theorem of_nnreal_lem_101 {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : aux_sym_113 T E a =
    (nnrealFinsetDef_7 T (fun q => a (α, q)) (E α) ⊞₂ nnrealFinsetDef_7 T (fun q => a (γ, q)) (E γ)) ⊞₂
      aux_sym_4518 ((Finset.univ.erase α).erase γ) fun δ => nnrealFinsetDef_7 T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := sum_eq_lem_258 T h hE
  flat.finset_eq_lem_94 e fun δ => mem δ _

omit h [W.IsDense] in
theorem aux_lem_21941 {α γ : σ} (e : α ≠ γ) : AuxNs2909 (aux_sym_352 (E α) (E γ)) :=
  hE.comp (aux_lem_30302 ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem aux_lem_19530 {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    AuxNs2909 fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (aux_lem_30302 f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem zmod_lem_109 (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, aux_decl_195 (fun q => a (α, q)) l (m + i) ≤ aux_decl_195 (fun q => a (γ, q)) l m) :
    aux_sym_113 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = aux_sym_113 T E a := by
  have two := aux_lem_21941 hE e
  rw [of_nnreal_lem_101 T h (aux_lem_19530 hE e β _) e, of_nnreal_lem_101 T h hE e, Function.update_self, Function.update_of_ne e.symm,
    zmod_of_nnreal_lem_25 T h i χ ha _ _ (by simpa using aux_lem_15142 two β 0), eq_of_zmod_nnreal_lem_54 T _ β (aux_sym_3104.1 two).1]
  refine congrArg _ (aux_eq_lem_11186 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem of_nnreal_lem_284 {Δ : Type} {Z : aux_sym_1797 → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : aux_sym_34 Z y) (hy' : aux_sym_34 Z y') :
    dist (aux_sym_113 T E a ⊞₂ y) (aux_sym_113 T E b ⊞₂ y') ^ 2 = dist (aux_sym_113 T E a) (aux_sym_113 T E b) ^ 2 + dist y y' ^ 2 :=
  (dist_eq_lem_155 ind (of_nnreal_lem_335 T h hE a).1 (of_nnreal_lem_335 T h hE b).1 (aux_eq_lem_7198 T h hE a b ▸ (of_nnreal_lem_335 T h hE _).1)
    (of_nnreal_lem_335 T h hE a).2 (of_nnreal_lem_335 T h hE b).2 hy hy').1

private theorem nnreal_finset_exists_lem_2 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, aux_sym_5666 p (γ α i)) ∧ aux_sym_7087 Ξ (aux_sym_113 T E a) (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (γ α) (E α)) := by
  have aux_sym_4795 := (aux_iff_lem_1763.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => aux_lem_25878, aux_iff_lem_620.2 (aux_eq_lem_11186 fun α _ => ?_)⟩
    rw [nnrealFinsetDef_7, nnreal_aux_3, Finset.univ_eq_empty, aux_sym_8059, Finset.range_zero, aux_sym_8059]
  | succ m =>
    have one : ∀ α, aux_sym_378 ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [aux_sym_378, Matrix.one_apply]
    have aux_sym_2273 : ∀ α i, aux_sym_623 i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = aux_sym_1611 p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : aux_sym_1611 p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [aux_sym_1611]
      have d₁ : aux_sym_1611 p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [aux_sym_1611, ZMod.val_one]
      funext ω
      simp [aux_sym_623, aux_sym_378, Matrix.one_apply, apply_ite (aux_sym_1611 p 0), d₀, d₁]
    have aux_sym_8338 : ∀ α i, aux_sym_5666 p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • aux_sym_6937 η q.1 else 0) :=
      fun α i => sum_mem_of_nnreal_finset_lem_2 fun q _ => by
        split_ifs
        exacts [(aux_sym_9561 _ _).smul _, aux_lem_25878]
    have := aux_sym_7565 hE 1 isUnit_one _ aux_sym_8338 (fun α => nnrealFinsetDef_7 T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (of_nnreal_lem_337 T h _).eqv.aux_sym_35 (aux_sym_4795 α))
      (fun α => by rw [one]; exact sum_le_of_nnreal_lem_14 T (aux_sym_4795 α) h _) hp
    simp only [aux_sym_2273] at this
    exact ⟨_, _, aux_sym_8338, this⟩

theorem aux_lem_18253 (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : AuxNs3858 (aux_sym_113 T E a) := by
  obtain ⟨Ξ, γ, hγ, aux_sym_3679⟩ := nnreal_finset_exists_lem_2 T h hE hp a
  have digits := aux_sym_8692 hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) digits
  have sub := D.aux_sym_11003 hp (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.finset_eq_lem_2 fun q => mem _ q (hγ _ _)] at sub
  rw [aux_eq_lem_11186 (u := fun α => nnreal_aux_3 D n (γ α) (E α)) fun α _ =>
    flat.finset_eq_lem_163 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at aux_sym_3679
  rwa [AuxNs3858, aux_sym_3679.aux_decl_3.1, aux_sym_3679.aux_decl_3.2.1]

end AuxNs4970
end aux_sym_4249.aux_sym_1256
