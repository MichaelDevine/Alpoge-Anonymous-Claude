module
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasureZmodPrime164
public import Proofs.Measure.MeasureZmodPrime179
public import Proofs.ZMod.AlgHomZmodPrime4
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.ZMod.ZmodPrimeNnreal51
public import Proofs.Finset.NnrealFinsetCardEq5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_46 (a : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) :
    zmodPrimeNnrealDef_6 S n a E = zmodPrimeNnrealDef_6 S n (fun m => aux_sym_9833.aux_sym_23 p (a m)) E := by
  have h : ∀ m, aux_sym_9833.aux_sym_23 p (a m - a (m + 1)) = aux_sym_9833.aux_sym_23 p (aux_sym_9833.aux_sym_23 p (a m) - aux_sym_9833.aux_sym_23 p (a (m + 1))) := by
    intro m
    funext μ
    simp only [aux_sym_9833.aux_sym_23, Set.indicator, Pi.sub_apply]
    split_ifs <;> simp
  unfold zmodPrimeNnrealDef_6
  congr 1
  funext m
  rw [h m]

omit [Fact p.Prime] in
private theorem eq_of_nnreal_lem_161 (f : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (aux_sym_9833.aux_sym_23 p f) = aux_sym_9833.aux_sym_23 p f := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs <;> rfl

private abbrev aux_sym_1782 (α γ : σ) : Type := {β : σ // β ≠ α ∧ β ≠ γ}

private theorem eq_of_zmod_lem_363 (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {G : aux_sym_1797 → σ → ZMod (p ^ n)}
    (hG : AuxNs2909 G) :
    aux_decl_413 S n A G = (zmodPrimeNnrealDef_6 S n (A α) (fun ω => G ω α) ⊞₂ zmodPrimeNnrealDef_6 S n (A γ) (fun ω => G ω γ)) ⊞₂
      aux_decl_413 S n (fun β : aux_sym_1782 α γ => A β) (fun ω β => G ω β) := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun β ω => G ω β) hG
  have hu : ∀ β, zmodPrimeNnrealDef_6 S n (A β) (fun ω => G ω β) ∈ ℒ := fun β => hmem β _ (aux_sym_6999 S (hA β))
  have huniv : (Finset.univ : Finset σ) =
      insert α (insert γ (Finset.univ.map (Function.Embedding.subtype _ : aux_sym_1782 α γ ↪ σ))) := by
    ext β
    by_cases h1 : β = α
    · simp [h1]
    by_cases h2 : β = γ
    · simp [h2]
    · simp [h1, h2]
  have h_step_13275 : γ ∉ Finset.univ.map (Function.Embedding.subtype _ : aux_sym_1782 α γ ↪ σ) := by simp
  have hnα : α ∉ insert γ (Finset.univ.map (Function.Embedding.subtype _ : aux_sym_1782 α γ ↪ σ)) := by
    simp [hαγ]
  simp only [aux_decl_413]
  rw [huniv, eq_of_finset_lem_289 h_step_50765 hnα (fun i _ => hu i), eq_of_finset_lem_289 h_step_50765 h_step_13275 (fun i _ => hu i),
    h_step_50765.eq_of_finset_lem_98 _ (fun i _ => hu _), ← h_step_50765.aux_lem_58 (hu α) (hu γ) (h_step_50765.aux_mem_lem_868 fun i _ => hu _)]
  rfl

omit [W.IsDense] in
private theorem aux_lem_9246 (hF : AuxNs2909 F) {α γ : σ} (hαγ : α ≠ γ) :
    AuxNs2909 (aux_sym_352 (fun ω (β : aux_sym_1782 α γ) => F ω β) (aux_sym_352 (fun ω => F ω α) (fun ω => F ω γ))) := by
  let f : (σ → ZMod (p ^ n)) →+ (aux_sym_1782 α γ → ZMod (p ^ n)) × (ZMod (p ^ n) × ZMod (p ^ n)) :=
    { toFun := fun g => (fun β => g β, (g α, g γ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : Function.Surjective f := by
    rintro ⟨r, x, y⟩
    refine ⟨fun β => if h : β = α then x else if h' : β = γ then y else r ⟨β, h, h'⟩, ?_⟩
    refine Prod.ext (funext fun β => ?_) (Prod.ext ?_ ?_)
    · simp [f, β.2.1, β.2.2]
    · simp [f]
    · simp [f, hαγ.symm]
  exact hF.comp (aux_lem_30302 f hs)

omit [W.IsDense] in
private theorem of_zmod_lem_238 (hF : AuxNs2909 F) {α γ : σ} (hαγ : α ≠ γ) (c : ZMod (p ^ n)) :
    AuxNs2909 fun ω => Function.update (F ω) α (F ω α + c * F ω γ) := by
  let e : (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun g => by
        funext β
        by_cases h : β = α
        · rw [h]; simp [Function.update_of_ne hαγ.symm]
        · simp [Function.update_of_ne h] }
  exact aux_sym_1069.aux_lem_17925 hF e

omit [W.IsDense] in
private theorem aux_lem_27694 {Δ : Type} {Z : aux_sym_1797 → Δ} (hF : AuxNs2909 F) (aux_sym_5944 : Indep F Z) {α γ : σ} (hαγ : α ≠ γ) :
    Indep (aux_sym_352 (fun ω => F ω α) (fun ω => F ω γ)) (aux_sym_352 Z (fun ω (β : aux_sym_1782 α γ) => F ω β)) := by
  have h' := (aux_sym_3104.1 (aux_lem_9246 hF hαγ)).2.2
  have h : Indep Z (aux_sym_352 (fun ω (β : aux_sym_1782 α γ) => F ω β) (aux_sym_352 (fun ω => F ω α) (fun ω => F ω γ))) :=
    aux_sym_5944.symm.mono (fun _ _ e => e) (fun ω ω' e => by simp only [aux_sym_352, e])
  exact (Indep.aux_lem_58 h h').1.symm

private theorem zmod_of_nnreal_lem_21 {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, AuxNs5949 n (B β)) (hF : AuxNs2909 F) {α γ : σ}
    (hαγ : α ≠ γ) (v : ZMod p) :
    aux_decl_413 S n B (fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω)) =
      zmodNnrealDef_14 S n (B α) (B γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        aux_decl_413 S n (fun β : aux_sym_1782 α γ => B β) fun ω β => F ω β := by
  have hl : ∀ ω, aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (v : OnePoint (ZMod p)) ω =
      F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ := fun ω => rfl
  simp only [hl]
  rw [eq_of_zmod_lem_363 S hB hαγ (of_zmod_lem_238 hF hαγ ((v.val : ℕ) : ZMod (p ^ n)))]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : aux_sym_1782 α γ) => Function.update (F ω) α (F ω α + ((v.val : ℕ) : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : aux_sym_1782 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]
  rfl

omit [W.IsDense] in
theorem of_zmod_nnreal_lem_53 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (G : aux_sym_1797 → σ → ZMod (p ^ n)) :
    aux_decl_413 S n (Function.update (Function.update A α a') γ c') G =
      aux_decl_413 S n (Function.update (Function.update A α (fun m => aux_sym_9833.aux_sym_23 p (a' m))) γ
        (fun m => aux_sym_9833.aux_sym_23 p (c' m))) G := by
  unfold aux_decl_413
  congr 1
  funext β
  rw [eq_of_zmod_nnreal_lem_46 S, eq_of_zmod_nnreal_lem_46 S (Function.update (Function.update A α _) γ _ β)]
  congr 1
  funext m
  by_cases h2 : β = γ
  · rw [h2]
    simp [eq_of_nnreal_lem_161]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, eq_of_nnreal_lem_161]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

omit [Fact p.Prime] [Fintype σ] in
theorem of_nnreal_lem_139 (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {a' c' : ℕ → ℝ → ℝ≥0}
    (ha' : AuxNs5949 n fun m => aux_sym_9833.aux_sym_23 p (a' m)) (hc' : AuxNs5949 n fun m => aux_sym_9833.aux_sym_23 p (c' m)) (β : σ) :
    AuxNs5949 n (Function.update (Function.update A α (fun m => aux_sym_9833.aux_sym_23 p (a' m))) γ
      (fun m => aux_sym_9833.aux_sym_23 p (c' m)) β) := by
  by_cases h2 : β = γ
  · rw [h2]
    simpa using hc'
  by_cases h1 : β = α
  · rw [h1]
    simpa [Function.update_of_ne hαγ] using ha'
  · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β

omit [Fact p.Prime] [Fintype σ] in
private theorem eq_of_nnreal_lem_372 {α γ : σ} (hαγ : α ≠ γ) (a' c' : ℕ → ℝ → ℝ≥0) (β : σ) (i : ℕ) :
    aux_sym_9833.aux_sym_23 p (Function.update (Function.update A α (fun m => aux_sym_9833.aux_sym_23 p (a' m))) γ
      (fun m => aux_sym_9833.aux_sym_23 p (c' m)) β i) = aux_sym_9833.aux_sym_23 p (Function.update (Function.update A α a') γ c' β i) := by
  by_cases h2 : β = γ
  · rw [h2]
    simp [eq_of_nnreal_lem_161]
  by_cases h1 : β = α
  · rw [h1]
    simp [Function.update_of_ne hαγ, eq_of_nnreal_lem_161]
  · simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem zmod_of_nnreal_lem_13 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a (m + 1) μ ≤ c m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : ℤ) :
    zmodNnrealDef_14 S n a c E₁ E₂ (aux_sym_5838.aux_sym_118 p v) =
      zmodPrimeNnrealDef_6 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ zmodPrimeNnrealDef_6 S n c E₂ := by
  rw [zmod_lem_153 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem zmod_of_nnreal_lem {B : σ → ℕ → ℝ → ℝ≥0} (hB : ∀ β, AuxNs5949 n (B β)) (hF : AuxNs2909 F) {α γ : σ}
    (hαγ : α ≠ γ) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, B α (m + 1) μ ≤ B γ m μ) (v : ℤ) :
    aux_decl_413 S n B (fun ω => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ)) =
      aux_decl_413 S n B (fun ω => Function.update (F ω) α
        (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (aux_sym_5838.aux_sym_118 p v) ω)) := by
  have hE : AuxNs2909 (aux_sym_352 (fun ω => F ω α) (fun ω => F ω γ)) := aux_sym_1069.aux_sym_10511 (aux_lem_9246 hF hαγ)
  rw [zmod_of_nnreal_lem_21 S hB hF hαγ, eq_of_zmod_lem_363 S hB hαγ (of_zmod_lem_238 hF hαγ _),
    zmod_of_nnreal_lem_13 S (hB α) (hB γ) h hE v]
  simp only [Function.update_self, Function.update_of_ne hαγ.symm]
  have hr : (fun ω (β : aux_sym_1782 α γ) => Function.update (F ω) α (F ω α + (v : ZMod (p ^ n)) * F ω γ) β) =
      fun ω (β : aux_sym_1782 α γ) => F ω β := by
    funext ω β
    exact Function.update_of_ne β.2.1 _ _
  rw [hr]

theorem zmod_nnreal_lem (hW : auxDef_5356) (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : AuxNs2909 F) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : ZMod p) :
    aux_sym_312 p N (fun v => aux_decl_413 S n A (fun ω => Function.update (F ω) α (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s =
      (N.card : ℝ≥0) • aux_decl_413 S n (Function.update (Function.update A α (A α - aux_sym_6004 N.card (A α) (A γ))) γ (A γ + aux_sym_6004 N.card (A α) (A γ))) (fun ω => Function.update (F ω) α (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) ⊞₂ aux_sym_312 p N y s := by
  have hu := aux_lem_9246 hF hαγ
  have hE : AuxNs2909 (aux_sym_352 (fun ω => F ω α) (fun ω => F ω γ)) := aux_sym_1069.aux_sym_10511 hu
  have h_step_34781 : AuxNs2909 fun ω (β : aux_sym_1782 α γ) => F ω β := aux_sym_1069.aux_sym_9113 hu
  have hind := aux_lem_27694 hF aux_sym_5944 hαγ
  have h_step_25315 : Indep (fun ω (β : aux_sym_1782 α γ) => F ω β) Z :=
    aux_sym_5944.mono (fun ω ω' e => by simp only [e]) (fun _ _ e => e)
  have h_step_25218 : ∀ β : aux_sym_1782 α γ, AuxNs5949 n (A β) := fun β => hA β
  have h_step_14946 : AuxNs3846 (aux_decl_413 S n (fun β : aux_sym_1782 α γ => A β) fun ω β => F ω β) := (aux_lem_11819 S h_step_25218).aux_sym_3123 _ h_step_34781
  have h_step_50592 : aux_sym_34 (fun ω (β : aux_sym_1782 α γ) => F ω β) (aux_decl_413 S n (fun β : aux_sym_1782 α γ => A β) fun ω β => F ω β) :=
    aux_lem_11205 S h_step_25218 h_step_34781
  have h_step_33264 := h_step_50592.mono (aux_sym_1069.aux_sym_2975 Z (fun ω (β : aux_sym_1782 α γ) => F ω β))
  have hyf : ∀ v ∈ N, aux_sym_34 (aux_sym_352 Z fun ω (β : aux_sym_1782 α γ) => F ω β) (y v) :=
    fun v aux_sym_6589 => (hy v aux_sym_6589).mono (aux_sym_1069.aux_sym_10186 _ _)
  obtain ⟨ha', hc', -⟩ := card_le_of_nnreal_lem_8 hW (hA α) (hA γ) hac hk hd
  have hL : ∀ v ∈ N, aux_decl_413 S n A (fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v =
      zmodNnrealDef_14 S n (A α) (A γ) (fun ω => F ω α) (fun ω => F ω γ) v ⊞₂
        ((aux_decl_413 S n (fun β : aux_sym_1782 α γ => A β) fun ω β => F ω β) ⊞₂ y v) := by
    intro v aux_sym_6589
    induction v using OnePoint.rec with
    | infty => exact absurd rfl (hN _ aux_sym_6589)
    | coe v =>
      rw [zmod_of_nnreal_lem_21 S hA hF hαγ v]
      obtain ⟨h_step_34582, h_step_35875⟩ := AuxStruct209.of_zmod_lem_230 S (hA α) (hA γ) hE (v : OnePoint (ZMod p))
      exact (dist_eq_lem_62 hind h_step_34582 h_step_35875 h_step_33264 (hyf _ aux_sym_6589)).2.symm
  have hc := nnreal_card_of_zmod_lem S hW (hA α) (hA γ) hac hk hd hE hind
    (y := fun v => (aux_decl_413 S n (fun β : aux_sym_1782 α γ => A β) fun ω β => F ω β) ⊞₂ y v)
    (fun v aux_sym_6589 => AuxNs4126.aux_sym_459 h_step_33264 (hyf v aux_sym_6589)) (s : OnePoint (ZMod p))
  rw [AuxNs5099.aux_eq_lem_16612 N _ hL, hc, nnreal_card_eq_of_zmod_lem_3 N h_step_25315 h_step_14946 h_step_50592 hy]
  have hX' : zmodNnrealDef_14 S n (A α - aux_sym_6004 N.card (A α) (A γ)) (A γ + aux_sym_6004 N.card (A α) (A γ))
      (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) =
      zmodNnrealDef_14 S n (fun m => aux_sym_9833.aux_sym_23 p (A α m - aux_sym_6004 N.card (A α) (A γ) m))
        (fun m => aux_sym_9833.aux_sym_23 p (A γ m + aux_sym_6004 N.card (A α) (A γ) m))
        (fun ω => F ω α) (fun ω => F ω γ) (s : OnePoint (ZMod p)) := by
    unfold zmodNnrealDef_14 aux_sym_5829
    rw [eq_of_zmod_nnreal_lem_46 S (A α - _), eq_of_zmod_nnreal_lem_46 S (A γ + _)]
    rfl
  obtain ⟨h_step_50919, h_step_1604⟩ := AuxStruct209.of_zmod_lem_230 S ha' hc' hE (s : OnePoint (ZMod p))
  rw [hX', (dist_eq_lem_62 hind (h_step_50919.smul _) (AuxNs4126.of_nnreal_lem_478 h_step_1604 _) (AuxNs4126.of_nnreal_lem_478 h_step_33264 _)
    (AuxNs148.of_zmod_finset_lem_13 hyf _)).2, ← aux_sym_7451, of_zmod_nnreal_lem_53 S hαγ]
  have hB : ∀ β, AuxNs5949 n (Function.update (Function.update A α
      (fun m => aux_sym_9833.aux_sym_23 p ((A α - aux_sym_6004 N.card (A α) (A γ)) m))) γ
      (fun m => aux_sym_9833.aux_sym_23 p ((A γ + aux_sym_6004 N.card (A α) (A γ)) m)) β) := by
    intro β
    by_cases h2 : β = γ
    · rw [h2]
      simpa using hc'
    by_cases h1 : β = α
    · rw [h1]
      simpa [Function.update_of_ne hαγ] using ha'
    · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hA β
  rw [zmod_of_nnreal_lem_21 S hB hF hαγ s]
  simp only [Function.update_self, Function.update_of_ne hαγ]
  congr 3
  congr 1
  funext β
  simp [Function.update_of_ne β.2.1, Function.update_of_ne β.2.2]

theorem card_sum_of_zmod_lem (hW : auxDef_5356) (hA : ∀ β, AuxNs5949 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, A α m μ = A γ m μ ∨
      (2 * μ / N.card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hN : ∀ v ∈ N, v ≠ OnePoint.infty) (hF : AuxNs2909 F) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep F Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : ZMod p) :
    aux_sym_2804 (aux_sym_312 p N (fun v => aux_decl_413 S n A (fun ω => Function.update (F ω) α (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * ∑ β, aux_decl_156 p n ((Function.update (Function.update A α (A α - aux_sym_6004 N.card (A α) (A γ))) γ (A γ + aux_sym_6004 N.card (A α) (A γ))) β) ((Function.update (Function.update A α (A α - aux_sym_6004 N.card (A α) (A γ))) γ (A γ + aux_sym_6004 N.card (A α) (A γ))) β) + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  obtain ⟨ha', hc', -⟩ := card_le_of_nnreal_lem_8 hW (hA α) (hA γ) hac hk hd
  have hB := of_nnreal_lem_139 (a' := A α - aux_sym_6004 N.card (A α) (A γ))
    (c' := A γ + aux_sym_6004 N.card (A α) (A γ)) hA hαγ ha' hc'
  have hU : AuxNs2909 fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω) :=
    of_zmod_lem_238 hF hαγ ((s.val : ℕ) : ZMod (p ^ n))
  have hi : Indep (fun ω => Function.update (F ω) α
      (aux_sym_4010 (fun ω' => F ω' α) (fun ω' => F ω' γ) (s : OnePoint (ZMod p)) ω)) Z :=
    aux_sym_5944.mono (fun ω ω' e => by simp only [aux_sym_4010, e]) (fun _ _ e => e)
  rw [zmod_nnreal_lem S hW hA hαγ hac hk hd hN hF aux_sym_5944 hy s, of_zmod_nnreal_lem_53 S hαγ]
  have h0 := aux_eq_zero_lem_338 hi (((aux_lem_11819 S hB).aux_sym_3123 _ hU).smul (N.card : ℝ≥0)) (AuxNs4126.of_nnreal_lem_478 (aux_lem_11205 S hB hU) _)
    (AuxNs148.of_zmod_finset_lem_13 hy (s : OnePoint (ZMod p)))
  rw [aux_eq_lem_15214, h0, aux_eq_lem_14871, mul_pow, ← AuxStruct209.aux_eq_lem_7453, sum_eq_lem_225 S hB hB hU]
  simp only [aux_decl_156, eq_of_nnreal_lem_372 hαγ, NNReal.coe_natCast]
  ring

end aux_sym_9833.Cone
