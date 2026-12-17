module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureIntegralZmodMem5
public import Proofs.Measure.MeasureZmodPrime186
public import Proofs.Measure.MeasureIntegralMatrixNeZero3
public import Proofs.ZMod.ZmodPrimeNnrealLe4
public import Proofs.Measure.MeasureZmodPrime161
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureMatrixZmod31
public import Proofs.Measure.MeasureZmodPrime156
public import Proofs.ZMod.ZmodPrimeNnrealMem

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs933

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem of_finset_lem_50 {Ξ h_step_14826 : W.M.F} (h : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.aux_lem_30355 0
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.aux_lem_29127 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

omit [W.IsDense] in
private theorem aux_lem_12466 {Γ : Type} (Z : aux_sym_1797 → Γ) : aux_sym_1256.aux_sym_34 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]

omit [W.IsDense] in
private theorem aux_lem_6628 {Γ : Type} {Z : aux_sym_1797 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_1256.aux_sym_34 Z (u i)) : aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_1256.aux_sym_34 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact aux_lem_12466 Z
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact AuxNs5947.aux_sym_459 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem aux_eq_lem_2244 {Γ Δ : Type} {Z₁ : aux_sym_1797 → Γ} {Z₂ : aux_sym_1797 → Δ} (hi : aux_sym_1256.Indep Z₁ Z₂)
    {x x' y : W.M.F} (hx : AuxNs3846 x) (hx' : AuxNs3846 x') (hxx : AuxNs3846 (x ⊞₂ x')) (fx : aux_sym_1256.aux_sym_34 Z₁ x)
    (fx' : aux_sym_1256.aux_sym_34 Z₁ x') (hy : aux_sym_1256.aux_sym_34 Z₂ y) : (x ⊞₂ x') ⊞₂ y = x ⊞₂ (x' ⊞₂ y) := by
  have h := (dist_eq_lem_155 hi hx hx' hxx fx fx' (aux_lem_12466 Z₂) hy).2.2
  rw [aux_sym_4274, aux_sym_3680] at h
  exact h.symm

omit [W.IsDense] in
private theorem aux_lem_32427 (Ξ x : W.M.F) : aux_sym_1256.aux_sym_7087 Ξ x x :=
  le_antisymm ((dist_le_lem_277 Ξ x x).trans (by simp)) (aux_le_lem_8617 Ξ x x)

omit [Fact p.Prime] [W.IsDense] in
private theorem of_nnreal_lem_5 {α β : ℝ → ℝ≥0} (hα : aux_sym_5666 p α) (hβ : aux_sym_5666 p β) : aux_sym_5666 p (α - β) := by
  refine ⟨hα.1.sub hβ.1, ?_⟩
  obtain ⟨B, hB⟩ := hα.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)

private theorem lt_of_zmod_lem_10 (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧
      (∀ γ i, aux_sym_5666 p γ → i < n → D.aux_sym_2265 γ (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ∈ 𝒦 ∧
        D.aux_sym_2265 γ (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_1256.aux_sym_34 (aux_sym_352 E₁ E₂) x := by
  have hd := AuxNs2909.of_zmod_lem_277 hE
  set G : aux_sym_1797 → Fin 2 × Fin n → ZMod p := fun ω a => (aux_sym_1611 p ↑a.2 ∘ ![E₁, E₂] a.1) ω with hG
  obtain ⟨T, aux_sym_4786, aux_sym_9572⟩ : ∃ T : (Fin 2 × Fin n → ZMod p) ≃ (Fin 2 × Fin n → ZMod p),
      (∀ x (i : Fin n), T x (0, i) = aux_sym_4010 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) ∧
      (∀ x (i : Fin n), T x (1, i) = aux_sym_8286 (fun _ : Unit => x (0, i)) (fun _ => x (1, i)) v ()) := by
    cases v with
    | infty =>
      refine ⟨⟨fun x a => x (Fin.rev a.1, a.2), fun x a => x (Fin.rev a.1, a.2), ?_, ?_⟩, ?_, ?_⟩
      · intro x; funext a; simp
      · intro x; funext a; simp
      · intro x i; rfl
      · intro x i; rfl
    | coe s =>
      refine ⟨⟨fun x a => if a.1 = 0 then x (0, a.2) + (s.val : ZMod p) * x (1, a.2) else x a,
        fun x a => if a.1 = 0 then x (0, a.2) - (s.val : ZMod p) * x (1, a.2) else x a, fun x => ?_, fun x => ?_⟩,
        ?_, ?_⟩
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · funext ⟨α, i⟩; fin_cases α <;> simp
      · intro x i; simp [aux_sym_4010]
      · intro x i; simp [aux_sym_8286]
  have hU : AuxNs2909 fun ω => T (G ω) := aux_sym_1069.aux_lem_17925 hd T
  obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix, -⟩ := D.flat (E := fun a ω => T (G ω) a) hU
  refine ⟨𝒦, aux_sym_10493, fun γ i hγ hi => ⟨?_, ?_⟩, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  · have h : aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v = fun ω => T (G ω) (0, ⟨i, hi⟩) := by
      funext ω; rw [aux_sym_4786]; cases v <;> simp [aux_sym_4010, hG]
    rw [h]; exact h_step_44527 γ _ hγ
  · have h : aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v = fun ω => T (G ω) (1, ⟨i, hi⟩) := by
      funext ω; rw [aux_sym_9572]; cases v <;> simp [aux_sym_8286, hG]
    rw [h]; exact h_step_44527 γ _ hγ
  · intro ω ω' h
    simp only [Prod.mk.injEq] at h
    have h_step_26439 : G ω = G ω' := by
      funext ⟨α, i⟩; fin_cases α <;> simp [hG, h.1, h.2]
    funext a; simp only [h_step_26439]

private theorem of_zmod_nnreal_lem_7 {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) {α β : ℝ → ℝ≥0} (hα : aux_sym_5666 p α)
    (hβ : aux_sym_5666 p β) (hle : β ≤ α) (v : OnePoint (ZMod p)) :
    D.aux_sym_2265 α (aux_sym_4010 e e' v) ⊞₂ D.aux_sym_2265 β (aux_sym_8286 e e' v) =
      D.aux_sym_2265 (α - β) (aux_sym_4010 e e' v) ⊞₂ (D.aux_sym_2265 β e ⊞₂ D.aux_sym_2265 β e') := by
  have hd : aux_sym_5666 p (α - β) := by
    refine ⟨hα.1.sub hβ.1, ?_⟩
    obtain ⟨B, hB⟩ := hα.2
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact tsub_le_self.trans (hB ⟨μ, hμ, rfl⟩)
  have hl := aux_lem_14401 (p := p) he v
  have h_step_39849 : AuxNs2909 (aux_sym_4010 e e' v) := (aux_sym_3104.mp hl.1).1
  obtain ⟨𝒦, hK, hmem, -⟩ := D.flat (E := ![aux_sym_4010 e e' v, aux_sym_8286 e e' v]) (AuxNs2909.aux_sym_2781 hl.1)
  have h1 : D.aux_sym_2265 (α - β) (aux_sym_4010 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hd
  have h2 : D.aux_sym_2265 β (aux_sym_4010 e e' v) ∈ 𝒦 := by simpa using hmem _ 0 hβ
  have h3 : D.aux_sym_2265 β (aux_sym_8286 e e' v) ∈ 𝒦 := by simpa using hmem _ 1 hβ
  have hsplit : D.aux_sym_2265 α (aux_sym_4010 e e' v) = D.aux_sym_2265 (α - β) (aux_sym_4010 e e' v) ⊞₂ D.aux_sym_2265 β (aux_sym_4010 e e' v) := by
    rw [← D.add hd hβ h_step_39849, tsub_add_cancel_of_le hle]
  rw [hsplit, hK.aux_lem_58 h1 h2 h3, aux_eq_lem_14213 D he hβ v]

private theorem integral_nnreal_mem_of_zmod_lem_2 (hp : 3 ≤ p) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hca : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ) (i : ℕ) :
    ∫ μ, (2 * (∑ v ∈ N, (((aux_sym_9833.aux_sym_23 p (a v i) - aux_sym_9833.aux_sym_23 p (c v i)) μ : ℝ) / 2 + aux_sym_9833.aux_sym_23 p (c v i) μ)) ^ 2 +
        ((μ.toNNReal * aux_sym_3839 N (fun v => (aux_sym_9833.aux_sym_23 p (a v i) - aux_sym_9833.aux_sym_23 p (c v i)) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 /
          2) ∂D.m =
      ∫ μ in aux_decl_165 p, ((1 / 2) * (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) ^ 2 +
        (1 / 2) * (zmodNnrealFinsetDef_25 N (a - c) i μ : ℝ) ^ 2) ∂measureEnnrealDef p := by
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := measurableSet_Ioo
  rw [D.aux_sym_3515 hp, ← integral_indicator h_step_41930]
  congr 1
  funext μ
  by_cases hμ : μ ∈ aux_decl_165 p
  · rw [Set.indicator_of_mem hμ]
    simp only [aux_sym_9833.aux_sym_23, Pi.sub_apply, Set.indicator_of_mem hμ, zmodNnrealFinsetDef_25]
    have hs : ∑ v ∈ N, (((a v i μ - c v i μ : ℝ≥0) : ℝ) / 2 + (c v i μ : ℝ)) =
        (∑ v ∈ N, ((a v i μ : ℝ) + c v i μ)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [NNReal.coe_sub (hca v i μ hμ)]
      ring
    rw [hs]
    ring
  · rw [Set.indicator_of_notMem hμ]
    have h0 : aux_sym_3839 N (fun _ => (0 : ℝ≥0)) = 0 := le_antisymm ((sum_le_lem_209 N _).trans (by simp)) bot_le
    simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, h0]

omit [W.IsDense] in
private theorem of_zmod_nnreal_lem_95 {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
    (v : OnePoint (ZMod p)) : aux_sym_1256.aux_sym_34 (aux_sym_352 e e') (D.aux_sym_2265 γ (aux_sym_8286 e e' v)) := by
  cases v with
  | infty =>
    have h := of_zmod_lem_88 D he hγ ((0 : ZMod p) : OnePoint (ZMod p))
    have hl : aux_sym_4010 e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e := by funext ω; simp [aux_sym_4010]
    rw [hl] at h
    simpa [aux_sym_8286] using h
  | coe s => simpa [aux_sym_8286, aux_sym_4010] using of_zmod_lem_88 D he hγ OnePoint.infty

omit [W.IsDense] in
private theorem aux_lem_11764 {Δ : Type} (Z : aux_sym_1797 → Δ) {i k : ℕ} (hik : i < k) (aux_sym_11025 : k ≤ n) :
    auxDef_10189 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) (aux_sym_352 Z (zmodDef_18 k ![E₁, E₂])) := by
  intro ω ω' h
  have hL := congrArg Prod.snd h
  have h0 := congrFun hL 0
  have h1 := congrFun hL 1
  simp only [zmodDef_18, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [aux_sym_352, Function.comp]
  rw [← eq_of_zmod_lem_174 hik aux_sym_11025 (E₁ ω), ← eq_of_zmod_lem_174 hik aux_sym_11025 (E₂ ω), h0, h1, eq_of_zmod_lem_174 hik aux_sym_11025, eq_of_zmod_lem_174 hik aux_sym_11025]

private theorem integral_zmod_mem_lem (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : aux_sym_1256.Indep (aux_sym_352 E₁ E₂) Z) {α β : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (hα : ∀ v i, aux_sym_5666 p (α v i))
    (hβ : ∀ v i, aux_sym_5666 p (β v i)) (hle : ∀ v i, β v i ≤ α v i) (s : OnePoint (ZMod p)) (k : ℕ) (hk : k ≤ n) :
    ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, aux_sym_1256.aux_sym_34 Z (y v)) →
      aux_sym_2804 (aux_sym_312 p N (fun v => aux_sym_4518 (Finset.range k) (fun i => D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
              D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂ y v) s) ^ 2 =
        ∑ i ∈ Finset.range k, ∫ μ, (2 * (∑ v ∈ N, (((α v i - β v i) μ : ℝ) / 2 + β v i μ)) ^ 2 +
          ((μ.toNNReal * aux_sym_3839 N (fun v => (α v i - β v i) μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro y hy
    simp [aux_sym_4518, aux_sym_3680]
  | succ k ih =>
    intro y hy
    have aux_sym_11025 : k < n := hk
    have he : AuxNs2909 (aux_sym_352 (aux_sym_1611 p k ∘ E₁) (aux_sym_1611 p k ∘ E₂)) := AuxNs2796.aux_sym_1928 hE aux_sym_11025
    have h_step_54047 : AuxNs2909 fun ω α => ![E₁, E₂] α ω := AuxNs2909.aux_sym_2781 hE
    have h_step_12701 := aux_lem_16523 h_step_54047 (i := k) aux_sym_11025.le
    have hf1 : auxDef_10189 (aux_sym_352 (aux_sym_1611 p k ∘ E₁) (aux_sym_1611 p k ∘ E₂)) (zmodDef_133 k ![E₁, E₂]) := by
      intro ω ω' h
      have h0 := congrFun h ⟨((0 : Fin 2), ⟨k, aux_sym_11025⟩), le_rfl⟩
      have h1 := congrFun h ⟨((1 : Fin 2), ⟨k, aux_sym_11025⟩), le_rfl⟩
      simp only [zmodDef_133, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [aux_sym_352, Function.comp, h0, h1]
    have hi1 : aux_sym_1256.Indep (aux_sym_352 (aux_sym_1611 p k ∘ E₁) (aux_sym_1611 p k ∘ E₂)) (zmodDef_18 k ![E₁, E₂]) :=
      h_step_12701.symm.mono hf1 (fun _ _ h => h)
    have h_step_36498 : auxDef_10189 (aux_sym_352 (aux_sym_352 (aux_sym_1611 p k ∘ E₁) (aux_sym_1611 p k ∘ E₂)) (zmodDef_18 k ![E₁, E₂])) (aux_sym_352 E₁ E₂) := by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      refine Prod.ext (Prod.ext (by simp [h1]) (by simp [h2])) (funext fun α => ?_)
      fin_cases α <;> simp [zmodDef_18, h1, h2]
    have aux_sym_3241 := aux_sym_5944.mono h_step_36498 (fun _ _ h => h)
    have hind := (Indep.aux_lem_58 aux_sym_3241.symm hi1).2
    have h_step_37811 : ∀ v, ∀ i < k, aux_sym_1256.aux_sym_34 (aux_sym_352 Z (zmodDef_18 k ![E₁, E₂]))
        (D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) := by
      intro v i hi
      have aux_sym_5070 : AuxNs2909 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) := AuxNs2796.aux_sym_1928 hE (by omega)
      exact (AuxNs5947.aux_sym_459 (of_zmod_lem_88 D aux_sym_5070 (hα v i) v) (of_zmod_nnreal_lem_95 aux_sym_5070 (hβ v i) v)).mono
        (aux_lem_11764 Z hi aux_sym_11025.le)
    have h_step_10819 : ∀ v ∈ N, aux_sym_1256.aux_sym_34 (aux_sym_352 Z (zmodDef_18 k ![E₁, E₂]))
        (aux_sym_4518 (Finset.range k) (fun i => D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v aux_sym_6589
      exact AuxNs5947.aux_sym_459 (aux_lem_6628 _ _ fun i hi => h_step_37811 v i (Finset.mem_range.mp hi))
        ((hy v aux_sym_6589).mono (fun _ _ h => congrArg Prod.fst h))
    have hsplit : ∀ v ∈ N,
        aux_sym_4518 (Finset.range (k + 1)) (fun i => D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂ y v =
        (D.aux_sym_2265 (α v k - β v k) (aux_sym_4010 (aux_sym_1611 p k ∘ E₁) (aux_sym_1611 p k ∘ E₂) v) ⊞₂
          (D.aux_sym_2265 (β v k) (aux_sym_1611 p k ∘ E₁) ⊞₂ D.aux_sym_2265 (β v k) (aux_sym_1611 p k ∘ E₂))) ⊞₂
          (aux_sym_4518 (Finset.range k) (fun i => D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
            D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂ y v) := by
      intro v aux_sym_6589
      obtain ⟨𝒦, h_step_11735, hmem, h_step_1732⟩ := lt_of_zmod_lem_10 (D := D) hE v
      have hP : ∀ i < n, (D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ∈ 𝒦 := fun i hi =>
        h_step_11735.box _ (hmem _ i (hα v i) hi).1 _ (hmem _ i (hβ v i) hi).2
      have hR : aux_sym_4518 (Finset.range k) (fun i => D.aux_sym_2265 (α v i) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (β v i) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ∈ 𝒦 :=
        h_step_11735.aux_mem_lem_868 fun i hi => hP i (by simp at hi; omega)
      rw [aux_sym_4366.finset_eq_lem_73 h_step_11735 (fun i hi => hP i (by omega)), aux_sym_7494 (aux_sym_4518 _ _)]
      rw [aux_eq_lem_2244 aux_sym_5944 (h_step_1732 _ (hP k aux_sym_11025)).1 (h_step_1732 _ hR).1 (h_step_1732 _ (h_step_11735.box _ (hP k aux_sym_11025) _ hR)).1
        (h_step_1732 _ (hP k aux_sym_11025)).2 (h_step_1732 _ hR).2 (hy v aux_sym_6589)]
      rw [of_zmod_nnreal_lem_7 he (hα v k) (hβ v k) (hle v k) v]
    have h_step_7549 := integral_nnreal_mem_of_zmod_lem_3 D he hind N (fun v => α v k - β v k) (fun v => β v k)
      (fun v => of_nnreal_lem_5 (hα v k) (hβ v k)) (fun v => hβ v k) h_step_10819 s
    rw [aux_eq_lem_16612 hsplit s, h_step_7549, ih (by omega) hy, Finset.sum_range_succ]
    ring

theorem integral_finset_le_of_zmod_lem_3 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v)) (hc : ∀ v, AuxNs5949 n (c v))
    (hca : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s) ^ 2 ≤
      ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (zmodNnrealFinsetDef_25 N (a - c) m μ : ℝ) ^ 2) ∂measureEnnrealDef p + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by

  rcases n with _ | j
  · have h0 : ∀ v, zmodNnrealDef_14 S 0 (a v) (c v) E₁ E₂ v ⊞₂ y v = y v := by
      intro v
      simp [zmodNnrealDef_14, aux_sym_5829, zmodPrimeNnrealDef_6, aux_sym_4518, aux_sym_3680]
    simp only [h0, Finset.range_zero, Finset.sum_empty, zero_add, le_refl]
  · have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
    have h_step_54047 : AuxNs2909 fun ω α => ![E₁, E₂] α ω := AuxNs2909.aux_sym_2781 hE
    have h_step_18795 : aux_sym_1256.Indep (fun ω α => ![E₁, E₂] α ω) Z := aux_sym_5944.mono (by
      intro ω ω' h
      have h1 : E₁ ω = E₁ ω' := congrArg Prod.fst h
      have h2 : E₂ ω = E₂ ω' := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [h1, h2]) (fun _ _ h => h)
    obtain ⟨B, hB, h_step_10233⟩ := AuxNs2909.aux_lem_17258 h_step_54047 h_step_18795
    obtain ⟨h_step_14826, h_step_19063, -, -, hoff, h_step_24235⟩ := aux_lt_lem_943 (W := W) h_step_54047 hB
    have h_step_26302 : ∀ v i, aux_sym_9833.aux_sym_23 p (c v i) ≤ aux_sym_9833.aux_sym_23 p (a v i) := by
      intro v i μ
      unfold aux_sym_9833.aux_sym_23
      by_cases hμ : μ ∈ aux_decl_165 p
      · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
        exact hca v i μ hμ
      · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
    have aux_sym_9320 : ∀ v, zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v = aux_sym_4518 (Finset.range (j + 1)) (fun i =>
        D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
          D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) := by
      intro v
      obtain ⟨𝒦, h_step_11735, hmem, -⟩ := lt_of_zmod_lem_10 (D := D) hE v
      rw [h_step_11735.aux_sym_8544 (fun i hi => (hmem _ i (aux_lem_31717 (ha v) i) (Finset.mem_range.mp hi)).1)
        (fun i hi => (hmem _ i (aux_lem_31717 (hc v) i) (Finset.mem_range.mp hi)).2)]
      rfl
    have hfd : ∀ i, auxDef_10189 (aux_sym_352 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂)) (fun ω α => aux_sym_1611 p i (![E₁, E₂] α ω)) := by
      intro i ω ω' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      simp only [aux_sym_352, Function.comp, h0, h1]
    have h_step_7155 : ∀ v, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 (zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v) := by
      intro v
      rw [aux_sym_9320 v]
      refine of_finset_lem_50 h_step_19063 _ _ fun i hi => h_step_19063.aux_lem_29127 ?_ ?_
      · exact h_step_24235 i (Finset.mem_range.mp hi) _
          ((of_zmod_lem_88 D (AuxNs2796.aux_sym_1928 hE (Finset.mem_range.mp hi)) (aux_lem_31717 (ha v) i) v).mono (hfd i))
      · exact h_step_24235 i (Finset.mem_range.mp hi) _
          ((of_zmod_nnreal_lem_95 (AuxNs2796.aux_sym_1928 hE (Finset.mem_range.mp hi)) (aux_lem_31717 (hc v) i) v).mono (hfd i))
    have h_step_1592 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) h_step_14826 (zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) :=
      fun v aux_sym_6589 => h_step_19063.aux_lem_29127 (h_step_7155 v) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233))
    have h_step_42453 : ∀ v ∈ N, aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (zmodNnrealDef_14 S (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) := by
      intro v aux_sym_6589
      refine (aux_le_lem_9550 h_step_19063 (h_step_7155 v) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233))
        (of_zmod_nnreal_lem_96 S (ha v) (hc v) hE v) (aux_lem_32427 _ _)).2 ?_
      obtain ⟨𝒦, h_step_11735, hmem, h_step_1732⟩ := lt_of_zmod_lem_10 (D := D) hE v
      have hdl : zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v ∈ 𝒦 := by
        rw [aux_sym_9320 v]
        exact h_step_11735.aux_mem_lem_868 fun i hi => h_step_11735.box _ (hmem _ i (aux_lem_31717 (ha v) i) (Finset.mem_range.mp hi)).1 _
          (hmem _ i (aux_lem_31717 (hc v) i) (Finset.mem_range.mp hi)).2
      have hl := aux_lem_14401 (p := p) hE v
      have aux_sym_8385 : AuxNs3846 (zmodNnrealDef_14 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        AuxNs2796.aux_lem_32603 (aux_sym_460 S (ha v)) (aux_sym_460 S (hc v)) hl.1
      have hfl : aux_sym_1256.aux_sym_34 (aux_sym_352 E₁ E₂) (zmodNnrealDef_14 S (j + 1) (a v) (c v) E₁ E₂ v) :=
        AuxNs5947.aux_sym_459 ((of_zmod_nnreal_lem_85 S (ha v) hl.1.aux_decl_90).mono fun ω ω' h => congrArg Prod.fst (hl.2.1 ω ω' h))
          ((of_zmod_nnreal_lem_85 S (hc v) hl.1.snd).mono fun ω ω' h => congrArg Prod.snd (hl.2.1 ω ω' h))
      rw [aux_eq_zero_lem_338 aux_sym_5944 (h_step_1732 _ hdl).1 (h_step_1732 _ hdl).2 (hy v aux_sym_6589), aux_eq_zero_lem_338 aux_sym_5944 aux_sym_8385 hfl (hy v aux_sym_6589)]
    have h1 := (card_le_of_zmod_finset_lem_4 h_step_19063 N h_step_1592 h_step_42453 s).1
    have hcong : aux_sym_312 p N (fun v => zmodNnrealFinsetDef_11 D (j + 1) (a v) (c v) E₁ E₂ v ⊞₂ y v) s =
        aux_sym_312 p N (fun v => aux_sym_4518 (Finset.range (j + 1)) (fun i =>
          D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_4010 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v) ⊞₂
            D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_8286 (aux_sym_1611 p i ∘ E₁) (aux_sym_1611 p i ∘ E₂) v)) ⊞₂ y v) s :=
      aux_eq_lem_16612 (fun v _ => by rw [aux_sym_9320 v]) s
    rw [hcong] at h1
    have h2 := integral_zmod_mem_lem (D := D) (N := N) hE aux_sym_5944 (α := fun v i => aux_sym_9833.aux_sym_23 p (a v i))
      (β := fun v i => aux_sym_9833.aux_sym_23 p (c v i)) (fun v i => aux_lem_31717 (ha v) i) (fun v i => aux_lem_31717 (hc v) i) h_step_26302 s
      (j + 1) le_rfl hy
    have h3 := pow_le_pow_left₀ (aux_sym_6881 _) h1 2
    rw [h2] at h3
    refine h3.trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_nnreal_mem_of_zmod_lem_2 (D := D) hp hca i

end aux_sym_9833.Cone
