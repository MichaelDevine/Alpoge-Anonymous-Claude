module
public import Proofs.Measure.MeasureIntegralZmod9
public import Proofs.Measure.MeasureMatrixZmod22
public import Proofs.Measure.MeasurableMeasureMatrix11
public import Proofs.Measure.MeasurableMeasureMatrixEq8
public import Proofs.Measure.MeasureZmodPrime149
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.ZMod.ZmodPrimeNnrealMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs5731

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

omit [W.IsDense] in
private theorem aux_lem_30372 {Γ : Type} (Y : aux_sym_1797 → Γ) : aux_sym_34 Y (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [aux_sym_10020.nnreal_eq_zero_lem_2]

omit [W.IsDense] in
private theorem of_finset_lem_202 {Γ : Type} {Y : aux_sym_1797 → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, aux_sym_34 Y (u i)) : aux_sym_34 Y (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  have hl : ∀ i ∈ s.toList, aux_sym_34 Y (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact aux_lem_30372 Y
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact AuxNs5947.aux_sym_459 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

private theorem of_nnreal_lem_105 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    auxDef_3059 n (nnrealDef_190 r a b) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨(r - (i : ℕ)) • B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · simp only [nnrealDef_190, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hB m μ) _) (hB' m μ)
  · simp only [nnrealDef_190, Pi.add_apply, Pi.smul_apply]
    exact add_le_add (nsmul_le_nsmul_right (hd m μ) _) (hd' m μ)
  · simp only [nnrealDef_190, hz m hm, hz' m hm, _root_.smul_zero, add_zero]

private theorem of_nnreal_lem_81 {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (j : ℕ) : aux_sym_5666 p (a j) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact ⟨hm j, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB j μ⟩⟩

private theorem of_nnreal_lem_186 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) (j : ℕ)
    (i : Fin (r + 1)) : aux_sym_5666 p (nnrealDef_187 r (a j) (b j) i) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, -, -⟩ := hb
  refine ⟨((hm j).const_smul _).add (hm' j), ⟨(r - (i : ℕ)) • B + B', ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  simp only [nnrealDef_187, Pi.add_apply, Pi.smul_apply]
  exact add_le_add (nsmul_le_nsmul_right (hB j μ) _) (hB' j μ)

private theorem aux_lem_21666 {j k : ℕ} (hjk : j < k) (aux_sym_11025 : k ≤ n) :
    auxDef_10189 (zmodDef_142 Z j) (zmodDef_18 k fun α ω => Z ω α) := by
  intro ω ω' h
  funext α
  have h1 := congrFun h α
  simp only [zmodDef_142]
  rw [← eq_of_zmod_lem_174 hjk aux_sym_11025 (Z ω α), ← eq_of_zmod_lem_174 hjk aux_sym_11025 (Z ω' α)]
  exact congrArg (aux_sym_1611 p j) h1

private theorem aux_lem_14583 (aux_sym_5944 : AuxNs2909 Z) {k : ℕ} (hk : k < n) : AuxNs2909 (zmodDef_142 Z k) := by
  have hG := aux_sym_1256.aux_sym_8692 (E := fun α ω => Z ω α) aux_sym_5944
  let f : (Fin (r + 1) × Fin n → ZMod p) →+ (Fin (r + 1) → ZMod p) :=
    { toFun := fun x α => x (α, ⟨k, hk⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun a => y a.1, rfl⟩
  exact hG.comp (aux_lem_30302 f hf)

private theorem aux_lem_29207 (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ} (h_step_29191 : Indep Z Z') {k : ℕ} (hk : k < n) :
    Indep (zmodDef_142 Z k) (aux_sym_352 Z' (zmodDef_18 k fun α ω => Z ω α)) := by
  have h_step_12701 := aux_lem_16523 (E := fun α ω => Z ω α) aux_sym_5944 (i := k) hk.le
  have hf1 : auxDef_10189 (zmodDef_142 Z k) (zmodDef_133 k fun α ω => Z ω α) := by
    intro ω ω' h
    funext α
    exact congrFun h ⟨(α, ⟨k, hk⟩), le_rfl⟩
  have hi1 : Indep (zmodDef_142 Z k) (zmodDef_18 k fun α ω => Z ω α) :=
    h_step_12701.symm.mono hf1 (aux_sym_1069.aux_lem_22342 _)
  have h_step_36498 : auxDef_10189 (aux_sym_352 (zmodDef_142 Z k) (zmodDef_18 k fun α ω => Z ω α)) Z := by
    intro ω ω' h
    exact Prod.ext (funext fun α => congrArg (aux_sym_1611 p k) (congrFun h α))
      (funext fun α => congrArg (aux_sym_27 p k) (congrFun h α))
  have aux_sym_3241 : Indep Z' (aux_sym_352 (zmodDef_142 Z k) (zmodDef_18 k fun α ω => Z ω α)) :=
    h_step_29191.symm.mono (aux_sym_1069.aux_lem_22342 _) h_step_36498
  exact (Indep.aux_lem_58 aux_sym_3241 hi1).2

include S in
private theorem zmod_finset_le_of_nnreal_lem_4 (hW : aux_sym_9833.auxDef_5356) (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, aux_sym_9833.AuxNs5949 n (ω v)) (hc : ∀ v, aux_sym_9833.AuxNs5949 n (c v))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (s : OnePoint (ZMod p)) (k : ℕ) :
    k ≤ n → ∀ {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, aux_sym_34 Z' (y v)) →
      aux_sym_2804 (aux_sym_312 p N (fun v => aux_sym_4518 (Finset.range k) (fun j =>
              zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v) s) ^ 2 ≤
        ∑ j ∈ Finset.range k, integralZmodPrimeDef_2 p r N ω c j + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  induction k with
  | zero =>
    intro _ y _
    simp [aux_sym_4518, aux_sym_3680]
  | succ k ih =>
    intro hk y hy
    have aux_sym_11025 : k < n := hk
    have hsplit : ∀ v ∈ N,
        aux_sym_4518 (Finset.range (k + 1)) (fun j => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v =
          zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v k) (c v k)) (zmodDef_142 Z k) (ℓ v) ⊞₂
            (aux_sym_4518 (Finset.range k) (fun j => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v aux_sym_6589
      obtain ⟨𝒦, h_step_11735, hmem, h_step_1732⟩ := nnreal_lt_of_zmod_lem (D := D) aux_sym_5944 (ℓ v)
      have hP : ∀ j < n, zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v) ∈ 𝒦 :=
        fun j hj => hmem _ (of_nnreal_lem_186 (hω v) (hc v) j) j hj
      have hB : aux_sym_4518 (Finset.range k) (fun j => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v)) ∈ 𝒦 :=
        h_step_11735.aux_mem_lem_868 fun j hj => hP j (by simp at hj; omega)
      rw [aux_sym_4366.finset_eq_lem_73 h_step_11735 (fun j hj => hP j (by omega)), aux_sym_7494 (aux_sym_4518 _ _)]
      have h := (dist_eq_lem_155 h_step_29191 (h_step_1732 _ (hP k aux_sym_11025)).1 (h_step_1732 _ hB).1
        (h_step_1732 _ (h_step_11735.box _ (hP k aux_sym_11025) _ hB)).1 (h_step_1732 _ (hP k aux_sym_11025)).2 (h_step_1732 _ hB).2
        (aux_lem_30372 Z') (hy v aux_sym_6589)).2.2
      rw [aux_sym_4274, aux_sym_3680] at h
      exact h.symm
    have h_step_10819 : ∀ v ∈ N, aux_sym_34 (aux_sym_352 Z' (zmodDef_18 k fun α ω => Z ω α))
        (aux_sym_4518 (Finset.range k) (fun j => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v j) (c v j)) (zmodDef_142 Z j) (ℓ v)) ⊞₂ y v) := by
      intro v aux_sym_6589
      refine AuxNs5947.aux_sym_459 (of_finset_lem_202 _ _ fun j hj => ?_)
        ((hy v aux_sym_6589).mono (aux_sym_1069.aux_sym_10186 _ _))
      have hj' := Finset.mem_range.mp hj
      exact (((of_zmod_nnreal_lem (D := D) (aux_lem_14583 aux_sym_5944 (by omega)) (of_nnreal_lem_186 (hω v) (hc v) j)
        (ℓ v)).2.mono (aux_lem_21666 hj' aux_sym_11025.le))).mono (aux_sym_1069.aux_sym_2975 _ _)
    have h_step_41247 := le_of_zmod_nnreal_lem_19 (D := D) hW S (aux_lem_14583 aux_sym_5944 aux_sym_11025) (aux_lem_29207 aux_sym_5944 h_step_29191 aux_sym_11025) N
      (fun v => ω v k) (fun v => c v k) (fun v => of_nnreal_lem_81 (hω v) k) (fun v => of_nnreal_lem_81 (hc v) k)
      ℓ hℓ h_step_10819 s
    have hb : integralZmodPrimeDef_2 p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v k)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v k)) 0 =
        integralZmodPrimeDef_2 p r N ω c k := by
      simp [integralZmodPrimeDef_2, aux_sym_9833.Cone.zmodNnrealFinsetDef_25, aux_sym_9833.Cone.auxDef_5939]
    have h_step_38333 := ih aux_sym_11025.le hy
    rw [aux_eq_lem_16612 hsplit s, Finset.sum_range_succ]
    linarith

theorem finset_sum_le_of_zmod_lem_3 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {Δ : Type} {Z' : aux_sym_1797 → Δ}
    (h_step_29191 : Indep Z Z') (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (hω : ∀ v, aux_sym_9833.AuxNs5949 n (ω v)) (hc : ∀ v, aux_sym_9833.AuxNs5949 n (c v))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S n (nnrealDef_190 r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      ∑ j ∈ Finset.range n, integralZmodPrimeDef_2 p r N ω c j + aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  have h1 := finset_le_of_zmod_lem_2 (D := D) S aux_sym_5944 h_step_29191 N (fun v => nnrealDef_190 r (ω v) (c v))
    (fun v => of_nnreal_lem_105 (hω v) (hc v)) ℓ hy s
  exact (pow_le_pow_left₀ (aux_sym_6881 _) h1 2).trans
    (zmod_finset_le_of_nnreal_lem_4 (D := D) S hW aux_sym_5944 h_step_29191 N ω c hω hc ℓ hℓ s n le_rfl hy)

end aux_sym_10207.AuxNs829
