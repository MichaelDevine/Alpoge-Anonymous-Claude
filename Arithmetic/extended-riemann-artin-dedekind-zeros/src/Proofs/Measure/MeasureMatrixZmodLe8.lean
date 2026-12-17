module

public import Proofs.ZMod.ZmodNnreal7
public import Proofs.Measure.MeasureMatrixSubgroupMem2
public import Proofs.Metric.DistLogNnreal8
public import Proofs.Metric.DistNnrealFinsetEq8
public import Proofs.Measure.MeasureZmodPrime101
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasurableMeasurePrime6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86 aux_sym_10207.aux_sym_86.MeasureZmodNs111

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem nnreal_finset_le_lem_5 (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ aux_sym_8036
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl aux_sym_8036
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem finset_of_zmod_nnreal_lem_10 {K : Type} [Field K] (W : AuxStruct53 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (hA : AuxNs2909 A) :
    aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 W fun o => zmodDef_88 i (A o)) ⊞₂ ρ₀ • aux_sym_9505 W A =
      aux_sym_4646 W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : AuxNs2970 (fun α o => A o α) := aux_sym_10207.MeasureMatrixNs7.aux_lem_722 hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have aux_sym_10077 : (fun i => aux_sym_9505 W fun o => zmodDef_88 i (A o)) = fun i =>
      aux_sym_4646 W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact sum_eq_lem_546 W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have aux_sym_3246 : aux_sym_9505 W A = aux_sym_4646 W (fun α o => A o α) 1 := (aux_eq_lem_4154 W hI hL).symm
  rw [aux_sym_10077, sum_eq_of_nnreal_finset_lem_13 W hK hI hL, aux_sym_3246, ← eq_of_nnreal_lem_318, ← aux_eq_lem_13344 W hK hI hL, nnreal_finset_le_lem_5]

private theorem of_nnreal_lem_244 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (c : ℝ≥0) : AuxNs5949 n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem aux_mem_lem_130 {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} {A : aux_sym_1797 → ∀ α, ZMod (Q α)} (h : AuxNs2909 (aux_sym_352 E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (fun o => E o α) (x α))
    (hy : ∀ α, AuxNs3846 (y α) ∧ aux_sym_34 (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, aux_sym_1797 → Γ s := fun s => Sum.rec (motive := fun s => aux_sym_1797 → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : AuxNs2909 fun o s => Z s o := by
    have h' := aux_sym_1069.aux_lem_17925 h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : AuxNs2970 Z := ((aux_iff_lem_1763 (E := Z)).1 hU).2
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => AuxNs3846 (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      aux_sym_34 (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, h_step_11735, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem finset_of_zmod_nnreal_lem_7 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, AuxNs5949 n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : aux_sym_1797 → ∀ α, ZMod (Q α))
    (hI : AuxNs2970 (fun α => aux_sym_352 (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, AuxNs2909 (aux_sym_352 (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    aux_sym_4518 Finset.univ (fun α => zmodPrimeNnrealDef_6 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        aux_sym_4646 (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      aux_sym_4518 Finset.univ (fun α => zmodPrimeNnrealDef_6 (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        aux_sym_4646 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : AuxNs2909 fun o α => (F o α, A o α) :=
    (aux_iff_lem_1763 (E := fun α => aux_sym_352 (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let aux_sym_9551 : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_step_44322 : AuxNs2909 (aux_sym_352 F A) := aux_sym_1069.aux_lem_17925 hV aux_sym_9551
  let aux_sym_3644 : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have h_step_7257 : AuxNs2909 (aux_sym_352 (fun o α => F o α + κ α (A o α)) A) := aux_sym_1069.aux_lem_17925 h_step_44322 aux_sym_3644
  have h_step_40667 : ∀ {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, AuxNs2909 (aux_sym_352 E A) → ∀ α, AuxNs2909 fun o => E o α :=
    fun hE α => ((aux_iff_lem_1763 (E := fun α o => _)).1 (aux_sym_3104.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (aux_sym_3104.1 (hU α)).2.1.1
  have aux_sym_5649 : ∀ α, AuxNs3846 (aux_sym_9505 W fun o => A o α) ∧ aux_sym_34 (fun o => A o α) (aux_sym_9505 W fun o => A o α) :=
    fun α => ⟨aux_lem_13361 (hL α), aux_sym_9660 (hL α)⟩
  have aux_sym_2202 : ∀ {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, AuxNs2909 (aux_sym_352 E A) → ∀ α,
      AuxNs3846 (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => E o α) ∧
        aux_sym_34 (fun o => E o α) (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.aux_lem_5543 (h_step_40667 hE α)).2 _ (Cone.aux_sym_6999 S (of_nnreal_lem_244 (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := aux_mem_lem_130 h_step_7257 _ _ (aux_sym_2202 h_step_7257) aux_sym_5649
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := aux_mem_lem_130 h_step_44322 _ _ (aux_sym_2202 h_step_44322) aux_sym_5649
  have h_step_12338 : ∀ α, (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • aux_sym_9505 W (fun o => A o α) =
      (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • aux_sym_9505 W (fun o => A o α) := fun α =>
    Cone.eq_of_zmod_nnreal_lem_49 S (κ α) (of_nnreal_lem_244 (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (aux_sym_3104.1 (hU α)).1 (aux_sym_3104.1 (hU α)).2.2
  unfold aux_sym_9833.aux_sym_4646
  rw [aux_eq_lem_3692 hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), aux_eq_lem_3692 hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext h_step_12338)

private theorem aux_eq_lem_10541 {X : Type} [MetricSpace X] [aux_sym_10020 X] {y y' : X}
    (h₁ : aux_sym_6129 y y = aux_sym_6129 y y') (h₂ : aux_sym_6129 y' y = aux_sym_6129 y' y') : y = y' := by
  have key : ∀ a b : X, aux_sym_6129 a b = (aux_sym_2804 a ^ 2 + aux_sym_2804 b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def auxDef_2897 (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := zmodDef_77 (some u)
  map_zero' := by
    funext p
    simp only [zmodDef_77, aux_sym_8814, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [zmodDef_77, aux_sym_8814, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem of_zmod_lem_78 {m : ℕ} [NeZero m] (u : ℤ) {E₁ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod m} (h_step_20940 : AuxNs2909 E₁) :
    AuxNs2909 fun o => zmodDef_77 (some u) (E₁ o) := by
  refine h_step_20940.comp (aux_lem_30302 (auxDef_2897 m u) fun y => ⟨zmodDef_77 (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (matrixDef_314 r (u : ZMod m)) (Matrix.mulVec (matrixDef_314 r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, aux_eq_lem_11843, Int.cast_neg, add_neg_cancel, aux_eq_lem_9915, Matrix.one_mulVec]

theorem finset_of_zmod_nnreal_lem (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : AuxNs269) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, AuxNs5949 n (g α))
    (E₁ : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (h_step_20940 : AuxNs2909 E₁) (A : aux_sym_1797 → ∀ α, ZMod (Q α))
    (hA : AuxNs2909 A) :
    zmodFinsetDef_11 (w := w) P n (nnrealDef_48 ρ₀ g) E₁ v ⊞₂ zmodNnrealFinsetDef_23 (w := w) P ρ₀ A =
      aux_sym_4518 Finset.univ (fun α => zmodPrimeNnrealDef_6 (w.sys P h) n (wt ρ₀ α • g α) fun o => zmodDef_77 v (E₁ o) α) ⊞₂
        aux_sym_4646 (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : aux_sym_7243 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (aux_sym_7243 P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold zmodNnrealFinsetDef_23
  rw [finset_of_zmod_nnreal_lem_10 (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold zmodFinsetDef_11
  simp only [h, ↓reduceDIte]
  have h_step_39862 : ∀ α, AuxNs5949 n (wt ρ₀ α • g α) := fun α => of_nnreal_lem_244 (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, h_step_50765, hmem, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α o => E₁ o α) h_step_20940
    have aux_sym_2202 : ∀ α (a : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → zmodPrimeNnrealDef_6 S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.aux_sym_6999 S ha)
    have aux_sym_7472 : ∀ φ, zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      aux_sym_9833.aux_mem_lem_868 h_step_50765 _ fun j => aux_sym_2202 (φ, j) _ (h_step_39862 (φ, Fin.rev j))
    have h_step_715 : ∀ α, (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => zmodDef_77 none (E₁ o) α) ∈ ℒ :=
      fun α => aux_sym_2202 (α.1, Fin.rev α.2) _ (h_step_39862 α)
    have hip : ∀ z ∈ ℒ, aux_sym_6129 z (aux_sym_4518 Finset.univ fun φ => zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        aux_sym_6129 z (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => zmodDef_77 none (E₁ o) α) := by
      intro z hz
      rw [aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ aux_sym_7472, aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ h_step_715, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          aux_sym_4518 Finset.univ (fun j => zmodPrimeNnrealDef_6 S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ fun j => aux_sym_2202 (φ, j) _ (h_step_39862 (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [zmodDef_77, wt]
    exact aux_eq_lem_10541 (hip _ (aux_sym_9833.aux_mem_lem_868 h_step_50765 _ aux_sym_7472)) (hip _ (aux_sym_9833.aux_mem_lem_868 h_step_50765 _ h_step_715))
  | some u =>
    have hG := of_zmod_lem_78 u h_step_20940
    obtain ⟨ℒ, h_step_50765, hmem, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun α o => zmodDef_77 (some u) (E₁ o) α) hG
    have aux_sym_2202 : ∀ α (a : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → zmodPrimeNnrealDef_6 S n a (fun o => zmodDef_77 (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.aux_sym_6999 S ha)
    have aux_sym_7472 : ∀ φ, zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      aux_sym_9833.aux_mem_lem_868 h_step_50765 _ fun i => aux_sym_2202 (φ, i) _ (h_step_39862 (φ, i))
    have h_step_715 : ∀ α, (zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => zmodDef_77 (some u) (E₁ o) α) ∈ ℒ :=
      fun α => aux_sym_2202 α _ (h_step_39862 α)
    have hip : ∀ z ∈ ℒ, aux_sym_6129 z (aux_sym_4518 Finset.univ fun φ => zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        aux_sym_6129 z (aux_sym_4518 Finset.univ fun α => zmodPrimeNnrealDef_6 S n (wt ρ₀ α • g α) fun o => zmodDef_77 (some u) (E₁ o) α) := by
      intro z hz
      rw [aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ aux_sym_7472, aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ h_step_715, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show zmodDef_159 S n (nnrealDef_48 ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          aux_sym_4518 Finset.univ (fun i => zmodPrimeNnrealDef_6 S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => zmodDef_77 (some u) (E₁ o) (φ, i)) from rfl]
      exact aux_sym_9833.sum_eq_lem_800 h_step_50765 hz _ fun i => aux_sym_2202 (φ, i) _ (h_step_39862 (φ, i))
    exact aux_eq_lem_10541 (hip _ (aux_sym_9833.aux_mem_lem_868 h_step_50765 _ aux_sym_7472)) (hip _ (aux_sym_9833.aux_mem_lem_868 h_step_50765 _ h_step_715))

end aux_sym_10207.Pair
