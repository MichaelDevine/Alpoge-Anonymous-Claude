module

public import Proofs.Galois.GaloisNumberFieldNnreal3
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberField56
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureGalois8
public import Proofs.Measure.MeasureGaloisNumberField42
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureMatrixZmodEq8
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureSubgroupFinsetEq

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs724.MeasureGaloisNs36

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

theorem dist_le_lem_145 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem aux_lem_6628 {K : Type} [Field K] {W : AuxStruct53 K} {Γ σ : Type} {Z : aux_sym_1797 → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  induction s.toList with
  | nil => intro g _; exact aux_sym_9332 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_5795, hu i g hg, ih g hg]

def auxDef_8849 {ι κ : Type} (aux_sym_7739 : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // aux_sym_7739 k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (aux_sym_7739 k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def auxDef_5259 {ι κ : Type} (aux_sym_7739 : κ → ι) (Γ : Type) : (∀ b : ι, {k // aux_sym_7739 k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (aux_sym_7739 k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_26905 (w : AuxNs305.AuxNs1686 L) {x y : w.W.M.F} (hx : AuxNs3846 x) (hy : AuxNs3846 y) : AuxNs3846 (x ⊞₂ y) := by
  have := AuxNs305.MeasureGaloisNs192.aux_lem_13750 w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [finset_eq_lem_70] using this

variable (E : AuxNs3964 L)

theorem eq_zero_of_alg_hom_lem_24 (f : AuxNs3964.AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.aux_sym_205 f τ i μ = 0 ∨ E.aux_sym_205 f τ i μ = 1 := by
  by_cases h : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [AuxNs3964.MeasurableMeasureNs12.lt_of_alg_hom_lem_4 E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (AuxNs3964.MeasurableMeasureNs12.eq_zero_of_alg_hom_lem_9 E f h)

theorem eq_zero_of_alg_hom_lem_23 {f f' : AuxNs3964.AuxNs2220 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.aux_sym_205 f τ i μ : ℝ) * E.aux_sym_205 f' τ i μ = 0 := by
  by_cases h : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [AuxNs3964.MeasurableMeasureNs12.lt_of_alg_hom_lem_4 E f hj hμ, AuxNs3964.MeasurableMeasureNs12.lt_of_alg_hom_lem_4 E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [AuxNs3964.MeasurableMeasureNs12.eq_zero_of_alg_hom_lem_9 E f h]

theorem aux_eq_zero_lem_1555 (m : ℕ) {f f' : AuxNs3964.AuxNs2220 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    aux_sym_10827 m (E.aux_sym_205 f) (E.aux_sym_205 f') = 0 := by
  unfold aux_sym_10827
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold integralNnrealFinsetDef
  simp [eq_zero_of_alg_hom_lem_23 E hd τ]

theorem aux_sym_7935 {κ : Type} (s : Finset κ) (f : κ → AuxNs3964.AuxNs2220 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, aux_sym_8036⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk h_step_3248 => hd k₀ hk₀ k hk (Ne.symm h_step_3248) τ j aux_sym_8036⟩
  · push_neg at h
    exact Or.inl h

theorem sum_le_of_finset_lem_117 {κ : Type} (s : Finset κ) (f : κ → AuxNs3964.AuxNs2220 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases aux_sym_7935 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem sum_eq_of_finset_lem_88 {κ : Type} (s : Finset κ) (f : κ → AuxNs3964.AuxNs2220 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.aux_sym_205 (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.aux_sym_205 (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.aux_sym_7328, μ ∈ E.aux_sym_3794 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [AuxNs3964.MeasurableMeasureNs12.lt_of_alg_hom_lem_4 E _ hj hμ,
      Finset.sum_congr rfl fun k _ => AuxNs3964.MeasurableMeasureNs12.lt_of_alg_hom_lem_4 E (f k) hj hμ]
    rcases aux_sym_7935 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk h_step_3248 => by simp [h0 k hk h_step_3248]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [AuxNs3964.MeasurableMeasureNs12.eq_zero_of_alg_hom_lem_9 E _ h]
    exact (Finset.sum_eq_zero fun k _ => AuxNs3964.MeasurableMeasureNs12.eq_zero_of_alg_hom_lem_9 E (f k) h).symm

end aux_sym_10207.AuxNs724.MeasureGaloisNs36

namespace aux_sym_10207.AuxNs724

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field MeasureGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_418 (hH : AuxNs305.expNnrealDef_4 L) : ∀ aux_sym_6518 k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (aux_sym_7739 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → aux_sym_1797 → aux_sym_8728 E.w.D q) (aux_sym_7894 : ι → aux_sym_1797 → aux_sym_8728 E.w.D q'),
      E.cardDef_121 aux_sym_6518 aux_sym_7739 m q q' X aux_sym_7894 →
    ∀ f : κ → AuxNs3964.AuxNs2220 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → aux_sym_7739 k = aux_sym_7739 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894)
        (E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894) ≤ (E.Z ^ k)⁻¹ := by
  intro aux_sym_6518 k
  refine ⟨4 * aux_sym_6518 + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ aux_sym_7739 m q q' _ _ X aux_sym_7894 hF f hf hd
  obtain ⟨hm1, h_step_38147, hU, -, h_step_15435, -, -, hq, hq', h_step_55426, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.aux_lem_6289
  have hcR : 4 * aux_sym_6518 + k + 4 ≤ E.aux_sym_2847 := hE.1
  have hZT : E.Z ^ (4 * aux_sym_6518 + k + 4) ≤ E.sc.T := hE.2.1
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_6903 : ∀ g : AuxNs3964.AuxNs2220 L, (∀ τ j, g τ j ≤ m) → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, AuxNs3964.AuxNs3630.aux_sym_7704 E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => aux_sym_7739 k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' aux_sym_8036
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' aux_sym_8036 (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // aux_sym_7739 k = b}, E.aux_sym_205 (f k.1)) = E.aux_sym_205 (AuxNs3964.finsetSumDef_124 aux_sym_7739 f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => aux_sym_7739 k = b) (fun k => by simp) (fun k => E.aux_sym_205 (f k))]
    exact (sum_eq_of_finset_lem_88 E _ f (hdb b)).symm
  have h_step_31346 : ∀ b, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (∑ k : {k // aux_sym_7739 k = b}, E.aux_sym_205 (f k.1)) := by
    intro b
    rw [hsum b]
    exact h_step_6903 _ fun τ j => sum_le_of_finset_lem_117 _ f (hdb b) hf τ j
  have h_step_10123 : E.Z ^ aux_sym_6518 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ aux_sym_6518 := by positivity
    have h4 : (E.Z ^ aux_sym_6518) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ aux_sym_6518) ^ 4 = E.Z ^ (4 * aux_sym_6518) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * aux_sym_6518 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have aux_sym_755 : ((E.Z ^ aux_sym_6518) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ aux_sym_6518 := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ aux_sym_6518 = ((E.Z ^ aux_sym_6518) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := aux_sym_755.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // aux_sym_7739 k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (h_step_15435.trans h_step_10123)
  have h_step_19688 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : AuxNs2909 fun o (b : ι) => ((aux_sym_7894 b o, fun k : {k // aux_sym_7739 k = b} => X k.1 o) :
      aux_sym_8728 E.w.D q' × ({k // aux_sym_7739 k = b} → aux_sym_8728 E.w.D q)) :=
    aux_sym_1069.aux_lem_17925 hU (auxDef_8849 aux_sym_7739 _ _)
  obtain ⟨h_step_35108, h_step_23325⟩ := aux_iff_lem_1763.mp hY
  have h_step_21785 : AuxNs2970 X := (aux_iff_lem_1763.mp (aux_sym_1069.aux_sym_9113 hU)).2
  have h_step_6856 : ∀ k, AuxNs2909 (X k) := (aux_iff_lem_1763.mp (aux_sym_1069.aux_sym_9113 hU)).1
  have h_step_42629 : ∀ b, AuxNs2909 (aux_sym_7894 b) := fun b => aux_sym_1069.aux_sym_9113 (h_step_35108 b)
  have h_step_50491 := fun b => E.ℛ.aux_decl_418 (κ := {k // aux_sym_7739 k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.aux_sym_205 (f k.1)) (by omega) (by omega) (fun k => h_step_6903 _ (hf k.1)) (h_step_31346 b)
    (fun k l aux_sym_8910 => aux_eq_zero_lem_1555 E m fun τ j aux_sym_8036 =>
      hd k.1 l.1 (fun h => aux_sym_8910 (Subtype.ext h)) (k.2.trans l.2.symm) τ j aux_sym_8036)
    (fun k τ j μ => eq_zero_of_alg_hom_lem_24 E (f k.1) τ j μ) (hcard b) hq hq' h_step_19688 (aux_sym_7894 b) (fun k => X k.1) (h_step_35108 b)
  set u : ι → E.w.W.M.F := fun b =>
    aux_sym_4518 Finset.univ fun k : {k // aux_sym_7739 k = b} => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    aux_sym_9505 E.w.W fun o (k : {k // aux_sym_7739 k = b}) => E.w.auxDef_6287 1 (X k.1) (fun o' => -E.w.algHomDef_175 1 (aux_sym_7894 b) o') o with aux_sym_6589
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.aux_sym_3555 (∑ k : {k // aux_sym_7739 k = b}, E.aux_sym_205 (f k.1)) q' (aux_sym_7894 b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // aux_sym_7739 k = b} :=
    fun b => (h_step_50491 b).2.1
  have hA : ∀ b, AuxNs2909 fun o (k : {k // aux_sym_7739 k = b}) => E.w.auxDef_6287 1 (X k.1) (fun o' => -E.w.algHomDef_175 1 (aux_sym_7894 b) o') o :=
    fun b => aux_sym_1069.aux_sym_10511 (h_step_50491 b).1
  have h_step_42391 : AuxNs2970 fun b o (k : {k // aux_sym_7739 k = b}) =>
      E.w.auxDef_6287 1 (X k.1) (fun o' => -E.w.algHomDef_175 1 (aux_sym_7894 b) o') o :=
    aux_sym_9833.aux_lem_30452 h_step_23325 fun b p k => auxDef_3892 (E.w.aux_decl_33 1) (p.2 k) (-aux_sym_1850 (E.w.aux_decl_33 1) p.1)
  have h_step_1139 : AuxNs2909 fun o (b : ι) (k : {k // aux_sym_7739 k = b}) =>
      E.w.auxDef_6287 1 (X k.1) (fun o' => -E.w.algHomDef_175 1 (aux_sym_7894 b) o') o :=
    (aux_iff_lem_1763 (E := fun b o (k : {k // aux_sym_7739 k = b}) =>
      E.w.auxDef_6287 1 (X k.1) (fun o' => -E.w.algHomDef_175 1 (aux_sym_7894 b) o') o)).mpr ⟨hA, h_step_42391⟩
  have h_step_51673 : AuxNs2909 fun o k₁ => E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁ o := aux_sym_1069.aux_lem_17925 h_step_1139 (auxDef_5259 aux_sym_7739 _)
  obtain ⟨h_step_5159, h_step_37062⟩ := aux_iff_lem_1763.mp h_step_51673
  have h_step_16641 : ∀ k₁, AuxNs3846 (aux_sym_9505 E.w.W (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁)) ∧
      aux_sym_34 (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) (aux_sym_9505 E.w.W (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁)) :=
    fun k₁ => ⟨aux_lem_13361 (h_step_5159 k₁).1, aux_sym_9660 (h_step_5159 k₁).1⟩
  obtain ⟨h_step_38946, hK₂, h_step_53982, -⟩ := aux_mem_lem_1470 h_step_37062 h_step_16641
  have hvb : ∀ b, v b = aux_sym_4518 Finset.univ fun k₁ : {k // aux_sym_7739 k = b} => aux_sym_9505 E.w.W (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁.1) := by
    intro b
    refine (eq_of_finset_lem_384 (hA b) Finset.univ fun o o' => ?_).trans (aux_eq_lem_11186 fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have h_step_44322 : E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_4518 Finset.univ v := by
    have h0 : E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_4518 Finset.univ fun k₁ => aux_sym_9505 E.w.W (E.auxDef_5642 aux_sym_7739 X aux_sym_7894 k₁) :=
      eq_of_finset_lem_384 h_step_51673 Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.eq_of_finset_sum_lem_3 (fun k₁ _ => h_step_53982 k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.aux_mem_lem_868 fun k₁ _ => h_step_53982 k₁.1
    · rw [← Fintype.sum_fiberwise aux_sym_7739]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.sum_lem_175 hz fun k₁ _ => h_step_53982 k₁.1).symm
  have h_step_20575 : ∀ k₁, AuxNs3846 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ∧ aux_sym_34 (X k₁) (E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.aux_sym_3123 (X k₁) (h_step_6903 _ (hf k₁)) hq (h_step_6856 k₁), E.ℛ.fix (X k₁) (h_step_6903 _ (hf k₁)) hq (h_step_6856 k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_21785 h_step_20575
  have hreg : aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) = aux_sym_4518 Finset.univ u := by
    refine hK.eq_of_finset_sum_lem_3 (fun k₁ _ => hmem k₁) (fun b _ => hK.aux_mem_lem_868 fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise aux_sym_7739]
    exact Finset.sum_congr rfl fun b _ => (hK.sum_lem_175 hz fun k₁ _ => hmem k₁.1).symm
  have h_step_28530 : ∀ b, AuxNs3846 (u b) ∧ aux_sym_34 (fun o => (aux_sym_7894 b o, fun k : {k // aux_sym_7739 k = b} => X k.1 o)) (u b) := fun b =>
    ⟨AuxNs305.MeasureGaloisNs192.aux_lem_13750 E.w _ _ fun k₁ => (h_step_20575 k₁.1).1,
      aux_lem_6628 _ fun k₁ => (h_step_20575 k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have h_step_54789 : ∀ b, AuxNs3846 (v b) ∧ aux_sym_34 (fun o => (aux_sym_7894 b o, fun k : {k // aux_sym_7739 k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨aux_lem_13361 (hA b).1, (aux_sym_9660 (hA b).1).mono fun o o' h => ?_⟩
    have h1 : aux_sym_7894 b o = aux_sym_7894 b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // aux_sym_7739 k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [AuxNs305.AuxNs1686.auxDef_6287, AuxNs305.AuxNs1686.algHomDef_175, h1, h2 k₁]
  have hrN : ∀ b, AuxNs3846 (r b) ∧ aux_sym_34 (fun o => (aux_sym_7894 b o, fun k : {k // aux_sym_7739 k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.aux_sym_3123 (aux_sym_7894 b) (h_step_31346 b) hq' (h_step_42629 b),
      (E.ℛ.fix (aux_sym_7894 b) (h_step_31346 b) hq' (h_step_42629 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : aux_sym_4518 Finset.univ (fun k₁ => E.ℛ.aux_sym_3555 (E.aux_sym_205 (f k₁)) q (X k₁)) ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894 =
      aux_sym_4518 Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, h_step_44322]
    have := finset_eq_of_nnreal_lem_10 h_step_23325 h_step_28530 h_step_54789 (fun b => aux_lem_26905 E.w (h_step_28530 b).1 (h_step_54789 b).1) 1
    simpa only [one_smul] using this
  have h_step_5484 : E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 = aux_sym_4518 Finset.univ r := by
    unfold AuxNs3964.finsetDef_131
    exact aux_eq_lem_11186 fun b _ => (congrArg (fun a => E.ℛ.aux_sym_3555 a q' (aux_sym_7894 b)) (hsum b)).symm
  have hR : E.finsetDef_131 aux_sym_7739 f q' aux_sym_7894 ⊞₂ E.auxDef_12045 aux_sym_7739 X aux_sym_7894 = aux_sym_4518 Finset.univ fun b => r b ⊞₂ v b := by
    rw [h_step_5484, h_step_44322]
    have := finset_eq_of_nnreal_lem_10 h_step_23325 hrN h_step_54789 (fun b => aux_lem_26905 E.w (hrN b).1 (h_step_54789 b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // aux_sym_7739 k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // aux_sym_7739 k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv aux_sym_7739)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have he0 : 0 < E.sc.e := E.sc.aux_sym_1729
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_6646 : 0 < E.Z ^ k := by positivity
  have h_step_37854 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ aux_sym_6518 * E.Z ^ k := mul_le_mul_of_nonneg_right h_step_15435 aux_sym_6646.le
      _ = E.Z ^ (aux_sym_6518 + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * aux_sym_6518 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.aux_sym_2847 := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.aux_sym_2847 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ E.aux_sym_2847 := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (aux_sym_4518 Finset.univ fun b => u b ⊞₂ v b) (aux_sym_4518 Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := dist_le_lem_145 _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // aux_sym_7739 k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ aux_sym_6646]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 h_step_37854
          _ ≤ 1 := h2

end aux_sym_10207.AuxNs724

end
