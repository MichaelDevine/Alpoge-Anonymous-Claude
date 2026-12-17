module
public import Proofs.Measure.MeasureZmodPrime105
public import Proofs.Measure.MeasureIntegralZmod9
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Matrix.MatrixDetFinsetMem
public import Proofs.Measure.MeasurableMeasureMatrix11
public import Proofs.Measure.MeasurableMeasureIntegral76
public import Proofs.Matrix.MatrixSubmoduleLinIndepEq6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs5731
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} {r n : ℕ}

private theorem zmod_eq_lem_4 (x : ZMod (p ^ 1)) :
    aux_sym_1611 p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold aux_sym_1611
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem zmod_sum_lem_3 (a : Fin (r + 1) → ZMod (p ^ 1)) (e : aux_sym_1797 → Fin (r + 1) → ZMod p) :
    aux_sym_623 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [aux_sym_623, aux_sym_378, Function.comp_apply, aux_sym_9833.Cone.AuxNs933.zmod_eq_lem_55 le_rfl]
  simp only [zmod_eq_lem_4]

private theorem zmod_lem_115 {e : aux_sym_1797 → Fin (r + 1) → ZMod p} (he : AuxNs2909 e) :
    AuxNs2909 fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have aux_sym_8036 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (aux_lem_30302 ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem eq_of_nnreal_lem_161 (f : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (aux_sym_9833.aux_sym_23 p f) = aux_sym_9833.aux_sym_23 p f := by
  unfold aux_sym_9833.aux_sym_23
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem eq_of_zmod_nnreal_lem_46 (S : aux_sym_10109 D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_9833.zmodPrimeNnrealDef_6 S n (fun m => aux_sym_9833.aux_sym_23 p (a m)) E = aux_sym_9833.zmodPrimeNnrealDef_6 S n a E := by
  unfold aux_sym_9833.zmodPrimeNnrealDef_6
  congr 1
  funext m
  congr 1
  funext μ
  unfold aux_sym_9833.aux_sym_23
  by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem finset_of_matrix_zmod_lem (S : aux_sym_10109 D) {E : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (0 + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, aux_sym_9833.AuxNs5949 1 (γ α)) :
    aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (0 + 1) E) (aux_sym_4518 Finset.univ fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (γ α) (aux_sym_378 (g α) E))
      (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (γ α 0)) (aux_sym_623 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.aux_sym_9678
  have hl : ∀ α, AuxNs2909 (aux_sym_378 (g α) E) := by
    intro α
    exact ((aux_iff_lem_1763 (E := fun α ω => aux_sym_378 (g α) E ω)).1 (AuxNs1767.aux_lem_12961 hE hg)).1 α
  have hx : ∀ α, aux_sym_1256.aux_sym_34 (aux_sym_378 (g α) E) (aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (γ α) (aux_sym_378 (g α) E)) := fun α =>
    aux_sym_9833.Cone.AuxNs933.of_zmod_nnreal_lem_85 S (hγ α) (hl α)
  have h_step_42453 : ∀ α, aux_sym_1256.aux_sym_7087 (aux_sym_6141 W (0 + 1) (aux_sym_378 (g α) E)) (aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (γ α) (aux_sym_378 (g α) E))
      (nnreal_aux_3 D (0 + 1) (fun i => aux_sym_9833.aux_sym_23 p (γ α i)) (aux_sym_378 (g α) E)) := fun α =>
    aux_sym_9833.Cone.aux_lem_26495 S (hγ α) (hl α)
  have key := aux_sym_7565 hE g hg (fun α i => aux_sym_9833.aux_sym_23 p (γ α i)) (fun α i => aux_sym_9833.Cone.AuxNs933.aux_lem_31717 (hγ α) i)
    (fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S 1 (γ α) (aux_sym_378 (g α) E)) hx h_step_42453 hp
  simpa only [zero_add, Finset.range_one, aux_eq_lem_1467] using key

private theorem zmod_lem_150 (S : aux_sym_10109 D) {e : aux_sym_1797 → Fin (r + 1) → ZMod p} (he : AuxNs2909 e) (a : aux_decl_584 r)
    (ha : ∀ α, aux_sym_9833.AuxNs5949 1 (a α)) (w : AuxNs269) :
    aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (zmodDef_159 S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (zmodNnrealFinsetDef_4 D (fun i => a i 0) e w) := by
  have hE := zmod_lem_115 (r := r) he
  cases w with
  | none =>
    have key := finset_of_matrix_zmod_lem S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [zmodDef_159, zmodDef_173, aux_sym_9833.Cone.aux_decl_413]
      congr 1
      funext α
      congr 1
      funext ω
      simp [aux_sym_378, Matrix.one_apply]
    · simp only [zmodNnrealFinsetDef_4]
      congr 1
      funext α
      congr 1
      rw [zmod_sum_lem_3]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (matrixDef_314 r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_eq_lem_36]; exact isUnit_one)
    have key := finset_of_matrix_zmod_lem S hE _ hg a ha
    convert key using 2
    · simp only [zmodDef_159, zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
      congr 1
    · simp only [zmodNnrealFinsetDef_4]
      congr 1
      funext α
      congr 1
      rw [zmod_sum_lem_3]
      funext ω
      simp only [aux_sym_8814, Matrix.mulVec, dotProduct, matrixDef_314, map_mul, map_pow, map_natCast, map_intCast]

private def nnrealDef_7 (p r : ℕ) (ω c : ℝ → ℝ≥0) : aux_decl_584 r :=
  fun i m => aux_sym_9833.aux_sym_23 p (nnrealDef_190 r (aux_sym_9833.Cone.auxDef_5939 1 ω) (aux_sym_9833.Cone.auxDef_5939 1 c) i m)

private theorem le_of_zmod_nnreal_lem_7 (S : aux_sym_10109 D) (hW : aux_sym_9833.auxDef_5356) {e : aux_sym_1797 → Fin (r + 1) → ZMod p}
    (he : AuxNs2909 e) {Δ : Type} {Z' : aux_sym_1797 → Δ} (h_step_29191 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, aux_sym_5666 p (ω v)) (hc : ∀ v, aux_sym_5666 p (c v))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      integralZmodPrimeDef_2 p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  set Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z := zmod_lem_115 he
  have h_step_29461 : ∀ ω α, aux_sym_1611 p 0 (Z ω α) = e ω α := fun ω α => aux_sym_9833.Cone.AuxNs933.zmod_eq_lem_55 le_rfl _
  have h_step_29256 : Indep Z Z' := h_step_29191.mono (fun ω ω' h => by simp only [h_step_28647, h]) (fun _ _ h => h)
  have h_step_41930 : MeasurableSet (aux_sym_4249.AuxNs4096.aux_decl_165 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, auxDef_3059 1 (nnrealDef_7 p r (ω v) (c v)) := by
    intro v i
    obtain ⟨h_step_18734, h_step_19835, h_step_27562⟩ := hω v
    obtain ⟨aux_sym_2239, aux_sym_7990, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * h_step_19835 + aux_sym_7990, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ h_step_41930
      unfold nnrealDef_190 aux_sym_9833.Cone.auxDef_5939
      split_ifs
      · exact (h_step_18734.const_smul _).add aux_sym_2239
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold nnrealDef_7 aux_sym_9833.aux_sym_23
      by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ h_step_19835 := h_step_27562 ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ aux_sym_7990 := hBc ⟨μ, hμ, rfl⟩
        unfold nnrealDef_190 aux_sym_9833.Cone.auxDef_5939
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold nnrealDef_7 aux_sym_9833.aux_sym_23 nnrealDef_190 aux_sym_9833.Cone.auxDef_5939
      simp
    · unfold nnrealDef_7 aux_sym_9833.aux_sym_23 nnrealDef_190 aux_sym_9833.Cone.auxDef_5939
      have : ¬ m < 1 := by omega
      simp [this]
  have h_step_24489 : ∀ v, zmodDef_159 S 1 (nnrealDef_190 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v))) Z (ℓ v) =
      zmodDef_159 S 1 (nnrealDef_7 p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [zmodDef_159, zmodDef_173, aux_sym_9833.Cone.aux_decl_413, Function.comp_apply]
      congr 1
      funext α
      exact (eq_of_zmod_nnreal_lem_46 S 1 _ _).symm
    | some u =>
      simp only [zmodDef_159, zmodDef_34, aux_sym_9833.Cone.aux_decl_413]
      congr 1
      funext α
      exact (eq_of_zmod_nnreal_lem_46 S 1 _ _).symm
  have h_step_44527 : ∀ v, zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v) (c v)) e (ℓ v) =
      zmodNnrealFinsetDef_4 D (fun i => nnrealDef_7 p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have aux_sym_10077 : ∀ i, nnrealDef_7 p r (ω v) (c v) i 0 = aux_sym_9833.aux_sym_23 p (nnrealDef_187 r (ω v) (c v) i) := by
      intro i
      simp [nnrealDef_7, nnrealDef_190, nnrealDef_187, aux_sym_9833.Cone.auxDef_5939]
    cases ℓ v with
    | none => simp only [zmodNnrealFinsetDef_4, aux_sym_10077, eq_of_nnreal_lem_161]
    | some u => simp only [zmodNnrealFinsetDef_4, aux_sym_10077, eq_of_nnreal_lem_161]
  have h_step_54047 : AuxNs2909 fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := aux_sym_5944
  obtain ⟨B, hB, h_step_10233⟩ := AuxNs2909.aux_lem_17258 h_step_54047 h_step_29256
  obtain ⟨h_step_14826, h_step_19063, -, -, hoff, h_step_24235⟩ := aux_lt_lem_943 (W := W) h_step_54047 hB
  have hfd : ∀ x : W.M.F, aux_sym_34 e x → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W 1 fun α ω => Z ω α) h_step_14826 x := by
    intro x hx
    refine h_step_24235 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [h_step_29461] using this
  have h_step_8857 : ∀ v, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W 1 fun α ω => Z ω α) h_step_14826 (zmodDef_159 S 1 (nnrealDef_7 p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((aux_lem_4526 S (hT v) aux_sym_5944 (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [h_step_28647, h]
  have h_step_1592 : ∀ v ∈ N, aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W 1 fun α ω => Z ω α) h_step_14826
      (zmodDef_159 S 1 (nnrealDef_7 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v aux_sym_6589 =>
    h_step_19063.aux_lem_29127 (h_step_8857 v) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233))
  have h_step_42453 : ∀ v ∈ N, aux_sym_1256.aux_sym_7087 (zmodFinsetDef_2 W 1 fun α ω => Z ω α)
      (zmodNnrealFinsetDef_4 D (fun i => nnrealDef_7 p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (zmodDef_159 S 1 (nnrealDef_7 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v aux_sym_6589
    have hfb := of_zmod_nnreal_lem (D := D) he (γ := fun i => nnrealDef_7 p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (aux_le_lem_9550 h_step_19063 (h_step_8857 v) (hoff _ ((hy v aux_sym_6589).aux_sym_90 h_step_10233))
      (AuxNs2796.aux_lem_26128 (zmod_lem_150 S he _ (hT v) (ℓ v))) (AuxNs2796.aux_lem_9468 _ _)).2 ?_
    rw [aux_eq_zero_lem_338 h_step_29256 (aux_lem_11483 S (hT v) aux_sym_5944 (ℓ v)) (aux_lem_4526 S (hT v) aux_sym_5944 (ℓ v)) (hy v aux_sym_6589),
      aux_eq_zero_lem_338 h_step_29191 hfb.1 hfb.2 (hy v aux_sym_6589)]
  have h1 := (card_le_of_zmod_finset_lem_4 h_step_19063 N h_step_1592 h_step_42453 s).1
  have h2 := le_of_zmod_nnreal_lem_12 S hW aux_sym_5944 h_step_29256 N ω c hω hc ℓ hℓ hy s
  simp only [← h_step_24489] at h1
  simp only [h_step_44527]
  exact (pow_le_pow_left₀ (aux_sym_6881 _) h1 2).trans h2


theorem le_of_zmod_nnreal_lem_19 (hW : aux_sym_9833.auxDef_5356) (S : aux_sym_10109 D) {e : aux_sym_1797 → Fin (r + 1) → ZMod p} (he : AuxNs2909 e)
    {Δ : Type} {Z' : aux_sym_1797 → Δ} (h_step_29191 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, aux_sym_5666 p (ω v)) (hc : ∀ v, aux_sym_5666 p (c v))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealFinsetDef_4 D (nnrealDef_187 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      integralZmodPrimeDef_2 p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 :=
  le_of_zmod_nnreal_lem_7 S hW he h_step_29191 N ω c hω hc ℓ hℓ hy s

end aux_sym_10207.AuxNs829.AuxNs5731
