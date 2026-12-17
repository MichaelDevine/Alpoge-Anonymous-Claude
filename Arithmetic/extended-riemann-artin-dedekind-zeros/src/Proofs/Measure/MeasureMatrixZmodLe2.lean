module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodDistLe2
public import Proofs.Metric.ZmodDistLogEq2
public import Proofs.Metric.ZmodDistLogEq5
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Prime.PrimeLogNnrealEq
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Measure.MeasureLogSqrtLe13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs5630

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

theorem zmod_dist_le_lem_13 {sc : AuxStruct286} {κ m : ℕ} (hm1 : 1 ≤ m) {q : AuxStruct196 κ m → ℕ} [∀ α, NeZero (q α)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (q α) a) (X : ∀ α, aux_sym_1797 → ZMod (q α)) (hX : ∀ α, AuxNs2909 (X α))
    (wt : AuxStruct196 κ m → ℝ≥0) (hwt : ∀ α, (wt α : ℝ) ≤ m) {τ' : ℝ} (hτ : sc.τ ≤ τ') (hτ1 : 2 * τ' ≤ 1)
    (hN : (Fintype.card (AuxStruct196 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2) (h_step_43070 : (m : ℝ) ≤ sc.G)
    (h_step_2717 : (m : ℝ) * sc.e ≤ 1) :
    sc.ω.AuxNs6603 ((Fintype.card (AuxStruct196 κ m) + 1) * sc.e) fun P =>
      ∀ E' : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), (∀ α, AuxNs2068 τ' (E' α) (aux_sym_1850 (X α))) →
        dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => wt α • (J α).Y (X α)))
          (aux_sym_4518 Finset.univ fun α => wt α • w.aux_decl_194 P sc.n a (E' α)) ≤
        20 * (Fintype.card (AuxStruct196 κ m) + 1) * (m * sc.e) + sc.e +
          Fintype.card (AuxStruct196 κ m) * (m * (sc.e + 4 * aux_sym_406 (2 * τ') sc.T)) := by
  classical
  set N := Fintype.card (AuxStruct196 κ m) with h_step_50861
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num)
  have hY : 1 ≤ sc.Y := by
    have h1 := (sc.aux_sym_7862 P₀ hP₀).2
    have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P₀ hP₀
    linarith
  have hq : ∀ α, ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q α ≤ sc.τ := by
    intro α P hP
    have h_step_27044 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_7542 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by linarith) (sc.aux_sym_7862 P hP).2 _
    have h2 := (J α).hat
    rw [div_le_iff₀ h_step_27044]
    have : 0 ≤ sc.Y ^ sc.n := by positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h_step_7542 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    have h1 := Real.log_le_log (by linarith) (sc.aux_sym_7862 P hP).2
    have h2 := sc.log_fld_46
    have h3 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have h_step_13229 : ∀ α, ∃ J' : w.AuxStruct96 sc.ω (q α) sc.n a sc.G sc.G (sc.e + 4 * aux_sym_406 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    (J α).toAuxStruct96.aux_sym_1710 w (J α).aux_sym_3831 (J α).le_one hτ hτ1 (hq α) hh
  choose J' hJ' using h_step_13229
  have h_step_33781 := sc.ω.mem_of_finset_lem_74 Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 τ' E (aux_sym_1850 (X α)) →
      dist (w.A.auxDef_6224 P ((J α).Y (X α))) (w.aux_decl_194 P sc.n a E) ≤ sc.e + 4 * aux_sym_406 (2 * τ') sc.T)
    (fun α _ => by
      have h := (J' α).names (X α) (hX α)
      rw [hJ' α] at h
      exact h)
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he0 := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := by
    refine sc.aux_sym_2272.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have happ : ∀ α ∈ (Finset.univ : Finset (AuxStruct196 κ m)),
      w.aux_sym_49 (wt α • (J α).Y (X α)) (m * sc.G) (m * sc.G) (m * sc.e) := by
    intro α _
    have h := AuxNs1686.aux_sym_49.smul (w := w) ((J α).approx (X α) (hX α)) (wt α)
    exact AuxNs1686.aux_sym_49.mono w h (mul_le_mul_of_nonneg_right (hwt α) (by linarith))
      (mul_le_mul_of_nonneg_right (hwt α) (by linarith)) (mul_le_mul_of_nonneg_right (hwt α) he0.le)
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 3 * sc.G ^ 2 := by push_cast; exact hN
  have hsum := w.dist_log_le_of_nnreal_lem_2 Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
    (fun α => wt α • (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := m * sc.G) (B₀ := m * sc.G) (e₀ := m * sc.e)
    (e₁ := sc.e) (S := ((N + 1 : ℕ) : ℝ) * (m * sc.G + 2))
    (fun α _ => AuxStruct302.eq_zero_of_nnreal_lem_37 (wt α) (J α).toAuxStruct96.toAuxStruct302 (X α) (hX α)) happ (fun _ _ => le_rfl)
    (by nlinarith) (by nlinarith) (mul_pos (by linarith) he0) h_step_2717 he0 rfl
    (log_le_lem_663 (by push_cast; linarith) hN' h_step_16459 h_step_43070 h_step_2717 (by linarith) he0 he1 sc.fld_1990)
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω h_step_33781 hsum.2) ?_ ?_
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_50861]
    linarith
  · rintro P _ ⟨hn, hs⟩ E' h_step_42058
    simp only [one_smul] at hs
    calc dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => wt α • (J α).Y (X α)))
          (aux_sym_4518 Finset.univ fun α => wt α • w.aux_decl_194 P sc.n a (E' α))
        ≤ dist (w.A.auxDef_6224 P (aux_sym_4518 Finset.univ fun α => wt α • (J α).Y (X α)))
            (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P (wt α • (J α).Y (X α))) +
          dist (aux_sym_4518 Finset.univ fun α => w.A.auxDef_6224 P (wt α • (J α).Y (X α)))
            (aux_sym_4518 Finset.univ fun α => wt α • w.aux_decl_194 P sc.n a (E' α)) := dist_triangle _ _ _
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ α, dist (w.A.auxDef_6224 P (wt α • (J α).Y (X α))) (wt α • w.aux_decl_194 P sc.n a (E' α)) :=
          add_le_add hs (dist_sum_le_of_finset_lem_2 _ _ _)
      _ ≤ (20 * ((N + 1 : ℕ) : ℝ) * (m * sc.e) + sc.e) +
          ∑ _α : AuxStruct196 κ m, (m : ℝ) * (sc.e + 4 * aux_sym_406 (2 * τ') sc.T) := by
          gcongr with α
          rw [eq_of_nnreal_lem_470, aux_sym_10020.dist_eq_of_nnreal_lem]
          exact mul_le_mul (hwt α) (hn α (Finset.mem_univ _) (E' α) (h_step_42058 α)) dist_nonneg (by linarith)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_step_50861]
          push_cast
          ring

theorem zmod_eq_lem_57 {κ m M : ℕ} [NeZero M] (b : ℤ) (Z : AuxStruct196 κ m → ZMod M) (k : Fin κ) (i : Fin (m + 1)) :
    aux_sym_8814 (b : ZMod M) (fun l => Z (k, l)) i = aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b Z (k, i) := by
  classical
  simp only [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct, aux_decl_229]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin (m + 1) => i < l)]
  have h2 : ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => ¬ i < l),
      ((l : ℕ).choose i : ZMod M) * (b : ZMod M) ^ ((l : ℕ) - i) * Z (k, l) = Z (k, i) := by
    rw [Finset.sum_eq_single_of_mem i (by simp)]
    · simp
    · intro l hl aux_sym_8036
      have hli : (l : ℕ) < i := by
        have := (Finset.mem_filter.mp hl).2
        have : l < i := lt_of_le_of_ne (not_lt.mp this) aux_sym_8036
        exact this
      simp [Nat.choose_eq_zero_of_lt hli]
  rw [h2, add_comm]
  congr 1
  push_cast
  simp

theorem nnreal_eq_lem_39 {m : ℕ} (i : Fin (m + 1)) (a : ℕ → ℝ → ℝ≥0) :
    ((m : ℕ) - (i : ℕ)) • a = ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • a := by
  funext j μ
  simp [nsmul_eq_mul]

variable {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

theorem aux_lem_6258 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E' : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (h_step_42058 : AuxNs2909 fun o α => E' α o) :
    ∃ 𝒦 : Set (w.core P).W'.M.F, AuxNs938 𝒦 ∧ (∀ α, zmodPrimeNnrealDef_6 (w.sys P h7) n a (E' α) ∈ 𝒦) ∧
      ∀ y ∈ 𝒦, AuxNs3846 y :=
  aux_mem_lem_1470 (aux_lem_722 h_step_42058) fun α =>
    ⟨(Cone.aux_sym_460 (w.sys P h7) ha).aux_sym_3123 _ (aux_lem_23252 h_step_42058 α),
      (Cone.aux_sym_460 (w.sys P h7) ha).eqv.aux_sym_35 (aux_lem_23252 h_step_42058 α)⟩

theorem nnreal_finset_of_zmod_lem_5 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (b : ℤ)
    (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (h_step_42058 : AuxNs2909 fun o α => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α)
    {𝒦 : Set (w.core P).W'.M.F} (hK : AuxNs938 𝒦)
    (hmem : ∀ α, zmodPrimeNnrealDef_6 (w.sys P h7) n a
      (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) ∈ 𝒦) :
    (aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b)) =
    aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • zmodPrimeNnrealDef_6 (w.sys P h7) n a
      (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) α) := by
  have h_step_12338 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      zmodPrimeNnrealDef_6 (w.sys P h7) n (((m : ℕ) - (i : ℕ)) • a) (fun o => aux_sym_8814 (b : ZMod ((P : ℕ) ^ n))
        (fun l => E (k, l) o) i) =
      ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • zmodPrimeNnrealDef_6 (w.sys P h7) n a
        (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
    intro k i
    have aux_sym_6589 : (fun o => aux_sym_8814 (b : ZMod ((P : ℕ) ^ n)) (fun l => E (k, l) o) i) =
        fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i) := by
      funext o; exact zmod_eq_lem_57 b (fun β => E β o) k i
    rw [aux_sym_6589, nnreal_eq_lem_39 i a]
    exact Cone.aux_lem_17964 (w.sys P h7) ha _ ((aux_iff_lem_1763.1 h_step_42058).1 (k, i))
  calc (aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) (some b))
      = aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_4518 Finset.univ fun i : Fin (m + 1) =>
          ((m : ℝ≥0) - ((i : ℕ) : ℝ≥0)) • zmodPrimeNnrealDef_6 (w.sys P h7) n a
            (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) (k, i)) := by
        refine aux_eq_lem_11186 fun k _ => ?_
        simp only [zmodDef_159, zmodDef_34, Cone.aux_decl_413]
        exact aux_eq_lem_11186 fun i _ => h_step_12338 k i
    _ = _ := by
        have aux_sym_8200 := hK.finset_eq_lem_2 (σ := Fin κ) (τ := Fin (m + 1))
          (w := fun q : Fin κ × Fin (m + 1) => ((m : ℝ≥0) - ((q.2 : ℕ) : ℝ≥0)) • zmodPrimeNnrealDef_6 (w.sys P h7) n a
            (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ n) b (fun β => E β o) q))
          (fun q => hK.smul _ _ (hmem q))
        exact aux_sym_8200.symm

theorem nnreal_finset_of_zmod_lem_6 {κ m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (E : AuxStruct196 κ m → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (h_step_50981 : ∀ α, AuxNs2909 (E α)) {𝒦 : Set (w.core P).W'.M.F} (hK : AuxNs938 𝒦)
    (hmem : ∀ α : AuxStruct196 κ m, zmodPrimeNnrealDef_6 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) ∈ 𝒦) :
    (aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none) =
    aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
      zmodPrimeNnrealDef_6 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) := by
  classical
  set u : AuxStruct196 κ m → (w.core P).W'.M.F := fun α => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
    zmodPrimeNnrealDef_6 (w.sys P h7) n a (E (α.1, Fin.rev α.2)) with h_step_24134
  have hu : ∀ α, u α ∈ 𝒦 := fun α => hK.smul _ _ (hmem α)
  have h_step_12338 : ∀ (k : Fin κ) (i : Fin (m + 1)),
      zmodPrimeNnrealDef_6 (w.sys P h7) n (((m : ℕ) - ((Fin.rev i : Fin (m + 1)) : ℕ)) • a) (fun o => E (k, i) o) =
        u (k, Fin.rev i) := by
    intro k i
    simp only [h_step_24134, Fin.rev_rev]
    rw [nnreal_eq_lem_39 (Fin.rev i) a]
    exact Cone.aux_lem_17964 (w.sys P h7) ha _ (h_step_50981 (k, i))
  set e : Fin κ × Fin (m + 1) → AuxStruct196 κ m := fun q => (q.1, Fin.rev q.2) with h_step_49467
  have he : ∀ x ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))), ∀ y ∈ (Finset.univ : Finset (Fin κ × Fin (m + 1))),
      e x = e y → x = y := by
    intro x _ y _ h
    simp only [h_step_49467, Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.1 h.2
  have h_step_5657 : (Finset.univ : Finset (Fin κ × Fin (m + 1))).image e = Finset.univ :=
    Finset.image_univ_of_surjective fun q => ⟨(q.1, Fin.rev q.2), by simp [h_step_49467]⟩
  calc (aux_sym_4518 Finset.univ fun k : Fin κ =>
      zmodDef_159 (w.sys P h7) n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) none)
      = aux_sym_4518 Finset.univ fun k : Fin κ => aux_sym_4518 Finset.univ fun i : Fin (m + 1) => u (k, Fin.rev i) := by
        refine aux_eq_lem_11186 fun k _ => ?_
        simp only [zmodDef_159, zmodDef_173, Cone.aux_decl_413, Function.comp]
        exact aux_eq_lem_11186 fun i _ => h_step_12338 k i
    _ = aux_sym_4518 Finset.univ fun q : Fin κ × Fin (m + 1) => u (e q) :=
        (hK.finset_eq_lem_2 (σ := Fin κ) (τ := Fin (m + 1)) (w := fun q => u (e q)) fun q => hu _).symm
    _ = aux_sym_4518 ((Finset.univ : Finset (Fin κ × Fin (m + 1))).image e) u :=
        finset_eq_lem_154 hK u hu e Finset.univ he
    _ = aux_sym_4518 Finset.univ u := by rw [h_step_5657]

end aux_sym_10207.AuxNs5630
