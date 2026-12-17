import Proofs.MvPolynomial.MvpolyMatrixDet53

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.F.LinearMapComplexNs5

noncomputable section

open Filter Topology

def auxDef_13420 {ℓ : ℕ} (π h_step_18135 : aux_sym_5591 ℓ) : aux_sym_5591 ℓ where
  r := π.r + h_step_18135.r
  p := π.p + h_step_18135.p
  lam := fun m => Fin.append (π.lam m) (h_step_18135.lam m)
  c := fun m => Fin.append (π.c m) (h_step_18135.c m)
  κ := Fin.append π.κ h_step_18135.κ
  aux_sym_5045 := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.aux_sym_5045 m i
    | right i => simpa using h_step_18135.aux_sym_5045 m i
  aux_sym_4491 := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.aux_sym_4491 i)
    | right i => simpa using (tendsto_pi_nhds.1 h_step_18135.aux_sym_4491 i)

theorem aux_eq_lem_7674 {ℓ : ℕ} (π h_step_18135 : aux_sym_5591 ℓ) (m : ℕ) :
    (auxDef_13420 π h_step_18135).lam m = Fin.append (π.lam m) (h_step_18135.lam m) := rfl

theorem eq_of_complex_lem_336 {ℓ : ℕ} (π h_step_18135 : aux_sym_5591 ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (auxDef_13420 π h_step_18135).aux_sym_344 m E = Fin.append (π.aux_sym_344 m E) (h_step_18135.aux_sym_344 m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [aux_sym_5591.aux_sym_344, auxDef_13420]
  | right i => simp [aux_sym_5591.aux_sym_344, auxDef_13420]

def linearMapComplexDef_41 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def linearMapComplexDef_11 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def aux_sym_6641 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨linearMapComplexDef_41 r1 r2 p1 p2 N, (linearMapComplexDef_41 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def aux_sym_4129 (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨linearMapComplexDef_11 r1 r2 p1 p2 N, (linearMapComplexDef_11 r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem of_complex_lem_308 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    aux_sym_6641 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem of_complex_lem_175 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    aux_sym_4129 r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem aux_eq_lem_6090 {N ℓ : ℕ} (π h_step_18135 : aux_sym_5591 ℓ) (m : ℕ) (y : X N ℓ) :
    aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (h_step_18135.lam m) i
  · funext i
    show (auxDef_13420 π h_step_18135).aux_sym_344 m y.2 (Fin.castAdd h_step_18135.p i) = π.aux_sym_344 m y.2 i
    rw [eq_of_complex_lem_336]
    exact Fin.append_left _ _ i

theorem aux_eq_lem_14052 {N ℓ : ℕ} (π h_step_18135 : aux_sym_5591 ℓ) (m : ℕ) (y : X N ℓ) :
    aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m y) = h_step_18135.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (h_step_18135.lam m) i
  · funext i
    show (auxDef_13420 π h_step_18135).aux_sym_344 m y.2 (Fin.natAdd π.p i) = h_step_18135.aux_sym_344 m y.2 i
    rw [eq_of_complex_lem_336]
    exact Fin.append_right _ _ i

theorem aux_lem_28420 {N ℓ : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (π h_step_18135 : aux_sym_5591 ℓ) (h1 : aux_sym_7570 T π S)
    (h2 : aux_sym_7570 T h_step_18135 S) : aux_sym_7570 T (auxDef_13420 π h_step_18135) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 aux_sym_3668 x hx
  have a := hm1 x hx
  have b := aux_sym_3668 x hx
  rw [eq_of_complex_lem_336]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem of_linear_map_complex_lem_6 {N ℓ s : ℕ} (T : ℕ → ℝ) (S : AuxNs274 N ℓ) (π h_step_18135 : aux_sym_5591 ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : aux_decl_562 T S s π A P) (h_step_275 : aux_sym_7570 T h_step_18135 S) :
    aux_decl_562 T S s (auxDef_13420 π h_step_18135) A (fun j w => P j (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, aux_lem_28420 T S π h_step_18135 hA h_step_275, fun j => ?_⟩
  obtain ⟨han, h_step_32633, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N).analyticAt 0)
  · have ht : Tendsto (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N) (𝓝 0) (𝓝 0) := by
      simpa using (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N).continuous.tendsto 0
    refine (ht.eventually h_step_32633).mono fun w hw => ?_
    simp only [of_complex_lem_308] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have h_step_21392 := aux_eq_lem_6090 (N := N) π h_step_18135 m x
    refine ⟨by beta_reduce; rw [h_step_21392]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra h_step_320
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt h_step_320]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m x)) := h_step_21392 ▸ hd.hasFDerivAt
    have hh := (hg.comp ((auxDef_13420 π h_step_18135).arg m x) (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have aux_sym_6589 := congrArg (fun L => L ((0, 0, A.symm (aux_sym_7117 N j)) : (auxDef_13420 π h_step_18135).W N)) hh
    exact aux_sym_6589.symm.trans h0

theorem aux_lem_9855 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : AuxNs274 N ℓ} (h : Base T S) (hs : AuxNs3941 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, aux_lem_25635 h hs⟩

theorem of_linear_map_complex_lem_14 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : AuxNs274 N ℓ} {π : aux_sym_5591 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : aux_decl_562 T S s π A P) (hs : AuxNs3941 S' S) : aux_decl_562 T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => aux_lem_25635 (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, aux_lem_25635 (h3 j).2.2.2 hs⟩⟩

theorem continuous_lem_115 {N ℓ : ℕ} (π : aux_sym_5591 ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have h_step_13830 : Continuous fun E : Fin ℓ → ℂ => π.aux_sym_344 m E := by
    refine continuous_pi fun j => ?_
    simp only [aux_sym_5591.aux_sym_344, aux_sym_2758]
    fun_prop
  exact continuous_const.prodMk ((h_step_13830.comp continuous_snd).prodMk continuous_fst)

theorem aux_sym_4092 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : AuxNs274 N ℓ) (π : aux_sym_5591 ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : aux_sym_7570 T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    aux_sym_7508 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, h_step_13568⟩ := hB
  have h1 : ∀ᶠ m in aux_sym_10496, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.aux_sym_4491 ε hε
  have h2 : ∀ᶠ m in aux_sym_10496, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in aux_sym_10496, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, h_step_13568, hA 1] with m hm1 aux_sym_3668 aux_sym_1236 h_step_12318 h_step_21979 x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [aux_sym_5591.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((h_step_21979 x hx).trans_lt aux_sym_1236) ((h_step_12318 x hx).trans_lt aux_sym_3668))
  exact Filter.mem_of_superset ((continuous_lem_115 π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem aux_sym_110 {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (aux_sym_8526 : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (aux_sym_8786 : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have h_step_43943 : ∀ y, G d y = 1 := fun y => by simp [G]
  have h_step_32086 : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using aux_sym_8786 ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, h_step_43943, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have h_step_52218 : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [h_step_43943] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, h_step_52218⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact h_step_52218 (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have h_step_25427 : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((aux_sym_8526.and hz).mono fun y h12 aux_sym_8036 => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ aux_sym_8036)
  have h_step_3871 : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (h_step_32086 (e + k)).mul (hFc.pow k)
  have h_step_39941 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have h_step_23409 : G e x = 0 := by
    by_contra aux_sym_8036
    have aux_sym_398 : ∀ᶠ y in 𝓝 x, H y ≠ 0 := h_step_3871.eventually_ne (by rw [h_step_39941]; exact aux_sym_8036)
    obtain ⟨y, hy1, hy2⟩ := (h_step_25427.and_eventually (aux_sym_398.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have h_step_10810 : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, h_step_43943] at h_step_23409
      exact one_ne_zero h_step_23409
  have hG : G e = g ⟨e, h_step_10810⟩ := by
    funext y
    simp [G, h_step_10810]
  refine ⟨⟨e, h_step_10810⟩, ?_, ?_⟩
  · rw [← hG]; exact h_step_23409
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem exists_of_tendsto_filter_lem {α : Type} (T : ℕ → ℝ) (hT : Tendsto T aux_sym_10496 atTop) (S : finsetDef_114 α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : aux_sym_6058 T S) (hQ : aux_sym_7508 S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : finsetDef_114 α, AuxNs3941 S' S ∧ aux_sym_6058 T S' ∧ aux_sym_7508 S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, h_step_42332⟩ := hS
  let aux_sym_9075 : Fin d → finsetDef_114 α := fun i m => (S m).filter (fun x => Q m x i)
  have aux_sym_9572 : ∀ᶠ m in aux_sym_10496, 1 ≤ T m := hT.eventually_ge_atTop 1
  have h_step_23456 : ∀ᶠ m in aux_sym_10496, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in aux_sym_10496, ∃ i, (S m).card ≤ d * (aux_sym_9075 i m).card := by
    filter_upwards [hQ, h_step_42332, aux_sym_9572] with m hm h_step_11881 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le h_step_11881
    have aux_sym_8036 : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := aux_sym_8036
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => aux_sym_9075 i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (aux_sym_9075 i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h_step_22545 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (aux_sym_9075 i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ h_step_22545
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in aux_sym_10496, (S m).card ≤ d * (aux_sym_9075 i m).card := by
    by_contra hcon
    have h_step_30065 : ∀ i, ¬ ∀ᶠ m in aux_sym_10496, (S m).card ≤ d * (aux_sym_9075 i m).card := fun i h => hcon ⟨i, h⟩
    have aux_sym_3246 : ∀ᶠ m in aux_sym_10496, ∀ i, ¬ ((S m).card ≤ d * (aux_sym_9075 i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (h_step_30065 i)
    obtain ⟨m, hm1, aux_sym_3668⟩ := (hcov.and aux_sym_3246).exists
    obtain ⟨i, hi⟩ := hm1
    exact aux_sym_3668 i hi
  refine ⟨i, aux_sym_9075 i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, h_step_42332, aux_sym_9572, h_step_23456] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h_step_48525 : ((S m).card : ℝ) ≤ d * (aux_sym_9075 i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (aux_sym_9075 i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (aux_sym_9075 i m).card := h_step_48525
      _ ≤ T m ^ (η / 2) * (aux_sym_9075 i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem aux_lem_18261 : aux_sym_2662.F.auxDef_825 := by
  intro h_step_33854 h_step_27882 h_step_1220 h_step_7516 h_step_51266 h_step_27365 N ℓ s T hT S π A P f aux_sym_9862 h_step_39148 h_step_18195 hf h_step_23016
  obtain ⟨h_step_18135, h_step_15689, h_step_275, h_step_15663, γ, hγ, h_step_10557⟩ := hf
  have h_step_16419 := of_linear_map_complex_lem_6 T S π h_step_18135 A P h_step_18195 h_step_275
  have h_step_30459 : aux_sym_7570 T (auxDef_13420 π h_step_18135) S := h_step_16419.2.1
  have h_step_43071 : AnalyticAt ℂ (fun w : (auxDef_13420 π h_step_18135).W N => h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N w)) 0 := by
    have h0 : AnalyticAt ℂ h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N 0) := by rw [map_zero]; exact h_step_15663
    exact h0.comp ((aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N).analyticAt 0)
  obtain ⟨d, c, hc, aux_sym_8526⟩ := h_step_1220 _ _ _ _ A _
    ⟨h_step_16419.1, fun j => ⟨(h_step_16419.2.2 j).1, (h_step_16419.2.2 j).2.1, (h_step_16419.2.2 j).2.2.1⟩⟩ _ h_step_43071
  have aux_sym_2202 : aux_sym_7508 S (fun m x => ∃ i : Fin d, c i ((auxDef_13420 π h_step_18135).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((auxDef_13420 π h_step_18135).arg m y) ≠ 0) := by
    have e1 := aux_sym_4092 T hT S (auxDef_13420 π h_step_18135) _ h_step_39148 h_step_30459 aux_sym_8526
    have e2 := aux_sym_4092 T hT S (auxDef_13420 π h_step_18135)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (auxDef_13420 π h_step_18135).W N => h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N w)) w) h_step_39148 h_step_30459
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        h_step_43071.eventually_analyticAt)
    filter_upwards [e1, e2, h_step_10557, h_step_23016] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨h_step_42004, h_step_4817⟩ := (h2 x hx).self_of_nhds
    have hca := (continuous_lem_115 (N := N) (auxDef_13420 π h_step_18135) m).continuousAt (x := x)
    refine aux_sym_110 x (aux_sym_4529 π P m) d (fun i y => c i ((auxDef_13420 π h_step_18135).arg m y))
      (fun y => h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy h_step_38787
      have h_step_20837 : ∀ j, P j (π.arg m y) = 0 := h_step_38787
      exact hy fun j => by
        show P j (aux_sym_6641 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m y)) = 0
        rw [aux_eq_lem_6090]
        exact h_step_20837 j
    · have h_step_30158 : ∀ᶠ y in 𝓝[aux_sym_4529 π P m] x,
          f m y = γ m * h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, aux_eq_lem_14052]
      exact hfr.mp (h_step_30158.mono fun y hy aux_sym_8036 h0 => aux_sym_8036 (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show h_step_15689 (aux_sym_4129 π.r h_step_18135.r π.p h_step_18135.p N ((auxDef_13420 π h_step_18135).arg m x)) = 0
      rw [aux_eq_lem_14052]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact h_step_4817.continuousAt.comp hca
    · exact fun i => (h_step_42004 i).continuousAt.comp hca
  obtain ⟨i, S', hsub, h_step_29876, h_step_24504⟩ := exists_of_tendsto_filter_lem T hT S d _ aux_sym_9862 aux_sym_2202
  obtain ⟨S'', h_step_15024, h_step_25596, hres⟩ := h_step_7516 h_step_51266 N ℓ s T hT S' (auxDef_13420 π h_step_18135) A _ (c i) h_step_29876
    (aux_lem_9855 h_step_39148 hsub) (of_linear_map_complex_lem_14 h_step_16419 hsub) (hc i).1 (hc i).2 h_step_24504
  exact ⟨S'', fun m => (h_step_15024 m).trans (hsub m), h_step_25596, hres⟩

end

end aux_sym_2662.F.LinearMapComplexNs5
