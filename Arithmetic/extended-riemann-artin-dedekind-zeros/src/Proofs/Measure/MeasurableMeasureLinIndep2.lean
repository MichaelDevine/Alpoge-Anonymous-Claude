module

public import Proofs.Measure.MeasureIntegrableIntegralMem5

public import Proofs.Measure.MeasureZmodPrimeDefs23

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs5099

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

private theorem aux_lem_25878 : aux_sym_5666 p 0 :=
  ⟨measurable_const, ⟨0, by rintro _ ⟨μ, -, rfl⟩; exact le_rfl⟩⟩

private theorem aux_sym_3022 {γ : ℝ → NNReal} (c : NNReal) (hγ : aux_sym_5666 p γ) :
    aux_sym_5666 p (c • γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  exact ⟨hγ.1.const_smul c, ⟨c * C, by
    rintro _ ⟨μ, hμ, rfl⟩
    exact mul_le_mul' le_rfl (hC ⟨μ, hμ, rfl⟩)⟩⟩

private theorem of_nnreal_lem_141 {γ γ' : ℝ → NNReal} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') :
    aux_sym_5666 p (γ + γ') := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact ⟨hγ.1.add hγ'.1, ⟨C + C', by
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)⟩⟩

private theorem ne_of_zmod_lem_4 (t : OnePoint (ZMod p)) : zmod_aux t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem ne_zero_of_zmod_lem_21 (s : OnePoint (ZMod p)) : zmodDef_275 s ≠ 0 := by
  simpa using (lin_indep_zmod_lem_14 (ne_of_zmod_lem_4 s).symm).ne_zero 0

private theorem aux_sym_4866 (B : AuxNs857 p M) {γ γ' : ℝ → NNReal} (hγ : aux_sym_5666 p γ)
    (hγ' : aux_sym_5666 p γ') (t : OnePoint (ZMod p)) :
    aux_sym_378 B (γ + γ') t = aux_sym_4249.aux_sym_10020.box (aux_sym_378 B γ t) (aux_sym_378 B γ' t) :=
  AuxNs857.aux_sym_8892 B hγ hγ' (ne_zero_of_zmod_lem_21 t)

private theorem aux_sym_3983 (B : AuxNs857 p M) {γ : ℝ → NNReal} (hγ : aux_sym_5666 p γ) (c : NNReal)
    (t : OnePoint (ZMod p)) : aux_sym_378 B (c • γ) t = c • aux_sym_378 B γ t :=
  AuxNs857.aux_sym_3689 B hγ c (ne_zero_of_zmod_lem_21 t)

private theorem dist_sum_le_of_zmod_lem_7 (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : dist (aux_sym_312 p N z s) (aux_sym_312 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  have h := dist_sum_le_lem_6 p (Finset.map (aux_sym_138 p) N) (fun v => z (Function.invFun (aux_sym_138 p) v))
    (fun v => z' (Function.invFun (aux_sym_138 p) v)) (aux_sym_138 p s)
  simp only [Finset.sum_map, Function.leftInverse_invFun (aux_sym_138 p).injective _] at h
  exact h

private theorem of_zmod_finset_lem_10 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : aux_sym_4249.aux_sym_6440.aux_sym_9799 n n')
    (hz : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.aux_sym_5591 n n' (z v)) : aux_sym_4249.aux_sym_10020.aux_sym_5591 n n' (aux_sym_312 p N z s) := by
  refine (hn.aux_iff_lem_232).mp (aux_lem_9654 p _ _ _ hn fun v aux_sym_6589 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp aux_sym_6589
  rw [Function.leftInverse_invFun (aux_sym_138 p).injective u]
  exact (hn.aux_iff_lem_232).mpr (hz u hu)

private theorem nnreal_card_of_zmod_lem_3 (N : Finset (OnePoint (ZMod p))) {z : OnePoint (ZMod p) → M.F}
    (s : OnePoint (ZMod p)) {n n' : M.F} (hn : aux_sym_4249.aux_sym_6440.aux_sym_9799 n n')
    (hz : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.aux_sym_5591 n n' (z v)) (c : NNReal) :
    aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (z v) (c • n)) s =
      aux_sym_4249.aux_sym_10020.box (aux_sym_312 p N z s) (((N.card : NNReal) * c) • n) := by
  have h := sum_eq_of_nnreal_lem_13 p (Finset.map (aux_sym_138 p) N) (fun v => z (Function.invFun (aux_sym_138 p) v))
    (aux_sym_138 p s) hn (fun v aux_sym_6589 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp aux_sym_6589
      rw [Function.leftInverse_invFun (aux_sym_138 p).injective u]
      exact (hn.aux_iff_lem_232).mpr (hz u hu)) (fun _ => c)
  simpa [aux_sym_312, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using h

private theorem of_nnreal_lem_254 {B : AuxNs857 p M} {γ : ℝ → NNReal}
    (hγ : aux_sym_5666 p γ) {y : M.F} (hy : AuxNs5099.AuxNs11 B γ y) :
    auxDef_1809 (fun v => AuxNs5099.aux_sym_9018 B γ (Function.invFun (aux_sym_138 p) v)) y := by
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p u) = u :=
    Function.leftInverse_invFun (aux_sym_138 p).injective
  have h0 : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) ((0 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((0 : ZMod p) : OnePoint (ZMod p))]; congr 1
    exact congrArg Option.some (map_zero (algebraMap (ZMod p) (aux_sym_7932 p))).symm
  have h1 : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) ((1 : aux_sym_7932 p) : OnePoint (aux_sym_7932 p)) =
      ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hinv ((1 : ZMod p) : OnePoint (ZMod p))]; congr 1
  have hi : Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (OnePoint.infty : OnePoint (aux_sym_7932 p)) =
      OnePoint.infty := by
    rw [← hinv OnePoint.infty]; congr 1
  have aux_sym_3145 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    simp
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h0, h1, hi]
  · exact AuxNs11.aux_lem_26387 hγ hy aux_sym_3145
  · exact AuxNs11.aux_lem_26387 hγ hy (OnePoint.coe_ne_infty _)
  · exact AuxNs11.aux_lem_26387 hγ hy (OnePoint.coe_ne_infty _)

private theorem nnreal_card_of_zmod_lem_4 {B : AuxNs857 p M} {γ : ℝ → NNReal} (hγ : aux_sym_5666 p γ)
    {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : NNReal) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, AuxNs5099.AuxNs11 B γ (y v))
    (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_378 B γ v) (y v)) s =
      aux_sym_4249.aux_sym_10020.box
        (aux_sym_4249.aux_sym_10020.box ((((N.card : NNReal) * ω - aux_sym_10664 N ω) / 2) • AuxNs5099.V B γ)
          (aux_sym_10664 N ω • AuxNs5099.aux_sym_378 B γ (aux_decl_26 N ω s)))
        (aux_sym_312 p N y s) := by
  have h_step_39365 : aux_sym_4249.aux_sym_6440.aux_sym_9799 (AuxNs5099.V B γ) (AuxNs5099.V' B γ) :=
    aux_lem_27520 B hγ
  have h_step_3829 : ∀ v, aux_sym_4249.aux_sym_10020.aux_sym_5591 (AuxNs5099.V B γ) (AuxNs5099.V' B γ)
      (AuxNs5099.aux_sym_9018 B γ v) := fun v => (aux_lem_25996 B hγ hγ v).1
  have aux_sym_5649 : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.aux_sym_5591 (AuxNs5099.V B γ) (AuxNs5099.V' B γ) (y v) :=
    fun v aux_sym_6589 => AuxNs11.aux_lem_25996 hγ (hy v aux_sym_6589)
  have aux_sym_8385 : ∀ (c : NNReal) v, c • AuxNs5099.aux_sym_378 B γ v =
      aux_sym_4249.aux_sym_10020.box (c • AuxNs5099.aux_sym_9018 B γ v) ((c * (1 / 2)) • AuxNs5099.V B γ) := by
    intro c v
    rw [← (nnreal_eq_lem_35 B hγ v).1, aux_sym_4249.aux_sym_10020.aux_sym_7451, smul_smul]
  have hz : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.aux_sym_5591 (AuxNs5099.V B γ) (AuxNs5099.V' B γ)
      (aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_9018 B γ v) (y v)) :=
    fun v aux_sym_6589 => aux_sym_4249.aux_sym_10020.aux_sym_5591.box h_step_39365 ((h_step_3829 v).smul ω) (aux_sym_5649 v aux_sym_6589)
  have aux_sym_9320 : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_378 B γ v) (y v) =
      aux_sym_4249.aux_sym_10020.box (aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_9018 B γ v) (y v))
        ((ω * (1 / 2)) • AuxNs5099.V B γ) := fun v aux_sym_6589 => by
    rw [aux_sym_8385]
    exact eq_of_nnreal_lem_48 h_step_39365 ((h_step_3829 v).smul ω) (aux_sym_5649 v aux_sym_6589) _
  rw [aux_eq_lem_16612 N s aux_sym_9320, nnreal_card_of_zmod_lem_3 N s h_step_39365 hz]
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 p u) = u :=
    Function.leftInverse_invFun (aux_sym_138 p).injective
  have h_step_35581 := of_zmod_nnreal_lem_34 p (aux_sym_1852 B)
    (aux_sym_10049 hγ hI) N
    (fun v => y (Function.invFun (aux_sym_138 p) v))
    (fun v aux_sym_6589 => by simpa only [hinv] using of_nnreal_lem_254 hγ (hy v aux_sym_6589))
    (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
  simp only [hinv] at h_step_35581
  change aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_9018 B γ v) (y v)) s =
    aux_sym_4249.aux_sym_10020.box (aux_sym_10664 N ω • AuxNs5099.aux_sym_9018 B γ (aux_decl_26 N ω s)) (aux_sym_312 p N y s) at h_step_35581
  have hA := (h_step_3829 (aux_decl_26 N ω s)).smul (aux_sym_10664 N ω)
  have hY := of_zmod_finset_lem_10 N s h_step_39365 aux_sym_5649
  rw [h_step_35581, aux_sym_8385, aux_sym_4249.aux_sym_10020.aux_sym_7494 (_ • AuxNs5099.V B γ),
    (aux_sym_4249.aux_sym_10020.aux_sym_5591.eq_of_nnreal_lem_505 h_step_39365 hA _ _).1,
    ← eq_of_nnreal_lem_48 h_step_39365 hA hY]
  have hle : aux_sym_10664 N ω ≤ (N.card : NNReal) * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using sum_le_lem_209 N fun _ => ω
  congr 3
  rw [← NNReal.coe_inj]
  push_cast [NNReal.coe_sub hle]
  ring

private theorem aux_sym_10124 (B : AuxNs857 p M) : AuxNs5099.V B 0 = 0 := by
  have h := eq_of_nnreal_lem_465 B (aux_lem_25878 (p := p)) 0
  rwa [zero_smul, aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2] at h

private theorem mem_of_zmod_nnreal_lem_6 (B : AuxNs857 p M) {γ : ℝ → NNReal} (hγ : aux_sym_5666 p γ)
    (v : OnePoint (ZMod p)) :
    AuxNs5099.aux_sym_378 B γ v ∈ aux_sym_4249.aux_sym_10020.AuxNs4442 (zmodDef_124 B fun _ => v) := by
  classical
  have h_step_34073 : AuxNs1035 (fun _ : ℝ => v) 0 (fun t => if t = v then γ else 0) := by
    refine ⟨aux_lem_25878, fun t => ?_, fun t μ hμ => ?_⟩
    · split_ifs
      exacts [hγ, aux_lem_25878]
    · split_ifs at hμ with h
      · exact h.symm
      · exact absurd rfl hμ
  have h := AuxNs1035.aux_sym_208 B h_step_34073
  rw [AuxNs1035.aux_eq_lem_15880 B h_step_34073 (s := v)
    fun u hu μ _ => by simp [hu]] at h
  simpa [aux_sym_10124, aux_sym_4249.aux_sym_10020.aux_sym_3680] using h

private theorem indicator_of_measurable_lem_3 {q : ℕ} {κ : ℝ → ℕ} (hκ : Measurable κ) (n : ℕ) :
    aux_sym_5666 q ((κ ⁻¹' {n}).indicator Real.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator (hκ (measurableSet_singleton n)), ⟨(q : NNReal), ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ ∈ κ ⁻¹' {n}
  · simpa [h, Real.toNNReal_le_iff_le_coe] using hμ.2.le
  · simp [h]

private noncomputable def auxDef_5807 (B : AuxNs857 p M) (g : AuxNs6406 p) : AuxNs857 p M :=
  { B with
    φ := B.φ.comp (B.a.hom g)
    aux_sym_6360 := fun ι _ S => (B.aux_sym_6360 ι _).trans (B.a.aux_sym_6360 g ι S) }

private theorem linear_map_zmod_eq_of_nnreal_lem (B : AuxNs857 p M) (g : AuxNs6406 p) (γ : ℝ → NNReal) {d : auxDef_270 p} (hd : d ≠ 0) :
    (auxDef_5807 B g).F γ d = B.F γ ((g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) d) := by
  unfold AuxNs857.F
  split_ifs with h
  · exact congrArg (aux_sym_4249.aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit)) ((B.B.aux_sym_8338 ⟨γ, h⟩).fld_196 g d hd)
  · rfl

private theorem linear_map_zmod_of_nnreal_lem (B : AuxNs857 p M) (g : AuxNs6406 p) (γ : ℝ → NNReal) {φ : AuxNs781 p}
    (hφ : AuxNs5229 p φ) :
    (auxDef_5807 B g).H γ φ =
      B.H γ (φ ∘ₗ ((g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p).symm : auxDef_270 p →ₗ[ZMod p] auxDef_270 p)) := by
  unfold AuxNs857.H
  split_ifs with h
  · exact congrArg (aux_sym_4249.aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit)) ((B.B.aux_sym_8338 ⟨γ, h⟩).fld_2958 g φ hφ)
  · rfl

private theorem linear_map_zmod_lem (g : AuxNs6406 p) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    AuxNs5229 p (φ ∘ₗ ((g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p).symm : auxDef_270 p →ₗ[ZMod p] auxDef_270 p)) := by
  refine ⟨fun h0 => hφ.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have h1 := LinearMap.congr_fun h0 ((g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p) v)
    simpa using h1
  · filter_upwards [hφ.2, (g⁻¹).2] with n hn hg
    have hg' : (g : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p).symm (e p n) = e p n := hg
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hg', hn]

private theorem eventually_filter_eq_zero_lem_5 (v : auxDef_270 p) : ∀ᶠ n in atTop, v n = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact v.support.finite_toSet.eventually_cofinite_notMem.mono fun n hn => by simpa using hn

private theorem aux_eq_lem_14163 (i j : ℕ) : e p i j = if i = j then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private def linearMapRingHomZmodDef (ψ : AuxNs781 p) (w : auxDef_270 p) (hw : ψ w = 0) : auxDef_270 p ≃ₗ[ZMod p] auxDef_270 p where
  toFun v := v + ψ v • w
  invFun v := v - ψ v • w
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  left_inv v := by simp only [map_add, map_smul, hw, smul_eq_mul, mul_zero, add_zero, add_sub_cancel_right]
  right_inv v := by simp only [map_sub, map_smul, hw, smul_eq_mul, mul_zero, sub_zero, sub_add_cancel]

private def eventuallyFilterDef (ψ : AuxNs781 p) (w : auxDef_270 p) (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0) : AuxNs6406 p :=
  ⟨linearMapRingHomZmodDef ψ w hw, by
    change ∀ᶠ n in atTop, e p n + ψ (e p n) • w = e p n
    filter_upwards [hψ] with n hn
    rw [hn, zero_smul, add_zero]⟩

private theorem eq_of_eventually_filter_lem_21 {ψ : AuxNs781 p} {w : auxDef_270 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    (v : auxDef_270 p) : (eventuallyFilterDef ψ w hw hψ).1 v = v + ψ v • w := rfl

private theorem eq_of_eventually_filter_lem_4 {ψ : AuxNs781 p} {w : auxDef_270 p} (hw : ψ w = 0) (hψ : ∀ᶠ n in atTop, ψ (e p n) = 0)
    {m : ℕ} (hm : w m = 0) : aux_decl_593 (eventuallyFilterDef ψ w hw hψ) (finsuppDef_53 p m) = finsuppDef_53 p m := by
  refine LinearMap.ext fun v => ?_
  change (v - ψ v • w) m = v m
  simp [hm]

private theorem aux_lem_25445 (i : ℕ) {d : auxDef_270 p} {φ : AuxNs781 p} (hφ : ∀ᶠ n in atTop, φ (e p n) = 0)
    (hd : φ d = 1) :
    ∃ g : AuxNs6406 p, g.1 (e p i) = d ∧ aux_decl_593 g (finsuppDef_53 p i) = φ ∧
      (∀ j < i, φ (e p j) = 0 → g.1 (e p j) = e p j) ∧
      (∀ᶠ m in atTop, g.1 (e p m) = e p m) ∧ ∀ᶠ m in atTop, aux_decl_593 g (finsuppDef_53 p m) = finsuppDef_53 p m := by
  obtain ⟨k, hik, hdk, h_step_8811⟩ :=
    ((eventually_gt_atTop i).and ((eventually_filter_eq_zero_lem_5 d).and hφ)).exists
  have hik' : i ≠ k := hik.ne
  have h1 : finsuppDef_53 p i (e p k) = 0 := by simp [aux_sym_928, hik']
  have h_step_49437 : ∀ᶠ n in atTop, finsuppDef_53 p i (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [aux_sym_928, hn.ne]
  let t₁ := eventuallyFilterDef (finsuppDef_53 p i) (e p k) h1 h_step_49437
  let ψ : AuxNs781 p := φ + (1 - φ (e p i)) • finsuppDef_53 p k
  have hψ : ∀ v, ψ v = φ v + (1 - φ (e p i)) * v k := fun v => rfl
  have h2 : ψ (d - (e p i + e p k)) = 0 := by
    rw [hψ]
    simp only [map_sub, map_add, hd, h_step_8811, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      hdk, aux_eq_lem_14163, hik', ↓reduceIte]
    ring
  have h_step_29222 : ∀ᶠ n in atTop, ψ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn aux_sym_11025
    simp [hψ, hn, aux_eq_lem_14163, aux_sym_11025.ne']
  let t₂ := eventuallyFilterDef ψ (d - (e p i + e p k)) h2 h_step_29222
  have h_step_23875 : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁).1 (e p j) = e p j := by
    intro j hji hjk h_step_33343
    change t₂.1 (t₁.1 (e p j)) = e p j
    rw [eq_of_eventually_filter_lem_21, eq_of_eventually_filter_lem_21]
    simp [aux_sym_928, Ne.symm hji, hψ, h_step_33343, aux_eq_lem_14163, hjk]
  have hg₁ : (t₂ * t₁).1 (e p i) = d := by
    change t₂.1 (t₁.1 (e p i)) = d
    have hs : finsuppDef_53 p i (e p i) = 1 := by simp [aux_sym_928]
    have hc : ψ (e p i + e p k) = 1 := by
      rw [hψ]
      simp only [map_add, h_step_8811, Finsupp.coe_add, Pi.add_apply, aux_eq_lem_14163, hik', ↓reduceIte]
      ring
    rw [eq_of_eventually_filter_lem_21, eq_of_eventually_filter_lem_21, hs, one_smul, hc, one_smul, add_sub_cancel]
  let χ : AuxNs781 p := finsuppDef_53 p i - φ ∘ₗ (t₂ * t₁).1.toLinearMap
  have h3 : χ (e p i) = 0 := by
    change finsuppDef_53 p i (e p i) - φ ((t₂ * t₁).1 (e p i)) = 0
    rw [hg₁, hd]
    simp [aux_sym_928]
  have h_step_34516 : ∀ᶠ n in atTop, χ (e p n) = 0 := by
    filter_upwards [hφ, eventually_gt_atTop k] with n hn aux_sym_11025
    change finsuppDef_53 p i (e p n) - φ ((t₂ * t₁).1 (e p n)) = 0
    rw [h_step_23875 n (hik.trans aux_sym_11025).ne' aux_sym_11025.ne' hn, hn]
    simp [aux_sym_928, (hik.trans aux_sym_11025).ne]
  let t₃ := eventuallyFilterDef χ (e p i) h3 h_step_34516
  have hfix : ∀ j, j ≠ i → j ≠ k → φ (e p j) = 0 → (t₂ * t₁ * t₃).1 (e p j) = e p j := by
    intro j hji hjk h_step_33343
    change (t₂ * t₁).1 (t₃.1 (e p j)) = e p j
    have : χ (e p j) = 0 := by
      change finsuppDef_53 p i (e p j) - φ ((t₂ * t₁).1 (e p j)) = 0
      rw [h_step_23875 j hji hjk h_step_33343, h_step_33343]
      simp [aux_sym_928, Ne.symm hji]
    rw [eq_of_eventually_filter_lem_21, this, zero_smul, add_zero, h_step_23875 j hji hjk h_step_33343]
  refine ⟨t₂ * t₁ * t₃, ?_, ?_, ?_, ?_, ?_⟩
  · change (t₂ * t₁).1 (t₃.1 (e p i)) = d
    rw [eq_of_eventually_filter_lem_21, h3, zero_smul, add_zero, hg₁]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (t₂ * t₁ * t₃).1.surjective v
    change finsuppDef_53 p i ((t₂ * t₁ * t₃).1.symm ((t₂ * t₁ * t₃).1 w)) = φ ((t₂ * t₁).1 (t₃.1 w))
    rw [LinearEquiv.symm_apply_apply, eq_of_eventually_filter_lem_21, map_add, map_smul, hg₁, map_add, map_smul, hd]
    change finsuppDef_53 p i w = φ ((t₂ * t₁).1 w) + (finsuppDef_53 p i w - φ ((t₂ * t₁).1 w)) • 1
    rw [smul_eq_mul, mul_one, add_sub_cancel]
  · intro j hj h_step_33343
    exact hfix j hj.ne (hj.trans hik).ne h_step_33343
  · filter_upwards [hφ, eventually_gt_atTop k] with m hm aux_sym_9143
    exact hfix m (hik.trans aux_sym_9143).ne' aux_sym_9143.ne' hm
  · filter_upwards [eventually_filter_eq_zero_lem_5 d, eventually_gt_atTop k] with m hdm aux_sym_9143
    have hmi : i ≠ m := (hik.trans aux_sym_9143).ne
    change aux_decl_593 t₂ (aux_decl_593 t₁ (aux_decl_593 t₃ (finsuppDef_53 p m))) = finsuppDef_53 p m
    rw [eq_of_eventually_filter_lem_4 _ _ (by simp [aux_eq_lem_14163, hmi]), eq_of_eventually_filter_lem_4 _ _ (by simp [aux_eq_lem_14163, aux_sym_9143.ne]),
      eq_of_eventually_filter_lem_4 _ _ (by simp [hdm, aux_eq_lem_14163, hmi, aux_sym_9143.ne])]

private theorem eq_of_lin_indep_zmod_lem_10 {d d' : auxDef_270 p} (aux_sym_8385 : LinearIndependent (ZMod p) ![d, d']) :
    ∃ g : AuxNs6406 p, g.1 (e p 0) = d ∧ g.1 (e p 1) = d' := by
  rw [LinearIndependent.pair_iff] at aux_sym_8385
  obtain ⟨l, hl⟩ : ∃ l, d l ≠ 0 := by
    by_contra h
    push Not at h
    have aux_sym_6653 : d = 0 := Finsupp.ext fun l => by simpa using h l
    exact one_ne_zero (aux_sym_8385 1 0 (by simp [aux_sym_6653])).1
  have hφ : ((d l)⁻¹ • finsuppDef_53 p l) d = 1 := inv_mul_cancel₀ hl
  have h_step_43550 : ∀ᶠ n in atTop, ((d l)⁻¹ • finsuppDef_53 p l) (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l] with n hn
    simp [aux_sym_928, hn.ne]
  obtain ⟨g₂, hg₂, -, -, -, -⟩ := aux_lem_25445 0 h_step_43550 hφ
  obtain ⟨u, rfl⟩ := g₂.1.surjective d'
  have aux_sym_8036 : u - u 0 • e p 0 ≠ 0 := by
    intro h
    have hu : u 0 • e p 0 = u := (sub_eq_zero.1 h).symm
    have := (aux_sym_8385 (u 0) (-1) (by rw [← hg₂, ← map_smul, hu, neg_one_smul, add_neg_cancel])).2
    exact one_ne_zero (neg_eq_zero.1 this)
  obtain ⟨l', hl'⟩ : ∃ l', (u - u 0 • e p 0) l' ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (Finsupp.ext fun l => by simpa using h l)
  have h_step_19156 : l' ≠ 0 := by
    rintro rfl
    simp [aux_eq_lem_14163] at hl'
  have hχ : (((u - u 0 • e p 0) l')⁻¹ • finsuppDef_53 p l') (u - u 0 • e p 0) = 1 := inv_mul_cancel₀ hl'
  have h_step_20731 : ∀ᶠ n in atTop, (((u - u 0 • e p 0) l')⁻¹ • finsuppDef_53 p l') (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop l'] with n hn
    simp [aux_sym_928, hn.ne]
  obtain ⟨h, hh₁, -, hfix, -, -⟩ := aux_lem_25445 1 h_step_20731 hχ
  have hh₀ : h.1 (e p 0) = e p 0 := hfix 0 one_pos (by simp [aux_sym_928, h_step_19156])
  have ht : finsuppDef_53 p 1 (u 0 • e p 0) = 0 := by simp [aux_sym_928]
  have h_step_8477 : ∀ᶠ n in atTop, finsuppDef_53 p 1 (e p n) = 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    simp [aux_sym_928, hn.ne]
  refine ⟨g₂ * h * eventuallyFilterDef (finsuppDef_53 p 1) (u 0 • e p 0) ht h_step_8477, ?_, ?_⟩
  · change g₂.1 (h.1 (e p 0 + finsuppDef_53 p 1 (e p 0) • (u 0 • e p 0))) = d
    simp [aux_sym_928, hh₀, hg₂]
  · change g₂.1 (h.1 (e p 1 + finsuppDef_53 p 1 (e p 1) • (u 0 • e p 0))) = g₂.1 u
    have hs : finsuppDef_53 p 1 (e p 1) = 1 := by simp [aux_sym_928]
    rw [hs, one_smul, map_add, hh₁, map_smul, hh₀, sub_add_cancel]


def aux_sym_4076 (γ : ℝ → ℝ≥0) : M.F := field B (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ

def aux_decl_308 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := aux_decl_26 N (γ μ / μ.toNNReal) s

theorem aux_lem_26136 (hγ : aux_sym_5666 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AuxNs1035 (aux_decl_308 N s γ') (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ := by
  refine ⟨AuxNs3685.aux_lem_16368 (card_lem_38 N) hγ,
    fun t => AuxNs3685.aux_lem_16368 (card_lem_41 N s t) hγ, fun t μ hμ => ?_⟩
  obtain ⟨h0, ht⟩ := aux_ne_zero_lem_296 N s t hμ
  simp only [aux_decl_308]
  rw [← h μ h0]
  exact ht

theorem aux_sym_1605 (hγ : aux_sym_5666 p γ) : AuxNs1035 (aux_decl_308 N s γ) (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ := by
  exact aux_lem_26136 N s hγ fun _ _ => rfl

theorem aux_lem_5677 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AuxNs1035 (aux_decl_308 N s (γ + γ')) (hom (aux_sym_363 N) γ) (fun t => hom (aux_sym_10411 N s t) γ) ∧
      AuxNs1035 (aux_decl_308 N s (γ + γ')) (hom (aux_sym_363 N) γ') fun t => hom (aux_sym_10411 N s t) γ' := by
  refine ⟨aux_lem_26136 N s hγ fun μ hμ => ?_, aux_lem_26136 N s hγ' fun μ hμ => ?_⟩
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_left hμ]
  · simp [(mul_eq_zero.mp (h0 μ)).resolve_right hμ]

theorem aux_eq_lem_7460 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aux_sym_4076 B N s (γ + γ') = aux_sym_4076 B N s γ ⊞₂ aux_sym_4076 B N s γ' := by
  obtain ⟨h1, h2⟩ := aux_lem_5677 N s hγ hγ' h0
  rw [aux_sym_4076, aux_sym_4076, aux_sym_4076, ← AuxNs1035.aux_eq_lem_14424 B h1 h2,
    AuxNs3685.aux_eq_lem_13212 (card_lem_38 N) h0]
  congr 1
  funext t
  exact AuxNs3685.aux_eq_lem_13212
    (card_lem_41 N s t) h0

theorem eq_of_nnreal_indicator_lem {I : Set ℝ} (hγ : aux_sym_5666 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    aux_sym_4076 B N s (ω • γ) = aux_sym_363 N ω • V B γ ⊞₂ aux_sym_10664 N ω • aux_sym_378 B γ (aux_decl_26 N ω s) := by
  have h_step_34073 := aux_lem_26136 N s (aux_sym_3022 ω hγ) (γ' := ω • γ) fun _ _ => rfl
  have hhom : ∀ f : NNReal → NNReal, f 0 = 0 → hom f (ω • γ) = f ω • γ := fun f hf => by
    subst hI
    exact indicator_eq_of_nnreal_lem f hf ω I
  have aux_sym_3898 : ∀ t, hom (aux_sym_10411 N s t) (ω • γ) = aux_sym_10411 N s t ω • γ := fun t =>
    hhom _ (card_lem_41 N s t).zero
  rw [aux_sym_4076, AuxNs1035.aux_eq_lem_15880 B h_step_34073 (s := aux_decl_26 N ω s)
    fun u hu μ _ => ?_]
  · rw [hhom _ (card_lem_38 N).zero, aux_sym_3898,
      eq_of_nnreal_lem_465 B hγ, aux_sym_3983 B hγ]
    simp [aux_sym_10411]
  · rw [aux_sym_3898]
    simp [aux_sym_10411, Ne.symm hu]

private theorem aux_lem_30418 (B : AuxNs857 p M) (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) :
    aux_sym_4076 B N s 0 = 0 := by
  have h := eq_of_nnreal_indicator_lem B N s aux_lem_25878 (Set.indicator_empty _).symm (0 : NNReal)
  rw [zero_smul, (card_lem_38 N).zero,
    aux_eq_zero_lem_1140 N, aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2,
    aux_sym_4249.aux_sym_10020.aux_sym_4274] at h
  exact h

theorem aux_lem_21164 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (aux_sym_4076 B N s γ) (aux_sym_4076 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have key : ∀ f : NNReal → NNReal, AuxNs3685 (N.card : NNReal) f → ∀ μ ∈ Set.Ico 1 (p : ℝ),
      |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε := fun f hf μ hμ => by
    have h1 := AuxNs3685.aux_le_lem_10461 (γ := γ) (γ' := γ') hf
      (by linarith [hμ.1] : (0 : ℝ) < μ)
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact AuxNs1035.zmod_dist_le_lem_6 B (aux_lem_26136 N s hγ fun _ _ => rfl)
    (aux_lem_26136 N s hγ' fun _ _ => rfl) (by positivity)
    (key _ (card_lem_38 N))
    fun t => key _ (card_lem_41 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.AuxNs3975 (y v))

def AuxNs67 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  aux_sym_312 p N (fun v => aux_sym_378 B γ v ⊞₂ y v) s = aux_sym_4076 B N s γ ⊞₂ aux_sym_312 p N y s

theorem aux_lem_4354 : AuxNs67 B N s y 0 := by
  have hl : ∀ v, B.F 0 (zmodDef_275 v) = 0 := fun v =>
    aux_eq_zero_lem_1164 B aux_lem_25878 (ne_zero_of_zmod_lem_21 v) fun _ _ => rfl
  simp only [AuxNs67, AuxNs5099.aux_sym_378, hl, aux_sym_4249.aux_sym_10020.aux_sym_3680, aux_lem_30418]

include hy

theorem AuxNs67.of_nnreal_indicator_lem {I : Set ℝ} (hγ : aux_sym_5666 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : AuxNs67 B N s y γ') : AuxNs67 B N s y (ω • γ + γ') := by
  have h_step_47454 := aux_sym_3022 ω hγ
  have h_step_51736 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (γ μ), h0 μ, mul_zero]
  have aux_sym_9320 : ∀ v ∈ N, aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B (ω • γ + γ') v) (y v) =
      aux_sym_4249.aux_sym_10020.box (ω • AuxNs5099.aux_sym_378 B γ v)
        (aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v)) := fun v aux_sym_6589 => by
    rw [aux_sym_4866 B h_step_47454 hγ' v, ← aux_sym_3983 B hγ ω v]
    exact aux_sym_4249.aux_sym_10020.AuxNs4442.aux_lem_58 (mem_of_zmod_nnreal_lem_6 B h_step_47454 v)
      (aux_sym_4249.aux_sym_10020.AuxNs4442.aux_sym_4773 (mem_of_zmod_nnreal_lem_6 B hγ' v))
      (aux_lem_29139 (hy v aux_sym_6589) _)
  have hpos : ∀ v ∈ N, AuxNs11 B γ (aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v)) := fun v aux_sym_6589 =>
    AuxNs11.box (aux_lem_15040 hγ' hγ h0 v)
      (aux_lem_18311 hγ (hy v aux_sym_6589))
  have hX : aux_sym_4249.aux_sym_10020.box ((((N.card : NNReal) * ω - aux_sym_10664 N ω) / 2) • V B γ)
      (aux_sym_10664 N ω • AuxNs5099.aux_sym_378 B γ (aux_decl_26 N ω s)) = aux_sym_4076 B N s (ω • γ) :=
    (eq_of_nnreal_indicator_lem B N s hγ hI ω).symm
  have hY : aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v)) s =
      aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ') (aux_sym_312 p N y s) := h
  obtain ⟨h1, h2⟩ := aux_lem_5677 N s h_step_47454 hγ' h_step_51736
  unfold AuxNs67
  rw [aux_eq_lem_16612 N s aux_sym_9320, nnreal_card_of_zmod_lem_4 hγ hI ω N hpos s, hX,
    hY, aux_eq_lem_7460 B N s h_step_47454 hγ' h_step_51736]
  exact (aux_sym_4249.aux_sym_10020.AuxNs4442.aux_lem_58 (AuxNs1035.aux_sym_208 B h1)
    (aux_sym_4249.aux_sym_10020.AuxNs4442.aux_sym_4773 (AuxNs1035.aux_sym_208 B h2))
    (aux_lem_29139
      ((AuxNs857.aux_lem_11811 B).fib N y s hy) _)).symm

theorem lt_of_measurable_nnreal_lem {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    aux_sym_5666 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      AuxNs67 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero =>
    have h : (fun μ => if κ μ < 0 then c (κ μ) * μ.toNNReal else 0) = (0 : ℝ → NNReal) := by
      funext μ
      simp
    rw [h]
    exact ⟨aux_lem_25878, aux_lem_4354 B N s⟩
  | succ n ih =>
    have h : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal +
          fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with hl | he | hg
      · simp [hl, Nat.lt_succ_of_lt hl, hl.ne]
      · simp [he]
      · simp [show ¬ κ μ < n + 1 by omega, show κ μ ≠ n by omega, show ¬ κ μ < n by omega]
    rw [h]
    have hb := indicator_of_measurable_lem_3 (q := p) hκ n
    refine ⟨of_nnreal_lem_141 (aux_sym_3022 _ hb) ih.1,
      AuxNs67.of_nnreal_indicator_lem B N s hy hb rfl (c n) ih.1 (fun μ => ?_) ih.2⟩
    by_cases hμ : κ μ = n <;> simp [hμ]

omit hy [Fact p.Prime] in
theorem measurable_le_of_nnreal_lem_4 (hγ : aux_sym_5666 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨fun μ => ⌊(γ μ : ℝ) / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1, ?_, fun μ hμ => ?_⟩
  · exact Nat.measurable_floor.comp
      (hγ.1.coe_nnreal_real.div (measurable_const.mul measurable_id))
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have aux_sym_5513 : (0 : ℝ) < δ := hδ
  have h_step_1154 : 0 < (δ : ℝ) * μ := mul_pos aux_sym_5513 hμ0
  have hx0 : 0 ≤ (γ μ : ℝ) / (δ * μ) := div_nonneg (NNReal.coe_nonneg _) h_step_1154.le
  have h_step_5382 : (γ μ : ℝ) ≤ C := NNReal.coe_le_coe.mpr (hC ⟨μ, hμ, rfl⟩)
  have aux_sym_9176 : (0 : ℝ) ≤ C := C.2
  refine ⟨Nat.lt_succ_of_le (Nat.floor_le_floor ?_), ?_⟩
  · rw [div_le_div_iff₀ h_step_1154 aux_sym_5513]
    have h1 : (γ μ : ℝ) * δ ≤ C * δ := mul_le_mul_of_nonneg_right h_step_5382 aux_sym_5513.le
    have h2 : (C : ℝ) * δ ≤ C * (δ * μ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right aux_sym_5513.le hμ.1) aux_sym_9176
    linarith
  · have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ))
    rw [le_div_iff₀ h_step_1154] at h1
    rw [div_lt_iff₀ h_step_1154] at h2
    rw [abs_of_nonneg (by linarith)]
    nlinarith [hμ.2]

theorem aux_lem_258 (hγ : aux_sym_5666 p γ) : AuxNs67 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set k : ℝ := (Fintype.card (OnePoint (ZMod p)) : ℝ)
  set K : ℝ := (p : ℝ) * (N.card * R) + (2 + k) * (N.card * p * R) with h_step_23840
  have hK : 0 ≤ K := by positivity
  have key : ∀ δ : NNReal, 0 < δ →
      dist (aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ v) (y v)) s)
        (aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ) (aux_sym_312 p N y s)) ≤ δ * K := by
    intro δ hδ
    obtain ⟨κ, n, hκ, hk⟩ := measurable_le_of_nnreal_lem_4 hγ hδ
    set γ' : ℝ → NNReal := fun μ => if κ μ < n then (κ μ : NNReal) * δ * μ.toNNReal else 0
      with h_step_14228
    have h_step_32982 : aux_sym_5666 p γ' ∧ AuxNs67 B N s y γ' :=
      lt_of_measurable_nnreal_lem B N s hy hκ (fun j => (j : NNReal) * δ) n
    obtain ⟨hγ', hf'⟩ := h_step_32982
    have hd : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      obtain ⟨hlt, hb⟩ := hk μ hμ
      simp only [h_step_14228, hlt, ↓reduceIte, NNReal.coe_mul, NNReal.coe_natCast,
        Real.coe_toNNReal _ (by linarith [hμ.1] : (0 : ℝ) ≤ μ)]
      exact hb
    have hε : (0 : ℝ) ≤ δ * p := by positivity
    have hL : dist (aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ v) (y v)) s)
        (aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v)) s) ≤
          N.card * (δ * p * R) := by
      refine (dist_sum_le_of_zmod_lem_7 N _ _ s).trans ?_
      calc ∑ v ∈ N, dist (aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ v) (y v))
            (aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v))
          ≤ ∑ _v ∈ N, δ * p * R := Finset.sum_le_sum fun v _ => by
            refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
            rw [dist_self, add_zero]
            exact dist_le_lem_59 B hγ hγ' (ne_zero_of_zmod_lem_21 v) hε hd
        _ = N.card * (δ * p * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h_step_17170 : dist (aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ') (aux_sym_312 p N y s))
        (aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ) (aux_sym_312 p N y s)) ≤ (2 + k) * (N.card * (δ * p) * R) := by
      refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      rw [dist_self, add_zero, dist_comm]
      exact aux_lem_21164 B N s hγ hγ' hε hd
    have hf'' : aux_sym_312 p N (fun v => aux_sym_4249.aux_sym_10020.box (AuxNs5099.aux_sym_378 B γ' v) (y v)) s =
        aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ') (aux_sym_312 p N y s) := hf'
    calc _ ≤ _ := dist_triangle _ (aux_sym_4249.aux_sym_10020.box (aux_sym_4076 B N s γ') (aux_sym_312 p N y s)) _
      _ ≤ N.card * (δ * p * R) + (2 + k) * (N.card * (δ * p) * R) :=
          add_le_add (by rw [← hf'']; exact hL) h_step_17170
      _ = δ * K := by rw [h_step_23840]; ring
  unfold AuxNs67
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  have hδ : 0 < (ε / (K + 1)).toNNReal := Real.toNNReal_pos.mpr (by positivity)
  refine (key _ hδ).trans ?_
  rw [Real.coe_toNNReal _ (by positivity), zero_add, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith

omit hy in
theorem aux_eq_lem_11902 (hγ : aux_sym_5666 p γ) : aux_sym_312 p N (aux_sym_378 B γ) s = aux_sym_4076 B N s γ := by
  have h := aux_lem_258 B N s (y := fun _ => 0)
    (fun _ _ => (AuxNs857.aux_lem_11811 B).cone.zero) hγ
  have h0 : aux_sym_312 p N (fun _ => (0 : M.F)) s = 0 := aux_eq_zero_lem_1539 p _ _
  unfold AuxNs67 at h
  simpa only [aux_sym_4249.aux_sym_10020.aux_sym_4274, h0] using h

omit hy in
theorem aux_lem_4759 {d d' : auxDef_270 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : AuxNs857 p M, B'.m = B.m ∧
    (∀ y, B.AuxNs3975 y → B'.AuxNs3975 y) ∧ ∀ γ, aux_sym_5666 p γ → ∀ v, B.F γ (zmodDef_303 p d d' v) = aux_sym_378 B' γ v := by
  obtain ⟨g, hg0, hg1⟩ := eq_of_lin_indep_zmod_lem_10 hd
  refine ⟨auxDef_5807 B g, rfl, fun y hy d₁ φ hφ h_step_20666 => ?_, fun γ _ v => ?_⟩
  · have hd₁ : d₁ ≠ 0 := fun h => h_step_20666 (by rw [h, map_zero])
    rw [linear_map_zmod_eq_of_nnreal_lem B g 1 hd₁, linear_map_zmod_of_nnreal_lem B g 1 hφ]
    exact hy _ _ (linear_map_zmod_lem g hφ) (by simpa using h_step_20666)
  · change B.F γ (zmodDef_303 p d d' v) = (auxDef_5807 B g).F γ (zmodDef_275 v)
    rw [linear_map_zmod_eq_of_nnreal_lem B g γ (ne_zero_of_zmod_lem_21 v)]
    congr 1
    rcases v with _ | t
    · simp [zmodDef_275, zmodDef_303, hg1]
    · simp [zmodDef_275, zmodDef_303, hg0, hg1]

end aux_sym_4249.aux_sym_1256.AuxNs5099
