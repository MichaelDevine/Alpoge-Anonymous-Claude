module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurableMeasureZmodLe9
public import Proofs.Measure.MeasurableMeasureIntegrable143
public import Proofs.Measure.MeasurableMeasureZmodEq14
public import Proofs.Measure.MeasurableMeasureIntegrable120

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1062
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829 aux_sym_10207.MeasurableMeasureNs70

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}

private theorem eq_of_nnreal_lem_177 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 X) (aux_sym_9833.Cone.auxDef_5939 1 Y) i = aux_sym_9833.Cone.auxDef_5939 1 ((r - (i : ℕ)) • X + Y) := by
  funext m
  simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
  split_ifs <;> simp

private theorem of_nnreal_lem_192 {X Y : ℝ → ℝ≥0} (hX : measurableNnrealDef X) (hY : measurableNnrealDef Y) :
    auxDef_3059 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 X) (aux_sym_9833.Cone.auxDef_5939 1 Y)) := by
  intro i
  rw [eq_of_nnreal_lem_177]
  obtain ⟨hXm, aux_sym_6369, hBX⟩ := hX
  obtain ⟨h_step_31370, aux_sym_2822, aux_sym_2192⟩ := hY
  refine aux_sym_9833.Cone.aux_lem_15404 ((hXm.const_smul _).add h_step_31370) ⟨(r - (i : ℕ)) • aux_sym_6369 + aux_sym_2822, fun μ => ?_⟩ le_rfl
  simp only [Pi.add_apply, Pi.smul_apply]
  exact add_le_add (by gcongr; exact hBX μ) (aux_sym_2192 μ)

private theorem le_of_nnreal_lem_10 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ aux_sym_9833.Cone.aux_sym_6029 p n a b :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem sum_of_nnreal_lem_11 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) {a : aux_decl_584 r}
    (f : Fin (r + 1) → ℝ → ℝ≥0) (ha : ∀ i, a i = aux_sym_9833.Cone.auxDef_5939 1 (f i)) (i : Fin (r + 1)) :
    ∑ k, aux_sym_10075 (auxDef_1910 a (μ k)) (U k) i =
      aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (f i (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)) := by
  funext m x
  simp only [Finset.sum_apply, aux_sym_10075, auxDef_1910, ha, aux_sym_9833.Cone.auxDef_5939]
  split_ifs <;> simp [Finset.sum_apply]

private theorem sum_of_nnreal_lem_2 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (μ : κ → ℝ) (X Y : ℝ → ℝ≥0) (k : ℕ) :
    ∑ j, ((k • X + Y) (μ j) / (μ j).toNNReal) • aux_sym_9676 (U j) =
      k • ∑ j, (X (μ j) / (μ j).toNNReal) • aux_sym_9676 (U j) + ∑ j, (Y (μ j) / (μ j).toNNReal) • aux_sym_9676 (U j) := by
  funext x
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_div, add_mul, mul_div_assoc, mul_assoc]

private theorem aux_sym_1058 (hW : aux_sym_9833.auxDef_5356) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hω : ∀ v, measurableNnrealDef (ω v)) (hc : ∀ v, measurableNnrealDef (c v)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (U : κ → Set ℝ) (a b : OnePoint (ZMod p) → κ → ℝ≥0),
      (∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p ∧ ∃ lam : ℝ≥0, AuxNs149 p (aux_sym_9676 (U k)) lam) ∧
      Pairwise (Function.onFun Disjoint U) ∧
      (∀ v, ∑ i, aux_sym_9833.Cone.aux_sym_6029 p 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)) i)
        (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k))) (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))) i) ≤ δ) ∧
      (∀ v, aux_sym_9833.Cone.aux_sym_6029 p 1 (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k))) ≤ δ) ∧
      (∀ v, aux_sym_9833.Cone.aux_sym_6029 p 1 (aux_sym_9833.Cone.auxDef_5939 1 (c v)) (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))) ≤ δ) := by
  let A : Fin 3 × OnePoint (ZMod p) → aux_decl_584 r := fun j =>
    if j.1 = 0 then aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω j.2)) (aux_sym_9833.Cone.auxDef_5939 1 (c j.2))
    else if j.1 = 1 then fun _ => aux_sym_9833.Cone.auxDef_5939 1 (ω j.2) else fun _ => aux_sym_9833.Cone.auxDef_5939 1 (c j.2)
  have h_step_37854 : ∀ v, A (0, v) = aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)) := fun v => by
    simp [A]
  have hA1 : ∀ v, A (1, v) = fun _ => aux_sym_9833.Cone.auxDef_5939 1 (ω v) := fun v => by simp [A]
  have hA2 : ∀ v, A (2, v) = fun _ => aux_sym_9833.Cone.auxDef_5939 1 (c v) := fun v => by simp [A]
  have hst : ∀ {X : ℝ → ℝ≥0}, measurableNnrealDef X → aux_sym_9833.AuxNs5949 1 (aux_sym_9833.Cone.auxDef_5939 1 X) := fun hX =>
    aux_sym_9833.Cone.aux_lem_15404 hX.1 hX.2 le_rfl
  have hA : ∀ j, auxDef_3059 1 (A j) := by
    rintro ⟨t, v⟩
    fin_cases t
    · simp only [Fin.zero_eta]; rw [h_step_37854]; exact of_nnreal_lem_192 (hω v) (hc v)
    · simp only [Fin.mk_one]; rw [hA1]; exact fun _ => hst (hω v)
    · rw [show ((⟨2, by omega⟩ : Fin 3), v) = ((2 : Fin 3), v) from rfl, hA2]; exact fun _ => hst (hc v)
  obtain ⟨κ, hκ, U, μ, hU, hdisj, -, -, happ⟩ := aux_lem_14989 (p := p) hW A hA hδ
  refine ⟨κ, hκ, U, fun v k => ω v (μ k) / (μ k).toNNReal, fun v k => c v (μ k) / (μ k).toNNReal,
    hU, hdisj, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · beta_reduce
    have h := happ (0, v)
    have e : ∀ i, ∑ k, aux_sym_10075 (auxDef_1910 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v))) (μ k)) (U k) i =
        aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)))
          (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k))) i := fun i => by
      rw [sum_of_nnreal_lem_11 U μ (fun i => (r - (i : ℕ)) • ω v + c v) (fun i => eq_of_nnreal_lem_177 _ _ i),
        eq_of_nnreal_lem_177, sum_of_nnreal_lem_2]
    rw [h_step_37854] at h
    simp only [e] at h
    exact h
  · beta_reduce
    have h := happ (1, v)
    have e : ∀ i, ∑ k, aux_sym_10075 (auxDef_1910 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (μ k)) (U k) i =
        aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)) := fun i =>
      sum_of_nnreal_lem_11 U μ (fun _ => ω v) (fun _ => rfl) i
    rw [hA1] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := le_of_nnreal_lem_10 (p := p) 1 (aux_sym_9833.Cone.auxDef_5939 1 (ω v))
      (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (ω v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith
  · beta_reduce
    have h := happ (2, v)
    have e : ∀ i, ∑ k, aux_sym_10075 (auxDef_1910 (fun _ : Fin (r + 1) => aux_sym_9833.Cone.auxDef_5939 1 (c v)) (μ k)) (U k) i =
        aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)) := fun i =>
      sum_of_nnreal_lem_11 U μ (fun _ => c v) (fun _ => rfl) i
    rw [hA2] at h
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 := le_of_nnreal_lem_10 (p := p) 1 (aux_sym_9833.Cone.auxDef_5939 1 (c v))
      (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, (c v (μ k) / (μ k).toNNReal) • aux_sym_9676 (U k)))
    have hr : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    push_cast at h
    nlinarith

omit [Fact p.Prime] in
private theorem sum_of_nnreal_lem_8 (hW : aux_sym_9833.auxDef_5356) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p) (a : κ → ℝ≥0) : measurableNnrealDef (∑ k, a k • aux_sym_9676 (U k)) := by
  refine ⟨?_, ∑ k, a k * (p : ℝ≥0), fun μ => ?_⟩
  · have h := Finset.measurable_sum (f := fun k => a k • aux_sym_9676 (U k)) Finset.univ fun k _ =>
      (measurable_real_toNNReal.indicator (hU k).1.measurableSet).const_smul (a k)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, aux_sym_9676]
  gcongr
  by_cases h : μ ∈ U k
  · have h' := (hU k).2 h
    rw [hW.1 p] at h'
    rw [Set.indicator_of_mem h, Real.toNNReal_le_iff_le_coe]
    exact_mod_cast h'.2.le
  · rw [Set.indicator_of_notMem h]
    exact bot_le

private theorem aux_le_lem_2798 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (j : ℕ) :
    0 ≤ bound p r N ω c j :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fact p.Prime] in
private theorem eq_of_nnreal_lem_135 (f g : ℝ → ℝ≥0) : aux_sym_9833.aux_sym_23 p (f - g) = aux_sym_9833.aux_sym_23 p f - aux_sym_9833.aux_sym_23 p g := by
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator, Pi.sub_apply]
  split_ifs <;> simp

omit [W.IsDense] in
private theorem eq_of_zmod_lem_154 {n : ℕ} {a b : aux_decl_584 r} (h : ∀ i m, aux_sym_9833.aux_sym_23 p (a i m) = aux_sym_9833.aux_sym_23 p (b i m))
    (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v : AuxNs269) : zmodDef_159 S n a Z v = zmodDef_159 S n b Z v := by
  have hc : ∀ (c d : ℕ → ℝ → ℝ≥0), (∀ m, aux_sym_9833.aux_sym_23 p (c m) = aux_sym_9833.aux_sym_23 p (d m)) → ∀ E : aux_sym_1797 → ZMod (p ^ n),
      aux_sym_9833.zmodPrimeNnrealDef_6 S n c E = aux_sym_9833.zmodPrimeNnrealDef_6 S n d E := by
    intro c d hcd E
    have e : ∀ m, aux_sym_9833.aux_sym_23 p (c m - c (m + 1)) = aux_sym_9833.aux_sym_23 p (d m - d (m + 1)) := fun m => by
      rw [eq_of_nnreal_lem_135, eq_of_nnreal_lem_135, hcd, hcd]
    simp only [aux_sym_9833.zmodPrimeNnrealDef_6, e]
  have hm : ∀ (c d : aux_decl_584 r), (∀ i m, aux_sym_9833.aux_sym_23 p (c i m) = aux_sym_9833.aux_sym_23 p (d i m)) →
      ∀ E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n), aux_sym_9833.Cone.aux_decl_413 S n c E = aux_sym_9833.Cone.aux_decl_413 S n d E := by
    intro c d hcd E
    simp only [aux_sym_9833.Cone.aux_decl_413]
    congr 1
    funext i
    exact hc _ _ (hcd i) _
  cases v with
  | none => exact hm _ _ (fun i m => h (Fin.rev i) m) _
  | some v => exact hm _ _ h _

omit [Fact p.Prime] in
private theorem of_nnreal_lem_200 (X Y : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) :
    aux_sym_9833.aux_sym_23 p (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 X) (aux_sym_9833.Cone.auxDef_5939 1 Y) i m) =
      aux_sym_9833.aux_sym_23 p (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p X)) (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p Y)) i m) := by
  funext μ
  simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939, aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs <;> simp_all

omit [Fact p.Prime] in
private theorem of_nnreal_lem_21 (hW : aux_sym_9833.auxDef_5356) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) :
    measurableNnrealDef (aux_sym_9833.aux_sym_23 p f) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.indicator (by rw [hW.1 p]; exact measurableSet_Ioo), B, fun μ => ?_⟩
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs with h
  · rw [hW.1 p] at h
    exact hB ⟨μ, ⟨h.1.le, h.2⟩, rfl⟩
  · exact bot_le

private theorem of_zmod_nnreal_lem_70 (hW : aux_sym_9833.auxDef_5356) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 =
      bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p (ω v)))
        (fun v => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p (c v))) 0 := by
  unfold bound
  refine setIntegral_congr_fun (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => ?_
  simp [aux_sym_9833.Cone.zmodNnrealFinsetDef_25, aux_sym_9833.Cone.auxDef_5939, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]

private theorem card_le_of_zmod_finset_lem_5 (N : Finset (OnePoint (ZMod p))) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (y : OnePoint (ZMod p) → W.M.F) (s : OnePoint (ZMod p)) {a a' : OnePoint (ZMod p) → aux_decl_584 r}
    (ha : ∀ v, auxDef_3059 1 (a v)) (ha' : ∀ v, auxDef_3059 1 (a' v)) {δ : ℝ}
    (h : ∀ v, ∑ i, aux_sym_9833.Cone.aux_sym_6029 p 1 (a v i) (a' v i) ≤ δ) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ≤
      aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a' v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) + N.card * √δ := by
  have aux_sym_5944 : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704
  have hd : dist (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s)
      (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a' v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ≤ N.card * √δ := by
    refine (aux_sym_2444.dist_sum_le_of_zmod_lem_7 N _ _ s).trans ?_
    calc ∑ v ∈ N, dist (zmodDef_159 S 1 (a v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) (zmodDef_159 S 1 (a' v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v)
        ≤ ∑ _v ∈ N, √δ := Finset.sum_le_sum fun v _ => by
          refine (dist_lem_19 _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          have e := AuxNs6437.dist_sum_eq_lem_9 S aux_sym_5944 (ha v) (ha' v) (ℓ v)
          rw [← Real.sqrt_sq dist_nonneg, e]
          exact Real.sqrt_le_sqrt (h v)
      _ = N.card * √δ := by simp
  have e1 : ∀ x : W.M.F, aux_sym_2804 x = dist x 0 := fun x => rfl
  rw [e1, e1]
  linarith [dist_triangle (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s)
    (aux_sym_312 p N (fun v => zmodDef_159 S 1 (a' v) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) 0]

private theorem aux_le_lem_5176 {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ δ : ℝ, 0 < δ → a ≤ b + C * δ) :
    a ≤ b := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := by positivity
  have h1 := h _ hδ
  have h2 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

private theorem aux_sym_216 (hW : aux_sym_9833.auxDef_5356) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, measurableNnrealDef (ω v)) (hc : ∀ v, measurableNnrealDef (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    {Δ : Type} {Z' : aux_sym_1797 → Δ} (hZ' : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).auxDef_7216 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)))
            (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  set F := aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)))
        (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) with hF
  set G := bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 with hG
  set Y := aux_sym_2804 (aux_sym_312 p N y s) ^ 2 with hY
  have hF0 : 0 ≤ F := dist_nonneg
  have h_step_41509 : 0 ≤ G := aux_le_lem_2798 N _ _ 0
  have h_step_33655 : 0 ≤ Y := sq_nonneg _
  set K : ℝ := 4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y + ((1 + ε) * (1 + ε⁻¹) * K + (1 + ε⁻¹) * (N.card : ℝ) ^ 2) * δ := by
    intro ε hε δ hδ
    obtain ⟨κ, _, U, a, b, hU, hdisj, hT, hA, hB⟩ := aux_sym_1058 (r := r) hW ω c hω hc hδ
    have hA' : ∀ v, measurableNnrealDef (∑ k, a v k • aux_sym_9676 (U k)) := fun v =>
      sum_of_nnreal_lem_8 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (a v)
    have hB' : ∀ v, measurableNnrealDef (∑ k, b v k • aux_sym_9676 (U k)) := fun v =>
      sum_of_nnreal_lem_8 hW U (fun k => ⟨(hU k).1, (hU k).2.1⟩) (b v)
    have h1 := card_le_of_zmod_finset_lem_5 S N ι ℓ y s
      (a := fun v => aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)))
      (a' := fun v => aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k)))
        (aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))))
      (fun v => of_nnreal_lem_192 (hω v) (hc v)) (fun v => of_nnreal_lem_192 (hA' v) (hB' v)) hT
    have h2 := sum_le_of_zmod_nnreal_lem_10 S hW U hU hdisj N a b ι ℓ hℓ hZ' hy s
    have h3 := card_le_of_zmod_nnreal_lem_5 (r := r) hW N hω hc hA' hB' hA hB hε
    have h4 := (pow_le_pow_left₀ hF0 h1 2).trans (aux_le_lem_2906 _ _ hε)
    have h5 : ((N.card : ℝ) * √δ) ^ 2 = (N.card : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ.le]
    rw [h5] at h4
    have aux_sym_3785 : 0 ≤ 1 + ε := by linarith
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h2 aux_sym_3785
    have h7 := mul_le_mul_of_nonneg_left h3 aux_sym_3785
    linarith
  have step : ∀ ε : ℝ, 0 < ε → F ^ 2 ≤ (1 + ε) ^ 2 * G + (1 + ε) * Y := fun ε hε => by
    have h_step_28972 : 0 ≤ 1 + ε⁻¹ := by have := inv_pos.2 hε; linarith
    exact aux_le_lem_5176 (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_step_28972) hK0)
      (mul_nonneg h_step_28972 (sq_nonneg _))) (key ε hε)
  have h_step_52789 : 0 ≤ 3 * G + Y := by linarith
  refine aux_le_lem_5176 h_step_52789 fun ε hε => ?_
  have hm0 : 0 < min ε 1 := lt_min hε one_pos
  have hm1 : min ε 1 ≤ 1 := min_le_right _ _
  have aux_sym_3668 : min ε 1 ≤ ε := min_le_left _ _
  have h := step _ hm0
  have h_step_21241 := mul_le_mul_of_nonneg_right aux_sym_3668 h_step_52789
  have h_step_256 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hm0.le h_step_41509)
  linarith

theorem le_of_zmod_nnreal_lem_6 (hW : aux_sym_9833.auxDef_5356) (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, aux_sym_5666 p (ω v)) (hc : ∀ v, aux_sym_5666 p (c v))
    (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v)
    {Δ : Type} {Z' : aux_sym_1797 → Δ} (hZ' : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).auxDef_7216 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, aux_sym_34 Z' (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)))
            (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (fun v => aux_sym_9833.Cone.auxDef_5939 1 (c v)) 0 +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  have hL : (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (ω v)) (aux_sym_9833.Cone.auxDef_5939 1 (c v)))
        (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) = (fun v => zmodDef_159 S 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p (ω v)))
        (aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9833.aux_sym_23 p (c v)))) (zmodDef_278 ι r) (ℓ v) ⊞₂ y v) := funext fun v => by
    rw [eq_of_zmod_lem_154 S (of_nnreal_lem_200 (ω v) (c v))]
  rw [hL, of_zmod_nnreal_lem_70 hW N ω c]
  exact aux_sym_216 S hW N _ _ (fun v => of_nnreal_lem_21 hW (hω v)) (fun v => of_nnreal_lem_21 hW (hc v)) ι ℓ hℓ hZ' hy s

end aux_sym_10207.AuxNs829.AuxNs1062
