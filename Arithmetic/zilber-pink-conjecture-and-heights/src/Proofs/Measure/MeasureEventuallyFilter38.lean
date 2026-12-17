module
public import Proofs.Measure.MeasureFilterContinuousDefs3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249
open aux_sym_10020

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem continuous_lem_191 : Continuous v.aux_sym_344 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.dist_nnreal_eq_zero_lem y y').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y')).continuous

theorem dist_le_lem_233 (y y' : aux_sym_6440 𝔏) {n} (hn : v.aux_sym_10069 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have key := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn v.aux_eq_zero_lem_1065
  simp only [v.aux_eq_zero_lem_492, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y') dist_nonneg)

theorem continuous_lem_93 {n} (hn : v.aux_sym_10069 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n AuxNs423.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.dist_le_lem_233 y y' hn).continuous
end aux_sym_9762

namespace AuxNs1028.AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {u : ℕ → ℕ} (P : S.d.AuxNs1547 R.U u S.lam)

abbrev auxDef_9087 : Type := {n ∈ P.v.B | P.v.aux_sym_10069 n = 0}

theorem aux_eq_zero_lem_1127 (g : aux_sym_7646) (n : auxDef_9087 P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.aux_sym_10069 n = 0} :=
  ⟨P.aux_sym_5080 g _ n.2.1, (P.fld_51 g _).trans n.2.2⟩

instance : MulAction aux_sym_7646 (auxDef_9087 P) where
  smul g n := ⟨P.mv g n.1, aux_eq_zero_lem_1127 P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul aux_sym_7646 (auxDef_9087 P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def auxDef_5901 (ι : S.X → aux_sym_6440 P.𝔏) : S.AuxNs3926 :=
  haveI := P.v.aux_lem_15692.aux_lem_152
  { B := auxDef_9087 P
    ν := fun x => ⟨P.v.aux_sym_344 (ι x), P.v.aux_sym_9694 _, (P.v.dist_nnreal_eq_zero_lem (ι x) (ι x)).2.1⟩
    aux_sym_5047 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → aux_sym_6440 P.𝔏} (h : AuxNs3146 ι) (aux_sym_2728 : ∀ x, (ι x).aux_sym_2728 = ι x)
  (val : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → ι x = P.cls y)

include h aux_sym_2728 val in
theorem aux_lem_15566 : (auxDef_5901 P ι).AuxNs263 := by
  have h_step_16895 : Continuous ι := (Isometry.of_dist_eq h.aux_sym_330).continuous
  have aux_sym_5339 {x : S.X} {c y} (g : aux_sym_7646) (hy : S.aux_sym_96 y x.1) (sl : S.A.AuxNs3690 S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toAuxStruct53.aux_sym_192 (g i) (y i) :=
    val (g • x) c _ (aux_sym_96.aux_sym_192 hy g).1 (MeasureTendstoNs.aux_lem_15351 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq_of_continuous_lem_3 (f := fun x => P.v.aux_sym_344 (ι (g • x))) (g := fun x => P.mv g (P.v.aux_sym_344 (ι x)))
      (P.v.continuous_lem_191.comp (h_step_16895.comp (aux_lem_10420 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_lem_191.comp h_step_16895)) (fun x c y hy sl => ?_) x
    simp only [aux_sym_5339 g hy sl, val x c y hy sl, P.aux_sym_3378 c y g sl]
  · show dist (P.v.aux_sym_344 (ι x)) (P.v.aux_sym_344 (ι y)) ≤ dist x y
    exact (P.v.dist_nnreal_eq_zero_lem _ _).1.trans_eq (by rw [aux_sym_2728, aux_sym_2728, h.aux_sym_330])
  · show dist (P.v.aux_sym_344 (ι x)) (P.v.aux_sym_344 (ι 0)) = aux_sym_2804 x
    rw [h.aux_sym_256, P.v.aux_lem_1131, P.v.dist_eq_lem_21, aux_sym_2728, h.aux_sym_2804]
  · have key := P.v.aux_sym_1938 (ι x) p.1 q.1 t ht
    rwa [← P.v.aux_lem_15692.aux_eq_lem_4594 p q ht] at key
  · show P.v.b (ι x) (P.v.aux_sym_344 (ι 0)) = 0
    rw [h.aux_sym_256, P.v.aux_lem_1131, P.v.aux_eq_zero_lem_492]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]
  · refine eq_of_continuous_lem_3 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_lem_93 ((P.fld_51 g _).trans p.2.2)).comp (h_step_16895.comp (aux_lem_10420 g).continuous))
      ((P.v.continuous_lem_93 p.2.2).comp h_step_16895) (fun x c y hy sl => ?_) x
    simp only [aux_sym_5339 g hy sl, val x c y hy sl, P.aux_sym_1591 c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.dist_nnreal_eq_zero_lem (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [aux_sym_2728, aux_sym_2728, h.aux_sym_330] at key
  · have key := (P.v.dist_eq_zero_lem_4 (ι x) (ι z)).1
    rwa [aux_sym_2728, aux_sym_2728, h.aux_sym_6129] at key
  · have key := (P.v.dist_eq_zero_lem_4 (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.aux_sym_344 (ι x)) ^ 2 ≤ dist p.1 (P.v.aux_sym_344 (ι 0)) ^ 2 + aux_sym_2804 x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [aux_sym_2728] at key
    rwa [h.aux_sym_256, P.v.aux_lem_1131, ← h.aux_sym_2804]

private theorem aux_sym_96.eventually_filter_eq_lem_37 {x : S.auxDef_11078} {y : ℕ → S.A.M.F} (hy : S.aux_sym_96 y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.aux_sym_96 w x ∧ (∀ i, aux_sym_10033.AuxNs2652 (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.AuxNs3690 S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, aux_sym_2220, aux_sym_8790⟩ := hy.eventually_filter_eq_lem (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, aux_sym_2220, aux_sym_8790.and eq⟩

include h val in
theorem aux_lem_15133 : TendstoEventuallyNhdsStruct u (auxDef_5901 P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, aux_sym_2220, aux_sym_8790⟩ := hy.eventually_filter_eq_lem_37 (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', h_step_14492, h_step_875⟩ := hy'.eventually_filter_eq_lem_37 (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have aux_sym_4369 : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.nnreal_fld_4 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(aux_sym_2220 J).1, (h_step_14492 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (aux_sym_4369.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw aux_sym_2220, ← val z _ w' hw' h_step_14492, ← h.smul] at lim
    refine lim.congr' ((aux_sym_8790.and (h_step_875.and aux_sym_4369)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, aux_sym_2220, aux_sym_8790⟩ := hy.eventually_filter_eq_lem (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, h_step_14492, h_step_875⟩ := hy'.eventually_filter_eq_lem (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.fld_2037 c w w' e aux_sym_2220 h_step_14492
      ((ev.and (aux_sym_8790.and h_step_875)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw aux_sym_2220, ← val z c w' hw' h_step_14492, ← h.box] at key
end AuxNs1028.AuxStruct10

end aux_sym_4249
