module

public import Proofs.Measure.MeasureFilterContinuousDefs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249
open aux_sym_10020

namespace aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem continuous_lem_191 : Continuous v.aux_sym_344 :=
  (LipschitzWith.mk_one fun y y' => (v.dist_nnreal_eq_zero_lem y y').1.trans (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y')).continuous

theorem dist_le_lem_233 (y y' : aux_sym_6440 𝔏) {n} (hn : v.aux_sym_10069 n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n AuxNs423.o := by
  have h := (v.dist_nnreal_eq_zero_lem y y').2.2.2.2 n AuxNs423.o hn v.aux_eq_zero_lem_1065
  rw [v.aux_eq_zero_lem_492, v.aux_eq_zero_lem_492, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 v.aux_sym_1852 y y') dist_nonneg)

theorem continuous_lem_93 {n} (hn : v.aux_sym_10069 n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n AuxNs423.o) fun y y' =>
    (v.dist_le_lem_233 y y' hn).trans_eq (mul_comm _ _)).continuous
end aux_sym_9762

namespace AuxNs1028.AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {u : ℕ → ℕ} (P : S.d.AuxNs1547 R.U u S.lam)

abbrev auxDef_9087 : Type := {n ∈ P.v.B | P.v.aux_sym_10069 n = 0}

theorem aux_eq_zero_lem_1127 (g : aux_sym_7646) (n : auxDef_9087 P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.aux_sym_10069 n = 0} :=
  ⟨P.aux_sym_5080 g _ n.2.1, (P.fld_51 g _).trans n.2.2⟩

instance : MulAction aux_sym_7646 (auxDef_9087 P) where
  smul g n := ⟨P.mv g n.1, aux_eq_zero_lem_1127 P g n⟩
  one_smul n := Subtype.ext (by change P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by change P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul aux_sym_7646 (auxDef_9087 P) := ⟨fun g n n' => (P.mv g).isometry n.1 n'.1⟩

def auxDef_5901 (ι : S.X → aux_sym_6440 P.𝔏) : S.AuxNs3926 :=
  haveI := P.v.aux_lem_15692.aux_lem_152
  { B := auxDef_9087 P
    ν := fun x => ⟨P.v.aux_sym_344 (ι x), P.v.aux_sym_9694 _, (P.v.dist_nnreal_eq_zero_lem (ι x) (ι x)).2.1⟩
    aux_sym_5047 := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → aux_sym_6440 P.𝔏} (h : AuxNs3146 ι) (aux_sym_2728 : ∀ x, (ι x).aux_sym_2728 = ι x)
  (val : ∀ (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y → ι x = P.cls y)

include h aux_sym_2728 val in
theorem aux_lem_15566 : (auxDef_5901 P ι).AuxNs263 := by
  have cont : Continuous ι := (Isometry.of_dist_eq h.aux_sym_330).continuous
  have base : ((auxDef_5901 P ι).ν 0).1 = AuxNs423.o := by
    change P.v.aux_sym_344 (ι 0) = AuxNs423.o
    rw [h.aux_sym_256, P.v.aux_lem_1131]
  have h_step_10902 : ∀ (g : aux_sym_7646) (x : S.X) c y, S.aux_sym_96 y x.1 → S.A.AuxNs3690 S.lam c y →
      ι (g • x) = P.cls fun i => S.A.toAuxStruct53.aux_sym_192 (g i) (y i) := fun g x c y hy sl =>
    val (g • x) c _ (hy.aux_sym_192 g).1 (MeasureTendstoNs.aux_lem_15351 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine eq_of_continuous_lem_3 (f := fun x => P.v.aux_sym_344 (ι (g • x))) (g := fun x => P.mv g (P.v.aux_sym_344 (ι x)))
      (P.v.continuous_lem_191.comp (cont.comp (aux_lem_10420 g).continuous))
      ((P.mv g).continuous.comp (P.v.continuous_lem_191.comp cont)) (fun x c y hy sl => ?_) x
    rw [h_step_10902 g x c y hy sl, val x c y hy sl, P.aux_sym_3378 c y g sl]
  · exact (P.v.dist_nnreal_eq_zero_lem (ι x) (ι y)).1.trans_eq (by rw [aux_sym_2728, aux_sym_2728, h.aux_sym_330])
  · change dist (P.v.aux_sym_344 (ι x)) ((auxDef_5901 P ι).ν 0).1 = _
    rw [base, P.v.dist_eq_lem_21, aux_sym_2728, h.aux_sym_2804]
  · have := P.v.aux_sym_1938 (ι x) p.1 q.1 t ht
    rwa [← P.v.aux_lem_15692.aux_eq_lem_4594 p q ht] at this
  · change P.v.b (ι x) ((auxDef_5901 P ι).ν 0).1 = 0
    rw [base, P.v.aux_eq_zero_lem_492]
  · change P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]
  · refine eq_of_continuous_lem_3 (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuous_lem_93 (g • p).2.2).comp (cont.comp (aux_lem_10420 g).continuous))
      ((P.v.continuous_lem_93 p.2.2).comp cont) (fun x c y hy sl => ?_) x
    rw [h_step_10902 g x c y hy sl, val x c y hy sl, P.aux_sym_1591 c y g _ sl]
  · have := (P.v.dist_nnreal_eq_zero_lem (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2
    rw [aux_sym_2728, aux_sym_2728, h.aux_sym_330] at this
    exact (le_abs_self _).trans this
  · have := (P.v.dist_eq_zero_lem_4 (ι x) (ι z)).1
    rwa [aux_sym_2728, aux_sym_2728, h.aux_sym_6129] at this
  · have := (P.v.dist_eq_zero_lem_4 (ι x) (ι x)).2 p.1 p.2.2
    rwa [aux_sym_2728, h.aux_sym_2804, ← base] at this

include h val in
theorem aux_lem_15133 : TendstoEventuallyNhdsStruct u (auxDef_5901 P ι) := by
  classical
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' good lim => ?_, fun x z y y' c e hy hy' good n => ?_⟩
  · let G : ℕ → Prop := fun i => (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|
    have hG : ∀ᶠ i in (R.U : Filter ℕ), G i := good.mono fun i hi => hi.2.2
    have bound : ∀ i (r : ℕ), (G i → (r : ℝ) ≤ c * S.lam i) → (if G i then r else 0) ≤ ⌈c⌉₊ * S.lam i := by
      intro i r hr
      split_ifs with hi
      · exact_mod_cast (hr hi).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
      · exact Nat.zero_le _
    obtain ⟨w, hw, aux_sym_5829, sl, e⟩ := hy.eventually_filter_eq_lem (ρ := fun i => if G i then ρ i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.1) fun i => bound i _ fun hi => hi.1
    obtain ⟨w', hw', aux_sym_10838, sl', e'⟩ := hy'.eventually_filter_eq_lem (ρ := fun i => if G i then ρ' i else 0) (c := ⌈c⌉₊)
      (good.mono fun i hi => by rw [ite_eq_left hi.2.2]; exact hi.2.1) fun i => bound i _ fun hi => hi.2.1
    have := P.nnreal_fld_4 ⌈c⌉₊ w w' _ _ (fun i => if G i then t i else 1) ξ
      (fun i => ⟨(sl i).1, (sl' i).1, aux_sym_5829 i, aux_sym_10838 i, bound i _ fun hi => hi.1, bound i _ fun hi => hi.2.1, ?_⟩)
      (lim.congr' (hG.mono fun i hi => by simp only [ite_eq_left hi]))
    · change Tendsto _ _ (𝓝 (P.v.b (ι x) (P.v.aux_sym_344 (ι (ξ • z)))))
      rw [h.smul, val x _ w hw sl, val z _ w' hw' sl']
      refine this.congr' ?_
      filter_upwards [hG, e, e'] with i hi e e'
      simp only [ite_eq_left hi, e, e']
    · split_ifs with hi
      exacts [hi.2.2, by simp]
  · obtain ⟨w, hw, -, sl, e₁⟩ := hy.eventually_filter_eq_lem (c := c) (good.mono fun i hi => hi.1) fun i => le_rfl
    obtain ⟨w', hw', -, sl', e₂⟩ := hy'.eventually_filter_eq_lem (c := c) (good.mono fun i hi => hi.2.1) fun i => le_rfl
    change P.v.b (ι x) n.1 + P.v.b (ι z) n.1 - e ≤ P.v.b (ι (x ⊞ z)) n.1
    rw [h.box, val x _ w hw sl, val z _ w' hw' sl']
    refine P.fld_2037 c w w' e sl sl' ?_ n.1 n.2.1 n.2.2
    filter_upwards [good, e₁, e₂] with i hi e₁ e₂
    rw [e₁, e₂]
    exact hi.2.2
end AuxNs1028.AuxStruct10

end aux_sym_4249
