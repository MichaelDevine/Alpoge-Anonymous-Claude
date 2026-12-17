module

public import Proofs.Measure.MeasureFilterNnrealEq10
public import Proofs.Submodule.SubmoduleLinearMapTendstoIff2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_lem_42 (p : ℕ) (ω : ι → ℝ) (a : aux_sym_9450.aux_sym_87 dep) :
    aux_sym_9450.aux_sym_10383 p ω a = ∑ β : aux_sym_9450.aux_sym_384 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [aux_sym_9450.aux_sym_10383, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_le_of_submodule_lem {K : Type} [Field K] {s : Set (aux_sym_9450.aux_sym_87 dep)} {U : Submodule
    K (aux_sym_9450.AuxStruct4 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem of_finset_lem_210 (T : Finset ι) (β : aux_sym_9450.aux_sym_384 dep) : (aux_sym_4076 (aux_sym_325 dep T) β : ℝ) =
    aux_sym_9450.aux_sym_5845 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [aux_sym_4076, aux_sym_325, aux_sym_9450.aux_sym_5845, h]

theorem sum_eq_of_finset_lem_158 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (aux_sym_4076 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [aux_sym_4076, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : AuxNs2746 dep)

def aux_sym_10976 (t : aux_sym_9450.aux_sym_384 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (aux_sym_7328 S.p)
    (aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep) where
  carrier := {φ | (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.aux_le_lem_6401 _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.aux_sym_7480]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.aux_le_lem_2718 _ _ _).trans hφ

private theorem aux_iff_lem_1836 {t : aux_sym_9450.aux_sym_384 dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ aux_sym_10976 S t L ↔ (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ φ) ≤ L := Iff.rfl

theorem aux_lt_lem_18 : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem aux_le_lem_73 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem aux_eq_lem_12129 (d w : aux_sym_9450.aux_sym_384 dep → ℕ) (β : aux_sym_9450.aux_sym_384 dep) :
    S.aux_sym_8177 (d + w) β = S.aux_sym_8177 d β + w β / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) := by
  simp [AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177, add_div]
theorem card_le_lem_95 : Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.aux_sym_4997 S.aux_sym_2120.le
  have := mul_pos S.ok.ε_pos S.aux_sym_2120
  rw [S.ok.aux_sym_4008]
  nlinarith

private theorem aux_le_lem_449 :
    Fintype.card (aux_sym_9450.aux_sym_384 dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (aux_sym_9450.aux_sym_384
        dep) * S.P.Δ) := by
  nlinarith [S.aux_le_lem_3918, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep))]

variable {S} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ}
theorem aux_le_lem_2363 (h : S.AuxStruct27 t C₀) {s : aux_sym_9450.aux_sym_87 dep} {d : aux_sym_9450.aux_sym_384 dep → ℕ}
    (hd : d ∈ S.aux_sym_13 (t + s)) (β : aux_sym_9450.aux_sym_384 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.aux_lem_3956.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (aux_le_lem_73 S _) (pow_pos (aux_lt_lem_18 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem aux_le_lem_306 (h : S.AuxStruct27 t C₀) : aux_sym_9450.submoduleDef_126 S.p dep (aux_sym_7328 S.p) 1 S.P.N ≤ aux_sym_10976 S t
    (S.m.lift (S.X.AuxStruct4 S.P)) := by
  refine mvpoly_le_of_submodule_lem fun a ha => (S.mvpoly_le_lem_184 a t).trans
    ((S.m.a.G.aux_le_lem_365 fun d hd _ => ?_).trans S.card_sum_le_lem_27)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (aux_le_lem_2363 h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, sum_lem_42] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := aux_le_lem_449 S
  show _ ≤ _
  linarith

theorem le_of_mvpoly_sum_lem {Z : S.Ω.Sub Unit} {v : aux_sym_6119 S.p dep S.P.N → aux_sym_7328 S.p}
    (aux_sym_6589 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ aux_sym_10976 S t (S.m.lift Z)) : (S.aux_decl_164 t).aux_sym_139 v ≤
             S.aux_sym_7112 t Z := by
  refine le_inf (Sub.aux_iff_lem_16.2 fun x hx => ?_) (Sub.aux_iff_lem_16.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.aux_iff_lem_2056.1 hx
  · exact Sub.aux_lem_614.2 fun i => by simpa [Pi.smul_def] using (S.aux_decl_164 t).1.smul_mem (v i) hw
  · have := Sub.aux_iff_lem_16.1 ((aux_iff_lem_1836 S).1 aux_sym_6589) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [sum_eq_of_matrix_lem_36, AuxNs2746.auxDef_140, map_sum, map_smul]

theorem aux_le_lem_5301 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.AuxStruct4 S.P) := by
  exact (S.m.fld_2696 Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.aux_le_lem_2921))

theorem aux_sym_6813 {f : S.m.N.toAuxStruct26.subalgebraDef_25} (hf : f ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep :=
    aux_sym_9450.auxDef_1572 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.linearMapDef_4 f ≤ S.m.lift (S.X.AuxStruct4 S.P) := by
  refine (Sub.aux_le_lem_3456 f le_top).trans ?_
  rw [← S.m.a.G.aux_eq_lem_9629]
  refine (S.aux_le_lem_5694 hf _).trans ((S.m.a.G.aux_le_lem_365 fun d hd _ => ?_).trans S.card_sum_le_lem_27)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.aux_sym_8177 d' β := fun β => by simp only [AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177]; positivity
  have := aux_le_lem_449 S
  have := card_le_lem_95 S
  show _ ≤ _
  simp only [aux_eq_lem_12129, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.fld_1518, S.cut, S.aux_sym_2120,
      S.aux_le_lem_3918]

theorem aux_lem_7311 (h : S.AuxStruct27 t C₀) (z : aux_sym_9450.aux_sym_384 dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    aux_sym_9450.aux_sym_87 dep}
    (ha : aux_sym_9450.aux_sym_10383 S.p (aux_sym_9450.aux_sym_5845 T) a ≤ θ - 3 * Fintype.card
        (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) {J : S.m.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.aux_sym_4684 + β.1.2)) :
    (S.aux_decl_164 t).linearMapDef_4
        (aux_sym_9450.val (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T (aux_sym_9450.wittDef_21 S.p (aux_sym_7328
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (aux_sym_4076 (aux_sym_325 dep T)) 0 ((aux_sym_325 dep T).card * S.P.A - θ)) := by
  rw [Sub.aux_eq_lem_2636, Sub.aux_eq_lem_2636]
  refine (Sub.aux_le_lem_3456 _ (Sub.aux_le_lem_3456 _ (S.mvpoly_le_lem_184 a t))).trans
    ((Sub.aux_le_lem_3456 _ (S.aux_le_lem_5694 aux_sym_5952 _)).trans (S.m.a.G.aux_le_lem_7720 fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (aux_lt_lem_18 S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ aux_sym_325 dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ aux_sym_325 dep T, (S.P.A + S.P.Δ - 3 - S.aux_sym_8177 (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (aux_le_lem_2363 h hd' β).2; rw [aux_eq_lem_12129]; linarith [hb β]
  rw [← hs, sum_lem_42] at ha
  simp only [← of_finset_lem_210, sum_eq_of_finset_lem_158] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((aux_sym_325 dep T).card : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.aux_le_lem_3918
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem linear_map_card_le_of_finset_lem (h : S.AuxStruct27 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (aux_sym_9450.submoduleDef_87 S.p dep (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5845 T) (θ - 3 * Fintype.card
        (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (aux_sym_7328 S.p) (S.h.e z)) ≤ aux_sym_10976 S t (S.m.lift (S.finsetCardDef_74 z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine mvpoly_le_of_submodule_lem fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, aux_sym_5952, h_step_1806⟩ := S.h.lift.point z
  refine (aux_iff_lem_1836 S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.aux_le_lem_6401 _ _ _).trans (sup_le ((Sub.aux_eq_lem_2636 _ _ _).le.trans
    ((aux_sym_6813 h_step_1806 _).trans (S.m.mono le_sup_right)))
    ((aux_lem_7311 h (fun β => z β.1.1) T ha aux_sym_5952).trans (aux_le_lem_5301 _)))

theorem measurable_le_of_nnreal_lem_2 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : AuxNs34 B | c ≤ aux_sym_378 s t ω} := by
  exact measurableSet_le measurable_const (measurable_of_nnreal_lem_3 s t)

theorem le_of_nnreal_lem_76 (h : S.AuxStruct27 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    aux_sym_9450.submoduleDef_126 S.p dep (aux_sym_7328 S.p) (fun l => ω l) γ ≤ aux_sym_10976 S t (S.m.lift (S.nnrealDef_58 ω γ)) := by
  refine mvpoly_le_of_submodule_lem fun a ha => (S.mvpoly_le_lem_184 a t).trans (S.m.a.G.aux_lem_490 fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.aux_sym_4615 d).trans ((aux_le_lem_5301 _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.aux_sym_6181]
  have hy := S.P.measurable_lem_156 (B := aux_sym_9450.aux_sym_384 dep)
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_13.inter (by measurability)) (measurable_le_of_nnreal_lem_2 _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨aux_sym_6589, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, sum_lem_42] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (aux_le_lem_2363 h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (aux_sym_6589 β).1
  simp only [aux_sym_5591.y, aux_sym_4028] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (NNReal.coe_nonneg _)

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
