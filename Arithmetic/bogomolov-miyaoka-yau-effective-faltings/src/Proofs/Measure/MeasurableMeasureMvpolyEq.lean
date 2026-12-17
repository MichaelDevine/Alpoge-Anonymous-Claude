module

public import Proofs.Measure.MeasureFilterEnnrealEq4
public import Proofs.LinearMap.LinearMapTendstoEventuallyIff

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_lem_42 (p : ℕ) (ω : ι → ℝ) (a : aux_sym_9450.aux_sym_87 dep) :
    aux_sym_9450.aux_sym_10383 p ω a = ∑ β : aux_sym_9450.aux_sym_384 dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [aux_sym_9450.aux_sym_10383, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem mvpoly_le_of_submodule_lem {K : Type} [Field K] {s : Set (aux_sym_9450.aux_sym_87 dep)} {U : Submodule K (aux_sym_9450.AuxStruct4 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem of_finset_lem_210 (T : Finset ι) (β : aux_sym_9450.aux_sym_384 dep) : (aux_sym_4076 (aux_sym_325 dep T) β : ℝ) = aux_sym_9450.aux_sym_5845 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [aux_sym_4076, aux_sym_325, aux_sym_9450.aux_sym_5845, h]

theorem sum_eq_of_finset_lem_158 {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (aux_sym_4076 T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [aux_sym_4076, h]]
  exact Finset.sum_congr rfl fun β h => by simp [aux_sym_4076, h]

variable (S : AuxNs2746 dep)

def aux_sym_10976 (t : aux_sym_9450.aux_sym_384 dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (aux_sym_7328 S.p) (aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep) where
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

theorem aux_lt_lem_18 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem aux_le_lem_73 (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem aux_le_lem_1508 (d : aux_sym_9450.aux_sym_384 dep → ℕ) (β : aux_sym_9450.aux_sym_384 dep) : 0 ≤ S.aux_sym_8177 d β := by
  have := aux_lt_lem_18 S
  unfold AuxNs2746.aux_sym_8177 AuxNs5507.aux_sym_8177
  positivity
theorem aux_eq_lem_12129 (d w : aux_sym_9450.aux_sym_384 dep → ℕ) (β : aux_sym_9450.aux_sym_384 dep) :
    S.aux_sym_8177 (d + w) β = S.aux_sym_8177 d β + w β / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) := by
  simp only [AuxNs2746.aux_sym_8177, AuxNs5507.aux_sym_8177, Pi.add_apply, Nat.cast_add, add_div]
theorem card_le_lem_95 : Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.aux_sym_4997
  have := S.ok.ε_pos
  have := S.aux_sym_2120
  rw [S.ok.aux_sym_4008]
  nlinarith

variable {S} {t : aux_sym_9450.aux_sym_384 dep → ℕ} {C₀ : ℝ}
theorem aux_le_lem_2363 (h : S.AuxStruct27 t C₀) {s : aux_sym_9450.aux_sym_87 dep} {d : aux_sym_9450.aux_sym_384 dep → ℕ} (hd : d ∈ S.aux_sym_13 (t + s)) (β : aux_sym_9450.aux_sym_384 dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.aux_lem_3956.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (aux_le_lem_73 S _) (pow_pos (aux_lt_lem_18 S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem aux_le_lem_306 (h : S.AuxStruct27 t C₀) : aux_sym_9450.submoduleDef_126 S.p dep (aux_sym_7328 S.p) 1 S.P.N ≤ aux_sym_10976 S t (S.m.lift (S.X.AuxStruct4 S.P)) := by
  refine mvpoly_le_of_submodule_lem fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvpoly_le_lem_184 a t).trans (le_trans (S.m.a.G.aux_le_lem_365 ?_) S.card_sum_le_lem_27)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (aux_le_lem_2363 h hd β).1
  rw [← hs, sum_lem_42] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem le_of_mvpoly_sum_lem {Z : S.Ω.Sub Unit} {v : aux_sym_6119 S.p dep S.P.N → aux_sym_7328 S.p}
    (aux_sym_6589 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ aux_sym_10976 S t (S.m.lift Z)) : (S.aux_decl_164 t).aux_sym_139 v ≤ S.aux_sym_7112 t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.aux_iff_lem_2056.1 hx
  refine ⟨Sub.aux_lem_614.2 fun a => (S.aux_decl_164 t).1.smul_mem (v a) hg, aux_sym_6589 ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sum_eq_of_matrix_lem_36, AuxNs2746.auxDef_140]

theorem aux_le_lem_5301 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.AuxStruct4 S.P) := by
  rw [← S.m.fld_2696 Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.aux_le_lem_2921 _)

theorem aux_sym_6813 {f : S.m.N.toAuxStruct26.subalgebraDef_25} (hf : f ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2)) (U : S.m.N.Sub Unit) :
    U.linearMapDef_4 f ≤ S.m.lift (S.X.AuxStruct4 S.P) := by
  refine (Sub.aux_le_lem_3456 f (le_top.trans S.m.a.G.aux_eq_lem_9629.ge)).trans ((S.aux_le_lem_5694 hf _).trans ?_)
  refine le_trans (S.m.a.G.aux_le_lem_365 ?_) S.card_sum_le_lem_27
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.aux_le_lem_3918]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.aux_sym_8177 d β := Finset.sum_nonneg fun β _ => aux_le_lem_1508 S d β
  show _ ≤ _
  simp only [aux_eq_lem_12129, Finset.sum_add_distrib]
  linarith [card_le_lem_95 S, S.cut, S.ok.fld_1518, S.aux_le_lem_3918, S.aux_sym_2120]

theorem aux_lem_7311 (h : S.AuxStruct27 t C₀) (z : aux_sym_9450.aux_sym_384 dep → ℤ) (T : Finset ι) {θ : ℝ} {a : aux_sym_9450.aux_sym_87 dep}
    (ha : aux_sym_9450.aux_sym_10383 S.p (aux_sym_9450.aux_sym_5845 T) a ≤ θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ) {J : S.m.N.toAuxStruct26.subalgebraDef_25}
    (aux_sym_5952 : J ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.aux_sym_4684 + β.1.2)) :
    (S.aux_decl_164 t).linearMapDef_4
        (aux_sym_9450.val (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T (aux_sym_9450.wittDef_21 S.p (aux_sym_7328 S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (aux_sym_4076 (aux_sym_325 dep T)) 0 ((aux_sym_325 dep T).card * S.P.A - θ)) := by
  rw [Sub.aux_eq_lem_2636, Sub.aux_eq_lem_2636]
  refine (Sub.aux_le_lem_3456 _ ((Sub.aux_le_lem_3456 J (S.mvpoly_le_lem_184 a t)).trans (S.aux_le_lem_5694 aux_sym_5952 _))).trans ?_
  refine S.m.a.G.aux_le_lem_7720 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have aux_sym_805 : ∀ β ∈ aux_sym_325 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.aux_sym_8177 (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.aux_sym_4684 + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (aux_lt_lem_18 S) _)).2 (by exact_mod_cast hw β)
    linarith [aux_eq_lem_12129 S d w β, (aux_le_lem_2363 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum aux_sym_805)
  rw [← hs, sum_lem_42] at ha
  simp only [← of_finset_lem_210, sum_eq_of_finset_lem_158] at ha
  have card : ((aux_sym_325 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.aux_le_lem_3918]) (by linarith [S.aux_le_lem_3918])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem linear_map_card_le_of_finset_lem (h : S.AuxStruct27 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (aux_sym_9450.submoduleDef_87 S.p dep (aux_sym_7328 S.p) (aux_sym_9450.aux_sym_5845 T) (θ - 3 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).map
      (LinearMap.mulLeft (aux_sym_7328 S.p) (S.h.e z)) ≤ aux_sym_10976 S t (S.m.lift (S.finsetCardDef_74 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvpoly_le_of_submodule_lem fun a ha => ?_)
  obtain ⟨J, aux_sym_5952, err⟩ := S.h.lift.point z
  have main := (aux_lem_7311 h (fun β => z β.1.1) T ha aux_sym_5952).trans (aux_le_lem_5301 _)
  have small := (aux_sym_6813 err ((S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.finsetCardDef_74 z T θ))
  rw [← Sub.aux_eq_lem_2636] at small
  have total := (Sub.aux_le_lem_6401 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurable_le_of_nnreal_lem_2 {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : AuxNs34 B | c ≤ aux_sym_378 s t ω} := measurableSet_le measurable_const (measurable_of_nnreal_lem_3 s t)

theorem le_of_nnreal_lem_76 (h : S.AuxStruct27 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    aux_sym_9450.submoduleDef_126 S.p dep (aux_sym_7328 S.p) (fun l => ω l) γ ≤ aux_sym_10976 S t (S.m.lift (S.nnrealDef_58 ω γ)) := by
  refine mvpoly_le_of_submodule_lem fun a (ha : γ ≤ _) => ?_
  refine (S.mvpoly_le_lem_184 a t).trans (S.m.a.G.aux_lem_490 ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.aux_sym_4615 d).trans (le_trans (S.m.mono ?_) (aux_le_lem_5301 _))
  have aux_sym_8596 : MeasurableSet {x : AuxNs34 (aux_sym_9450.aux_sym_384 dep) | ∀ β, |S.P.y x β - S.aux_sym_8177 d β| ≤ 2} := by
    have := S.P.measurable_lem_156 (B := aux_sym_9450.aux_sym_384 dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.aux_sym_6181]
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_13.inter aux_sym_8596) (measurable_le_of_nnreal_lem_2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, aux_sym_3679⟩
  rw [← hs, sum_lem_42] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.aux_sym_8177 d β := (abs_le.1 (aux_sym_3679 β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(aux_le_lem_2363 h hd β).1, S.aux_le_lem_3918]) (ω _).2

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360
