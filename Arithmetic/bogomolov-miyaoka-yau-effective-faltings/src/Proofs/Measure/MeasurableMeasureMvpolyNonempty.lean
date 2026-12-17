module

public import Proofs.Measure.MeasureMvpolyMatrix8
public import Proofs.Measure.MeasurableMeasureSubalgebraIff
public import Proofs.MvPolynomial.MvpolyPrimeEqZero
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.MvPolynomial.MvpolySubmoduleLinIndepEq
import Proofs.Submodule.SubmoduleFinsetFinsuppEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A] {T : aux_sym_9450.aux_sym_87 (aux_sym_9450.auxDef_1572 dep) →₀ A} {D : ℕ}
    (h : aux_sym_9450.AuxNs5071 p (aux_sym_7328 p) T) (h_step_26491 : ∀ I (β : aux_sym_9450.aux_sym_384 dep), p ^ (D + β.1.2 + 1) ≤ aux_sym_9450.aux_sym_8248 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (aux_decl_146 p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := aux_sym_9450.aux_decl_56 p dep (aux_sym_7328 p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h h_step_26491
  obtain ⟨μ, hμ⟩ := AuxNs4409.mvpoly_alg_hom_eq_lem_25 (K := aux_sym_7328 p) ν fun β β' => AuxNs4409.aux_lem_29027 h (hν.aux_sym_9694 β) (hν.aux_sym_9694 β')
  obtain ⟨b, hb⟩ := AuxNs4409.aux_lem_44 (π N) {a | aux_sym_9450.aux_sym_10383 p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩

theorem AuxNs462.aux_sym_23 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}
    {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D : ℕ} (m : AuxNs462 X P D) (h : P.R + P.Δ + 3 ≤ p) (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ aux_sym_9450.aux_sym_8248 p I β) : m.a.T I = 0 := by
  refine AuxNs4409.aux_eq_zero_lem_2064 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + aux_sym_9450.aux_sym_8248 p I) = 0 := by
    by_contra aux_sym_8036
    have top := m.top _ aux_sym_8036 β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + aux_sym_9450.aux_sym_8248 p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [aux_sym_8177, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.fld_1186, zero, zero_mul]

namespace AuxNs2746
variable (S : AuxNs2746 dep)
abbrev aux_sym_8177 (d : aux_sym_9450.aux_sym_384 dep → ℕ) (β : aux_sym_9450.aux_sym_384 dep) : ℝ := AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β

private theorem aux_sym_4997 : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.aux_sym_4997]
private theorem aux_lt_lem_1246 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.aux_sym_7269]) S.ok.ε_pos.le
private theorem aux_lt_lem_18 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem aux_sym_2120 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.aux_sym_4008, S.aux_lt_lem_1246]) S.ok.ε_pos.le
theorem aux_le_lem_3918 : 8 ≤ S.P.Δ := by nlinarith [S.ok.aux_sym_7269, S.aux_sym_4997, S.aux_lt_lem_1246]
theorem aux_le_lem_3434 : S.P.N ≤ S.p := by linarith [S.ok.fld_1518, S.cut, S.aux_lt_lem_1246, S.aux_sym_2120]
theorem aux_lt_lem_1261 : 0 < S.prodDef_64 := Finset.prod_pos fun _ _ => pow_pos S.aux_lt_lem_18 _

theorem aux_le_lem_2921 : S.X.AuxNs187 S.P ≤ S.X.AuxStruct4 S.P := by
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_72.diff S.P.measurable_lem_13) S.P.measurable_lem_41
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.fld_1518, S.aux_sym_2120]
theorem aux_le_lem_3287 : S.X.AuxStruct4 S.P ≤ S.X.M S.P :=
  S.X.C.aux_le_lem_9417 S.P.measurable_lem_41 S.P.measurable_lem_72 Set.inter_subset_left.eventuallyLE
private theorem aux_eq_lem_4437 : S.P.aux_sym_2331 \ S.P.aux_sym_2339 = S.P.auxDef_858 (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := by
  ext ω
  simp only [aux_sym_5591.aux_sym_2339, aux_sym_5591.aux_sym_2331, aux_sym_5591.auxDef_858, aux_sym_5591.auxDef_3263, auxDef_11378, aux_sym_8954, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have h_step_27837 := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => h_step_27837 (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => h_step_27837 (.inr h)⟩
  · rintro ⟨aux_sym_6589, hx, hN⟩
    refine ⟨fun β => ⟨(aux_sym_6589 β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (aux_sym_6589 β).2.not_ge h
    · exact hN.not_ge h
theorem aux_lem_7188 : S.X.aux_sym_7933 S.P = (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  rw [← S.aux_eq_lem_4437, measureReal_sdiff (s₂ := S.P.aux_sym_2339) Set.inter_subset_left S.P.measurable_lem_41, AuxStruct92.aux_sym_7933, AuxStruct315.rel,
    inf_eq_right.2 S.aux_le_lem_3287, AuxStruct92.M, AuxStruct92.AuxStruct4, S.X.C.measurable_fld_7 _ S.P.measurable_lem_72,
    S.X.C.measurable_fld_7 _ S.P.measurable_lem_41, S.X.law]
theorem measure_card_le_lem_3 : |S.X.aux_sym_7933 S.P - S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)| ≤
    10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε * (S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  rw [S.aux_lem_7188]
  refine S.ok.measurable_fld_4 _ (measurable_lem_132 _ _ _) fun x hx β => ⟨(aux_le_lem_8792 _ _ _ x hx β).1, ?_⟩
  linarith [(aux_le_lem_8792 _ _ _ x hx β).2, S.aux_sym_2120]
private theorem measure_le_lem_17 : S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := by
  have h := (abs_le.1 S.measure_card_le_lem_3).1
  have aux_sym_6589 := (mul_pos S.ok.r_pos (measure_lt_lem_6 (B := aux_sym_9450.aux_sym_384 dep) S.aux_sym_2120)).le
  have hε : 10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.aux_sym_4997, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε aux_sym_6589]
theorem aux_lt_lem_442 : 0 < S.X.aux_sym_7933 S.P := by
  linarith [S.measure_le_lem_17, mul_pos S.ok.r_pos (measure_lt_lem_6 (B := aux_sym_9450.aux_sym_384 dep) S.aux_sym_2120)]
theorem card_le_lem_344 : S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ 2 * S.X.aux_sym_7933 S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (measure_card_le_lem_4 S.aux_sym_2120)) S.ok.r_pos.le).trans S.measure_le_lem_17
  rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_9450.aux_sym_384 dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.aux_lt_lem_1246.le ?_ _
    have hε : S.P.ε * Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ 1 := by nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.aux_sym_4008]
    nlinarith [S.aux_sym_2120]

theorem aux_lem_3956 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} : d ∈ S.aux_sym_13 t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.aux_sym_4684 := pow_pos S.aux_lt_lem_18 _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.aux_lt_lem_18 _
  have e : S.aux_sym_8177 d β = d β / S.p ^ S.aux_sym_4684 / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem aux_iff_lem_397 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} (s : aux_sym_9450.aux_sym_384 dep → ℕ) : d + S.p ^ S.aux_sym_4684 • s ∈ S.aux_sym_13 (t + s) ↔ d ∈ S.aux_sym_13 t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem aux_eq_lem_533 {t t' d : aux_sym_9450.aux_sym_384 dep → ℕ} (h : d ∈ S.aux_sym_13 t) (h' : d ∈ S.aux_sym_13 t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)

theorem card_sum_le_lem_27 : S.m.a.G.aux_sym_60 {d | S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep) * (S.P.Δ + 2) ≤ ∑ β, S.aux_sym_8177 d β} ≤
    S.m.lift (S.X.AuxStruct4 S.P) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans (S.m.mono ?_)
  have aux_sym_8596 : MeasurableSet {ω : AuxNs34 (aux_sym_9450.aux_sym_384 dep) | ∀ β, |S.P.y ω β - S.aux_sym_8177 d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.measurable_lem_156).sub_const _).abs) measurable_const
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_13.inter aux_sym_8596) S.P.measurable_lem_41 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨aux_sym_6589, hx⟩, hy⟩
  refine ⟨fun β => ⟨(aux_sym_6589 β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.aux_sym_8177 d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (aux_sym_6589 β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.aux_sym_8177 d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem card_sum_le_lem_50 : S.m.lift (S.X.AuxStruct4 S.P) ≤ S.m.a.G.aux_sym_60 {d | S.P.N - 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ ∑ β, S.aux_sym_8177 d β} := by
  refine (S.m.aux_sym_10040 _ S.P.measurable_lem_41).trans (S.m.a.G.aux_le_lem_365 ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, aux_sym_6589, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (aux_sym_6589 β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.aux_sym_8177 d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (aux_sym_6589 β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.aux_sym_8177 d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact sub_le_iff_le_add.2 (by linarith)

variable {S}
theorem AuxNs3684.mul {s s' : aux_sym_9450.aux_sym_384 dep → ℕ} {f g} (h : S.AuxNs3684 s f) (h' : S.AuxNs3684 s' g) : S.AuxNs3684 (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem AuxNs3684.aux_decl_164 {s : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f) (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    (S.aux_decl_164 t).linearMapDef_4 f ≤ S.aux_decl_164 (t + s) :=
  AuxNs4409.aux_le_lem_8313 _ h fun _ hd => (S.aux_iff_lem_397 s).2 hd
theorem aux_lem_21349 {s : aux_sym_9450.aux_sym_87 dep} {f} (h : f ∈ aux_sym_9450.submoduleDef_61 S.p (aux_sym_7328 S.p) S.aux_sym_4684 S.m.a.T s) : S.AuxNs3684 s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show aux_sym_9450.aux_sym_8248 S.p I = S.p ^ S.aux_sym_4684 • (s : aux_sym_9450.aux_sym_384 dep → ℕ) from funext hI]
    exact S.m.a.fld_1186 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem aux_lem_6731 : S.AuxNs3684 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem AuxNs3684.pow {s : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f) (n : ℕ) : S.AuxNs3684 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact aux_lem_6731
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem AuxNs3684.aux_lem_22193 {s a : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f) (aux_sym_8036 : s ≠ a) (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * f * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) = 0 :=
  AuxNs4409.aux_eq_zero_lem_22 _ h fun _ hd hd' =>
    aux_sym_8036 (add_left_cancel (S.aux_eq_lem_533 ((S.aux_iff_lem_397 s).2 hd) hd'))
variable (S)
theorem mvpoly_lem_24 (a : aux_sym_9450.aux_sym_87 dep) : S.AuxNs3684 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ aux_lem_6731
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((aux_lem_21349 (S.h.lift.aux_sym_9694 β)).pow n)
theorem aux_le_lem_5694 {Q : (aux_sym_9450.aux_sym_384 dep → ℕ) → Prop} {f} (h : f ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T Q)
    (H : Set (aux_sym_9450.aux_sym_384 dep → ℕ)) :
    (S.m.a.G.aux_sym_60 H).linearMapDef_4 f ≤ S.m.a.G.aux_sym_60 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := AuxNs4409.submoduleDef_3 _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact AuxNs4409.aux_le_lem_8313 _ (S.m.a.fld_1186 I) fun d hd => ⟨d, hd, _, hI, rfl⟩

private theorem lead (a : aux_sym_9450.aux_sym_87 dep) {U : Submodule (aux_sym_7328 S.p) S.m.N.toAuxStruct26.subalgebraDef_25}
    (hU : ∀ s : aux_sym_9450.aux_sym_87 dep, (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) → aux_sym_9450.aux_decl_372 S.p a < aux_sym_9450.aux_decl_372 S.p s →
      ∀ f, S.AuxNs3684 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← AuxNs4409.finset_prod_eq_of_alg_hom_lem] at h
  refine (iSup₂_le fun s hs f hf => hU s (AuxNs4409.aux_eq_lem_9894 hs.1) hs.2 f (aux_lem_21349 hf) : _ ≤ U) h

theorem mvpoly_le_lem_184 (a : aux_sym_9450.aux_sym_87 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) : (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.aux_sym_60 {d | ∃ s : aux_sym_9450.aux_sym_87 dep, (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) ∧ d ∈ S.aux_sym_13 (t + s)} := by
  have one : ∀ s : aux_sym_9450.aux_sym_87 dep, (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) → ∀ f, S.AuxNs3684 s f → f ∈ AuxNs4409.submoduleDef_3 (S.aux_decl_164 t)
      (S.m.a.G.aux_sym_60 {d | ∃ s : aux_sym_9450.aux_sym_87 dep, (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) ∧ d ∈ S.aux_sym_13 (t + s)}) :=
    fun s hs f hf => (hf.aux_decl_164 t).trans (S.m.a.G.aux_le_lem_365 fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvpoly_lem_24 a))).1 (S.lead a fun s hs _ => one s hs)
theorem mvpoly_lem_234 (a : aux_sym_9450.aux_sym_87 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) := by
  have h := S.lead a (U := AuxNs4409.aux_sym_2280 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a))) (S.m.a.G.aux_sym_297 (S.aux_sym_13 t)))
    fun s _ hs f hf => hf.aux_lem_22193 (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [AuxNs4409.aux_iff_lem_894, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (AuxNs4409.aux_eq_lem_4240 _ (S.mvpoly_lem_24 a) fun _ hd => (S.aux_iff_lem_397 a).2 hd)
theorem mvpoly_eq_zero_lem_44 {a a' : aux_sym_9450.aux_sym_87 dep} (aux_sym_8036 : a' ≠ a) (h : aux_sym_9450.aux_decl_372 S.p a ≤ aux_sym_9450.aux_decl_372 S.p a') (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) = 0 := by
  have one : ∀ s : aux_sym_9450.aux_sym_87 dep, s ≠ a → ∀ f, S.AuxNs3684 s f →
      f ∈ AuxNs4409.aux_sym_2280 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a))) (S.m.a.G.aux_sym_297 (S.aux_sym_13 t)) :=
    fun s hs f hf => hf.aux_lem_22193 (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' aux_sym_8036 _ (S.mvpoly_lem_24 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))

private def top : aux_sym_9450.aux_sym_87 dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.aux_sym_9563
private theorem aux_lem_578 : S.aux_decl_255 = Sub.linearMapComapDef_2 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem mvpoly_le_lem_74 {a : aux_sym_9450.aux_sym_87 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    Sub.linearMapComapDef_2 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.aux_decl_255 := by
  have e : (MvPolynomial.monomial S.top 1 : aux_sym_9450.AuxStruct4 (aux_sym_7328 S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.aux_lem_578, e, map_mul, ← (Sub.aux_lem_23800 _).le_iff_le, Sub.aux_eq_lem_2636,
    le_bot_iff.1 ((Sub.aux_lem_23800 _).l_u_le ⊥), Sub.aux_eq_lem_4588]
theorem aux_lem_20659 : S.m.a.G.AuxNs427 S.aux_decl_255 := S.aux_lem_578 ▸ S.m.a.G.aux_lem_20659 (S.mvpoly_lem_24 S.top)
end AuxNs2746

end aux_sym_4249.AuxNs4096.AuxNs5507
