module

public import Proofs.Measure.MeasureMvpolyMatrix36
public import Proofs.Measure.MeasurableMeasureSubalgebra
public import Proofs.MvPolynomial.MvpolyPrimeEqZero2
public import Proofs.MvPolynomial.MvpolyPolySubmoduleDefs3
public import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2
import Proofs.MvPolynomial.MvpolySubmoduleLinIndepEq2
import Proofs.Submodule.SubmoduleFinsetFinsuppEqZero2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem nonempty_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (aux_sym_7328 p) A]
    {T : aux_sym_9450.aux_sym_87 (aux_sym_9450.auxDef_1572 dep) →₀ A} {D : ℕ}
    (h : aux_sym_9450.AuxNs5071 p (aux_sym_7328 p) T)
    (h_step_26491 : ∀ I (β : aux_sym_9450.aux_sym_384 dep),
      p ^ (D + β.1.2 + 1) ≤ aux_sym_9450.aux_sym_8248 p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (aux_decl_146 p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := aux_sym_9450.aux_decl_56 p dep (aux_sym_7328 p)
  obtain ⟨ϱ, ν, hL⟩ := hl A D T h h_step_26491
  obtain ⟨μ, hμ⟩ := AuxNs4409.mvpoly_alg_hom_eq_lem_25 (K := aux_sym_7328 p) ν fun β γ =>
    AuxNs4409.aux_lem_29027 h (hL.aux_sym_9694 β) (hL.aux_sym_9694 γ)
  obtain ⟨b, hb⟩ := AuxNs4409.aux_lem_44 (π N) {a | aux_sym_9450.aux_sym_10383 p 1 a < N}
    (hd.surj N hN) (by
      rw [hd.ker N hN, aux_sym_9450.submoduleDef_126]
      congr 1
      ext a
      simp [not_lt])
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ : (fun β => μ (MvPolynomial.X β)) = ν) ▸ hL, b, hb⟩⟩
theorem AuxNs462.aux_sym_23 {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
    {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}
    {X : AuxStruct92 p Ω j κ} {P : aux_sym_5591} {D : ℕ} (m : AuxNs462 X P D) (h : P.R + P.Δ + 3 ≤ p)
    (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ aux_sym_9450.aux_sym_8248 p I β) : m.a.T I = 0 := by
  refine AuxNs4409.aux_eq_zero_lem_2064 m.a.G fun d => ?_
  by_cases aux_sym_8036 : m.a.G.π (d + aux_sym_9450.aux_sym_8248 p I) = 0
  · rw [m.a.fld_1186 I d, aux_sym_8036, zero_mul]
  have h1 := m.top _ aux_sym_8036 β
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [aux_sym_8177, div_le_iff₀ (pow_pos hp _)] at h1
  have h2 : (p : ℝ) ^ (D + j β + 1) ≤ (d + aux_sym_9450.aux_sym_8248 p I) β := by
    exact_mod_cast hI.trans (Nat.le_add_left _ _)
  rw [pow_succ] at h2
  nlinarith [pow_pos hp (D + j β)]
namespace AuxNs2746
variable (S : AuxNs2746 dep)
abbrev aux_sym_8177 (d : aux_sym_9450.aux_sym_384 dep → ℕ) (β : aux_sym_9450.aux_sym_384 dep) : ℝ :=
  AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β

private theorem aux_sym_4997 : S.P.ε ≤ 1 / 100 := by
  have h0 : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le]
private theorem aux_lt_lem_1246 : 0 < S.P.Δ := by
  by_contra h
  nlinarith [S.ok.aux_sym_7269, S.ok.ε_pos]
private theorem aux_lt_lem_18 : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem aux_sym_2120 : 0 < S.P.N := by
  by_contra h
  nlinarith [S.ok.aux_sym_4008, S.aux_lt_lem_1246, S.ok.ε_pos]
theorem aux_le_lem_3918 : 8 ≤ S.P.Δ := by nlinarith [S.ok.aux_sym_7269, S.aux_sym_4997, S.aux_lt_lem_1246]
theorem aux_le_lem_3434 : S.P.N ≤ S.p := by linarith [S.ok.fld_1518, S.cut, S.aux_sym_2120, S.aux_lt_lem_1246]
theorem aux_lt_lem_1261 : 0 < S.prodDef_64 := Finset.prod_pos fun _ _ => pow_pos S.aux_lt_lem_18 _
theorem aux_le_lem_2921 : S.X.AuxNs187 S.P ≤ S.X.AuxStruct4 S.P := by
  refine S.X.C.aux_le_lem_9417 (S.P.measurable_lem_72.diff S.P.measurable_lem_13) S.P.measurable_lem_41
    (HasSubset.Subset.eventuallyLE ?_)
  rintro ω ⟨hM, hg⟩
  refine ⟨hM, ?_⟩
  by_cases aux_sym_6589 : ∃ β, S.P.A + S.P.Δ ≤ aux_sym_4028 ω β
  · exact Or.inl aux_sym_6589
  push_neg at aux_sym_6589
  obtain ⟨β, hβ⟩ := not_forall.1 fun (h' : ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.R) =>
    hg ⟨fun β => ⟨(hM β).1, aux_sym_6589 β⟩, h'⟩
  have := Finset.single_le_sum (fun γ _ => (hM γ).2) (Finset.mem_univ β)
  exact Or.inr (show S.P.N ≤ ∑ γ, (ω γ).2 by
    linarith [not_lt.1 (not_and.1 hβ (hM β).2), S.ok.fld_1518, S.aux_sym_2120])
theorem aux_le_lem_3287 : S.X.AuxStruct4 S.P ≤ S.X.M S.P :=
  S.X.C.aux_le_lem_9417 S.P.measurable_lem_41 S.P.measurable_lem_72
    (HasSubset.Subset.eventuallyLE Set.inter_subset_left)
private theorem aux_eq_lem_4437 :
    S.P.aux_sym_2331 \ S.P.aux_sym_2339 = S.P.auxDef_858 (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := by
  ext ω
  simp [aux_sym_5591.aux_sym_2331, aux_sym_5591.aux_sym_2339, aux_sym_5591.auxDef_858, aux_sym_5591.auxDef_3263, auxDef_11378, aux_sym_8954, forall_and]
  tauto
private theorem measurable_lem_39 : MeasurableSet (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := by
  simp only [auxDef_11378, aux_sym_8954, Set.setOf_and, Set.setOf_forall]
  refine (MeasurableSet.iInter fun β => measurableSet_le measurable_const
    (measurable_pi_apply β)).inter ((measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const))
theorem aux_lem_7188 : S.X.aux_sym_7933 S.P =
    (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  have hO := S.P.measurable_lem_41 (B := aux_sym_9450.aux_sym_384 dep)
  have hM := S.P.measurable_lem_72 (B := aux_sym_9450.aux_sym_384 dep)
  have hsub : (S.P.aux_sym_2339 : Set (AuxNs34 (aux_sym_9450.aux_sym_384 dep))) ⊆ S.P.aux_sym_2331 := Set.inter_subset_left
  rw [AuxStruct92.aux_sym_7933, AuxStruct315.rel, AuxStruct92.M, AuxStruct92.AuxStruct4, ← S.X.C.measurable_fld_2 _ _ hM hO, Set.inter_eq_right.2 hsub,
    S.X.C.measurable_fld_7 _ hM, S.X.C.measurable_fld_7 _ hO, ← measureReal_sdiff hsub hO, aux_eq_lem_4437, S.X.law]
private theorem aux_le_lem_3344 {x : aux_sym_9450.aux_sym_384 dep → ℝ}
    (hx : x ∈ auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) (β) : 0 ≤ x β ∧ x β ≤ 4 * S.P.N :=
  ⟨hx.1 β, by
    linarith [Finset.single_le_sum (fun γ _ => hx.1 γ) (Finset.mem_univ β), hx.2.1, S.aux_sym_2120]⟩
theorem measure_card_le_lem_3 : |S.X.aux_sym_7933 S.P - S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)| ≤
    10 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε *
      (S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  rw [S.aux_lem_7188]
  exact S.ok.measurable_fld_4 _ S.measurable_lem_39 fun x hx => S.aux_le_lem_3344 hx
private theorem aux_le_lem_8443 :
    S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ 2 * S.X.aux_sym_7933 S.P := by
  have h0 : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) := Nat.cast_nonneg _
  have hb : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.Δ < S.P.N := by
    rw [S.ok.aux_sym_4008]
    nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos, S.aux_sym_2120, mul_nonneg h0 S.ok.ε_pos.le]
  have hG : Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) S.P.Δ) ⊆
      auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N := fun x hx => by
    simp at hx
    refine ⟨fun β => (hx β).1, ?_, by simp⟩
    have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (hx β).2.le
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have aux_sym_6589 : volume.real (Set.pi Set.univ fun _ : aux_sym_9450.aux_sym_384 dep => Set.Ico (0 : ℝ) S.P.Δ) =
      S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal fun _ => S.aux_lt_lem_1246.le]
    simp
  have h := (abs_le.1 (S.ok.measurable_fld_4 _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun x hx => S.aux_le_lem_3344 (hG hx))).1
  rw [aux_sym_6589] at h
  have hm : (aux_sym_8265 (aux_sym_10603 dep) S.κ).real (S.P.auxDef_858 (Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) S.P.Δ)) ≤
      S.X.aux_sym_7933 S.P := by
    rw [S.aux_lem_7188]
    exact measureReal_mono (Set.inter_subset_inter_right _ fun ω h => hG h)
  nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos, mul_nonneg h0 S.ok.ε_pos.le,
    mul_pos S.ok.r_pos (pow_pos S.aux_lt_lem_1246 (Fintype.card (aux_sym_9450.aux_sym_384 dep)))]
theorem aux_lt_lem_442 : 0 < S.X.aux_sym_7933 S.P := by
  linarith [S.aux_le_lem_8443,
    mul_pos S.ok.r_pos (pow_pos S.aux_lt_lem_1246 (Fintype.card (aux_sym_9450.aux_sym_384 dep)))]
theorem card_le_lem_344 : S.P.r * S.P.Δ ^ Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ 2 * S.X.aux_sym_7933 S.P :=
  S.aux_le_lem_8443
theorem aux_lem_3956 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} : d ∈ S.aux_sym_13 t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.aux_sym_8177 d β ∧ S.aux_sym_8177 d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  simp only [aux_sym_13, Set.mem_setOf_eq, aux_sym_8177, AuxNs5507.aux_sym_8177]
  refine forall_congr' fun β => ?_
  have hr : (0 : ℝ) < (S.p : ℝ) ^ β.1.2 := pow_pos S.aux_lt_lem_18 _
  rw [← Nat.floor_div_eq_div (K := ℝ), Nat.floor_eq_iff (by positivity), pow_add, ← div_div,
    div_le_div_iff_of_pos_right hr, div_lt_div_iff_of_pos_right hr]
  push_cast
  exact Iff.rfl
theorem aux_iff_lem_397 {t d : aux_sym_9450.aux_sym_384 dep → ℕ} (s : aux_sym_9450.aux_sym_384 dep → ℕ) :
    d + S.p ^ S.aux_sym_4684 • s ∈ S.aux_sym_13 (t + s) ↔ d ∈ S.aux_sym_13 t := by
  simp [aux_sym_13, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos S.aux_sym_4684)]
theorem card_sum_le_lem_27 : S.m.a.G.aux_sym_60 {d | S.P.N + Fintype.card (aux_sym_9450.aux_sym_384 dep) * (S.P.Δ + 2) ≤
      ∑ β, S.aux_sym_8177 d β} ≤ S.m.lift (S.X.AuxStruct4 S.P) := by
  refine S.m.a.G.aux_lem_490 fun d hd => (S.m.aux_sym_4615 d).trans (S.m.mono (S.X.C.aux_le_lem_9417
    (S.P.measurable_lem_13.inter ?_) S.P.measurable_lem_41 (HasSubset.Subset.eventuallyLE ?_)))
  · simp only [aux_sym_5591.y, Set.setOf_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rintro ω ⟨⟨aux_sym_6589, hx⟩, hy⟩
  simp only [aux_sym_5591.y, aux_sym_5591.auxDef_3263, aux_sym_4028, abs_le, Set.mem_setOf_eq] at aux_sym_6589 hy
  refine ⟨fun β => ⟨(aux_sym_6589 β).1, (hx β).1⟩, Or.inr (show S.P.N ≤ _ from ?_)⟩
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β ≤ (ω β).2 + (S.P.Δ + 2) by linarith [(aux_sym_6589 β).1, (hy β).1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hd' : _ ≤ ∑ β, AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β := hd
  linarith
theorem card_sum_le_lem_50 : S.m.lift (S.X.AuxStruct4 S.P) ≤
    S.m.a.G.aux_sym_60 {d | S.P.N - 2 * Fintype.card (aux_sym_9450.aux_sym_384 dep) ≤ ∑ β, S.aux_sym_8177 d β} := by
  refine (S.m.aux_sym_10040 _ S.P.measurable_lem_41).trans
    (S.m.a.G.aux_le_lem_365 fun d ⟨ω, ⟨⟨_, aux_sym_6598⟩, aux_sym_6589, _⟩, hy⟩ _ => ?_)
  simp only [aux_sym_5591.y, aux_sym_5591.auxDef_3263, aux_sym_4028, abs_le, Set.mem_setOf_eq] at aux_sym_6589 hy
  have := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => show
    (ω β).2 ≤ AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β + 2 by linarith [(aux_sym_6589 β).2, (hy β).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rcases aux_sym_6598 with ⟨β, hβ⟩ | h
  · exact absurd (aux_sym_6589 β).2 (not_lt.2 hβ)
  · show _ ≤ ∑ β, AuxNs5507.aux_sym_8177 S.p (aux_sym_10603 dep) S.aux_sym_4684 d β
    have h' : S.P.N ≤ ∑ β, (ω β).2 := h
    linarith

variable {S}
theorem AuxNs3684.mul {s s' : aux_sym_9450.aux_sym_384 dep → ℕ} {f g} (h : S.AuxNs3684 s f) (h' : S.AuxNs3684 s' g) :
    S.AuxNs3684 (s + s') (f * g) := fun d => by
  rw [mul_assoc, h' d, ← mul_assoc, h, smul_add, add_comm (S.p ^ S.aux_sym_4684 • s), add_assoc, mul_assoc]
theorem AuxNs3684.aux_decl_164 {s : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f)
    (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    (S.aux_decl_164 t).linearMapDef_4 f ≤ S.aux_decl_164 (t + s) :=
  AuxNs4409.aux_le_lem_8313 S.m.a.G h fun _ hi => (S.aux_iff_lem_397 s).2 hi
theorem aux_lem_21349 {s : aux_sym_9450.aux_sym_87 dep} {f}
    (h : f ∈ aux_sym_9450.submoduleDef_61 S.p (aux_sym_7328 S.p) S.aux_sym_4684 S.m.a.T s) : S.AuxNs3684 s f := by
  refine Submodule.span_induction (fun x ⟨I, hI, e⟩ d => e ▸ (S.m.a.fld_1186 I d).trans
    (congrArg (fun x => S.m.a.G.π x * S.m.a.T I) (funext fun β => congrArg (d β + ·) (hI β))))
    (fun d => by simp) (fun x y _ _ hx hy d => by rw [add_mul, mul_add, hx, hy])
    (fun c x _ hx d => by rw [smul_mul_assoc, hx, mul_smul_comm]) h
private theorem aux_lem_6731 : S.AuxNs3684 0 1 := fun d => by simp
private theorem AuxNs3684.pow {s : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f) (n : ℕ) :
    S.AuxNs3684 (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact aux_lem_6731
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem AuxNs3684.aux_lem_22193 {s a : aux_sym_9450.aux_sym_384 dep → ℕ} {f} (h : S.AuxNs3684 s f) (aux_sym_8036 : s ≠ a)
    (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * f * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) = 0 :=
  AuxNs4409.aux_eq_zero_lem_22 S.m.a.G h fun _ hi hi' =>
    aux_sym_8036 (add_left_cancel (funext fun β => (((S.aux_iff_lem_397 s).2 hi) β).symm.trans (hi' β)))
variable (S)
theorem mvpoly_lem_24 (a : aux_sym_9450.aux_sym_87 dep) : S.AuxNs3684 a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1, map_one, Finsupp.coe_zero]
    exact aux_lem_6731
  | add f g hf hg =>
    rw [← one_mul (1 : aux_sym_7328 S.p), ← MvPolynomial.monomial_mul_monomial, map_mul, Finsupp.coe_add]
    exact hf.mul hg
  | single β n =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow, ← Finsupp.smul_single_one, Finsupp.coe_smul]
    exact (aux_lem_21349 (S.h.lift.aux_sym_9694 β)).pow n
theorem aux_le_lem_5694 {Q : (aux_sym_9450.aux_sym_384 dep → ℕ) → Prop} {f}
    (h : f ∈ aux_sym_9450.aux_sym_2433 S.p (aux_sym_7328 S.p) (dep := aux_sym_9450.auxDef_1572 dep) S.m.a.T Q)
    (H : Set (aux_sym_9450.aux_sym_384 dep → ℕ)) :
    (S.m.a.G.aux_sym_60 H).linearMapDef_4 f ≤ S.m.a.G.aux_sym_60 {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  show f ∈ AuxNs4409.submoduleDef_3 _ _
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact AuxNs4409.aux_le_lem_8313 S.m.a.G (S.m.a.fld_1186 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : aux_sym_9450.aux_sym_87 dep) {U : Submodule (aux_sym_7328 S.p) S.m.N.toAuxStruct26.subalgebraDef_25}
    (hU : ∀ s : aux_sym_9450.aux_sym_87 dep,
      (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) →
      aux_sym_9450.aux_decl_372 S.p a < aux_sym_9450.aux_decl_372 S.p s → ∀ f, S.AuxNs3684 s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _)
    fun β => Finset.mem_toList.2 (Finset.mem_univ β)
  beta_reduce at h
  rw [← AuxNs4409.finset_prod_eq_of_alg_hom_lem] at h
  refine (iSup₂_le ?_ : _ ≤ U) h
  intro s hs f hf
  exact hU s (AuxNs4409.aux_eq_lem_9894 hs.1) hs.2 f (aux_lem_21349 hf)
theorem mvpoly_le_lem_184 (a : aux_sym_9450.aux_sym_87 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    (S.aux_decl_164 t).linearMapDef_4 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.aux_sym_60 {d | ∃ s : aux_sym_9450.aux_sym_87 dep,
      (∀ ω, aux_sym_9450.aux_sym_10383 S.p ω s = aux_sym_9450.aux_sym_10383 S.p ω a) ∧ d ∈ S.aux_sym_13 (t + s)} := by
  show S.h.ϱ _ ∈ AuxNs4409.submoduleDef_3 (S.aux_decl_164 t) _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a 1))]
  refine add_mem (S.lead a fun s hs _ f hf => ?_) ?_
  · exact (hf.aux_decl_164 t).trans (S.m.a.G.aux_le_lem_365 fun d hd _ => ⟨s, hs, hd⟩)
  · exact ((S.mvpoly_lem_24 a).aux_decl_164 t).trans (S.m.a.G.aux_le_lem_365 fun d hd _ => ⟨a, fun _ => rfl, hd⟩)
theorem mvpoly_lem_234 (a : aux_sym_9450.aux_sym_87 dep) (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) := by
  have h := S.lead a (U := AuxNs4409.aux_sym_2280 (S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a))) (S.m.a.G.aux_sym_297 (S.aux_sym_13 t)))
    fun s _ hh f hf => AuxNs4409.aux_iff_lem_894.2 (hf.aux_lem_22193 (fun e =>
      hh.ne' (congrArg (aux_sym_9450.aux_decl_372 S.p) (DFunLike.coe_injective e))) t)
  rw [AuxNs4409.aux_iff_lem_894, mul_sub, sub_mul, sub_eq_zero] at h
  rw [h]
  exact AuxNs4409.aux_eq_lem_4240 S.m.a.G (S.mvpoly_lem_24 a) fun _ hi => (S.aux_iff_lem_397 a).2 hi
theorem mvpoly_eq_zero_lem_44 {a a' : aux_sym_9450.aux_sym_87 dep} (aux_sym_8036 : a' ≠ a)
    (h : aux_sym_9450.aux_decl_372 S.p a ≤ aux_sym_9450.aux_decl_372 S.p a') (t : aux_sym_9450.aux_sym_384 dep → ℕ) :
    S.m.a.G.aux_sym_297 (S.aux_sym_13 (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.aux_sym_297 (S.aux_sym_13 t) = 0 := by
  show S.h.ϱ _ ∈ AuxNs4409.aux_sym_2280 _ _
  rw [← sub_add_cancel (S.h.ϱ _) (S.h.μ (MvPolynomial.monomial a' 1))]
  exact add_mem (S.lead a' fun s _ hh f hf => hf.aux_lem_22193 (fun e => (h.trans_lt hh).ne'
    (congrArg (aux_sym_9450.aux_decl_372 S.p) (DFunLike.coe_injective e))) t)
    ((S.mvpoly_lem_24 a').aux_lem_22193 (fun e => aux_sym_8036 (DFunLike.coe_injective e)) t)
private def top : aux_sym_9450.aux_sym_87 dep :=
  Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.aux_sym_9563
private theorem aux_lem_578 : S.aux_decl_255 = Sub.linearMapComapDef_2 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [AuxNs2746.aux_decl_255, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [AuxNs2746.top, Finsupp.coe_equivFunOnFinite_symm]
theorem mvpoly_le_lem_74 {a : aux_sym_9450.aux_sym_87 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.aux_sym_9563) :
    Sub.linearMapComapDef_2 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.aux_decl_255 := by
  have aux_sym_7858 : MvPolynomial.monomial S.top (1 : aux_sym_7328 S.p) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le]
    exact fun β => by simpa [AuxNs2746.top] using h β
  rw [S.aux_lem_578, aux_sym_7858, map_mul, ← Sub.aux_lem_23800, Sub.aux_eq_lem_2636]
  exact ((Sub.aux_lem_23800 _).monotone_l ((Sub.aux_lem_23800 _).l_u_le ⊥)).trans (Sub.aux_lem_23800 _).l_bot.le
theorem aux_lem_20659 : S.m.a.G.AuxNs427 S.aux_decl_255 :=
  S.aux_lem_578 ▸ S.m.a.G.aux_lem_20659 (S.mvpoly_lem_24 S.top)
end AuxNs2746

end aux_sym_4249.AuxNs4096.AuxNs5507
