import Proofs.MvPolynomial.MvpolyMatrixDet30
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701.MvpolyMatrixNs53
theorem aux_sym_4595 {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem aux_lem_32432 {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem aux_lem_33221 (h : x ≠ 0) : aux_sym_6129 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem eq_of_complex_lem_564 (c : ℂ) (x y : E N) : aux_sym_6129 (c • x) y = star c * aux_sym_6129 x y := by rw [aux_sym_6129, star_smul, smul_dotProduct]; rfl
theorem eq_of_complex_lem_1062 (c : ℂ) (x y : E N) : aux_sym_6129 x (c • y) = c * aux_sym_6129 x y := by rw [aux_sym_6129, dotProduct_smul]; rfl
theorem aux_eq_lem_15390 (x x' y : E N) : aux_sym_6129 (x + x') y = aux_sym_6129 x y + aux_sym_6129 x' y := by rw [aux_sym_6129, star_add, add_dotProduct]; rfl
theorem aux_eq_lem_16447 (x y y' : E N) : aux_sym_6129 x (y + y') = aux_sym_6129 x y + aux_sym_6129 x y' := by rw [aux_sym_6129, dotProduct_add]; rfl
theorem aux_eq_lem_2125 (x z : E N) : aux_sym_3763 x *ᵥ z = (aux_sym_6129 x z / aux_sym_6129 x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / aux_sym_6129 x x * z j = (∑ j, star (x j) * z j) / aux_sym_6129 x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem aux_sym_215 (h : x' ≠ 0) (e : aux_sym_3763 x' = aux_sym_3763 x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := aux_eq_lem_2125 x' x'
  rw [div_self (aux_lem_33221 h), one_smul, e, aux_eq_lem_2125] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem eq_of_complex_lem_852 (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : aux_sym_3763 (c • x) = aux_sym_3763 x := by
  ext i j
  have := aux_lem_33221 h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / aux_sym_6129 (c • x) (c • x) = x i * star (x j) / aux_sym_6129 x x
  rw [eq_of_complex_lem_564, eq_of_complex_lem_1062, star_mul']
  field_simp
theorem continuous_lem_201 {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => aux_sym_6129 (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def aux_sym_297 (x : E N) : Fin N → Fin N → ℂ := aux_sym_3763 x
theorem continuous_lem_35 (h : x ≠ 0) : ContinuousAt aux_sym_297 x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (continuous_lem_201 continuousAt_id continuousAt_id) (aux_lem_33221 h)
theorem of_norm_lem_46 {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => aux_sym_6129 (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem eq_of_complex_lem_139 (x z w w' : E N) (c : ℂ) : complexDef_530 x z (c • w + w') = star c * complexDef_530 x z w + complexDef_530 x z w' := by
  simp only [complexDef_530, aux_eq_lem_15390, eq_of_complex_lem_564]
  ring
theorem complex_deriv_eq_zero_lem_5 {p : E n → E N} {y : E n} (h : ∀ l, complexDef_530 x z (aux_decl_36 p y l) = 0) (u : E n) : complexDef_530 x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => complexDef_530 x z w = 0) (fun a b ha hb => ?_) (by simp [complexDef_530, aux_sym_6129]) fun l _ => ?_
  · rw [← one_smul ℂ a, eq_of_complex_lem_139, ha, hb, mul_zero, add_zero]
  · have := eq_of_complex_lem_139 x z (aux_decl_36 p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [complexDef_530, aux_sym_6129])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => complexDef_530 x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => complexDef_530 x z (W l), fun a b => funext fun l => by
    simp only [complexDef_530, aux_eq_lem_16447, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [complexDef_530, eq_of_complex_lem_1062, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def AuxNs297 (G : J → aux_sym_7951 N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → aux_sym_3763 x = a → aux_sym_3763 z = b → ∀ w, aux_sym_3888 G x w = 0 → complexDef_530 x z w = 0
theorem aux_iff_lem_575 {G : J → aux_sym_7951 N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    AuxNs297 G (aux_sym_3763 x) (aux_sym_3763 z) ↔ ∀ w, aux_sym_3888 G x w = 0 → complexDef_530 x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := aux_sym_215 a e
  obtain ⟨c', -, rfl⟩ := aux_sym_215 b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [aux_sym_3888, aux_sym_4595 (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := aux_lem_33221 x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [complexDef_530, eq_of_complex_lem_564, eq_of_complex_lem_1062]
  field_simp

theorem aux_decl_367 (fl : complexAnalyticDerivDef_6) (aux_sym_6360 : detComplexDerivDef_2) {G : E k → J → aux_sym_7951 N} {Ω D O l L P} (g : AuxNs1349 (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : auxDef_8270 (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, AuxNs297 (G s) (aux_sym_3763 (P (q.1, s))) (aux_sym_3763 (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have aux_sym_4206 := g.fld_601.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.aux_sym_5420 (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have aux_sym_4166 : ∀ x z : E N, x ≠ 0 → complexDef_530 x z x = 0 ∧ complexDef_530 x x z = 0 := fun x z h => by
    have := aux_lem_33221 h
    constructor <;> rw [complexDef_530] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := aux_sym_6360 n k
    (fun q l => complexDef_530 (P (q.1, s)) (P (q.2.2, q.2.1)) (aux_decl_36 (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds aux_sym_4206 (prod_mem_nhds (g.fld_601.2.2.mem_nhds hs) aux_sym_4206)) fun q hq => by
      have a2 := g.aux_sym_5420 (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have aux_sym_10146 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => aux_decl_36 (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := aux_lem_33221 (ne _ hq.1 s hs)
        simp only [complexDef_530, div_eq_mul_inv]
        exact ((of_norm_lem_46 aux_sym_10146 c2).mul ((of_norm_lem_46 c1 c1).inv i0)).sub
          (((of_norm_lem_46 c1 c2).mul (of_norm_lem_46 aux_sym_10146 c1)).mul (((of_norm_lem_46 c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (aux_decl_36 (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset aux_sym_4206 fun y a => funext fun l => (aux_sym_4166 _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (aux_decl_36 (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => complexDef_530 (P (y₀, s)) (P (y', s)) (aux_decl_36 (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact complex_deriv_eq_zero_lem_5 (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [complexDef_530, aux_sym_6129])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (aux_sym_10106 _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(aux_sym_10106 q a).1, (aux_sym_10106 q a).2.1, (aux_sym_10106 q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [aux_iff_lem_575 hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (aux_sym_10106 q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [eq_of_complex_lem_139, (aux_sym_4166 _ _ (ne _ a.2.1 s hs)).1, complex_deriv_eq_zero_lem_5 (congrFun h), mul_zero, add_zero]

theorem aux_sym_9726 {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → aux_sym_7951 N} (aux_sym_425 : aux_sym_7646.aux_decl_738 n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ aux_decl_194 (G s), aux_sym_3763 x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ aux_decl_194 (G t), aux_sym_3763 x ∈ A := by
  have aux_sym_6170 := aux_sym_425.isOpen.mem_nhds hs
  filter_upwards [aux_sym_6170, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → aux_sym_3763 x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((continuous_lem_35 x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((aux_lem_32432 (mem_of_superset aux_sym_6170 fun t a => aux_sym_425.form t a j) (fun α => (aux_sym_425.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t h_step_23122 ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← eq_of_complex_lem_852 hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [aux_sym_4595 (aux_sym_425.form t h_step_23122 j), hx.2 j, mul_zero]

section
theorem aux_decl_377 {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem aux_sym_3679 {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (h_step_41229 : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (aux_sym_5027 : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (aux_sym_10587 : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have aux_sym_2887 := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s aux_sym_2887 y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 h_step_41229
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, aux_sym_9368⟩ := al s aux_sym_2887 x ⟨hx.1, hx.2.1⟩
      obtain ⟨aux_sym_7014, aux_sym_619⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, aux_sym_7014⟩).1 (by rwa [aux_sym_9368, aux_sym_619])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s aux_sym_2887 x ⟨hx.1, hx.2.1⟩).2, ← (al s aux_sym_2887 x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [aux_sym_5027] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem h_step_41229 (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (aux_sym_10587 (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t aux_sym_1323.2.2 _ aux_sym_1492.2).1.1, aux_sym_4257⟩, by have := (rel _ aux_sym_1323 _ aux_sym_1492).2 rfl; rwa [(al s aux_sym_2887 x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨aux_sym_1323, aux_sym_1492, -, aux_sym_9620⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s aux_sym_2887 _ aux_sym_1323.2.1).1.1, aux_sym_9620⟩, ?_⟩
    have := (rel _ aux_sym_1323 _ aux_sym_1492).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' aux_sym_1323.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → aux_sym_7951 N} {Z : E k → AuxNs6851 n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem aux_sym_10990 (fl : complexAnalyticDerivDef_6) (ge : complexDef_130) (gc : continuousDef_27) (aux_sym_6360 : detComplexDerivDef_2) (aux_sym_425 : aux_sym_7646.aux_decl_738 n d a b U G)
    (pj : ∀ t ∈ U, AuxNs244 d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      AuxNs297 (G s) x z → AuxNs297 (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, AuxNs297 (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, AuxNs297 (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : AuxStruct121 n (Z s).M) (c : ∀ t ∈ O, AuxStruct121 n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ complexDerivDef_28 c₀ ∧ (∀ t h, complexDerivDef_28 (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ AuxNs297 (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        aux_sym_5591 (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ aux_sym_5591 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ aux_decl_194 (G q.2)) ∧ aux_sym_6129 (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, aux_sym_2887, h_step_10270, g2⟩ := ge n N k d a b J U G aux_sym_425 s hs x₀ h₀
  obtain ⟨aux_sym_3206, aux_sym_10172⟩ := g.aux_sym_1139 s aux_sym_2887 x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at aux_sym_3206 aux_sym_10172
  obtain ⟨A, h_step_37086, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, aux_sym_3206⟩
  choose c c1 c2 aux_sym_10146 using fun t (h : t ∈ O) => ch t h (aux_sym_425.form t (h_step_10270 h)) _ (ε t) (pj t (h_step_10270 h)).lines
  have aux_sym_4960 : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = aux_sym_297 (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (aux_sym_10146 t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, aux_sym_7098⟩ := aux_sym_4960 s aux_sym_2887 y₀ aux_sym_3206
  obtain rfl : x = (c s aux_sym_2887).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [aux_sym_7098, aux_sym_10172]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256⟩ := aux_decl_367 fl aux_sym_6360 g (aux_sym_425.form s hs) aux_sym_3206 aux_sym_2887
    (by have := (aux_sym_10146 s aux_sym_2887 _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have aux_sym_4206 := g.fld_601.2.1.mem_nhds aux_sym_3206
  have h_step_47800 := g.fld_601.2.2.mem_nhds aux_sym_2887
  have aux_sym_6792 := (g.aux_sym_5420 (y₀, s) ⟨aux_sym_3206, aux_sym_2887⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ aux_sym_3206 s aux_sym_2887).1.1.1
  have aux_sym_5078 : ContinuousAt (fun q => aux_sym_297 (P q)) (y₀, s) := (continuous_lem_35 P0).comp aux_sym_6792
  have aux_sym_2139 := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [aux_sym_7098]
    refine aux_sym_3679 (M := fun t => range (ε t)) (Q := fun q => aux_sym_297 (P q)) (A := A) (f := f) h_step_37086 cf aux_sym_4206 h_step_47800 h2
      (h1.mem_nhds h3) aux_sym_5078 aux_sym_2139 h4 ?_ (fun t h y m => ?_) h7 h_step_21241 h_step_256
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := aux_sym_10146 t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => aux_sym_3763 (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, aux_sym_9222⟩ := aux_sym_4960 t h y m
      exact ⟨⟨⟨_, aux_sym_9222⟩, aux_sym_9222 ▸ (c2 t h).le t1⟩, (congrArg f aux_sym_9222).symm.trans ((aux_sym_10146 t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have aux_sym_8753 : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := aux_sym_2139.prodMk continuousAt_snd
  have aux_sym_10939 : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (aux_sym_297 (P (q.1, s))) (aux_sym_297 (P (φ q, q.2))) < δ ∧
      aux_sym_6129 (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds aux_sym_4206 h_step_47800)) (inter_mem (aux_sym_2139.preimage_mem_nhds (h4.symm ▸ aux_sym_4206)) (inter_mem
      (((aux_sym_5078.comp_of_eq u1 rfl).dist (aux_sym_5078.comp_of_eq aux_sym_8753 aux_sym_10939)).eventually_lt_const (by simpa [h4] using δ0))
      ((continuous_lem_201 (aux_sym_6792.comp_of_eq u1 rfl) (aux_sym_6792.comp_of_eq aux_sym_8753 aux_sym_10939)).eventually_ne (by simpa [h4] using aux_lem_33221 P0))))
  have hc := fun t h => ((pj t (h_step_10270 h)).aux_sym_5811 (c t h)).2 fun x m => ⟨_, (aux_sym_10146 t h x m).2.2⟩
  refine ⟨_, O, c s aux_sym_2887, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s aux_sym_2887, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := interior_subset m
  obtain ⟨t1, -, aux_sym_9222⟩ := aux_sym_4960 t aux_sym_4257 _ aux_sym_9620
  obtain ⟨r1, -, aux_sym_1252⟩ := aux_sym_4960 s aux_sym_2887 y aux_sym_1492
  refine ⟨aux_sym_4257, ⟨(c1 s aux_sym_2887).ge aux_sym_1492, (c1 t aux_sym_4257).ge aux_sym_9620, (aux_sym_10106 _ aux_sym_1323).1, (aux_sym_10106 _ aux_sym_1323).2.1⟩, ?_, (aux_sym_10146 t aux_sym_4257 _ t1).2.2, (aux_sym_10146 s aux_sym_2887 _ r1).2.2,
    g.aux_sym_5420 _ ⟨aux_sym_9620, aux_sym_4257⟩, mem_of_superset ((g.fld_601.2.1.prod g.fld_601.2.2).mem_nhds ⟨aux_sym_9620, aux_sym_4257⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, aux_sym_3922⟩
  rw [aux_sym_9222, aux_sym_1252]
  exact ⟨aux_sym_4065, (h7 _ ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ _ ⟨(aux_sym_10106 _ aux_sym_1323).2.2, aux_sym_9620⟩).2 rfl⟩
end aux_sym_7646.aux_sym_8701.MvpolyMatrixNs53
namespace aux_sym_7646.aux_sym_8701

open MvpolyMatrixNs53 in
theorem aux_lem_17865 : complexAnalyticDerivDef_6 → complexAnalyticEventuallyDef_16 → complexDef_130 → continuousDef_27 → detComplexDerivDef_2 → eventuallyNhdsCompactDef → auxDef_3964 := by
  intro fl _ ge gc aux_sym_6360 nb n N k d a b J _ U G Z ε aux_sym_425 pj s hs
  classical
  have key := aux_sym_10990 fl ge gc aux_sym_6360 aux_sym_425 pj hs
  have aux_sym_6170 := aux_sym_425.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (AuxNs297 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_step_37086 h => by
      filter_upwards [aux_sym_6170, aux_sym_9726 aux_sym_425 hs A h_step_37086 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t h_step_23122 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t h_step_23122).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 aux_sym_10106 h7 using fun x => (key x).2 δ δ0
  have aux_sym_10648 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_step_45498, aux_sym_8799⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (aux_sym_10648 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and aux_sym_6170))
  choose e he using fun t : W => MvpolyMatrixNs53.aux_decl_377 _ (MvpolyMatrixNs53.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (MvpolyMatrixNs53.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ AuxNs297 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have aux_sym_1771 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((aux_sym_10106 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (aux_sym_10648 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, h_step_45498, aux_sym_8799, fun t m => (hW m).2.2, fun t => (aux_sym_1771 t).homeoOfEquivCompactToT2, fun x t aux_sym_8043 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW aux_sym_8043).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_step_45498), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (aux_sym_10106 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, aux_sym_8043⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).aux_sym_5811 _]
  · obtain ⟨ht, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h7 x₀ _ _ r.1
    have q : (aux_sym_1771 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ aux_sym_1492
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv aux_sym_1323.2.1, aux_sym_4257⟩

end aux_sym_7646.aux_sym_8701
