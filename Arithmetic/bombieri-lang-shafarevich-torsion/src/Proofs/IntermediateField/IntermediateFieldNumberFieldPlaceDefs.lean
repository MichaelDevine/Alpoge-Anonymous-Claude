import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField Filter AuxNs ENNReal
noncomputable section

structure AuxStruct286 : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  aux_sym_6638 : Tendsto J U atTop

namespace AuxStruct286
variable (σ : AuxStruct286) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) aux_sym_7787
instance : Algebra aux_sym_7787 σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I aux_sym_7787)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => aux_sym_7787) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => aux_sym_7787) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → aux_sym_7787 := Quotient.out a
def aux_decl_25 (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def aux_sym_9676 (a : ι → σ.Q) : ℝ≥0∞ := σ.aux_decl_25 fun i => aux_decl_372 fun j => σ.rep (a j) i
def aux_sym_5212 (a : σ.Q) : ℝ≥0∞ := σ.aux_decl_25 fun i => auxDef_8983 (σ.rep a i)
def AuxNs823 (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def aux_sym_270 (a : σ.Q) : Prop := (∃ D, σ.AuxNs823 a D) ∧ σ.aux_sym_5212 a = 0 ∧ σ.aux_sym_9676 ![1, a] ≠ ⊤

structure aux_sym_3628 (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  aux_sym_7916 : Over aux_sym_7787 O
  const : ∀ c, φ ⟨_, aux_sym_7916 c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def aux_sym_3628.val {σ : AuxStruct286} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (e : σ.aux_sym_3628 Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem aux_eq_lem_15725 (a : σ.Q) : ((σ.rep a : σ.I → aux_sym_7787) : σ.Q) = a := Quotient.out_eq' a
theorem aux_eq_lem_16547 (f : σ.I → aux_sym_7787) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.aux_eq_lem_15725 _)
theorem eventually_iff_lem_21 {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.aux_eq_lem_15725 a).symm.trans ((Germ.coe_eq.2 h).trans (σ.aux_eq_lem_15725 b))⟩
theorem eventually_eq_lem_4 {a : σ.Q} {f : σ.I → aux_sym_7787} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.aux_eq_lem_16547 f
theorem aux_lem_21447 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.aux_eq_lem_16547 fun _ => 1
theorem aux_lem_22072 : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.aux_eq_lem_16547 fun _ => 0
theorem aux_lem_23897 (c : aux_sym_7787) : ∀ᶠ i in σ.U, σ.rep (algebraMap aux_sym_7787 σ.Q c) i = c := σ.aux_eq_lem_16547 fun _ => c
theorem aux_lem_10383 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.eventually_eq_lem_4 (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, aux_eq_lem_15725, aux_eq_lem_15725])
theorem aux_lem_18978 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.eventually_eq_lem_4 (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, aux_eq_lem_15725, aux_eq_lem_15725])
theorem aux_lem_8840 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.eventually_eq_lem_4 (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, aux_eq_lem_15725])
theorem aux_lem_8620 (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.eventually_eq_lem_4 (f := σ.rep a ^ n) (by rw [Germ.coe_pow, aux_eq_lem_15725])
theorem eventually_iff_lem_3 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.aux_lem_22072.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.aux_eq_lem_15725 a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem aux_ne_zero_lem_1111 {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.eventually_iff_lem_3 (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem aeval_lem_41 {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ aux_sym_7787) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.aux_lem_23897 c
  | add p q hp hq => filter_upwards [hp, hq, σ.aux_lem_10383 (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.aux_lem_18978 (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem alg_hom_eventually_iff_lem (a b : σ.Q) (c : aux_sym_7787) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap aux_sym_7787 σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.aux_lem_10383 a b).and ((σ.aux_lem_18978 a b).and ((σ.aux_lem_8840 a).and
    ((σ.aux_lem_8620 a n).and ((σ.aux_lem_23897 c).and (σ.eventually_iff_lem_3 a)))))
theorem poly_eventually_eq_zero_lem (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial aux_sym_7787, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → aux_sym_7787), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.aux_eq_lem_15725 _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → aux_sym_7787)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => aux_sym_7787) i)).eval (σ.rep a i) := fun P a =>
    (σ.eventually_eq_lem_4 (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.aux_eq_lem_15725 a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => aux_sym_7787) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => aux_sym_7787) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.eventually_iff_lem_3 (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => aux_sym_7787) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => aux_sym_7787) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem aux_decl_431 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.aux_sym_6638.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def aux_sym_6583 (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem tendsto_nhds_of_nnreal_lem_5 (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.aux_sym_6583 f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [aux_sym_6583, h.limsup_eq]
theorem aux_eq_lem_283 (f : σ.I → ℝ) : σ.aux_decl_25 f = σ.aux_sym_6583 fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.aux_sym_6638.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem le_of_eventually_ennreal_lem {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.aux_sym_6583 f ≤ σ.aux_sym_6583 g := le_of_tendsto_of_tendsto (σ.tendsto_nhds_of_nnreal_lem_5 f) (σ.tendsto_nhds_of_nnreal_lem_5 g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem eq_of_ennreal_nnreal_lem_8 (f g : σ.I → ℝ≥0∞) : σ.aux_sym_6583 (fun i => f i + g i) = σ.aux_sym_6583 f + σ.aux_sym_6583 g := tendsto_nhds_unique (σ.tendsto_nhds_of_nnreal_lem_5 _)
  (by simpa only [ENNReal.add_div] using (σ.tendsto_nhds_of_nnreal_lem_5 f).add (σ.tendsto_nhds_of_nnreal_lem_5 g))
theorem eq_of_ennreal_nnreal_lem_6 {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.aux_sym_6583 (fun i => c * f i) = c * σ.aux_sym_6583 f := tendsto_nhds_unique (σ.tendsto_nhds_of_nnreal_lem_5 _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.tendsto_nhds_of_nnreal_lem_5 f) (.inr hc))
theorem eq_zero_of_ennreal_nnreal_lem {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.aux_sym_6583 (fun _ => c) = 0 := tendsto_nhds_unique (σ.tendsto_nhds_of_nnreal_lem_5 _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.aux_sym_6638) (.inr hc))
theorem le_of_eventually_lem {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.aux_decl_25 f ≤ ENNReal.ofReal q * σ.aux_decl_25 g := by
  rw [aux_eq_lem_283, aux_eq_lem_283, ← σ.eq_of_ennreal_nnreal_lem_6 ofReal_ne_top, ← σ.eq_of_ennreal_nnreal_lem_6 ofReal_ne_top, ← add_zero (σ.aux_sym_6583 fun i => .ofReal q * _),
    ← σ.eq_zero_of_ennreal_nnreal_lem (c := .ofReal C) ofReal_ne_top, ← eq_of_ennreal_nnreal_lem_8]
  refine σ.le_of_eventually_ennreal_lem (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem aux_le_lem_3051 (f g : σ.I → ℝ) : σ.aux_decl_25 (fun i => f i + g i) ≤ σ.aux_decl_25 f + σ.aux_decl_25 g := by
  rw [aux_eq_lem_283, aux_eq_lem_283, aux_eq_lem_283, ← eq_of_ennreal_nnreal_lem_8]
  exact σ.le_of_eventually_ennreal_lem (.of_forall fun i => ofReal_add_le)
theorem aux_eq_lem_10624 : σ.aux_decl_25 σ.J = 1 := (limsup_congr ((σ.aux_sym_6638.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem eventually_le_of_ennreal_lem {f : σ.I → ℝ} {c : ℝ} (h : σ.aux_decl_25 f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.aux_sym_6638.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem eq_of_eventually_lem_4 {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.aux_decl_25 f = σ.aux_decl_25 g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem eventually_eq_lem_16 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, aux_decl_372 (fun j => σ.rep ((c • a) j) i) = aux_decl_372 fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.aux_lem_18978 c (a j)).and (σ.eventually_iff_lem_3 c)).mono fun _ h =>
    (congrArg aux_decl_372 (funext h.1)).trans (aux_eq_lem_2850 _ (mt h.2.1 hc))
theorem aux_eq_lem_1261 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.aux_sym_9676 (c • a) = σ.aux_sym_9676 a := σ.eq_of_eventually_lem_4 (σ.eventually_eq_lem_16 a hc)
theorem aux_eq_lem_1115 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.aux_sym_9676 (fun p : ι × ι' => a p.1 * b p.2) = σ.aux_sym_9676 a + σ.aux_sym_9676 b := by
  rw [aux_sym_9676, σ.eq_of_eventually_lem_4 (((eventually_all.2 fun p : ι × ι' => σ.aux_lem_18978 (a p.1) (b p.2)).and ((σ.aux_ne_zero_lem_1111 ha).and
    (σ.aux_ne_zero_lem_1111 hb))).mono fun _ h => (congrArg aux_decl_372 (funext h.1)).trans (aux_eq_lem_14068 h.2.1 h.2.2)), aux_sym_9676, aux_sym_9676, aux_eq_lem_283, aux_eq_lem_283, aux_eq_lem_283,
    ← eq_of_ennreal_nnreal_lem_8]
  simp only [ofReal_add (aux_le_lem_7207 _) (aux_le_lem_7207 _)]
theorem aux_eq_zero_lem_306 (c : σ.Q) : σ.aux_sym_9676 (fun _ : ι => c) = 0 := by simp [aux_sym_9676, aux_decl_25, aux_sym_10840]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem aux_le_lem_3050 (i : ι) : O.valuation (a i) ≤ aux_sym_9734 O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem option_eq_lem_25 : ∃ o : Option ι, aux_sym_9734 O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [aux_sym_9734]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem aux_le_lem_4694 (f : O.ValueGroup → O.ValueGroup) (aux_sym_1305 : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (aux_sym_9734 O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := option_eq_lem_25 O a <;> rw [e]
  exacts [by simp [aux_sym_1305], h j]
theorem aux_eq_lem_11823 (g : Ω) (a : ι → Ω) : aux_sym_9734 O (g • a) = O.valuation g * aux_sym_9734 O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (aux_le_lem_3050 O a i) _))
    (aux_le_lem_4694 O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (aux_le_lem_3050 O (g • a) i))
end
theorem eventually_ne_zero_lem_4 (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, aux_sym_9734 O b' = aux_sym_9734 O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, aux_decl_372 (fun j => σ.rep (b' j) i) = n * aux_decl_372 fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [aux_sym_9734], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [aux_sym_10840]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (aux_le_lem_3050 O b i) n)) (aux_le_lem_4694 O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (aux_le_lem_3050 O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.aux_lem_8620 (b j) n).mono fun i e => (congrArg aux_decl_372 (funext e)).trans (aux_eq_lem_15969 _ n)⟩

theorem eventually_iff_lem_22 (B : ℕ → σ.I → aux_sym_7787 → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over aux_sym_7787 O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra aux_sym_7787 σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.aux_lem_18978 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.aux_lem_10383 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.aux_lem_23897 c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.aux_lem_8840 a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.aux_lem_18978 x y⁻¹).and (σ.aux_lem_8840 y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem eventually_iff_lem_18 (q : σ.I → aux_sym_122) : ∃ O : ValuationSubring σ.Q, Over aux_sym_7787 O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.eventually_iff_lem_22 (fun N i a => 0 < N ∧ (N : aux_sym_7787) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (aux_lem_29426 c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.aux_lem_22072.and (σ.eventually_iff_lem_3 x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.eventually_iff_lem_3 y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem eventually_iff_of_number_field_place_lem (v : σ.I → NumberField.InfinitePlace aux_sym_7787) : ∃ O : ValuationSubring σ.Q, Over aux_sym_7787 O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.eventually_iff_lem_22 (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (aux_sym_349.gen fun _ : Unit => c).F =>
        w ⟨c, aux_sym_349.aux_sym_6336 (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ aux_sym_7787), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.aux_lem_22072.and (σ.eventually_iff_lem_3 x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.eventually_iff_lem_3 y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem eventually_lt_lem {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.aux_decl_431 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem eventually_lt_lem_5 (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over aux_sym_7787 O → ∃ β, aux_sym_9734 O a ≤ O.valuation (x β) * aux_sym_9734 O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace aux_sym_7787, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : aux_sym_122, ∃ β,
        O.v N * aux_sym_9734 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * aux_sym_9734 O.1 fun j => σ.rep (b j) i := by
  have aux_sym_2417 : ∀ (O : aux_sym_122) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have aux_sym_3 : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace aux_sym_7787) c (y : ι' → aux_sym_7787), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over aux_sym_7787 O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (option_eq_lem_25 O b).imp fun o e j => (aux_le_lem_3050 O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.eventually_lt_lem (fun N i (v : NumberField.InfinitePlace aux_sym_7787) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => aux_sym_3 (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.eventually_iff_of_number_field_place_lem v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.eventually_lt_lem_5 (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => aux_sym_3 (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => aux_sym_3 N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.aux_lem_18978 (x β) (o.elim 0 b), σ.aux_lem_22072] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.eventually_lt_lem (fun N i (O : aux_sym_122) => ∃ β,
      O.v N * aux_sym_9734 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * aux_sym_9734 O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => aux_sym_2417 O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.eventually_iff_lem_18 v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.eventually_lt_lem_5 (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => aux_sym_2417 _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.aux_lem_18978 (x β) (o.elim 0 b), σ.aux_lem_22072] with i q e1 e0
      refine ⟨β, aux_le_lem_4694 _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (aux_le_lem_3050 _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    aux_sym_3 (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => aux_sym_2417 O (dvd_mul_left N' N)⟩⟩
theorem eventually_le_lem_47 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over aux_sym_7787 O → O.valuation g * aux_sym_9734 O a ^ p ≤ aux_sym_9734 O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * aux_decl_372 (fun j => σ.rep (a j) i) ≤ q * aux_decl_372 (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.eventually_ne_zero_lem_4 a p
  obtain ⟨τ', _, b', aux_sym_8407, -, aux_sym_5404⟩ := σ.eventually_ne_zero_lem_4 b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [aux_eq_lem_11823, a1, aux_sym_8407, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, aux_sym_5404, σ.eventually_eq_lem_16 a' hg, σ.aux_ne_zero_lem_1111 (smul_ne_zero hg (a2 ha)), σ.aux_lem_21447] with i t e1 e2 aux_sym_7858 n aux_sym_755
  have := log_ennreal_le_of_place_lem (b := fun j => σ.rep (b' j) i) n aux_lem_6877 0 0 N hN (by simpa only [aux_sym_755, pow_zero] using t.1)
    (by simpa only [aux_sym_755, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (aux_le_lem_7207 _) (by positivity)), aux_sym_7858, e1, e2] at this
theorem aux_sym_2097 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over aux_sym_7787 O → O.valuation g * aux_sym_9734 O a ^ p ≤ aux_sym_9734 O b ^ q) :
    p * σ.aux_sym_9676 a ≤ q * σ.aux_sym_9676 b := (σ.eventually_le_lem_47 a b ha p q hg h).elim fun _ h => by
  have := σ.le_of_eventually_lem p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (e : σ.aux_sym_3628 Ω)
theorem aux_sym_3628.aux_sym_12 (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem aux_sym_3628.aux_lem_585 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.aux_sym_12 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.aux_sym_12, ← e.aux_sym_12]))
theorem aux_sym_3628.aux_lem_530 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.aux_sym_12 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.aux_sym_12, ← e.aux_sym_12]))
theorem aux_sym_3628.aux_lem_531 {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.aux_sym_12 (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.aux_sym_12]))
theorem aux_sym_3628.alg_hom_eq_lem_71 (c : aux_sym_7787) : e.val (algebraMap aux_sym_7787 Ω c) = algebraMap aux_sym_7787 σ.Q c :=
  (e.aux_sym_12 ⟨_, e.aux_sym_7916 c⟩).trans (e.const c)
theorem aux_sym_3628.aux_lem_2587 {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.aux_sym_12 ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem aux_sym_3628.aux_sym_63 {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.aux_lem_585 m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.aux_sym_12 1).trans (map_one _)
theorem aux_sym_3628.alg_hom_iff_lem_32 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : aux_sym_7787) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap aux_sym_7787 σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.aux_lem_530 ha hb, e.aux_lem_585 ha hb, by rw [Algebra.smul_def, e.aux_lem_585 (e.aux_sym_7916 c) ha, e.alg_hom_eq_lem_71], e.aux_lem_2587 ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.aux_sym_63 h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.aux_lem_585 ha (pow_mem hb n), e.aux_lem_531 hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.aux_lem_585 ha (pow_mem m n), e.aux_lem_531 m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem aux_sym_3628.aux_sym_10227 {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ aux_sym_7787) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.aux_sym_7916 c, e.alg_hom_eq_lem_71 c⟩
  | add p q hp hq => rw [map_add, map_add, e.aux_lem_530 hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.aux_lem_585 hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem aux_sym_3628.aux_lem_83 (E : IntermediateField aux_sym_7787 Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[aux_sym_7787] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.aux_sym_12 ⟨a, h a a.2⟩).symm⟩
theorem aux_sym_3628.comp (O : ValuationSubring σ.Q) (hO : Over aux_sym_7787 O) : ∃ O' : ValuationSubring Ω, Over aux_sym_7787 O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.aux_sym_12 b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.aux_sym_12 ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.aux_sym_63 ((e.aux_lem_2587 ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.aux_sym_7916 c, e.alg_hom_eq_lem_71 c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.aux_sym_63 hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.aux_lem_2587 ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.aux_lem_585 ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end AuxStruct286

end
end aux_sym_10583
