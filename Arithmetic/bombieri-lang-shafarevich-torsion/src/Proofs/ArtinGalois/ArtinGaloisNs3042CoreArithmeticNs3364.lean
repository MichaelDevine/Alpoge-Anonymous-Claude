import Proofs.WittSubspace.ArtinGaloisNs3042WittSubspaceNs766
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField Filter PolynomialRingsNs ENNReal
noncomputable section

structure CoreArithmeticNs3364 : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  tendsto_eq_lem_376 : Tendsto J U atTop

namespace CoreArithmeticNs3364
variable (σ : CoreArithmeticNs3364) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) ArtinGaloisStruct462
instance : Algebra ArtinGaloisStruct462 σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I ArtinGaloisStruct462)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → ArtinGaloisStruct462 := Quotient.out a
def convexMeasureDef_2 (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def artinGaloisDef_1432 (a : ι → σ.Q) : ℝ≥0∞ := σ.convexMeasureDef_2 fun i => affineHeight fun j => σ.rep (a j) i
def matrix_linear_ne_zero_lem_412 (a : σ.Q) : ℝ≥0∞ := σ.convexMeasureDef_2 fun i => absDef_368 (σ.rep a i)
def PolynomialRingsDegreesNs (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def ConvexMeasurePermNs (a : σ.Q) : Prop := (∃ D, σ.PolynomialRingsDegreesNs a D) ∧ σ.matrix_linear_ne_zero_lem_412 a = 0 ∧ σ.artinGaloisDef_1432 ![1, a] ≠ ⊤

structure ArtinGaloisNs1088 (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  matrix_linear_mem_lem_1994 : Over ArtinGaloisStruct462 O
  const : ∀ c, φ ⟨_, matrix_linear_mem_lem_1994 c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def ArtinGaloisNs1088.val {σ : CoreArithmeticNs3364} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (e : σ.ArtinGaloisNs1088 Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem artin_galois_eventually_lem_144 (a : σ.Q) : ((σ.rep a : σ.I → ArtinGaloisStruct462) : σ.Q) = a := Quotient.out_eq' a
theorem artin_galois_iff_lem_880 (f : σ.I → ArtinGaloisStruct462) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.artin_galois_eventually_lem_144 _)
theorem combinatorics_graph_iff_lem_408 {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.artin_galois_eventually_lem_144 a).symm.trans ((Germ.coe_eq.2 h).trans (σ.artin_galois_eventually_lem_144 b))⟩
theorem combinatorics_graph_iff_lem_24 {a : σ.Q} {f : σ.I → ArtinGaloisStruct462} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.artin_galois_iff_lem_880 f
theorem artin_galois_eventually_lem_120 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.artin_galois_iff_lem_880 fun _ => 1
theorem combinatorics_graph_eventually_lem_28 : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.artin_galois_iff_lem_880 fun _ => 0
theorem artin_galois_eventually_lem_128 (c : ArtinGaloisStruct462) : ∀ᶠ i in σ.U, σ.rep (algebraMap ArtinGaloisStruct462 σ.Q c) i = c := σ.artin_galois_iff_lem_880 fun _ => c
theorem artin_galois_eventually_lem_68 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.combinatorics_graph_iff_lem_24 (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, artin_galois_eventually_lem_144, artin_galois_eventually_lem_144])
theorem combinatorics_graph_eventually_lem_20 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.combinatorics_graph_iff_lem_24 (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, artin_galois_eventually_lem_144, artin_galois_eventually_lem_144])
theorem artin_galois_eventually_lem_58 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.combinatorics_graph_iff_lem_24 (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, artin_galois_eventually_lem_144])
theorem artin_galois_eventually_lem_54 (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.combinatorics_graph_iff_lem_24 (f := σ.rep a ^ n) (by rw [Germ.coe_pow, artin_galois_eventually_lem_144])
theorem abs_iff_lem_24 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.combinatorics_graph_eventually_lem_28.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.artin_galois_eventually_lem_144 a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem combinatorics_graph_eventually_lem_42 {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.abs_iff_lem_24 (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem artin_galois_eventually_of_mvpoly_poly_lem_8 {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ ArtinGaloisStruct462) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.artin_galois_eventually_lem_128 c
  | add p q hp hq => filter_upwards [hp, hq, σ.artin_galois_eventually_lem_68 (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.combinatorics_graph_eventually_lem_20 (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem artin_galois_iff_lem_80 (a b : σ.Q) (c : ArtinGaloisStruct462) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap ArtinGaloisStruct462 σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.artin_galois_eventually_lem_68 a b).and ((σ.combinatorics_graph_eventually_lem_20 a b).and ((σ.artin_galois_eventually_lem_58 a).and
    ((σ.artin_galois_eventually_lem_54 a n).and ((σ.artin_galois_eventually_lem_128 c).and (σ.abs_iff_lem_24 a)))))
theorem poly_deriv_supp_eventually_lem (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial ArtinGaloisStruct462, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → ArtinGaloisStruct462), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.artin_galois_eventually_lem_144 _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → ArtinGaloisStruct462)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i)).eval (σ.rep a i) := fun P a =>
    (σ.combinatorics_graph_iff_lem_24 (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.artin_galois_eventually_lem_144 a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.abs_iff_lem_24 (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem prod_eq_lem_8 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.tendsto_eq_lem_376.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def tendstoDef_22 (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem tendsto_eq_lem_198 (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.tendstoDef_22 f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [tendstoDef_22, h.limsup_eq]
theorem artin_galois_eventually_lem_6 (f : σ.I → ℝ) : σ.convexMeasureDef_2 f = σ.tendstoDef_22 fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.tendsto_eq_lem_376.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem artin_galois_le_lem_2786 {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.tendstoDef_22 f ≤ σ.tendstoDef_22 g := le_of_tendsto_of_tendsto (σ.tendsto_eq_lem_198 f) (σ.tendsto_eq_lem_198 g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem artin_galois_ne_lem_140 (f g : σ.I → ℝ≥0∞) : σ.tendstoDef_22 (fun i => f i + g i) = σ.tendstoDef_22 f + σ.tendstoDef_22 g := tendsto_nhds_unique (σ.tendsto_eq_lem_198 _)
  (by simpa only [ENNReal.add_div] using (σ.tendsto_eq_lem_198 f).add (σ.tendsto_eq_lem_198 g))
theorem tendsto_eq_zero_lem_6 {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.tendstoDef_22 (fun i => c * f i) = c * σ.tendstoDef_22 f := tendsto_nhds_unique (σ.tendsto_eq_lem_198 _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.tendsto_eq_lem_198 f) (.inr hc))
theorem artin_galois_eq_zero_lem_444 {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.tendstoDef_22 (fun _ => c) = 0 := tendsto_nhds_unique (σ.tendsto_eq_lem_198 _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.tendsto_eq_lem_376) (.inr hc))
theorem artin_galois_le_lem_10 {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.convexMeasureDef_2 f ≤ ENNReal.ofReal q * σ.convexMeasureDef_2 g := by
  rw [artin_galois_eventually_lem_6, artin_galois_eventually_lem_6, ← σ.tendsto_eq_zero_lem_6 ofReal_ne_top, ← σ.tendsto_eq_zero_lem_6 ofReal_ne_top, ← add_zero (σ.tendstoDef_22 fun i => .ofReal q * _),
    ← σ.artin_galois_eq_zero_lem_444 (c := .ofReal C) ofReal_ne_top, ← artin_galois_ne_lem_140]
  refine σ.artin_galois_le_lem_2786 (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem artin_galois_le_lem_1050 (f g : σ.I → ℝ) : σ.convexMeasureDef_2 (fun i => f i + g i) ≤ σ.convexMeasureDef_2 f + σ.convexMeasureDef_2 g := by
  rw [artin_galois_eventually_lem_6, artin_galois_eventually_lem_6, artin_galois_eventually_lem_6, ← artin_galois_ne_lem_140]
  exact σ.artin_galois_le_lem_2786 (.of_forall fun i => ofReal_add_le)
theorem artin_galois_eventually_lem_118 : σ.convexMeasureDef_2 σ.J = 1 := (limsup_congr ((σ.tendsto_eq_lem_376.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem artin_galois_eventually_lem {f : σ.I → ℝ} {c : ℝ} (h : σ.convexMeasureDef_2 f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.tendsto_eq_lem_376.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem artin_galois_eventually_lem_74 {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.convexMeasureDef_2 f = σ.convexMeasureDef_2 g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem artin_galois_eventually_lem_38 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, affineHeight (fun j => σ.rep ((c • a) j) i) = affineHeight fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.combinatorics_graph_eventually_lem_20 c (a j)).and (σ.abs_iff_lem_24 c)).mono fun _ h =>
    (congrArg affineHeight (funext h.1)).trans (witt_subspace_eq_lem_554 _ (mt h.2.1 hc))
theorem artin_galois_ne_zero_lem_64 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.artinGaloisDef_1432 (c • a) = σ.artinGaloisDef_1432 a := σ.artin_galois_eventually_lem_74 (σ.artin_galois_eventually_lem_38 a hc)
theorem artin_galois_eq_lem_646 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.artinGaloisDef_1432 (fun p : ι × ι' => a p.1 * b p.2) = σ.artinGaloisDef_1432 a + σ.artinGaloisDef_1432 b := by
  rw [artinGaloisDef_1432, σ.artin_galois_eventually_lem_74 (((eventually_all.2 fun p : ι × ι' => σ.combinatorics_graph_eventually_lem_20 (a p.1) (b p.2)).and ((σ.combinatorics_graph_eventually_lem_42 ha).and
    (σ.combinatorics_graph_eventually_lem_42 hb))).mono fun _ h => (congrArg affineHeight (funext h.1)).trans (witt_subspace_eq_lem_3026 h.2.1 h.2.2)), artinGaloisDef_1432, artinGaloisDef_1432, artin_galois_eventually_lem_6, artin_galois_eventually_lem_6, artin_galois_eventually_lem_6,
    ← artin_galois_ne_lem_140]
  simp only [ofReal_add (witt_subspace_le_lem_930 _) (witt_subspace_le_lem_930 _)]
theorem val_eq_zero_lem (c : σ.Q) : σ.artinGaloisDef_1432 (fun _ : ι => c) = 0 := by simp [artinGaloisDef_1432, convexMeasureDef_2, log_height_abs_eq_zero_lem_2]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem val_exists_lem_64 (i : ι) : O.valuation (a i) ≤ valDef_34 O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem val_abs_eq_lem_8 : ∃ o : Option ι, valDef_34 O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [valDef_34]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem artin_galois_le_of_val_lem_2 (f : O.ValueGroup → O.ValueGroup) (linear_recurrence_eq_lem_96 : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (valDef_34 O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := val_abs_eq_lem_8 O a <;> rw [e]
  exacts [by simp [linear_recurrence_eq_lem_96], h j]
theorem val_eventually_lem_6 (g : Ω) (a : ι → Ω) : valDef_34 O (g • a) = O.valuation g * valDef_34 O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (val_exists_lem_64 O a i) _))
    (artin_galois_le_of_val_lem_2 O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (val_exists_lem_64 O (g • a) i))
end
theorem ArtinGaloisStruct116 (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, valDef_34 O b' = valDef_34 O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, affineHeight (fun j => σ.rep (b' j) i) = n * affineHeight fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [valDef_34], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [log_height_abs_eq_zero_lem_2]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (val_exists_lem_64 O b i) n)) (artin_galois_le_of_val_lem_2 O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (val_exists_lem_64 O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.artin_galois_eventually_lem_54 (b j) n).mono fun i e => (congrArg affineHeight (funext e)).trans (witt_subspace_eq_lem_3438 _ n)⟩

theorem val_iff_lem_406 (B : ℕ → σ.I → ArtinGaloisStruct462 → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra ArtinGaloisStruct462 σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.combinatorics_graph_eventually_lem_20 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.artin_galois_eventually_lem_68 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.artin_galois_eventually_lem_128 c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.artin_galois_eventually_lem_58 a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.combinatorics_graph_eventually_lem_20 x y⁻¹).and (σ.artin_galois_eventually_lem_58 y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem artin_galois_eventually_of_val_lem (q : σ.I → WittSubspaceNs26) : ∃ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.val_iff_lem_406 (fun N i a => 0 < N ∧ (N : ArtinGaloisStruct462) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (core_arithmetic_ne_zero_lem_692 c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.combinatorics_graph_eventually_lem_28.and (σ.abs_iff_lem_24 x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.abs_iff_lem_24 y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem artin_galois_eventually_of_inf_place_val_lem (v : σ.I → NumberField.InfinitePlace ArtinGaloisStruct462) : ∃ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.val_iff_lem_406 (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (WittSubspaceNs70.gen fun _ : Unit => c).F =>
        w ⟨c, WittSubspaceNs70.witt_subspace_mem_lem_370 (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ ArtinGaloisStruct462), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.combinatorics_graph_eventually_lem_28.and (σ.abs_iff_lem_24 x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.abs_iff_lem_24 y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem artin_galois_eventually_lem_30 {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.prod_eq_lem_8 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem artin_galois_eventually_lem_94 (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O → ∃ β, valDef_34 O a ≤ O.valuation (x β) * valDef_34 O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace ArtinGaloisStruct462, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : WittSubspaceNs26, ∃ β,
        O.v N * valDef_34 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * valDef_34 O.1 fun j => σ.rep (b j) i := by
  have supp_coeff_eq_lem_2 : ∀ (O : WittSubspaceNs26) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have polynomial_rings_eq_lem : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace ArtinGaloisStruct462) c (y : ι' → ArtinGaloisStruct462), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over ArtinGaloisStruct462 O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (val_abs_eq_lem_8 O b).imp fun o e j => (val_exists_lem_64 O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.artin_galois_eventually_lem_30 (fun N i (v : NumberField.InfinitePlace ArtinGaloisStruct462) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => polynomial_rings_eq_lem (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.artin_galois_eventually_of_inf_place_val_lem v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.artin_galois_eventually_lem_94 (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => polynomial_rings_eq_lem (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => polynomial_rings_eq_lem N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.combinatorics_graph_eventually_lem_20 (x β) (o.elim 0 b), σ.combinatorics_graph_eventually_lem_28] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.artin_galois_eventually_lem_30 (fun N i (O : WittSubspaceNs26) => ∃ β,
      O.v N * valDef_34 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * valDef_34 O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => supp_coeff_eq_lem_2 O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.artin_galois_eventually_of_val_lem v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.artin_galois_eventually_lem_94 (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => supp_coeff_eq_lem_2 _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.combinatorics_graph_eventually_lem_20 (x β) (o.elim 0 b), σ.combinatorics_graph_eventually_lem_28] with i q e1 e0
      refine ⟨β, artin_galois_le_of_val_lem_2 _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (val_exists_lem_64 _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    polynomial_rings_eq_lem (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => supp_coeff_eq_lem_2 O (dvd_mul_left N' N)⟩⟩
theorem artin_galois_eventually_of_val_lem_2 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O → O.valuation g * valDef_34 O a ^ p ≤ valDef_34 O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * affineHeight (fun j => σ.rep (a j) i) ≤ q * affineHeight (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.ArtinGaloisStruct116 a p
  obtain ⟨τ', _, b', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516⟩ := σ.ArtinGaloisStruct116 b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [val_eventually_lem_6, a1, mvpoly_poly_eq_lem_1986, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, polynomial_rings_eq_lem_3516, σ.artin_galois_eventually_lem_38 a' hg, σ.combinatorics_graph_eventually_lem_42 (smul_ne_zero hg (a2 ha)), σ.artin_galois_eventually_lem_120] with i t e1 e2 matrix_linear_eq_lem_9940 n matrix_linear_eq_lem_662
  have := abs_exists_of_inf_place_lem (b := fun j => σ.rep (b' j) i) n witt_subspace_ne_zero_lem_70 0 0 N hN (by simpa only [matrix_linear_eq_lem_662, pow_zero] using t.1)
    (by simpa only [matrix_linear_eq_lem_662, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (witt_subspace_le_lem_930 _) (by positivity)), matrix_linear_eq_lem_9940, e1, e2] at this
theorem artin_galois_le_of_val_lem {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over ArtinGaloisStruct462 O → O.valuation g * valDef_34 O a ^ p ≤ valDef_34 O b ^ q) :
    p * σ.artinGaloisDef_1432 a ≤ q * σ.artinGaloisDef_1432 b := (σ.artin_galois_eventually_of_val_lem_2 a b ha p q hg h).elim fun _ h => by
  have := σ.artin_galois_le_lem_10 p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (e : σ.ArtinGaloisNs1088 Ω)
theorem ArtinGaloisNs1088.matrix_linear_eq_lem_10 (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem ArtinGaloisNs1088.artin_galois_mem_lem_24 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.matrix_linear_eq_lem_10 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.matrix_linear_eq_lem_10, ← e.matrix_linear_eq_lem_10]))
theorem ArtinGaloisNs1088.artin_galois_mem_lem_22 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.matrix_linear_eq_lem_10 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.matrix_linear_eq_lem_10, ← e.matrix_linear_eq_lem_10]))
theorem ArtinGaloisNs1088.artin_galois_eq_zero_lem_8 {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.matrix_linear_eq_lem_10 (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.matrix_linear_eq_lem_10]))
theorem ArtinGaloisNs1088.val_iff_lem_102 (c : ArtinGaloisStruct462) : e.val (algebraMap ArtinGaloisStruct462 Ω c) = algebraMap ArtinGaloisStruct462 σ.Q c :=
  (e.matrix_linear_eq_lem_10 ⟨_, e.matrix_linear_mem_lem_1994 c⟩).trans (e.const c)
theorem ArtinGaloisNs1088.val_iff_lem_56 {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.matrix_linear_eq_lem_10 ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem ArtinGaloisNs1088.abs_ne_zero_lem {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.artin_galois_mem_lem_24 m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.matrix_linear_eq_lem_10 1).trans (map_one _)
theorem ArtinGaloisNs1088.val_mem_lem_42 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : ArtinGaloisStruct462) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap ArtinGaloisStruct462 σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.artin_galois_mem_lem_22 ha hb, e.artin_galois_mem_lem_24 ha hb, by rw [Algebra.smul_def, e.artin_galois_mem_lem_24 (e.matrix_linear_mem_lem_1994 c) ha, e.val_iff_lem_102], e.val_iff_lem_56 ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.abs_ne_zero_lem h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.artin_galois_mem_lem_24 ha (pow_mem hb n), e.artin_galois_eq_zero_lem_8 hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.artin_galois_mem_lem_24 ha (pow_mem m n), e.artin_galois_eq_zero_lem_8 m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem ArtinGaloisNs1088.mvpoly_poly_mem_lem_304 {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ ArtinGaloisStruct462) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.matrix_linear_mem_lem_1994 c, e.val_iff_lem_102 c⟩
  | add p q hp hq => rw [map_add, map_add, e.artin_galois_mem_lem_22 hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.artin_galois_mem_lem_24 hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem ArtinGaloisNs1088.artin_galois_eq_lem_14 (E : IntermediateField ArtinGaloisStruct462 Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[ArtinGaloisStruct462] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.matrix_linear_eq_lem_10 ⟨a, h a a.2⟩).symm⟩
theorem ArtinGaloisNs1088.comp (O : ValuationSubring σ.Q) (hO : Over ArtinGaloisStruct462 O) : ∃ O' : ValuationSubring Ω, Over ArtinGaloisStruct462 O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.matrix_linear_eq_lem_10 b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.matrix_linear_eq_lem_10 ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.abs_ne_zero_lem ((e.val_iff_lem_56 ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.matrix_linear_mem_lem_1994 c, e.val_iff_lem_102 c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.abs_ne_zero_lem hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.val_iff_lem_56 ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.artin_galois_mem_lem_24 ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end CoreArithmeticNs3364

end
end ArtinGaloisNs3042
