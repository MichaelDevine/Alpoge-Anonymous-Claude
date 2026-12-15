import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticTypeclass2
import Proofs.CoreArithmetic.ArtinGaloisNs780ArtinGaloisLe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [CoreArithmeticTypeclass2 K t]
local notation "ι" => algebraMap K F

def coeff_abs_eq_zero_lem : coreArithmeticDef_1030 K t := ⟨t, core_arithmetic_le_lem_5212⟩
variable {K t} in
def ArtinGaloisNs2926 (g : coreArithmeticDef_1030 K t) : Prop := ∃ c : K, (g : F) = ι c

structure PolynomialRingsNs6 where
  V : Type
  root : V
  κ : V → Type
  polynomialRingsDef_528 : ∀ x, Field (κ x)
  G : ∀ x, PolynomialRingsNs712 (κ x)
  ρ : ∀ x, coreArithmeticDef_1030 K t →+* κ x
  ker : ∀ g : coreArithmeticDef_1030 K t, nu_2 K t g < 1 ↔ ∀ x, ρ x g = 0
  prop_fld_450 : ∀ g : coreArithmeticDef_1030 K t, ArtinGaloisNs2926 g → ∀ x, ρ x g = 0 → nu_2 K t g < 1
  polynomial_rings_eq_zero_lem_392 : ∀ x z, z ∈ (G x).C ↔ ∃ g, ArtinGaloisNs2926 g ∧ z = ρ x g
  core_arithmetic_mem_lem_348 : ∀ x, ρ x (coeff_abs_eq_zero_lem K t) ∉ (G x).C
  Adj : coreArithmeticDef_1030 K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (coeff_abs_eq_zero_lem K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] PolynomialRingsNs6.polynomialRingsDef_528

variable {K t}
theorem ArtinGaloisNs2926.add {f g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 f) (b : ArtinGaloisNs2926 g) : ArtinGaloisNs2926 (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem ArtinGaloisNs2926.core_arithmetic_prop_lem_12 {f g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 f) (b : ArtinGaloisNs2926 g) : ArtinGaloisNs2926 (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem ArtinGaloisNs2926.mul {f g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 f) (b : ArtinGaloisNs2926 g) : ArtinGaloisNs2926 (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem ArtinGaloisNs2926.pow {f : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 f) (n : ℕ) : ArtinGaloisNs2926 (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem ArtinGaloisNs2926.mvpoly_poly_eq_lem : ArtinGaloisNs2926 (1 : coreArithmeticDef_1030 K t) := ⟨1, by simp⟩

namespace PolynomialRingsNs6
variable (R : PolynomialRingsNs6 K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (coeff_abs_eq_zero_lem K t)
def CoreArithmeticNs3170 (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, ArtinGaloisNs2926 g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem mvpoly_poly_eq_lem_10 {g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.polynomial_rings_eq_zero_lem_392 x _).2 ⟨g, a, rfl⟩
theorem MatrixLinearNs2798 {g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.prop_fld_450 g a x h) x'
theorem CoreArithmeticNs3170.combinatoricsGraphDef_36 {g : coreArithmeticDef_1030 K t} (a : ArtinGaloisNs2926 g) : R.CoreArithmeticNs3170 0 fun x => R.ρ x g :=
  ⟨fun x => PolynomialRingsNs712.H.mvpoly_poly_eq_lem_10 (mvpoly_poly_eq_lem_10 a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem CoreArithmeticNs3170.congr (a : R.CoreArithmeticNs3170 k y) (h : ∀ x, z x = y x) : R.CoreArithmeticNs3170 k z := by rwa [funext h]
theorem CoreArithmeticNs3170.add (a : R.CoreArithmeticNs3170 k y) (b : R.CoreArithmeticNs3170 k z) : R.CoreArithmeticNs3170 k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem CoreArithmeticNs3170.mul (a : R.CoreArithmeticNs3170 j y) (b : R.CoreArithmeticNs3170 k z) : R.CoreArithmeticNs3170 (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (mvpoly_poly_eq_lem_10 hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (mvpoly_poly_eq_lem_10 hg' f.1))
  have matrix_linear_eq_lem_12938 := mul_lt_one_of_lt_of_le (a f hf) c2
  have combinatoricsGraphDef_634 := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at matrix_linear_eq_lem_12938 combinatoricsGraphDef_634
  convert Valuation.map_add_lt _ matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem CoreArithmeticNs3170.pow (a : R.CoreArithmeticNs3170 j y) (n : ℕ) : R.CoreArithmeticNs3170 (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (CoreArithmeticNs3170.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem CoreArithmeticNs3170.up (o : R.CoreArithmeticNs3170 1 fun _ => 1) (a : R.CoreArithmeticNs3170 j y) (h : j ≤ k) : R.CoreArithmeticNs3170 k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem CoreArithmeticNs3170.add' (o : R.CoreArithmeticNs3170 1 fun _ => 1) (a : R.CoreArithmeticNs3170 j y) (b : R.CoreArithmeticNs3170 k z) :
    R.CoreArithmeticNs3170 (max j k) fun x => y x + z x := (CoreArithmeticNs3170.up o a (le_max_left _ _)).add (CoreArithmeticNs3170.up o b (le_max_right _ _))
theorem coeff_eq_lem_2 {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (PolynomialRingsNs712.tensor_liouville_prop_lem_2 hc h0 d)
theorem convexMeasureDef_12 {κ : Type} [Field κ] (G : PolynomialRingsNs712 κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.core_arithmetic_eq_zero_lem h)
theorem core_arithmetic_exists_of_log_surj_lem {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.CoreArithmeticNs3170 k y ∧ R.CoreArithmeticNs3170 k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, ArtinGaloisNs2926 g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.polynomial_rings_eq_zero_lem_392 _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine coeff_eq_lem_2 (sub_mem (mul_mem b (mvpoly_poly_eq_lem_10 hg _)) (mvpoly_poly_eq_lem_10 hg' _)) (d := f.2) ?_
      have matrix_linear_eq_lem_12938 := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at matrix_linear_eq_lem_12938
      convert Valuation.map_sub_lt _ (a2 f hf) matrix_linear_eq_lem_12938 using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [MatrixLinearNs2798 hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have linear_recurrence_eq_lem_486 := key ⟨x, d⟩ (by simp)
    have linear_recurrence_eq_lem_500 := key ⟨x', d'⟩ (by simp)
    simp only at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 := MatrixLinearNs2798 (((ha.pow (2 ^ n)).mul hg).core_arithmetic_prop_lem_12 hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, linear_recurrence_eq_lem_486]) x'
    rw [map_sub, map_mul, map_pow] at linear_recurrence_eq_lem_320
    exact convexMeasureDef_12 (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination linear_recurrence_eq_lem_500 - linear_recurrence_eq_lem_320))
variable (o : R.CoreArithmeticNs3170 1 fun _ => 1) (core_arithmetic_prop_lem_698 : R.CoreArithmeticNs3170 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o core_arithmetic_prop_lem_698 hc
theorem core_arithmetic_exists_lem_368 (m n : ℕ) (a : R.CoreArithmeticNs3170 j fun x => c x ^ 2 ^ m) (b : R.CoreArithmeticNs3170 k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, ArtinGaloisNs2926 g ∧ ∀ x, c x = R.ρ x g := core_arithmetic_exists_of_log_surj_lem hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using core_arithmetic_prop_lem_698.pow k, b, by simp [max_eq_right h]⟩
theorem core_arithmetic_exists_lem_120 (m n : ℕ) (hy : R.CoreArithmeticNs3170 j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.CoreArithmeticNs3170 j fun x => c x ^ 2 ^ m * y x) (b : R.CoreArithmeticNs3170 k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, ArtinGaloisNs2926 g ∧ ∀ x, c x = R.ρ x g := core_arithmetic_exists_of_log_surj_lem hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add core_arithmetic_prop_lem_698).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end PolynomialRingsNs6

macro "tac_step_4" o:term : tactic => `(tactic| ((apply PolynomialRingsNs6.CoreArithmeticNs3170.up $o); (focus (repeat' with_reducible first | assumption | exact PolynomialRingsNs6.CoreArithmeticNs3170.combinatoricsGraphDef_36 (by assumption) | apply PolynomialRingsNs6.CoreArithmeticNs3170.add' $o | apply PolynomialRingsNs6.CoreArithmeticNs3170.mul | apply PolynomialRingsNs6.CoreArithmeticNs3170.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : coreArithmeticDef_1030 K t) : (Φ.S x).polynomial_rings_lt_lem_158 g ≤ 1 := core_arithmetic_iff_lem_986.1 g.2 _ (Φ.matrix_linear_dvd_of_ideal_prime_lem x)
omit [CoreArithmeticTypeclass2 K t] in
theorem Frame.log_eventually_lem_8 (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).polynomial_rings_lt_lem_158 (t - ι c) := by
  have := (Φ.matrix_linear_dvd_of_ideal_prime_lem x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.lin_indep_iff_of_mvpoly_poly_lem (x : Φ.V) : (Φ.S x).polynomial_rings_lt_lem_158 t = 1 := le_antisymm (Φ.le x (coeff_abs_eq_zero_lem K t)) (by simpa using Φ.log_eventually_lem_8 x 0)
theorem Frame.prod_eq_lem_6 (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).polynomial_rings_lt_lem_158 m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.lin_indep_iff_of_mvpoly_poly_lem x
def Frame.zmodZmodDef (o : Φ.CoreArithmeticNs3170 1 fun _ => 1) : PolynomialRingsNs6 K t where
  V := Φ.V
  root := Φ.root
  κ x := CoreArithmeticNs2294 (Φ.S x)
  polynomialRingsDef_528 _ := inferInstance
  G x := toPolynomialRingsNs712 (Φ.prop_fld_2232 x)
  ρ x := { toFun g := matrixLinearDef_666 (Φ.S x) g
           map_one' := matrix_linear_mem_lem_1402
           map_mul' a b := matrix_linear_mem_lem_1366 (Φ.le x a) (Φ.le x b)
           map_zero' := core_arithmetic_eq_zero_lem_802 (by simp)
           map_add' a b := matrix_linear_mem_lem_1624 (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => core_arithmetic_eq_zero_lem_802 (norm_iff_lem_58.1 h _ (Φ.matrix_linear_dvd_of_ideal_prime_lem x)), fun h => norm_iff_lem_58.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.combinatorics_graph_eq_lem_462 w hw
    exact hx.lt_one_iff_lt_one.1 ((matrix_linear_eq_zero_lem_638 (Φ.le x g)).1 (h x))⟩
  prop_fld_450 := by
    rintro g ⟨c, hc⟩ x h
    have := (matrix_linear_eq_zero_lem_638 (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [norm_eq_lem_218]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.matrix_linear_dvd_of_ideal_prime_lem x).1 1 c).2 (by simpa using b))
  polynomial_rings_eq_zero_lem_392 x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (norm_eq_lem_218 c).le.trans (by simpa using ((Φ.matrix_linear_dvd_of_ideal_prime_lem x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  core_arithmetic_mem_lem_348 x := fun ⟨c, h, e⟩ => (Φ.log_eventually_lem_8 x c).not_gt ((matrix_linear_iff_lem_860 (Φ.lin_indep_iff_of_mvpoly_poly_lem x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show polynomial_rings_eq_lem_2610 f.2 (matrixLinearDef_666 _ m) = max 1 (polynomial_rings_eq_lem_2610 f.2 (matrixLinearDef_666 _ t))
    refine (core_arithmetic_eq_zero_lem_624 (S := Φ.S f.1) f.2 (Φ.prod_eq_lem_6 f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (core_arithmetic_eq_zero_lem_624 (S := Φ.S f.1) f.2 (Φ.lin_indep_iff_of_mvpoly_poly_lem f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨coeff_abs_eq_zero_lem K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.CoreArithmeticNs3170.le {k : ℕ} {Y : Φ.V → F} (a : Φ.CoreArithmeticNs3170 k Y) (x : Φ.V) : (Φ.S x).polynomial_rings_lt_lem_158 (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using abs_ne_zero_lem_330 (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.lin_indep_iff_of_mvpoly_poly_lem] using abs_ne_zero_lem_330 (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.log_eventually_lem_8 x c).not_gt hc).elim
theorem Frame.CoreArithmeticNs3170.zmodZmodDef (o : Φ.CoreArithmeticNs3170 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.CoreArithmeticNs3170 k Y) :
    (Φ.zmodZmodDef o).CoreArithmeticNs3170 k fun x => matrixLinearDef_666 (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((abs_exists_lem_370 (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (core_arithmetic_eq_zero_lem_624 (S := Φ.S x) d (Φ.lin_indep_iff_of_mvpoly_poly_lem x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).polynomial_rings_lt_lem_158 (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.prod_eq_lem_6 x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).polynomial_rings_lt_lem_158 (ι c) ≤ 1 := by
      have b := (abs_ne_zero_lem_330 (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).polynomial_rings_lt_lem_158 (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : coreArithmeticDef_1030 K t := ⟨ι c, (norm_eq_lem_218 c).le.trans (by simpa using ((Φ.matrix_linear_dvd_of_ideal_prime_lem e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.prod_eq_lem_6 f.1 h.2.1
    have m1 : (Φ.zmodZmodDef o).ρ f.1 m ≠ 0 := fun z => ((matrix_linear_eq_zero_lem_638 (Φ.le f.1 m)).1 z).ne (Φ.prod_eq_lem_6 f.1 h.2.1)
    have e0 : matrixLinearDef_666 (Φ.S f.1) ((m : F) ^ k) = matrixLinearDef_666 (Φ.S f.1) m ^ k := map_pow ((Φ.zmodZmodDef o).ρ f.1) m k
    have e1 : matrixLinearDef_666 (Φ.S f.1) (Y f.1) / matrixLinearDef_666 (Φ.S f.1) m ^ k - matrixLinearDef_666 (Φ.S f.1) (ι c) =
        matrixLinearDef_666 (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have log_sum_prod_exists_lem : matrixLinearDef_666 (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).polynomial_rings_lt_lem_158 (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).polynomial_rings_lt_lem_158 ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [matrix_linear_mem_lem_964 (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ log_sum_prod_exists_lem), ← e0, ← matrix_linear_mem_lem_1366 (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (polynomial_rings_eq_lem_2610 (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (abs_exists_lem_370 (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end Arithmetic2.ArtinGaloisNs780
