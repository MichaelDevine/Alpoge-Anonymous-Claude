import Proofs.ArtinGalois.MatrixLinearNs1010CoreArithmeticNs3878

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1010
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1734.A PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open CoreArithmeticNs3762 (CoreArithmeticNs226 ComplexAnalyticNs64 ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over CombinatoricsGraphNs772)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : AbelianHeightsNs16 C p} {M M' d d' : ℕ} {a : ComplexAnalyticNs64 e.v C e.s M} {b : ComplexAnalyticNs64 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : CoreArithmeticNs1920 D.n ℚ} {x : a.R →+* e.v.V} {k : CoreArithmeticNs1920 e.s.N e.v.V} {y : IsPolynomialRingsEqPred490 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : CoreArithmeticNs1920 e.s.N a.R} {ψ : b.R →+* b.R} {Γ : CoreArithmeticNs1920 e.s.N b.R}

variable (a) in
abbrev MatrixLinearNs1262 {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : CoreArithmeticNs1920 e.s.N A) : Prop := SchemesCurvesNs588 e.H (complex_analytic_eq_lem_4 a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def CoreArithmeticNs4006 (x : a.R →+* e.v.V) (k : CoreArithmeticNs1920 e.s.N e.v.V) : Prop := ∃ Y, MatrixLinearNs1262 a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def CoreArithmeticNs3736 : Prop := (complex_analytic_eq_lem_4 a φ G).ConvexMeasureSitesNs2 p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, CoreArithmeticNs112 a x k → IsUnit (x h) → CoreArithmeticNs4006 a φ G x k
include e in
theorem matrix_eq_lem_36 {A : Type} [CommRing A] (h : MatrixLinearNs1720 p A) : MatrixLinearNs1610 p (.span {(p : A)}) p := ideal_eq_of_prime_lem_26 e.K.hp.1 e.K.hp.2 h
theorem core_arithmetic_eq_lem_60 : MatrixLinearNs1720 p a.R := ⟨a.matrix_linear_eq_zero_of_norm_lem_2, a.tendsto_eq_lem_400⟩
theorem matrix_linear_eq_lem_6526 (l : Lift p φ) (l' : Lift p φ') : TensorLiouvilleNs16 (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem sum_ne_zero_of_abs_lem (l : Lift p φ) {x' : a.R →+* e.v.V} (h : TensorLiouvilleNs16 (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 polynomial_rings_exists_of_coeff_lem_6
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := nu_2.2 (by
    simpa [e.core_arithmetic_eq_lem_482.2] using e.core_arithmetic_eq_lem_482.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (ideal_le_lem_10 x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem core_arithmetic_exists_lem_410 {A : Type} [CommRing A] (c : MatrixLinearNs1720 p A) {x x' : a.R →+* A} (h : TensorLiouvilleNs16 (.span {(p : A)}) x x') : ∃! Y, MatrixLinearNs1262 a x x' Y :=
  (matrix_linear_eq_lem_3778 m).core_arithmetic_exists_lem_932 Fact.out (matrix_eq_lem_36 (e := e) c) h
theorem matrix_linear_mem_lem_2396 {X} (h : CoreArithmeticNs3878 p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 polynomial_rings_exists_of_coeff_lem_6 core_arithmetic_eq_lem_60 fun x u => congrFun₂ (q x u) i j
theorem CoreArithmeticNs4006.lift (h : CoreArithmeticNs4006 a φ G x k) {Y} (t : MatrixLinearNs1262 a φ φ' Y) : CoreArithmeticNs4006 a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := witt_subspace_eq_of_ideal_lem_12 x t (ideal_le_lem_10 x)
  exact ⟨_, (matrix_linear_eq_lem_3778 m).core_arithmetic_eq_lem_24610 Fact.out (matrix_eq_lem_36 (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem CoreArithmeticNs3736.lift (h : CoreArithmeticNs3736 a φ G) (l : Lift p φ') {Y} (t : MatrixLinearNs1262 a φ φ' Y) : CoreArithmeticNs3736 a φ' (Y * G) :=
  have f := (use SchemesCurvesNs588.matrix_norm_sum_eq_lem e.lt.1 _ _ _ h.1 _ φ' (.id _) core_arithmetic_eq_lem_60 l).2 (Y * G) ⟨Y, witt_subspace_eq_lem_2896 t _ _, rfl⟩
  ⟨matrix_linear_prop_of_card_sum_lem_2 m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem CoreArithmeticNs3736.matrix_linear_eq_of_mvpoly_poly_lem_8 (h : CoreArithmeticNs3736 a φ G) (h' : CoreArithmeticNs3736 a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine matrix_linear_mem_lem_2396 m (((den m).core_arithmetic_eq_lem_236 (mvpoly_poly_ideal_eq_zero_lem_18 m) n).core_arithmetic_eq_lem_236 (mvpoly_poly_ideal_eq_zero_lem_18 m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.polynomial_rings_eq_lem_90 m).1.1.1.mul_right_cancel (q.trans ((core_arithmetic_exists_lem_410 m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem artinGaloisDef_16 : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (matrix_linear_eq_lem_3778 m') sumDef_80 (polynomial_rings_eq_lem_3886 m') _ (matrix_linear_eq_lem_3778 m) sumDef_80 (polynomial_rings_eq_lem_3886 m) (artin_galois_iff_lem_86 o).1 (artin_galois_iff_lem_86 o).2.1 (artin_galois_iff_lem_86 o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem det_eq_lem_342 (h : TensorLiouvilleNs16 (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (CoreArithmeticNs4006 a φ G x k ↔ G.map x * k = Y) ∧
    (CoreArithmeticNs4006 b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := core_arithmetic_exists_lem_410 m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := core_arithmetic_exists_lem_410 m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (matrix_linear_eq_lem_3778 m).core_arithmetic_eq_lem_21182 Fact.out (matrix_eq_lem_36 (e := e) e.pad) h t (matrix_linear_eq_lem_3778 m') (artin_galois_iff_lem_86 o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem CoreArithmeticNs4006.ideal_prime_eq_zero_lem (n : Γ.map η * g.1 = g.1.map φ * G) (h : CoreArithmeticNs4006 a φ G x k) : CoreArithmeticNs4006 b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := det_eq_lem_342 m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem CoreArithmeticNs4006.up (u : (complex_analytic_eq_lem_4 a φ G).ConvexMeasureSitesNs2 p e.H e.μ ⊤) (u' : (complex_analytic_eq_lem_4 b ψ Γ).ConvexMeasureSitesNs2 p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : CoreArithmeticNs4006 b ψ Γ (x.comp η) (g.1.map x * k)) : CoreArithmeticNs4006 a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.artin_galois_prop_lem_1510 u (matrix_eq_lem_36 (e := e) e.pad) u' (artin_galois_iff_lem_86 o).1 (artin_galois_iff_lem_86 o).2.1 (artin_galois_iff_lem_86 o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ witt_subspace_eq_lem_3536 h.choose_spec.1.1)
  obtain rfl := (artinGaloisDef_16 m m' o).2.2 _ _ (sum_ne_zero_of_abs_lem u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := det_eq_lem_342 m m' o c (G := G) (k := k) (Γ := Γ) (witt_subspace_eq_lem_3536 w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 (artin_galois_iff_lem_86 o).1 φ) x).1.1.mul_left_cancel h)
theorem CoreArithmeticNs3736.polynomial_rings_eq_of_mvpoly_poly_lem_4 (w : d.Coprime p) (v : ArtinGaloisNs3002 D D d α) (h : CoreArithmeticNs3736 a φ G) (h' : CoreArithmeticNs3736 b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine matrix_linear_mem_lem_2396 m (((den m).core_arithmetic_eq_lem_236 (mvpoly_poly_ideal_eq_zero_lem_18 m) n).core_arithmetic_eq_lem_236 (mvpoly_poly_ideal_eq_zero_lem_18 m) (mt ((artinGaloisDef_16 m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := det_eq_lem_342 m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.polynomial_rings_eq_lem_90 m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem core_arithmetic_eq_lem_7168 : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem CoreArithmeticNs3736.pull (s : CombinatoricsGraphNs772 a b η) (l : Lift p φ) (h : CoreArithmeticNs3736 b ψ Γ) : CoreArithmeticNs3736 a φ (Γ.map η) := by
  have f := (use SchemesCurvesNs588.matrix_norm_sum_eq_lem e.lt.1 _ _ _ h.1 _ φ η core_arithmetic_eq_lem_60 l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (complex_analytic_eq_lem_4 a φ (Γ.map η)).ConvexMeasureSitesNs2 p e.H e.μ ⊤ := matrix_linear_prop_of_card_sum_lem_2 m l f.1 fun i => by
    simpa only [IsSumEqPred30, complex_analytic_eq_lem_4, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((artinGaloisDef_16 m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 s.2) i).up m m' s.2 c u u' (core_arithmetic_eq_lem_7168.2 rfl)⟩
end

variable (a φ) in
def MatrixLinearNs1182 : CoreArithmeticNs1920 e.s.N a.R := Classical.epsilon (CoreArithmeticNs3736 a φ)
theorem artin_galois_eq_lem_24 (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := ideal_le_lem_10 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem core_arithmetic_eq_lem_12882 (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def WittSubspaceNs304 : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, CoreArithmeticNs3736 a φ G
variable (ex : WittSubspaceNs304 e) (m : a ∈ e.𝒜 M)
include ex m
theorem matrix_linear_prop_lem_62 (l : Lift p φ) : CoreArithmeticNs3736 a φ (MatrixLinearNs1182 a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.core_arithmetic_eq_of_matrix_lem_476 M a m
  obtain ⟨ψ, h⟩ := core_arithmetic_eq_lem_12882 j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (artin_galois_eq_lem_24 j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem polynomial_rings_prop_of_matrix_det_lem_6 (l : Lift p φ) (l' : Lift p φ') : ∃ Y, MatrixLinearNs1262 a φ φ' Y ∧ MatrixLinearNs1182 a φ' = Y * MatrixLinearNs1182 a φ :=
  (core_arithmetic_exists_lem_410 m core_arithmetic_eq_lem_60 (matrix_linear_eq_lem_6526 l l')).exists.imp fun _ t => ⟨t, (matrix_linear_prop_lem_62 ex m l').matrix_linear_eq_of_mvpoly_poly_lem_8 m ((matrix_linear_prop_lem_62 ex m l).lift m l' t)⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : ArtinGaloisNs3002 D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (MatrixLinearNs1182 b ψ).map η * g.1 = g.1.map φ * MatrixLinearNs1182 a φ :=
  ((artinGaloisDef_16 m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (matrix_linear_prop_lem_62 ex m h.1).polynomial_rings_eq_of_mvpoly_poly_lem_4 m m' o h.2 w v (matrix_linear_prop_lem_62 ex m' l)⟩
omit ex in
theorem mvpoly_poly_coeff_ne_zero_lem_22 : ∃ φ : a.R →+* a.R, Lift p φ := (e.norm_integral_eq_of_measurable_lem p _ _ _ Fact.out (polynomial_rings_eq_lem_3886 m)).2.2.2.2.1
theorem CoreArithmeticNs4006.tensorLiouvilleDef_2 (l : Lift p φ) (l' : Lift p φ') (h : CoreArithmeticNs4006 a φ (MatrixLinearNs1182 a φ) x k) : CoreArithmeticNs4006 a φ' (MatrixLinearNs1182 a φ') x k :=
  let ⟨_, t, q⟩ := polynomial_rings_prop_of_matrix_det_lem_6 ex m l l'; q ▸ h.lift m t
theorem CoreArithmeticNs112.coreArithmeticDef_584 (h : CoreArithmeticNs112 a x k) (l : Lift p φ) : CoreArithmeticNs4006 a φ (MatrixLinearNs1182 a φ) x k := by
  have i : MatrixLinearNs92 e fun a x k => ∀ φ, Lift p φ → CoreArithmeticNs4006 a φ (MatrixLinearNs1182 a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 ex m m' w v o l; (t φ l').ideal_prime_eq_zero_lem m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := mvpoly_poly_coeff_ne_zero_lem_22 m'; let ⟨_, l'', c, n⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 ex m m' w v o l
      ((t ψ l).up m m' o c (matrix_linear_prop_lem_62 ex m l'').1 (matrix_linear_prop_lem_62 ex m' l).1 n).tensorLiouvilleDef_2 ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := matrix_linear_prop_lem_62 ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (artin_galois_iff_lem_564 i m h).2 ((artin_galois_iff_lem_564 i m o).1 fun _ l' => (u _ _ o c).tensorLiouvilleDef_2 ex m l l') φ l
theorem convex_measure_eq_lem_4656 (f₀ : CoreArithmeticNs3732 e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : CoreArithmeticNs3732 e.H e.μ (MatrixLinearNs1182 a φ)) (h : CoreArithmeticNs112 a x k) :
    x.comp φ = e.σ'.comp x ∧ (MatrixLinearNs1182 a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.coreArithmeticDef_584 ex m l
  have u := h.polynomial_rings_eq_lem_90 m
  have o := (matrix_linear_prop_lem_62 ex m l).1
  have := e.K.core_arithmetic_eq_lem_5498 o (matrix_eq_lem_36 (e := e) e.pad) t.1 (witt_subspace_eq_lem_2896 t _ _) (linear_recurrence_eq_of_det_lem_2 (matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 f x) u.2))
  rw [← this] at t
  rw [(core_arithmetic_exists_lem_410 m e.pad t.1).unique t (witt_subspace_eq_lem_2896 (e.K.mvpoly_poly_eq_lem o (matrix_eq_lem_36 (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem core_arithmetic_iff_lem_988 {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (polynomial_rings_exists_of_coeff_lem_6 (e := e)), zero_mul, zero_add]
theorem polynomial_rings_iff_of_det_abs_lem (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : ArtinGaloisNs3002 D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 a φ))) ↔ IsUnit (x (η (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := polynomial_rings_prop_of_matrix_det_lem_6 ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (matrix_linear_prop_lem_62 ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ core_arithmetic_eq_lem_60 l₁ (c1.2.1 φ' η c.symm) (matrix_linear_prop_lem_62 ex m l₁).1.wn (artin_galois_iff_lem_86 o).1 (artin_galois_iff_lem_86 o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (matrix_linear_prop_lem_62 ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 core_arithmetic_eq_lem_60 l ⟨Y, witt_subspace_eq_lem_2896 t _ _, q⟩
    (matrix_linear_prop_lem_62 ex m l).1.wn linear_recurrence_eq_lem_854 witt_subspace_eq_lem_3268 (by rw [ConvexMeasureCellNs6, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (core_arithmetic_iff_lem_988 u').trans (core_arithmetic_iff_lem_988 u)
omit ex m in
theorem det_eq_lem_56 : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = artin_galois_exists_of_poly_lem e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem core_arithmetic_eq_lem_3960 (l : Lift p φ) : CoreArithmeticNs3762.MatrixLinearNs1182 a φ (MatrixLinearNs1182 a φ) := by
  have o := (matrix_linear_prop_lem_62 ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : MatrixLinearNs1182 a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, core_arithmetic_eq_lem_10070 (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.tac_step_4 _ _ a.tendsto_eq_lem_400 (Ideal.mem_span_singleton_self _)).matrix_linear_eq_lem_6780, mulVec_mulVec, mul_assoc]
theorem sumDef_528 (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : CoreArithmeticNs1920 e.s.N a.R, MatrixLinearNs1182 a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (CoreArithmeticNs3762.mvpoly_poly_ideal_eq_zero_lem_10 a (CoreArithmeticNs3762.abs_sum_exists_of_deg_lem I)).map φ) * MatrixLinearNs1182 a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := polynomial_rings_prop_of_matrix_det_lem_6 ex m l l'
  obtain rfl : q = q' := funext fun I => (SchemesCurvesNs588.IsPolynomialRingsExistsPred10 Fact.out (matrix_eq_lem_36 (e := e) core_arithmetic_eq_lem_60)).matrix_linear_eq_lem_3186
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : mvpoly_poly_ideal_eq_zero_lem_10 e.H (complex_analytic_eq_lem_4 a (.id _) 0) = CoreArithmeticNs3762.mvpoly_poly_ideal_eq_zero_lem_10 a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [mvpoly_poly_ideal_eq_zero_lem_10, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, MatrixLinearNs1452.IsIdealMemPred4, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * MatrixLinearNs1182 a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem matrix_linear_eq_of_ideal_lem (l : Lift p φ) (o : a.ArtinGaloisNs2186 x y E) (h : IsUnit (x (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.ArtinGaloisNs2186 x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ CoreArithmeticNs3762.CoreArithmeticNs3732 (MatrixLinearNs1182 b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => polynomial_rings_exists_of_coeff_lem_6 (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 ex m' m (Nat.coprime_one_left p) complex_analytic_ne_zero_lem_18 s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (matrix_linear_prop_lem_62 ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [artin_galois_exists_of_poly_lem, RingHom.map_det] at this
    exact show IsUnit (artin_galois_exists_of_poly_lem e.H e.μ (MatrixLinearNs1182 b ψ)) from core_arithmetic_eq_lem_7168.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    matrix_linear_eventually_of_ideal_prime_lem.2 (((matrix_linear_prop_lem_62 ex m' l').lift m' l₁ (witt_subspace_eq_lem_2896 t _ _)).matrix_linear_eq_of_mvpoly_poly_lem_8 m' (matrix_linear_prop_lem_62 ex m' l₁) ▸ f)⟩
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 {b : ComplexAnalyticNs64 e.v C e.s M} {c : ComplexAnalyticNs64 e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : CombinatoricsGraphNs772 b c j.toRingHom) (s' : CombinatoricsGraphNs772 a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (MatrixLinearNs1182 b ψ).map ι = MatrixLinearNs1182 a φ := by
  obtain ⟨χ, u⟩ := core_arithmetic_eq_lem_12882 j ψ
  have l' := artin_galois_eq_lem_24 ι l h
  have t := matrix_linear_prop_lem_62 ex m'' (artin_galois_eq_lem_24 j l' u)
  rw [(matrix_linear_prop_lem_62 ex m' l').matrix_linear_eq_of_mvpoly_poly_lem_8 m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (matrix_linear_prop_lem_62 ex m l).matrix_linear_eq_of_mvpoly_poly_lem_8 m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end PureShimura.MatrixLinearNs1010
