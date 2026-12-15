import Proofs.CoreArithmetic.CoreArithmeticNs3740CoreArithmeticNs1746

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}

variable {U V : SchemesCurvesNs794 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
theorem polynomial_rings_eq_of_ideal_prime_lem_8 (el : IsIdealExistsPred70) (hp : p.Prime) (U : SchemesCurvesNs794 p W m) {I : Ideal B} (c : IsAdicComplete I B) (u : (p : B) ∈ I) (w : W →+* B)
    (τ : Fin m → B) (y : U.S →+* B ⧸ I) (h1 : ∀ a, y (U.j a) = mk I (w a)) (h2 : ∀ i, y (U.t i) = mk I (τ i)) :
    ∃! y' : U.S →+* B, (∀ f, mk I (y' f) = y f) ∧ y'.comp U.j = w ∧ ∀ i, y' (U.t i) = τ i :=
  (existsUnique_congr fun _ => and_congr RingHom.ext_iff ⟨fun e => ⟨RingHom.ext fun a => by simpa using RingHom.congr_fun e (.C a),
    fun i => by simpa using RingHom.congr_fun e (.X i)⟩, fun e => MvPolynomial.ringHom_ext
      (fun a => by simpa using RingHom.congr_fun e.1 a) fun i => by simpa using e.2 i⟩).1 (el p _ _ B _ hp U.pad U.measurableDef_2 I c u
    (MvPolynomial.eval₂Hom w τ) y (MvPolynomial.ringHom_ext (by simpa using h1) (by simpa using h2)))
theorem polynomial_rings_eq_lem_3234 (el : IsIdealExistsPred70) (w : SchemesCurvesNs410 p W) (U : SchemesCurvesNs794 p W m) : SchemesCurvesNs856 p U.t := fun B _ I c u x τ h => by
  obtain ⟨y, ⟨a, -, d⟩, un⟩ := polynomial_rings_eq_of_ideal_prime_lem_8 el w.1 U c u (x.comp U.j) τ ((mk I).comp x) (fun _ => rfl) fun i =>
    (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨y, ⟨fun f => Ideal.Quotient.eq.1 (a f), d⟩, fun y' e =>
    un y' ⟨fun f => Ideal.Quotient.eq.2 (e.1 f), core_arithmetic_mem_of_ideal_lem_12 u (core_arithmetic_exists_lem_1356 w) fun f => e.1 _, e.2⟩⟩
theorem polynomial_rings_eq_of_prime_lem_30 (el : IsIdealExistsPred70) (hp : p.Prime) (U : SchemesCurvesNs794 p W m) (mvpoly_poly_le_of_submodule_lem : Lift p σ) (τ : Fin m → U.S) (h : ∀ i, τ i - U.t i ^ p ∈ polynomial_rings_eq_lem_4420 p U.S) :
    ∃ φ : U.S →+* U.S, Lift p φ ∧ φ.comp U.j = U.j.comp σ ∧ ∀ i, φ (U.t i) = τ i := by
  obtain ⟨y, e⟩ : ∃ y : U.S →+* U.S ⧸ polynomial_rings_eq_lem_4420 p U.S, ∀ f, y f = mk _ (f ^ p) := ⟨⟨⟨⟨fun f => mk _ (f ^ p), by simp⟩, fun a b => by
    simp [mul_pow]⟩, by simp [hp.ne_zero], fun a b => by
      obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
      show mk _ _ = mk _ _ + mk _ _
      rw [← map_add, Ideal.Quotient.eq, e, add_sub_cancel_left, mem_span_singleton]
      try simp only [mul_assoc]
      exact dvd_mul_right _ _⟩, fun _ => rfl⟩
  obtain ⟨φ, ⟨a, b⟩, -⟩ := polynomial_rings_eq_of_ideal_prime_lem_8 el hp U U.pad.2 (mem_span_singleton_self _) (U.j.comp σ) τ y (fun a => (e _).trans
    (Ideal.Quotient.eq.2 (by simpa using matrix_linear_le_lem U.j (mvpoly_poly_le_of_submodule_lem a))).symm) fun i => (e _).trans (Ideal.Quotient.eq.2 (h i)).symm
  exact ⟨φ, fun f => Ideal.Quotient.eq.1 ((a f).trans (e f)), b⟩
theorem sum_eq_lem_164 (dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0) (v : Fin m → IsPolynomialRingsEqPred490 n R) (i) : ∑ j, a.d i (a.t j) • v j = v i := by
  simp [dt]
theorem polynomial_rings_eq_lem_5318 (d : MatrixLinearRingNs4 A) (v : IsPolynomialRingsEqPred490 n A) : ad H.L A (d ∘ v) = (ad H.L A v).map d := by
  ext; simp [matrix_sum_eq_lem_22, mul_comm]
theorem mvpolyPolyIdealDef_48 {M : Type} [Ring M] {e a b s B C B' C' u v u' v' : M} (ha : a + e * B = B' * e) (hb : b + e * C = C' * e)
    (linear_recurrence_eq_lem_486 : s + (b * B + e * u) = u' * e + B' * b) (linear_recurrence_eq_lem_500 : s + (a * C + e * v) = v' * e + C' * a) (h : v - u = B * C - C * B) :
    (v' - u') * e = (B' * C' - C' * B') * e := by
  obtain rfl := eq_sub_of_add_eq ha
  obtain rfl := eq_sub_of_add_eq hb
  obtain rfl := eq_add_of_sub_eq h
  rw [sub_mul, ← sub_eq_iff_eq_add.2 linear_recurrence_eq_lem_486, ← sub_eq_iff_eq_add.2 linear_recurrence_eq_lem_500]; noncomm_ring
theorem polynomial_rings_eq_lem_3106 (E : ArtinGaloisNs636 H μ A) (z : AbelianHeightsNs112 H μ Λ Z) (d : MatrixLinearRingNs4 A) : (ex H Z).map d = ad H.L A (d ∘ Z) * ex H Z := by
  have z' : AbelianHeightsNs112 H μ Λ (d ∘ Z) := fun i e => z i fun c => e ((congrArg d c).trans (map_zero d))
  have c : ad H.L A Z * ad H.L A (d ∘ Z) = ad H.L A (d ∘ Z) * ad H.L A Z := by rw [← sub_eq_zero, ← L.matrix_linear_eq_lem_4996, E.matrixLinearDef_184 z z', L.sum_eq_zero_lem_176]
  have i : d (Ring.inverse 2) = 0 := by
    have := congrArg d E.IsCoreArithmeticEqPred2
    rw [d.map_one_eq_zero, mul_two, map_add] at this
    rw [← one_mul (d _), ← E.IsCoreArithmeticEqPred2, mul_assoc, two_mul, this, mul_zero]
  rw [ex, Matrix.map_add _ (map_add d), Matrix.map_add _ (map_add d), artin_galois_le_lem_1080, Matrix.map_smul _ _ fun a => by simp [i], sq,
    PureShimura.SchemesCurvesNs588.ArtinGaloisNs2926.matrix_eq_zero_lem_228, ← polynomial_rings_eq_lem_5318, c, ← two_smul A, smul_smul, E.IsCoreArithmeticEqPred2, mul_add, mul_add, mul_smul_comm, E.det_eq_lem_342 z' z z, smul_zero, add_zero,
    zero_add, mul_one, one_smul]
theorem polynomial_rings_mem_lem_104 (E : ArtinGaloisNs636 H μ A) (z : AbelianHeightsNs112 H μ ⊤ Z) : ex H Z ∈ MatrixLinearNs1452.G H ⊤ ⊤ := by
  have o : ∀ i, AbelianHeightsNs112 H μ ⊤ (Pi.single i (Z i)) := fun i j e => by
    obtain rfl : j = i := by_contra fun c => e (Pi.single_eq_of_ne c _)
    exact z j (by rwa [Pi.single_eq_same] at e)
  have o' : ∀ i, ex H (Pi.single i (Z i)) ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring A) := fun i => by
    by_cases c : Z i = 0
    · rw [c, Pi.single_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem]; exact one_mem _
    rw [show Pi.single i (Z i) = Z i • (Pi.single i 1 : IsPolynomialRingsEqPred490 n A) by rw [← Pi.single_smul, smul_eq_mul, mul_one], ex, L.matrix_linear_eq_zero_lem_1314, smul_pow,
      smul_smul]
    exact MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_le_lem_2054 (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_420 (ν := μ) (by rw [(z i c).1]; norm_num)) trivial trivial
  have : ∀ s : Finset (Fin n), AbelianHeightsNs112 H μ ⊤ (∑ i ∈ s, Pi.single i (Z i)) ∧ ex H (∑ i ∈ s, Pi.single i (Z i)) ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring A) :=
    fun s => Finset.sum_induction _ (fun v => AbelianHeightsNs112 H μ ⊤ v ∧ ex H v ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring A)) (fun _ _ a b =>
      ⟨LinearRecurrenceNs128.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ (⊤ : MatrixLinearNs1452.ArtinGaloisFramesNs l)}) a.1 b.1, E.artin_galois_eq_lem_10166 a.1 b.1 ▸ mul_mem a.2 b.2⟩)
      ⟨fun _ e => (e rfl).elim, ArtinGaloisNs636.torus_fourier_ne_zero_lem (H := H) (A := A) ▸ one_mem _⟩ fun i _ => ⟨o i, o' i⟩
  exact Finset.univ_sum_single Z ▸ (this _).2
theorem polynomial_rings_eq_lem_5620 (r : IsRegular (p : A)) (h : CoreArithmeticNs3732 H μ (coeffDef_30 p H μ A * g)) : CoreArithmeticNs3732 H μ g := fun i j q =>
  (r.pow _).1 (((diagonal_mul _ _ _ _).symm.trans (h i j q)).trans (mul_zero _).symm)
theorem det_exists_lem_58 (E : ArtinGaloisNs636 H μ A) (h : IsArtinGaloisNeZeroPred6 H Λ g) (f : CoreArithmeticNs3732 H μ g) : IsUnit (computable_eq_lem_48 H (-μ) g) :=
  nonsing_inv_nonsing_inv g (det_eq_of_matrix_lem_126 h) ▸ E.mvpoly_poly_eq_lem_14.matrix_linear_eq_of_det_lem_24 (linear_recurrence_eq_lem_872 h) (by
    rw [neg_neg]; exact (isUnit_iff_isUnit_det _).1 (E.ideal_det_abs_le_lem (linear_recurrence_eq_lem_872 h) (det_eq_lem f (det_eq_of_matrix_lem_126 h))))
theorem prod_mem_of_submodule_lem_12 (E : ArtinGaloisNs636 H μ A) (P : MatrixLinearNs1720 p A) (w : coreArithmeticDef_382 p H μ ⊤ G) (f : CoreArithmeticNs3732 H μ G) :
    ∃ Z u, AbelianHeightsNs112 H (-μ) ⊤ Z ∧ IsArtinGaloisNeZeroPred6 H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) u ∧ ConvexMeasureCellNs6 φ G (coeffDef_30 p H μ A * u) (ex H Z) := by
  obtain ⟨k, g, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, g1, g2, c⟩ := E.expDef_2 P φ w (by
    obtain ⟨g, h, rfl⟩ := w
    exact matrix_det_eq_lem_372 (p := p) (g := g) ▸ (isUnit_iff_isUnit_det _).1 (det_exists_lem_58 E h (polynomial_rings_eq_lem_5620 P.1 f)))
  obtain ⟨Z, ⟨z, matrix_linear_mem_lem_1776⟩, -⟩ := E.mvpoly_poly_eq_lem_14.matrix_linear_mem_of_mvpoly_poly_lem_134 linear_recurrence_eq_lem_486 (det_exists_lem_58 E linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500)
  have hm := core_arithmetic_eq_of_matrix_lem_476.2 ⟨linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_486 (E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 z), matrix_linear_le_lem_816 linear_recurrence_eq_lem_500 (neg_neg μ ▸ (core_arithmetic_eq_lem_22152 (c := 0) P z).1), matrix_linear_mem_lem_1776⟩
  have e : k * ex H Z * ex H (-Z) = k := by rw [mul_assoc, mul_eq_one_comm.1 (E.mvpoly_poly_eq_lem_14.core_arithmetic_eq_lem_22888 z), mul_one]
  generalize k * ex H Z = v at hm e
  rw [ConvexMeasureCellNs6] at c
  refine ⟨_, _, core_arithmetic_eq_lem_9904 z, linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 hm φ)) (linear_recurrence_eq_lem_954 (core_arithmetic_eq_of_matrix_lem_476.2 ⟨g1, polynomial_rings_eq_lem_5620 P.1 (linear_recurrence_eq_of_det_lem_2 linear_recurrence_eq_lem_500 (det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_486).isRegular (c ▸ matrix_linear_le_lem_816 (IsCoreArithmeticEqPred1214 linear_recurrence_eq_lem_500 φ) f)),
    g2⟩) hm), ?_⟩
  rw [ConvexMeasureCellNs6, ← mul_assoc, ← core_arithmetic_eq_zero_lem_584 (linear_recurrence_eq_lem_872 (polynomial_rings_prop_lem_392 hm φ)), mul_assoc, mul_assoc, mul_assoc g, e, ← mul_assoc _ g, c, ← e, Matrix.map_mul,
    mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 hm φ))]
def mvpoly_poly_coeff_ne_zero_lem (a : CoreArithmeticNs812 n m R) (x : R →+* A) (d : Fin m → MatrixLinearRingNs4 A) (φ : A →+* A) (G : CoreArithmeticNs1920 n A) : CoreArithmeticNs812 n m A :=
  ⟨fun i => x (a.t i), d, fun i => x ∘ a.A i, φ, G⟩
theorem WittSubspaceNs754.pull (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ Λ) (P : MatrixLinearNs1720 p A) (mvpoly_poly_le_of_submodule_lem : Lift p φ) (measurableDef_2 : SchemesCurvesNs856 p fun i => x (a.t i)) {d : Fin m → MatrixLinearRingNs4 A}
    (dt : ∀ i j, d i (x (a.t j)) = if i = j then 1 else 0) (f : CoreArithmeticNs2796 p H a φ x G) : (mvpoly_poly_coeff_ne_zero_lem a x d φ G).ConvexMeasureSitesNs2 p H μ Λ := by
  have := P.2
  have h : ∀ i f, d i (x f) = x (a.d i f) := fun i f => by
    rw [(matrix_linear_eq_lem_3778 ok).log_card_sum_le_lem (mem_span_singleton_self (p : A)) (d i) f]; simp [dt]
  refine ⟨⟨P, mvpoly_poly_le_of_submodule_lem⟩, measurableDef_2, dt, fun i c e => ok.sub i c fun z => e ((congrArg x z).trans (map_zero x)), fun i j c => ?_,
    ok.sumDef_80.imp fun e u => ?_, fun i => ?_, (K.wn ok P mvpoly_poly_le_of_submodule_lem f).1⟩
  · show d i (x _) - d j (x _) = (ad H.L A (x ∘ _) *ᵥ (x ∘ _)) c
    rw [h, h, ← map_sub, ok.polynomial_rings_eq_of_inj_lem_26, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50]; rfl
  · have := u.map x
    rw [RingHom.map_det] at this; exact this
  · rw [← sum_eq_lem_164 (a := mvpoly_poly_coeff_ne_zero_lem a x d φ G) dt (mvpoly_poly_coeff_ne_zero_lem a x d φ G).A i]; exact (K.wn ok P mvpoly_poly_le_of_submodule_lem f).2 _
variable (H) in
def absSumAbsDef (a : CoreArithmeticNs812 n m R) (Z : IsPolynomialRingsEqPred490 n R) (G : CoreArithmeticNs1920 n R) : CoreArithmeticNs812 n m R := ⟨a.t, a.d, fun i => ex H Z *ᵥ a.A i + a.d i ∘ Z, a.φ, G⟩
theorem expDef_2 {a : CoreArithmeticNs812 n m A} (E : ArtinGaloisNs636 H μ A) (ok : a.ConvexMeasureSitesNs2 p H μ ⊤) (z : AbelianHeightsNs112 H (-μ) ⊤ Z) (w : coreArithmeticDef_382 p H μ ⊤ G) (c : ConvexMeasureCellNs6 a.φ a.G G (ex H Z)) :
    (absSumAbsDef H a Z G).ConvexMeasureSitesNs2 p H μ ⊤ ∧ ∀ d, IsSumEqPred30 H a (absSumAbsDef H a Z G) d (.id A) (.id A) (ex H Z) := by
  have := ok.pad.1.2
  have u := E.mvpoly_poly_eq_lem_14.core_arithmetic_eq_lem_22888 z
  have h : ∀ i, (ex H Z).map (a.d i) + ex H Z * ad H.L A (a.A i) = ad H.L A ((absSumAbsDef H a Z G).A i) * ex H Z := fun i => by
    rw [polynomial_rings_eq_lem_3106 E.mvpoly_poly_eq_lem_14 z, (E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 z).1.2, ← add_mul, ← L.matrix_linear_eq_lem_7480, add_comm]; rfl
  have fl : ∀ (x : A →+* A) d, IsSumEqPred30 H a (absSumAbsDef H a Z G) d x x ((ex H Z).map x) := fun x =>
    (matrix_linear_eq_lem_3778 ok).matrix_linear_eq_of_matrix_lem_1364 (η := .id A) (mem_span_singleton_self (p : A)) fun i => by
      show _ + _ * ad _ _ (∑ j, a.d i (a.t j) • a.A j) = ad _ _ (∑ j, a.d i (a.t j) • (absSumAbsDef H a Z G).A j) * _
      rw [sum_eq_lem_164 ok.dt, sum_eq_lem_164 ok.dt, h]
  have cm : ∀ i j, ((ex H Z).map (a.d i)).map (a.d j) = ((ex H Z).map (a.d j)).map (a.d i) := fun i j => Matrix.ext fun b c =>
    sub_eq_zero.1 (((matrix_linear_eq_lem_3778 ok).log_card_sum_le_lem (x := .id A) (mem_span_singleton_self (p : A)) ⁅a.d j, a.d i⁆ _).trans (by
      simp [Derivation.commutator_apply, ok.dt, apply_ite (a.d _)]))
  have polynomial_rings_eq_lem_4404 : ∀ i j, a.d i ∘ (absSumAbsDef H a Z G).A j - a.d j ∘ (absSumAbsDef H a Z G).A i = ad H.L A ((absSumAbsDef H a Z G).A i) *ᵥ (absSumAbsDef H a Z G).A j := fun i j => by
    have k := fun i j => congrArg (·.map (a.d j)) (h i)
    simp only [Matrix.map_add _ (map_add (a.d _)), PureShimura.SchemesCurvesNs588.ArtinGaloisNs2926.matrix_eq_zero_lem_228] at k
    refine E.inj ((E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 z).1.1.mul_right_cancel ?_)
    rw [L.matrix_linear_eq_lem_7996, polynomial_rings_eq_lem_5318, polynomial_rings_eq_lem_5318, L.matrix_linear_eq_lem_4996]
    exact mvpolyPolyIdealDef_48 (h i) (h j) (k i j) (cm j i ▸ k j i) (by
      rw [← polynomial_rings_eq_lem_5318, ← polynomial_rings_eq_lem_5318, ← L.matrix_linear_eq_lem_7996, ← L.matrix_linear_eq_lem_4996]; exact congrArg _ (funext (ok.polynomial_rings_eq_of_inj_lem_26 i j)))
  have sumDef_80 : ∀ i c, H.wt c ⬝ᵥ μ = -1 → (absSumAbsDef H a Z G).A i c = a.A i c := fun i c q => by
    show (ex H Z *ᵥ a.A i) c + a.d i (Z c) = _
    rw [show Z c = 0 from by_contra fun e => by
      have := (z c e).1
      rw [dotProduct_neg] at this; omega, map_zero, add_zero, ← add_sub_cancel 1 (ex H Z), add_mulVec, one_mulVec, Pi.add_apply,
      add_eq_left]
    refine Finset.sum_eq_zero (s := .univ) (f := fun j => (ex H Z - 1) c j * a.A i j) fun j _ =>
      mul_eq_zero_of_left (zero_dvd_iff.1 ((core_arithmetic_eq_lem_22152 ok.pad.1 z).2 c j ?_)) _
    have := abs_le.1 (E.w j)
    rw [dotProduct_neg, dotProduct_neg]; omega
  refine ⟨⟨ok.pad, ok.measurableDef_2, ok.dt, fun _ _ _ => trivial, fun i j => congrFun (polynomial_rings_eq_lem_4404 i j), ok.sumDef_80.imp fun e q => by
    simpa only [fun i j => sumDef_80 i (e j).1 (e j).2.1] using q, fun i => ?_, w⟩, fl _⟩
  have := combinatorics_graph_eq_lem_798 (schemes_curves_eq_lem_1126 (g := ex H Z) (fl (.id A) _) u) (combinatorics_graph_eq_lem_798 (core_arithmetic_eq_lem_6920 ok i) (fl a.φ _))
  rw [← show _ = _ from c, mul_assoc, mul_eq_one_comm.1 u, mul_one] at this
  rw [← sum_eq_lem_164 ok.dt (absSumAbsDef H a Z G).A i]; exact this

namespace WittSubspaceNs754
variable (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ ⊤)
include K ok
theorem polynomial_rings_iff_lem_202 (I : PolynomialRingsNs1006 p H μ σ k a U) (z : U.S →+* A) (P : MatrixLinearNs1720 p A) (mvpoly_poly_le_of_submodule_lem : Lift p φ) (f : CoreArithmeticNs2796 p H a φ (z.comp I.x) G) :
    CoreArithmeticNs3732 H μ G ↔ z.comp I.c.φ = φ.comp z := by
  have := P.2
  obtain ⟨⟨e1, -⟩, e2, -, G₀, linear_recurrence_eq_lem_96, c⟩ := I.fr
  obtain ⟨o, -, u, u1, -, core_arithmetic_eq_lem_20322⟩ := I.ok
  have matrixLinearDef_936 : CoreArithmeticNs3732 H μ (G₀.map z) := by
    have d := det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 e1) I.c.φ)
    rw [← nonsing_inv_mul_cancel_left _ G₀ d, ← show _ = _ from c, core_arithmetic_eq_lem_20322]
    exact IsCoreArithmeticEqPred1214 (matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 e2 _) d) (matrix_linear_le_lem_816 (matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (core_arithmetic_eq_of_matrix_lem_476.1 u1).2.1) e2)) z
  refine ⟨fun h => ?_, fun e => (K.core_arithmetic_exists_lem_128 ok P mvpoly_poly_le_of_submodule_lem _).unique (core_arithmetic_eq_lem_666 linear_recurrence_eq_lem_96 z e.symm) f ▸ matrixLinearDef_936⟩
  have r := det_eq_lem_190 P.1 ((K.tac_step_4 P).core_arithmetic_eq_lem_14526 (prime_eventually_lem_4 (K.wn ok U.pad o.pad.2 linear_recurrence_eq_lem_96).1 z))
  have finrankDef_12 := ideal_le_lem_62 (x := z) mvpoly_poly_le_of_submodule_lem o.pad.2
  obtain ⟨Y, t, -⟩ := K.core_arithmetic_exists_lem_932 ok P (x := (z.comp I.c.φ).comp I.x) (x' := (φ.comp z).comp I.x) fun f => finrankDef_12 _
  obtain ⟨IsPolynomialRingsExistsPred146, t0, rfl⟩ := linear_recurrence_eq_lem_96
  obtain rfl : Y * (IsPolynomialRingsExistsPred146 * a.G.map I.x).map z = G := (K.core_arithmetic_exists_lem_128 ok P mvpoly_poly_le_of_submodule_lem _).unique ⟨_, K.IsAbsPropPred42 ok P (core_arithmetic_prop_of_ideal_lem_10 z (matrix_linear_le_lem z) t0) t, by
    rw [Matrix.map_mul, mul_assoc]; rfl⟩ f
  have q := K.artinGaloisDef_1108 (Z := 0) ok P (fun _ e => (e rfl).elim) ((z.comp I.c.φ).comp I.x)
  simp only [smul_zero, ArtinGaloisNs636.torus_fourier_ne_zero_lem, mul_one] at q
  have q := q.unique ⟨t.1, Y, t, linear_recurrence_eq_of_det_lem_2 matrixLinearDef_936 r h⟩ ⟨(K.core_arithmetic_eq_lem_2826 ok P _).1, 1, K.core_arithmetic_eq_lem_2826 ok P _, schemes_curves_eq_lem_3642 _⟩
  exact (SchemesCurvesNs856.ext o.measurableDef_2 (mem_span_singleton_self _) finrankDef_12 fun i => by
    rw [(I.coreArithmeticDef_1672 i).2, ← (I.coreArithmeticDef_1672 i).1]; exact RingHom.congr_fun q _).symm
variable (el : IsIdealExistsPred70) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (w : SchemesCurvesNs410 p W) (mvpoly_poly_le_of_submodule_lem : Lift p σ)
include el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem
theorem polynomial_rings_eq_lem_2676 (x : R →+* U.S) (coreArithmeticDef_1672 : ∀ i, x (a.t i) = U.t i) (u : IsUnit (artin_galois_exists_of_poly_lem H μ (a.G.map x))) :
    ∃ I : PolynomialRingsNs1006 p H μ σ 0 a U, I.x = x := by
  have P := U.pad
  have E := K.tac_step_4 P
  have := P.2
  obtain ⟨g, g1, g2⟩ := prime_eventually_lem_4 ok.wn x
  obtain ⟨Z, ⟨z, matrix_linear_mem_lem_1776⟩, -⟩ := E.matrix_linear_mem_of_mvpoly_poly_lem_134 (linear_recurrence_eq_lem_872 g1) (E.matrix_linear_eq_of_det_lem_24 g1 (by rwa [g2, matrix_det_eq_lem_372] at u))
  obtain ⟨x', ⟨finrankDef_12, Y, t, core_arithmetic_le_lem_1694⟩, -⟩ := K.artinGaloisDef_1108 ok P z (x.comp a.φ)
  obtain ⟨φ, f1, f2, linear_recurrence_eq_lem_228⟩ := polynomial_rings_eq_of_prime_lem_30 el K.hp U mvpoly_poly_le_of_submodule_lem (fun i => x' (a.t i)) fun i => by
    simpa [coreArithmeticDef_1672] using add_mem (finrankDef_12 (a.t i)) (Ideal.mem_comap.1 (matrix_linear_le_lem x (ok.pad.2 (a.t i))))
  obtain rfl : φ.comp x = x' := SchemesCurvesNs856.ext ok.measurableDef_2 (mem_span_singleton_self (p : U.S)) (fun f => by
    simpa using sub_mem (ideal_le_lem_62 (x := x) f1 ok.pad.2 f) (finrankDef_12 f)) fun i => (congrArg φ (coreArithmeticDef_1672 i)).trans (linear_recurrence_eq_lem_228 i)
  have f : CoreArithmeticNs2796 p H a φ x (Y * a.G.map x) := ⟨Y, t, rfl⟩
  have mvpolyPolyAbsDef_50 : CoreArithmeticNs3732 H μ (Y * a.G.map x) := linear_recurrence_eq_of_det_lem_2 matrix_linear_mem_lem_1776 (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_872 g1) (E.linear_recurrence_eq_lem_116 z))).isRegular (by
    rw [g2, mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 g1), E.matrix_linear_eq_lem_830 z, ← mul_assoc]; exact matrix_linear_le_lem_816 core_arithmetic_le_lem_1694 (schemes_curves_eq_lem_3642 _))
  obtain ⟨Z, v, z, v1, c⟩ := prod_mem_of_submodule_lem_12 (φ := φ) E P (K.wn ok P f1 f).1 mvpolyPolyAbsDef_50
  obtain ⟨-, d, hd, -⟩ := sum_eq_lem_1098 p W m U w
  obtain ⟨o, fl⟩ := expDef_2 E (K.pull ok P f1 ((funext coreArithmeticDef_1672).symm ▸ polynomial_rings_eq_lem_3234 el w U) (fun i j => (coreArithmeticDef_1672 j).symm ▸ (hd i).2 j) f) z
    ⟨_, (core_arithmetic_eq_of_matrix_lem_476.1 v1).1, rfl⟩ c
  exact ⟨⟨x, _, ex H Z, fun i => ⟨coreArithmeticDef_1672 i, coreArithmeticDef_1672 i⟩, ⟨o, f2, v, v1, fun _ _ => mem_span_singleton.2 ((pow_zero (p : U.S)).symm ▸ one_dvd _),
    rfl⟩, ⟨(E.mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 z).1, fun _ _ s => E.linear_recurrence_eq_lem_504 s Z ▸ polynomial_rings_mem_lem_104 (E.mvpoly_poly_eq_lem_14.map s) fun i e => z i fun q =>
      e ((congrArg s q).trans (map_zero s))⟩, neg_neg μ ▸ (core_arithmetic_eq_lem_22152 (c := 0) P z).1, fl, _, f, c⟩, rfl⟩
omit ok in
theorem polynomial_rings_exists_lem_476 (I : PolynomialRingsNs1006 p H μ σ k a U) (V : SchemesCurvesNs794 p W m) (π : U.S →+* V.S) (h : MatrixLinearNs2814 U V π) : ∃ I', I.MatrixLinearNs760 I' π := by
  have := V.pad.2
  obtain ⟨⟨e1, e0⟩, e2, fl, G₀, linear_recurrence_eq_lem_96, c⟩ := I.fr
  obtain ⟨o, -, u, u1, u0, core_arithmetic_eq_lem_20322⟩ := I.ok
  have coreArithmeticDef_1672 := fun i => (congrArg π (I.coreArithmeticDef_1672 i).2).trans (h.2 i)
  obtain ⟨φ, f1, f2, linear_recurrence_eq_lem_228⟩ := polynomial_rings_eq_of_prime_lem_30 el K.hp V mvpoly_poly_le_of_submodule_lem (fun i => π (I.c.φ (I.c.t i))) fun i => by
    simpa [coreArithmeticDef_1672] using matrix_linear_le_lem π (o.pad.2 (I.c.t i))
  have e : φ.comp π = π.comp I.c.φ := SchemesCurvesNs856.ext o.measurableDef_2 (mem_span_singleton_self _) (ideal_le_lem_62 f1 o.pad.2) fun i =>
    (congrArg φ (coreArithmeticDef_1672 i)).trans (linear_recurrence_eq_lem_228 i)
  obtain ⟨-, d, hd, -⟩ := sum_eq_lem_1098 p W m V w
  have h_step_hyp_14056 : ∀ δ, IsSumEqPred30 H a I.c δ (π.comp I.x) π (I.e.map π) := fun δ => schemes_curves_eq_lem_1126 ((matrix_linear_eq_lem_3778 o).matrix_linear_eq_of_matrix_lem_1364 (mem_span_singleton_self (p : V.S))
    (fun i => schemes_curves_eq_lem_1126 (fl _) (nonsing_inv_mul _ (det_eq_of_matrix_lem_126 (polynomial_rings_exists_lem_10 e1)))) δ) (by
      rw [← Matrix.map_mul, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 (polynomial_rings_exists_lem_10 e1)), Matrix.map_one _ (map_zero π) (map_one π)])
  exact ⟨⟨π.comp I.x, mvpoly_poly_coeff_ne_zero_lem I.c π d φ (I.c.G.map π), I.e.map π, fun i => ⟨(congrArg π (I.coreArithmeticDef_1672 i).1).trans (h.2 i), coreArithmeticDef_1672 i⟩,
    ⟨K.pull o V.pad f1 ((funext coreArithmeticDef_1672).symm ▸ polynomial_rings_eq_lem_3234 el w V) (fun i j => (coreArithmeticDef_1672 j).symm ▸ (hd i).2 j) (K.core_arithmetic_eq_lem_25810 o V.pad e), f2, _, polynomial_rings_prop_lem_392 u1 π,
      matrix_eq_lem_2536 u0 π, show I.c.G.map π = _ by rw [core_arithmetic_eq_lem_20322, Matrix.map_mul, linear_recurrence_eq_lem_474]⟩, ⟨(polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 e1) π).1, fun F _ s => e0 F (s.comp π)⟩,
    IsCoreArithmeticEqPred1214 e2 π, h_step_hyp_14056, _, core_arithmetic_eq_lem_666 linear_recurrence_eq_lem_96 π e, wittSubspaceDef_846 c π e⟩, h, rfl, rfl, e, rfl, fun _ => rfl⟩
end WittSubspaceNs754
theorem polynomial_rings_eq_lem_3320 (el : IsIdealExistsPred70) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) : IsSchemesCurvesIffPred44 := core_arithmetic_prop_lem_2186 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w mvpoly_poly_le_of_submodule_lem => by
  subst e
  exact ⟨K.polynomial_rings_eq_lem_2676 ok el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem, fun _ I => ⟨K.polynomial_rings_exists_lem_476 el sum_eq_lem_1098 w mvpoly_poly_le_of_submodule_lem I, fun _ _ _ z _ => K.polynomial_rings_iff_lem_202 ok I z⟩⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
