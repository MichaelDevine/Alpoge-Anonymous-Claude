import Proofs.SchemesCurves.ArtinGaloisNs1838PolynomialRingsEq
import Proofs.CoreArithmetic.MatrixLinearNs1352CoreArithmeticMem
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
open MvPowerSeries CoreArithmeticNs1734 CoreArithmeticNs1734.MatrixLinearNs1352
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def ConvexMeasureNs1340 (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev mvpolyPolyMvpolyDef_106 : R →+* R ⧸ polynomial_rings_eq_lem_4420 p R := Ideal.Quotient.mk _
theorem ideal_exists_lem_48 : ConvexMeasureNs1340 p (mvpolyPolyMvpolyDef_106 p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem ConvexMeasureNs1340.sum_eq_lem_4 {q : R →+* R'} (h : ConvexMeasureNs1340 p q) : ∃ e : (R ⧸ polynomial_rings_eq_lem_4420 p R) ≃+* R', ∀ x, e (mvpolyPolyMvpolyDef_106 p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem ConvexMeasureNs1340.eq {q : R →+* R'} (h : ConvexMeasureNs1340 p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem ConvexMeasureNs1340.mvpoly_poly_eq_lem_20 {q : R →+* R'} (h : ConvexMeasureNs1340 p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem ConvexMeasureNs1340.computable_abs_exists_lem {q : R →+* R'} (h : ConvexMeasureNs1340 p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem ConvexMeasureNs1340.sumDef_340 {q : R →+* R'} (h : ConvexMeasureNs1340 p q) : ConvexMeasureNs1340 p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [core_arithmetic_dvd_lem_164, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := ideal_coeff_iff_lem_6 u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem ConvexMeasureNs1340.matrix_linear_eq_of_mvpoly_poly_lem_274 {σ : Type} {q : R →+* R'} (h : ConvexMeasureNs1340 p q) : ConvexMeasureNs1340 p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem schemes_curves_eq_lem_1342 {q : R →+* R'} {q' : S →+* S'} (h : ConvexMeasureNs1340 p q) (h' : ConvexMeasureNs1340 p q') {η : R →+* S} :
    SchemesCurvesNs418 p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.sum_eq_lem_4
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := h'.sum_eq_lem_4
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← matrix_linear_eq_zero_lem_1192]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (mvpolyPolyMvpolyDef_106 p R x))) = mvpolyPolyMvpolyDef_106 p S (η x)
    rw [he, RingEquiv.symm_apply_eq, matrix_linear_eq_zero_lem_1192]; exact RingHom.congr_fun b x
theorem schemes_curves_eq_lem_3998 {η : R →+* S} {ζ : S →+* T} (a : SchemesCurvesNs418 p η) (b : SchemesCurvesNs418 p ζ) : SchemesCurvesNs418 p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem schemes_curves_eq_of_prime_lem (el : IsIdealExistsPred70) (hp : p.Prime) {η : R →+* S} (a : MatrixLinearNs1720 p S) (b : SchemesCurvesNs418 p η) (c : IsAdicComplete (polynomial_rings_eq_lem_4420 p T) T) {ρ : T →+* R'}
    (h : ConvexMeasureNs1340 p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.sum_eq_lem_4
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem ideal_iff_lem_68 {k : ℕ} {x : R} : x ∈ polynomial_rings_eq_lem_4420 p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem core_arithmetic_eq_lem_1822 {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem abs_eq_lem_518 {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (polynomial_rings_eq_lem_4420 p R) R :=
  core_arithmetic_eq_lem_1822 (fun x hx => by simpa [ideal_iff_lem_68, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [ideal_iff_lem_68, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem val_mem_lem_76 (h : IsAdicComplete (polynomial_rings_eq_lem_4420 p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (polynomial_rings_eq_lem_4420 p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination core_arithmetic_eq_lem_15176)
theorem schemes_curves_exists_lem_226 {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem prime_le_lem_88 (h : MatrixLinearNs1720 p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (witt_subspace_eq_zero_lem_8 h.2 fun k => ideal_iff_lem_68.2 (e k))
theorem prime_dvd_lem (d : (polynomial_rings_eq_lem_4420 p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem ideal_prime_dvd_lem (d : (polynomial_rings_eq_lem_4420 p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (h : MatrixLinearNs1720 p R) (d : (polynomial_rings_eq_lem_4420 p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => ideal_prime_dvd_lem d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := schemes_curves_exists_lem_226 (prime_le_lem_88 h z.1)
    obtain ⟨j, b, rfl, hb⟩ := schemes_curves_exists_lem_226 (prime_le_lem_88 h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact prime_dvd_lem d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem abs_dvd_lem_8 {β : R →+* S} (s : IsSaturated p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem tensor_liouville_le_lem_2 (w : SchemesCurvesNs410 p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), ConvexMeasureNs1340 p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (polynomial_rings_eq_lem_4420 p W)
  refine ⟨W ⧸ polynomial_rings_eq_lem_4420 p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 ideal_exists_lem_48.mvpoly_poly_eq_lem_20, _, ideal_exists_lem_48⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (mvpolyPolyMvpolyDef_106 p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨mvpolyPolyMvpolyDef_106 p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, ideal_exists_lem_48.2]; exact ha⟩
theorem matrix_linear_iff_lem_732 (w : SchemesCurvesNs410 p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (val_mem_lem_76 w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : SchemesCurvesNs794 p W m) (i : U.S →+* T) (a : MatrixLinearNs1720 p T) (b : SchemesCurvesNs418 p i) : SchemesCurvesNs794 p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact schemes_curves_eq_lem_3998 U.measurableDef_2 b⟩
def coreArithmeticDef_34 {ι : Type} [Finite ι] (V : ι → SchemesCurvesNs794 p W m) : SchemesCurvesNs794 p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    core_arithmetic_eq_lem_1822 (fun x hx => funext fun i => witt_subspace_eq_zero_lem_8 (V i).pad.2 fun k => ideal_iff_lem_68.2 (pi_dvd_iff.1 (ideal_iff_lem_68.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => ideal_iff_lem_68.2 (pi_dvd_iff.1 (ideal_iff_lem_68.1 (hf e)) i)
      exact ⟨L, fun n => ideal_iff_lem_68.2 (pi_dvd_iff.2 fun i => ideal_iff_lem_68.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).measurableDef_2
  refine (schemes_curves_eq_lem_1342 ideal_exists_lem_48 (q' := RingHom.pi fun i => (mvpolyPolyMvpolyDef_106 p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (mvpolyPolyMvpolyDef_106 p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => ideal_exists_lem_48.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ polynomial_rings_eq_lem_4420 p _) (∀ i, (V i).S ⧸ polynomial_rings_eq_lem_4420 p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem schemes_curves_eq_lem_3806 {U V V' : SchemesCurvesNs794 p W m} {π π'} (a : MatrixLinearNs2814 U V π) (b : MatrixLinearNs2814 V V' π') : MatrixLinearNs2814 U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs1352
