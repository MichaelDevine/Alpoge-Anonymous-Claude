import Proofs.Derivation.DerivationMvpolySubmoduleEqZero3
import Proofs.PowerSeries.PowerSeriesLaurentMatrix2
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_5200
open MvPowerSeries Finsupp

variable {σ A B : Type} [CommRing A] [CommRing B] {p : ℕ}

theorem mem_of_ideal_prime_lem_2 (hp : p.Prime) {I : Ideal B} (h : (p : B) ∈ I) (a b : B) : (a + b) ^ p - (a ^ p + b ^ p) ∈ I := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp a b
  rw [e, add_sub_cancel_left, mul_assoc, mul_assoc]
  exact I.mul_mem_right _ h

theorem aux_sym_287 (h : AuxNs4262 p A) : AuxNs4262 p (MvPowerSeries σ A) := by
  rw [AuxNs4262, ← map_natCast (C : A →+* MvPowerSeries σ A)]
  exact ⟨aux_lem_14952 h.1, ideal_lem_39 h.2⟩

theorem aux_lem_30097 {f : MvPowerSeries σ A} : (p : MvPowerSeries σ A) ∣ f ↔ ∀ d, (p : A) ∣ coeff d f := by
  rw [← map_natCast (C : A →+* MvPowerSeries σ A), coeff_iff_lem_15]

def aux_sym_53 (hp : p ≠ 0) (φ₀ : A →+* A) : MvPowerSeries σ A →+* MvPowerSeries σ A :=
  (expand p hp).toRingHom.comp (MvPowerSeries.map φ₀)
theorem eq_of_ring_hom_lem_102 (hp : p ≠ 0) (φ₀ : A →+* A) (i : σ) : aux_sym_53 hp φ₀ (X i) = X i ^ p := by
  show expand p hp (MvPowerSeries.map φ₀ (X i)) = _
  rw [map_X, expand_X]
theorem aux_eq_lem_2884 (hp : p ≠ 0) (φ₀ : A →+* A) (c : A) : aux_sym_53 hp φ₀ (C c : MvPowerSeries σ A) = C (φ₀ c) := by
  show expand p hp (MvPowerSeries.map φ₀ (C c)) = _
  rw [map_C, expand_C]

variable [Fintype σ] {φ₀ : A →+* A} {φ : MvPowerSeries σ A →+* MvPowerSeries σ A}

theorem lift (hp : p.Prime) (h : Lift p φ₀) (h1 : ∀ i, φ (X i) = X i ^ p) (h2 : ∀ c, φ (C c) = C (φ₀ c)) : Lift p φ := by
  let π := MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk (Ideal.span {(p : A)}))
  have hπ : ∀ f, π f = 0 ↔ f ∈ Ideal.span {(p : MvPowerSeries σ A)} := fun f => by
    simp only [π, Ideal.mem_span_singleton, aux_lem_30097, MvPowerSeries.ext_iff, coeff_map, map_zero,
      Ideal.Quotient.eq_zero_iff_mem]
  refine fun f => (hπ _).1 (aux_sym_7754 (I := aux_sym_2169 σ _) inferInstance (AddMonoidHom.mk' (fun f => π (φ f - f ^ p)) fun a b => ?_)
    (fun i => X i ^ p) (fun i => Ideal.pow_mem_of_mem _ (aux_mem_lem_1690 i) _ hp.pos) (fun c => (hπ _).2 ?_) (fun i g => ?_) f)
  · have := (hπ _).2 (mem_of_ideal_prime_lem_2 hp (Ideal.mem_span_singleton_self _) a b)
    simp only [map_sub, map_add] at this ⊢
    linear_combination -this
  · rw [h2, ← map_pow, ← map_sub, ← map_natCast (C : A →+* MvPowerSeries σ A), Ideal.mem_span_singleton]
    exact map_dvd _ (Ideal.mem_span_singleton.1 (h c))
  · show π _ = _ * π _
    rw [map_mul φ, h1, mul_pow, ← mul_sub, map_mul, map_pow, map_X]

theorem aux_sym_27 (hp : p.Prime) (h : Lift p φ₀) (r : auxDef_5292 p A) : auxDef_5292 p (MvPowerSeries σ A) := fun f hf =>
  aux_lem_30097.2 fun d => r _ (by
    have a := (dvd_sub_left hf).1 (Ideal.mem_span_singleton.1 (lift hp h (eq_of_ring_hom_lem_102 hp.ne_zero φ₀) (aux_eq_lem_2884 hp.ne_zero φ₀) f))
    have b : (p : A) ∣ φ₀ (coeff d f) := (aux_lem_30097.1 a (p • d)).trans (coeff_expand_smul p hp.ne_zero _ d).dvd
    exact (dvd_sub_right b).1 (Ideal.mem_span_singleton.1 (h _)))

theorem aux_sym_1486 : powerSeriesIdealRingHomDef := fun p m A _ φ₀ hp h1 h2 => by
  refine ⟨⟨aux_sym_53 hp.ne_zero φ₀, ⟨h1, h2, eq_of_ring_hom_lem_102 _ _, aux_eq_lem_2884 _ _⟩, fun φ h => aux_eq_lem_244 (I := aux_sym_2169 _ A) inferInstance
      (fun i => h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (aux_mem_lem_1690 i) _ hp.pos) (fun c => by rw [h.2.2.2, aux_eq_lem_2884])
      fun i => by rw [h.2.2.1, eq_of_ring_hom_lem_102]⟩, fun φ h => lift hp h2 h.2.2.1 h.2.2.2, aux_sym_287 h1, aux_sym_27 hp h2,
    fun B _ I hI j τ hτ => ?_, inferInstance, ?_, aux_sym_287 (σ := Unit) h1, aux_sym_53 (σ := Unit) hp.ne_zero φ₀,
    lift hp h2 (eq_of_ring_hom_lem_102 _ _) (aux_eq_lem_2884 _ _), eq_of_ring_hom_lem_102 _ _ (), aux_eq_lem_2884 _ _⟩
  · obtain ⟨f, a, b⟩ := aux_lem_13146 hI j τ hτ
    exact ⟨f, ⟨RingHom.ext a, b⟩, fun g h => aux_eq_lem_244 hI (fun i => h.2 i ▸ hτ i)
      (fun c => (RingHom.congr_fun h.1 c).trans (a c).symm) fun i => (h.2 i).trans (b i).symm⟩
  · have := of_ideal_lem_54 (σ := Fin m) h1.2
    rwa [Ideal.map_span, Set.image_singleton, map_natCast, ← Ideal.span_insert] at this

theorem aux_sym_4369 (hp : p.Prime) (h : Lift p φ₀) (hs : Function.Surjective φ₀) {I : Ideal B} (hI : IsAdicComplete I B)
    (hpI : (p : B) ∈ I) (x : MvPowerSeries σ A →+* B) (τ : σ → B) (hτ : ∀ i, τ i - x (X i) ∈ I) :
    ∃! x' : MvPowerSeries σ A →+* B, AuxNs462 I x x' ∧ ∀ i, x' (X i) = τ i := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun y y' a b => RingHom.ext fun f => sub_eq_zero.1 (aux_lem_465 hI fun k => ?_)
  · obtain ⟨T, a, b⟩ := aux_lem_13146 (of_ideal_lem_54 (σ := σ) (P := aux_sym_2169 σ A) inferInstance) (C.comp C) (fun i : σ => C (X i) + X i)
      fun i => add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (aux_mem_lem_1690 i))) (Ideal.mem_sup_right (aux_mem_lem_1690 i))
    obtain ⟨E, c, d⟩ := aux_lem_13146 hI x _ hτ
    have e : constantCoeff.comp T = RingHom.id _ :=
      (aux_eq_lem_244 (I := aux_sym_2169 σ A) inferInstance aux_mem_lem_1690 (fun c => by simp [a]) fun i => by simp [b]).symm
    refine ⟨E.comp T, fun f => ?_, fun i => by simp [b, c, d]⟩
    obtain ⟨g, e', -⟩ := aux_decl_456 (T f)
    rw [RingHom.comp_apply, e', map_add, c, show constantCoeff (T f) = f from RingHom.congr_fun e f, add_sub_cancel_left, map_sum]
    exact sum_mem fun i _ => by rw [map_mul, d]; exact I.mul_mem_right _ (hτ i)
  refine Ideal.pow_le_pow_right k.le_succ ?_
  induction k generalizing f with
  | zero => simpa using sub_mem (a.1 f) (b.1 f)
  | succ k ih =>
    obtain ⟨g, rfl⟩ := sum_prod_eq_lem_18 hp.ne_zero f
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun e _ => ?_
    simp only [map_mul, map_prod, map_pow, a.2, b.2, ← mul_sub]
    refine Ideal.mul_mem_left _ _ ?_
    choose u' hu using fun d => hs (coeff d (g e))
    obtain ⟨u, hu'⟩ := coeff_eq_lem_197 u'
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (lift hp h (eq_of_ring_hom_lem_102 hp.ne_zero φ₀) (aux_eq_lem_2884 hp.ne_zero φ₀) u)
    rw [← show MvPowerSeries.map φ₀ u = g e from MvPowerSeries.ext fun d => by rw [coeff_map, hu', hu],
      show expand p _ _ = _ from eq_add_of_sub_eq hr]
    obtain ⟨s, hs⟩ := exists_add_pow_prime_eq hp (y u - y' u) (y' u)
    rw [sub_add_cancel] at hs
    have c : (y u - y' u) ^ p ∈ I ^ (k + 1 + 1) := by
      have := Ideal.pow_mem_pow (ih u) p
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith [hp.two_le]) this
    convert add_mem (add_mem (aux_mem_lem_1848 hpI (ih r)) c) (Ideal.mul_mem_right (y' u * s) _ (aux_mem_lem_1848 hpI (ih u))) using 1
    simp only [map_add, map_mul, map_pow, map_natCast]
    linear_combination hs

end aux_sym_6671.aux_sym_4504.aux_sym_5200
