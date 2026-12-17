import Proofs.MvPolynomial.MvpolyPolyPowerSeries18
import Proofs.Ideal.IdealRingHomPrimeMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_5200
open MvPowerSeries aux_sym_4504 aux_sym_4504.aux_sym_5200
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def aux_sym_6687 (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev aux_sym_3042 : R →+* R ⧸ aux_sym_6695 p R := Ideal.Quotient.mk _
theorem aux_lem_17864 : aux_sym_6687 p (aux_sym_3042 p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem aux_sym_6687.aux_decl_23 {q : R →+* R'} (h : aux_sym_6687 p q) : ∃ e : (R ⧸ aux_sym_6695 p R) ≃+* R', ∀ x, e (aux_sym_3042 p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem aux_sym_6687.eq {q : R →+* R'} (h : aux_sym_6687 p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem aux_sym_6687.aux_sym_256 {q : R →+* R'} (h : aux_sym_6687 p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem aux_sym_6687.aux_sym_111 {q : R →+* R'} (h : aux_sym_6687 p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem aux_sym_6687.aux_sym_5695 {q : R →+* R'} (h : aux_sym_6687 p q) : aux_sym_6687 p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [aux_lem_30097, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := coeff_eq_lem_197 u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem aux_sym_6687.aux_sym_5331 {σ : Type} {q : R →+* R'} (h : aux_sym_6687 p q) : aux_sym_6687 p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem ring_hom_iff_lem_2 {q : R →+* R'} {q' : S →+* S'} (h : aux_sym_6687 p q) (h' : aux_sym_6687 p q') {η : R →+* S} :
    AuxNs2954 p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.aux_decl_23
  obtain ⟨e', aux_sym_7719⟩ := h'.aux_decl_23
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← aux_sym_7719]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (aux_sym_3042 p R x))) = aux_sym_3042 p S (η x)
    rw [he, RingEquiv.symm_apply_eq, aux_sym_7719]; exact RingHom.congr_fun b x
theorem of_ring_hom_lem_223 {η : R →+* S} {ζ : S →+* T} (a : AuxNs2954 p η) (b : AuxNs2954 p ζ) : AuxNs2954 p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem aux_sym_1275 (el : aux_sym_8539) (hp : p.Prime) {η : R →+* S} (a : AuxNs4262 p S) (b : AuxNs2954 p η) (c : IsAdicComplete (aux_sym_6695 p T) T) {ρ : T →+* R'}
    (h : aux_sym_6687 p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.aux_decl_23
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem aux_iff_lem_996 {k : ℕ} {x : R} : x ∈ aux_sym_6695 p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem aux_sym_1018 {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem aux_lem_10860 {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (aux_sym_6695 p R) R :=
  aux_sym_1018 (fun x hx => by simpa [aux_iff_lem_996, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [aux_iff_lem_996, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem aux_sym_9398 (h : IsAdicComplete (aux_sym_6695 p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, aux_sym_6589⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (aux_sym_6695 p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination aux_sym_6589)
theorem aux_eq_lem_11858 {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem aux_lem_28161 (h : AuxNs4262 p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (aux_lem_465 h.2 fun k => aux_iff_lem_996.2 (e k))
theorem aux_lem_3880 (d : (aux_sym_6695 p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem aux_lem_26344 (d : (aux_sym_6695 p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem aux_sym_94 (h : AuxNs4262 p R) (d : (aux_sym_6695 p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => aux_lem_26344 d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := aux_eq_lem_11858 (aux_lem_28161 h z.1)
    obtain ⟨j, b, rfl, hb⟩ := aux_eq_lem_11858 (aux_lem_28161 h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact aux_lem_3880 d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem of_ring_hom_lem_99 {β : R →+* S} (s : aux_sym_305 p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem aux_sym_81 (w : aux_sym_4396 p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), aux_sym_6687 p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (aux_sym_6695 p W)
  refine ⟨W ⧸ aux_sym_6695 p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 aux_lem_17864.aux_sym_256, _, aux_lem_17864⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (aux_sym_3042 p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨aux_sym_3042 p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, aux_lem_17864.2]; exact ha⟩
theorem aux_lem_18427 (w : aux_sym_4396 p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (aux_sym_9398 w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : aux_sym_8950 p W m) (i : U.S →+* T) (a : AuxNs4262 p T) (b : AuxNs2954 p i) : aux_sym_8950 p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact of_ring_hom_lem_223 U.aux_sym_4369 b⟩
def aux_decl_151 {ι : Type} [Finite ι] (V : ι → aux_sym_8950 p W m) : aux_sym_8950 p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    aux_sym_1018 (fun x hx => funext fun i => aux_lem_465 (V i).pad.2 fun k => aux_iff_lem_996.2 (pi_dvd_iff.1 (aux_iff_lem_996.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => aux_iff_lem_996.2 (pi_dvd_iff.1 (aux_iff_lem_996.1 (hf e)) i)
      exact ⟨L, fun n => aux_iff_lem_996.2 (pi_dvd_iff.2 fun i => aux_iff_lem_996.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).aux_sym_4369
  refine (ring_hom_iff_lem_2 aux_lem_17864 (q' := RingHom.pi fun i => (aux_sym_3042 p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (aux_sym_3042 p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => aux_lem_17864.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ aux_sym_6695 p _) (∀ i, (V i).S ⧸ aux_sym_6695 p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem aux_lem_31089 {U V V' : aux_sym_8950 p W m} {π π'} (a : aux_sym_10576 U V π) (b : aux_sym_10576 V V' π') : aux_sym_10576 U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end aux_sym_6671.aux_sym_6390.aux_sym_5200
