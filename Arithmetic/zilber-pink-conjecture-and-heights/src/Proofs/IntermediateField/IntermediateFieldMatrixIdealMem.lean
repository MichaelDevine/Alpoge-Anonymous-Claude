import Proofs.IntermediateField.IntermediateFieldValuationPolyMem8
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq32

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412
open aux_sym_6671.AuxNs462.T
variable {T : aux_sym_6157} {f : T.R} {g : T.G} {A : Subgroup T.G} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ} {x x' : T.X}

theorem aux_sym_5613 (a : f ∈ T.aux_sym_35 A) : f ∈ m.B ⊤ A := m.aux_sym_7997.2 ⟨a, m.aux_lem_5776 f⟩
theorem aux_sym_3628.smul (h : m.aux_sym_3628 V x) (a : g ∈ m.Γ) : m.aux_sym_3628 V (g • x) := by
  have : ∀ f ∈ T.aux_sym_35 m.Γ, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.aux_sym_2867 g f x, k g a]
  simpa only [aux_sym_3628, this _ (m.aux_sym_961 _), this _ (m.aux_mem_lem_2490 (m.aux_mem_lem_1651 V (K := ⊤) _))] using h
theorem aux_mem_lem_769 (h : ∀ i, T.ev x (m.z i) ∈ V) (a : f ∈ m.B V A) : T.ev x f ∈ V := m.aux_mem_lem_276 (T.ev x : T.R →+* ℂ) V (m.aux_mem_lem_930 h) (m.aux_sym_7997.1 a).2
theorem aux_lem_33271 (h : ∀ i, T.ev x (m.z i) ∈ V) {a : m.A V ⊤} (k : a ∈ m.aux_sym_251 V ⊤) : V.valuation (T.ev x a.1) < 1 := by
  obtain ⟨y, -, e⟩ := aux_decl_415 ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) V fun b => m.aux_mem_lem_930 h _ b.2
  exact (e a).1 ((show m.aux_sym_251 V ⊤ ≤ y from Ideal.span_le.2 fun b ⟨c, l, q⟩ =>
    (e b).2 ((congrArg _ ((congrArg (T.ev x) q).trans ((T.ev x).commutes c))).trans_lt l)) k)
theorem aux_lem_29301 (h : m.AuxNs243 aux_sym_4014 x) (f : T.R) : IsAlgebraic ℚ (T.ev x f) :=
  ((m.aux_lem_5776 f).map_of_comp_eq (T := aux_sym_4014) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict aux_sym_4014 fun a => m.aux_sym_4136
    (S := aux_sym_4014.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => show T.ev x _ ∈ aux_sym_4014 by rw [AlgHom.commutes]; exact c.2) h a.2)
    (T.ev x : T.R →+* ℂ) rfl).isAlgebraic.restrictScalars ℚ
theorem AuxNs34.aux_decl_202 (l : m.AuxNs34 A) (a : g ∈ m.Γ) (n : g ∉ A) {c : m.κ →₀ ℕ} (k : c ∈ m.χ) (Q : Ideal T.R) [i : Q.IsPrime]
    (e : ∀ b ∈ T.aux_sym_35 A, T.ρ g b - b ∈ Q) : m.aux_sym_176 c ∈ Q := by
  have := m.aux_sym_6549 l.op ((fun b => T.ρ g b - b) '' T.aux_sym_35 A) (Set.image_subset_iff.2 fun b r => (aux_sym_4831 A).sub_mem
    (m.aux_sym_7997.1 (l.aux_sym_472 ⊤ a (aux_sym_5613 r))).1 r) (aux_sym_4831 A).one_mem (fun x q => absurd (A.inv_mem_iff.1 (m.aux_sym_10556 l.op l.le (inv_mem a)
      fun b r => (aux_eq_lem_303 g x b).symm.trans (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (q _ ⟨b, r, rfl⟩))))) n) k
  rw [mul_one] at this
  exact i.radical_le_iff.2 (Ideal.span_le.2 (Set.image_subset_iff.2 e)) this
@[reducible] def aux_sym_299 (V : ValuationSubring ℂ) (le : A ≤ m.Γ) : Algebra (m.A V ⊤) (m.B V A) := (Subring.inclusion (m.aux_le_lem_1756 le)).toAlgebra
theorem aux_eq_lem_4490 {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : Subring.inclusion l a = ⟨a.1, l a.2⟩ := rfl
theorem aux_lem_17685 (le : A ≤ m.Γ) (a : m.A V ⊤) : letI := aux_sym_299 V le; algebraMap (m.A V ⊤) (m.B V A) a = ⟨a.1, m.aux_le_lem_1756 le a.2⟩ := aux_eq_lem_4490 _ a
theorem of_ideal_lem_55 (le : A ≤ m.Γ) {q : Ideal (m.B V A)} {a : m.A V ⊤} : letI := aux_sym_299 V le
    a ∈ q.under (m.A V ⊤) ↔ ⟨a.1, m.aux_le_lem_1756 le a.2⟩ ∈ q := Ideal.mem_comap
theorem AuxNs34.aux_sym_7594 (l : m.AuxNs34 A) (i : ∀ f ∈ T.aux_sym_35 m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) : letI := aux_sym_299 V l.le
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (_ : Algebra.IsInvariant (m.A V ⊤) (m.B V A) G)
      (_ : SMulCommClass G (m.A V ⊤) (m.B V A)) (_ : FaithfulSMul (m.A V ⊤) (m.B V A)) (q : m.Γ →* G), Function.Surjective q ∧
      (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧ ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.aux_sym_472 V g.2 b.2⟩ := by
  letI := aux_sym_299 V l.le
  obtain ⟨G, _, _, _, q, aux_sym_6786, k, cd, aux_sym_10448⟩ := l.AuxNs334 V
  refine ⟨G, inferInstance, inferInstance, inferInstance, ⟨fun b k => ⟨⟨_, i _ (fun g a => congrArg Subtype.val ((aux_sym_10448 ⟨g, a⟩ b).symm.trans (k _))) (m.aux_sym_7997.1 b.2).2⟩, rfl⟩⟩,
    ⟨aux_sym_6786.forall.2 fun g a b => ?_⟩, (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _), q, aux_sym_6786, k, cd, aux_sym_10448⟩
  have e : q g • algebraMap (m.A V ⊤) (m.B V A) a = algebraMap (m.A V ⊤) (m.B V A) a := by
    rw [aux_lem_17685]; exact (aux_sym_10448 g _).trans (Subtype.ext (m.aux_mem_lem_2490 a.2 g g.2))
  rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul', e]
theorem AuxNs34.aux_decl_45 (l : m.AuxNs34 A) (i : ∀ f ∈ T.aux_sym_35 m.Γ, IsIntegral (m.A V ⊤) f → f ∈ m.A V ⊤) (a : m.A V ⊤)
    (k : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.aux_sym_472 V r b.2⟩ - b ∈ q) → ⟨_, m.aux_le_lem_1756 l.le a.2⟩ ∈ q) :
    (Localization.awayMap (Subring.inclusion (m.aux_le_lem_1756 l.le)) a).Etale ∧ (Localization.awayMap (Subring.inclusion (m.aux_le_lem_1756 l.le)) a).Finite := by
  letI := aux_sym_299 V l.le
  obtain ⟨G, _, _, _, _, _, _, q, aux_sym_6786, o, -, aux_sym_10448⟩ := l.aux_sym_7594 i
  exact localization_alg_hom_of_ideal_lem_2 (G := G) a (aux_sym_6786.forall.2 fun g n r j e => k g g.2 (mt (o g).2 n) r j fun b => aux_sym_10448 g b ▸ e b)
theorem iff_of_ideal_lem_35 (q : Ideal (m.B V A)) [q.IsPrime] : ∃ w : ValuationSubring T.Ω, ∀ b : m.B V A, T.ι b.1 ∈ w ∧
    (w.valuation (T.ι b.1) < 1 ↔ b ∈ q) := aux_sym_195 (f := T.ι.comp (m.B V A).subtype) (aux_injective_lem_259.comp Subtype.val_injective) q
theorem AuxNs34.aux_lem_32148 (l : m.AuxNs34 A) : m.aux_sym_9612 ⊤ A := ⟨m.aux_le_lem_1756 l.le, fun c k a e => l.aux_decl_45 (fun _ r _ => m.aux_lem_30255 r) a fun g r n q _ i => by
  obtain ⟨w, u⟩ := iff_of_ideal_lem_35 q
  obtain ⟨Q, _, j⟩ := aux_decl_415 T.ι w fun f => m.aux_mem_lem_276 T.ι w (fun a b => (u ⟨a, m.aux_le_lem_1756 l.le b⟩).1) (m.aux_lem_5776 f)
  exact (u _).2.1 ((j _).1 (e ▸ l.aux_decl_202 r n k Q fun b t => (j _).2 ((u _).2.2 (i ⟨b, aux_sym_5613 t⟩))))⟩

namespace aux_sym_8606
variable (h : m.aux_sym_8606 V K π s p) (hp : p.Prime)
include h
theorem aux_mem_lem_1852 : (p : m.A V ⊤) ∈ m.aux_sym_251 V ⊤ := mem_of_alg_hom_complex_lem_3 (c := p) (by simpa using h.aux_sym_4978.1) _ (by simp)
theorem complex_lt_of_ideal_alg_hom_lem (c : aux_sym_4014) (r) (q : Ideal (m.A V ⊤)) (n : q ≠ ⊤) (a : ⟨algebraMap aux_sym_4014 T.R c, m.aux_sym_3826 r⟩ ∈ q) : V.valuation (c : ℂ) < 1 :=
  by_contra fun z => n (q.eq_top_of_isUnit_mem a (.of_mul_eq_one ⟨_, m.aux_sym_3826 (c := c⁻¹) (by simpa using inv_mem' V z)⟩
    (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [mul_inv_cancel₀ fun e => z (by simp [e]), map_one]; rfl)))))
theorem aux_mem_lem_1923 (l : m.AuxNs34 A) (c : m.aux_sym_2711 V m.Γ x x') : ∃ g ∈ m.Γ, m.aux_sym_2711 V A (g • x) x' := by
  let e (x : T.X) (a : m.aux_sym_3628 V x) := (IsLocalRing.residue V).comp (((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V
    fun b => aux_mem_lem_769 a.1 b.2)
  have k : ∀ a b : V, IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation ((a : ℂ) - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)
  obtain ⟨g, a, r⟩ := l.conj V (.id _) (e x c.1) (e x' c.2.1) (by rintro _ rfl; simp) fun b r =>
    ⟨b, rfl, ((k _ _).2 (c.2.2 b.1 (m.aux_sym_7997.2 ⟨r, (m.aux_sym_7997.1 b.2).2⟩))).symm⟩
  exact ⟨_, inv_mem a, c.1.smul (inv_mem a), c.2.1, fun b t => aux_eq_lem_303 g x b ▸ (k _ _).1 (r ⟨b, t⟩).symm⟩
include hp
theorem aux_mem_lem_1027 (a : f ∈ T.aux_sym_35 A) : ∃ n : ℕ, (p : T.R) ^ n * f ∈ m.B V A :=
  (h.den hp f).imp fun _ i => m.aux_sym_7997.2 ⟨(aux_sym_4831 A).mul_mem (pow_mem (natCast_mem _ p) _) a, i⟩
theorem aux_sym_2810 (q : Ideal (m.A V ⊤)) [i : q.IsPrime] (a : (p : m.A V ⊤) ∈ q) : m.aux_sym_251 V ⊤ ≤ q := Ideal.span_le.2 fun b ⟨c, l, e⟩ => by
  have p0 : (p : aux_sym_4014) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨n, r⟩ := aux_decl_198 hp V h.aux_sym_4978.1 (isAlgebraic_nat p) (mem_algebraicClosure_iff.1 c.2) (Nat.cast_ne_zero.2 hp.ne_zero) l
  refine i.mem_of_pow_mem n (q.mem_of_dvd ⟨⟨_, m.aux_sym_3826 (c := c ^ n / p) ((V.valuation_le_one_iff _).1 (by
    simpa using div_le_one_of_le₀ r.le zero_le))⟩, Subtype.ext ?_⟩ a)
  rw [Subring.coe_pow, e, ← map_pow, ← congrArg (algebraMap aux_sym_4014 T.R) (mul_div_cancel₀ (c ^ n) p0), map_mul, map_natCast]; rfl
theorem aux_decl_202 (o : A ∈ T.Op) (le : A ≤ m.Γ) (e : m.aux_sym_9612 V A) (a : g ∈ m.Γ) (c : m.aux_sym_2711 V A (g • x) x) : g ∈ A := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.2.1.2
  have z : ∀ f ∈ m.A V ⊤, T.ev (g • x) f = T.ev x f := fun f k => by rw [← T.aux_sym_2867 g f x, m.aux_mem_lem_2490 k g a]
  let φ (x : T.X) (a : m.aux_sym_3628 V x) := ((T.ev x : T.R →+* ℂ).comp (m.B V A).subtype).codRestrict V fun b => aux_mem_lem_769 a.1 b.2
  let t := Subring.inclusion l ⟨_, m.aux_mem_lem_1651 V d⟩
  have u1 : IsUnit (φ x c.2.1 t) := (V.valuation_eq_one_iff _).2 u
  have aux_sym_8753 : IsUnit (φ _ c.1 t) := (V.valuation_eq_one_iff _).2 ((congrArg _ (z _ (m.aux_mem_lem_1651 V d))).trans u)
  have := eq_of_ideal_ring_hom_lem_7 (localization_alg_hom_of_ring_hom_lem (e d k ⟨_, m.aux_mem_lem_1651 V d⟩ rfl).1) _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top
    (IsLocalization.Away.lift t aux_sym_8753) (IsLocalization.Away.lift t u1) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Subtype.ext (z (Subring.inclusion l b).1 (by rw [aux_eq_lem_4490]; exact b.2))) fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers t) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun b => Ideal.Quotient.eq.2 ((V.valuation_lt_one_iff _).2 (c.2.2 b.1 b.2)))) b)
  refine m.aux_sym_10556 (x := x) o le a fun f r => ?_
  obtain ⟨n, q⟩ := h.aux_mem_lem_1027 hp r
  have := RingHom.congr_fun this (algebraMap (m.B V A) _ ⟨_, q⟩)
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at this
  replace this : T.ev (g • x) (p ^ n * f) = T.ev x (p ^ n * f) := congrArg Subtype.val this
  simpa [hp.ne_zero] using this
theorem aux_lem_23727 (l : m.AuxNs34 A) (u : ∀ g ∈ m.Γ, ∀ w, m.AuxNs417 V w → (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A) :
    m.aux_sym_9612 V A := by
  letI := aux_sym_299 V l.le
  haveI := h.aux_sym_9431
  obtain ⟨G, _, _, _, _, _, _, κ, aux_sym_6786, aux_sym_9003, -, aux_sym_10448⟩ := l.aux_sym_7594 fun _ => h.aux_decl_130
  haveI := Algebra.IsInvariant.isIntegral (m.A V ⊤) (m.B V A) G
  have u' : ∀ (g : m.Γ) (r : Ideal (m.B V A)), r.IsPrime → r.under (m.A V ⊤) = m.aux_sym_251 V ⊤ →
      (∀ b, κ g • b - b ∈ r) → g.1 ∈ A := fun g r _ e i => by
    obtain ⟨w, k⟩ := iff_of_ideal_lem_35 r
    exact u g g.2 w (fun a => ⟨(k ⟨_, m.aux_le_lem_1756 l.le a.2⟩).1, (k ⟨_, m.aux_le_lem_1756 l.le a.2⟩).2.trans (by rw [← e, of_ideal_lem_55])⟩) fun b t =>
      (k _).2.2 (aux_sym_10448 g _ ▸ i ⟨b, t⟩ :)
  choose t t1 t2 using fun g : G => show ∃ t ∉ m.aux_sym_251 V ⊤, g ≠ 1 →
      t ∈ (Ideal.span (Set.range fun b : m.B V A => g • b - b)).under (m.A V ⊤) by
    by_contra! k
    obtain ⟨g, rfl⟩ := aux_sym_6786 g
    obtain ⟨r, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (m.aux_sym_251 V ⊤) _ fun t z => by_contra fun n => (k t n).2 z
    exact (k 1 ((Ideal.ne_top_iff_one _).1 h.aux_sym_9431.ne_top)).1 ((aux_sym_9003 g).2
      (u' g r b c fun b => a (Ideal.subset_span ⟨b, rfl⟩)))
  have aux_sym_9222 : ∏ g, t g ∉ m.aux_sym_251 V ⊤ := fun z => let ⟨g, _, z⟩ := h.aux_sym_9431.prod_mem_iff.1 z; t1 g z
  refine ⟨m.aux_le_lem_1756 l.le, fun c k a e => l.aux_decl_45 (fun _ => h.aux_decl_130) a fun g r n q hq i => by_contra fun z => ?_⟩
  have aux_sym_6713 : ∀ g (r : g ∈ m.Γ), g ∉ A → ∀ q : Ideal (m.B V A), q.IsPrime → (∀ b, ⟨_, l.aux_sym_472 V r b.2⟩ - b ∈ q) →
      (p : m.A V ⊤) ∈ q.under _ ∨ a ∈ q.under _ := fun g r n q _ i => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, v⟩ := iff_of_ideal_lem_35 q
    have p1 : w.valuation (T.ι p) = 1 := (aux_iff_lem_1376 w (v p).1).2 (mt (v p).2.1 (by simpa [Ideal.mem_comap] using z))
    obtain ⟨Q, j, o⟩ := aux_decl_415 T.ι w fun f => by
      obtain ⟨N, d⟩ := h.den hp f
      have := (w.valuation_le_one_iff _).2 (m.aux_mem_lem_276 T.ι w (fun a b => (v ⟨a, m.aux_le_lem_1756 l.le b⟩).1) d)
      rwa [map_mul, map_mul, map_pow, map_pow, p1, one_pow, one_mul, w.valuation_le_one_iff] at this
    refine (of_ideal_lem_55 l.le).2 <| (v ⟨_, m.aux_le_lem_1756 l.le a.2⟩).2.1 ((o _).1 (e.symm.subst (motive := (· ∈ Q)) (l.aux_decl_202 r n k Q fun b t => ?_)))
    obtain ⟨N, d⟩ := h.aux_mem_lem_1027 hp t
    refine (j.mem_or_mem ?_).resolve_left fun z : (p : T.R) ^ N ∈ Q => ((o _).1 (j.mem_of_pow_mem N z)).ne p1
    simpa [mul_sub] using (o _).2 ((v _).2.2 (i ⟨_, d⟩))
  have sq := h.aux_sym_2810 hp (q.under (m.A V ⊤)) ((aux_sym_6713 g r n q hq i).resolve_right (mt (of_ideal_lem_55 l.le).1 z))
  obtain ⟨N, b, aux_sym_8738⟩ := h.gen.2 c k
  let J (I : Fin (T.n + 1) → m.κ) : m.A V ⊤ := ⟨_, mul_mem (m.aux_mem_lem_1810 V (I 0)) (m.aux_le_lem_2611 (h.gen.1 I))⟩
  obtain ⟨I, hI⟩ : ∃ I, algebraMap _ (m.B V A) (J I) ∉ q := by
    by_contra! w
    refine z ((of_ideal_lem_55 l.le).1 ((Ideal.IsPrime.under (m.A V ⊤) q).mem_of_pow_mem (r := a) N ?_))
    rw [show a ^ N = ∑ I, ⟨_, m.aux_le_lem_2611 (b I).2⟩ * J I from Subtype.ext (by simp [J, e, aux_sym_8738])]
    exact sum_mem fun I _ => Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 (w I))
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := ideal_alg_hom_eq_of_mvpoly_lem_6 (B := m.B V A) (Subring.inclusion (m.aux_sym_1813 V)) (fun b => ⟨_, m.aux_mem_lem_1810 V (I b)⟩) (a * J I) p (∏ g, t g)
    (m.aux_sym_251 V ⊤) q (h.aux_sym_4369 ⊤ le_top c k I _ _ _ (congrArg (· * _) e) fun _ => rfl)
    (l.aux_decl_45 (fun _ => h.aux_decl_130) _ fun g r n q hq i => (of_ideal_lem_55 l.le).1 <| (aux_sym_6713 g r n q hq i).elim (Ideal.mul_mem_right _ _)
      fun z => Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ z)).1
    (l.aux_decl_45 (fun _ => h.aux_decl_130) _ fun g r n q _ i => (of_ideal_lem_55 l.le).1 <| (q.under (m.A V ⊤)).mul_mem_right _ (Ideal.prod_mem _ (Finset.mem_univ _)
      (Ideal.comap_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun b => by rw [aux_sym_10448]; exact i b)) (t2 (κ ⟨g, r⟩) (mt (aux_sym_9003 _).1 n))))).1
    (Nat.cast_ne_zero.2 hp.ne_zero) (fun z => aux_sym_9222 (z ▸ zero_mem _)) (fun w => (hq.mem_or_mem ((map_mul _ _ _).subst (motive := (· ∈ q)) w)).elim z hI)
    (fun n j b ⟨d, w⟩ => by
      have p0 : (p : T.R) ^ n * ((p ^ n : aux_sym_4014)⁻¹ • b.1) = b.1 := by
        rw [← map_natCast (algebraMap aux_sym_4014 T.R), ← map_pow, ← Algebra.smul_def, smul_inv_smul₀ (by simp [hp.ne_zero])]
      refine ⟨⟨_, m.aux_sym_7997.2 ⟨(aux_sym_4831 A).smul_mem (m.aux_sym_7997.1 b.2).1 _, h.aux_sym_8261 fun v o => ?_⟩⟩, Subtype.ext (by simpa using p0.symm)⟩
      have : (∏ g, t g).1 ^ j * ((p ^ n : aux_sym_4014)⁻¹ • b.1) = d.1 := mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 hp.ne_zero)) (by
        rw [aux_lem_17685, map_natCast] at w; rw [mul_left_comm, p0]; exact congrArg Subtype.val w)
      have := (v.valuation_le_one_iff _).2 (this ▸ o.int (m.aux_sym_7997.1 d.2).2)
      rwa [map_mul, map_mul, map_pow, map_pow, o.aux_sym_303 aux_sym_9222, one_pow, one_mul, v.valuation_le_one_iff] at this)
    (Ideal.span_mono fun b ⟨d, v, w⟩ => ⟨⟨b.1, d, ⟨(V.valuation_le_one_iff _).1 v.le, trivial⟩, w.symm⟩, Ideal.mem_comap.1 (sq (mem_of_alg_hom_complex_lem_3 v b w)), rfl⟩) (by
      rintro ⟨_, d, v, rfl⟩ w
      exact mem_of_alg_hom_complex_lem_3 (h.complex_lt_of_ideal_alg_hom_lem d v.1 (q.under _) (Ideal.comap_ne_top _ hq.ne_top) (Ideal.mem_comap.2 w)) _ rfl)
  exact n (u' ⟨g, r⟩ y aux_sym_2778 y2 (h_step_28263 (MulSemiringAction.toAlgEquiv _ _ (κ ⟨g, r⟩)) fun b => by
    rw [MulSemiringAction.toAlgEquiv_apply, aux_sym_10448]; exact i b))
theorem aux_sym_8240 (l : m.AuxNs34 A) (a : g ∈ m.Γ) (e : ∀ b ∈ m.B V A, T.ρ g b = b) : g ∈ A := by_contra fun n => by
  obtain ⟨x, -, c, k, u⟩ := h.aux_sym_4076
  have := l.aux_decl_202 a n k ⊥ fun b t => by
    obtain ⟨N, d⟩ := h.aux_mem_lem_1027 hp t
    simpa [hp.ne_zero, sub_eq_zero] using e _ d
  simp [show m.aux_sym_176 c = 0 from this] at u
theorem split (le : A ≤ m.Γ) (u : m.AuxNs417 V w) (b : f ∈ m.B V A) (n : f ≠ 0) : ∃ c : aux_sym_4014, (c : ℂ) ∈ V ∧ ∃ s ∈ m.B V A, ∃ r ∈ m.B V A,
    w.valuation (T.ι s) = 1 ∧ w.valuation (T.ι r) = 1 ∧ s * f = algebraMap aux_sym_4014 T.R c * r := by
  obtain ⟨c, e⟩ := h.val u (T.ι f)
  have c0 := e ▸ (map_ne_zero w.valuation).2 ((map_ne_zero_iff _ aux_injective_lem_259).2 n)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.aux_decl_367 le u (m.aux_sym_7997.1 b).1 ((aux_sym_4831 A).algebraMap_mem c) (fun z => c0 (by simp [z]))
    ((w.valuation_le_one_iff _).1 (by rw [map_div₀, e, div_self c0]))
  refine ⟨c, (u.aux_sym_2745 c).1 ((w.valuation_le_one_iff _).1 (e ▸ (w.valuation_le_one_iff _).2 (u.int (m.aux_sym_7997.1 b).2))), s, s1, r, r1, v,
    mul_right_cancel₀ c0 ?_, q.trans (mul_comm _ _)⟩
  rw [← map_mul, ← map_mul, ← q, map_mul, map_mul, v, e]
theorem aux_sym_939 (l : m.AuxNs34 A) (n : ¬ p ∣ A.relIndex m.Γ) : m.aux_sym_9612 V A := h.aux_lem_23727 hp l fun g a w u i => h.aux_sym_8240 hp l a fun b t => by
  letI := aux_sym_299 V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, -, -, cd, aux_sym_10448⟩ := l.aux_sym_7594 fun _ => h.aux_decl_130
  obtain ⟨q, _, e⟩ := u.aux_sym_5619 A
  refine congrArg Subtype.val ((aux_sym_10448 ⟨g, a⟩ ⟨b, t⟩).symm.trans <| AuxNs462.T.aux_sym_939 (G := q.inertia G) q (fun g b => g.2 b) (fun z => ((e _).1 z).ne
    ((congrArg _ (map_natCast (T.ι.comp (m.B V A).subtype) _)).trans (aux_eq_lem_5114 w hp (by simpa using (u p).2.2 h.aux_mem_lem_1852)
      fun d => n (cd ▸ d.trans (Subgroup.card_subgroup_dvd_card _))))) (fun b z => ?_)
    ⟨κ ⟨g, a⟩, fun b => by rw [aux_sym_10448]; exact (e _).2 (i b.1 b.2)⟩ ⟨b, t⟩)
  obtain ⟨c, v, s, s1, r, r1, s2, r2, k⟩ := h.split hp l.le u b.2 fun q => z (Subtype.ext q)
  exact ⟨algebraMap (m.A V ⊤) _ ⟨_, m.aux_sym_3826 v⟩, ⟨s, s1⟩, ⟨r, r1⟩, fun g => smul_algebraMap g.1 _, fun z => ((e _).1 z).ne s2,
    fun z => ((e _).1 z).ne r2, Subtype.ext k⟩
theorem star (l : m.AuxNs34 A) (aux_sym_4369 : m.aux_sym_9612 V A) {σ : ℂ ≃+* ℂ} {Φ : T.R ≃+* T.R} (aux_sym_3644 : T.AuxNs6449 σ Φ) (aux_sym_8025 : aux_sym_9078.aux_sym_6091.AuxNs3849 V σ)
    (z : ∀ i, Φ (m.z i) = m.z i) (co : ∀ f ∈ T.aux_sym_35 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) (c : m.aux_sym_3628 V x) (r : m.AuxNs243 aux_sym_4014 x)
    (mv : T.aux_sym_8306 σ Φ A x x) (b : f ∈ m.B V A) : Φ f ∈ m.B V A ∧ (∀ w, m.AuxNs417 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧
      ∀ x, m.aux_sym_3628 V x → V.valuation (T.ev x (Φ f - f)) < 1 := by
  letI := aux_sym_299 V l.le
  obtain ⟨G, _, _, _, _, _, _, κ, aux_sym_6786, o, -, aux_sym_10448⟩ := l.aux_sym_7594 fun _ => h.aux_decl_130
  have k : ∀ a : aux_sym_4014, (a : ℂ) ∈ V → ∃ d : aux_sym_4014, V.valuation (d : ℂ) < 1 ∧ Φ (algebraMap aux_sym_4014 T.R a) = algebraMap aux_sym_4014 T.R (a + d) := fun a v =>
    ⟨⟨σ a, mem_algebraicClosure_iff.2 (aux_sym_9078.aux_sym_6397.aux_lem_2838 σ.toRingHom (mem_algebraicClosure_iff.1 a.2))⟩ - a,
      aux_sym_8025 _ (mem_algebraicClosure_iff.1 a.2) v, aux_eq_lem_11073 fun x => by rw [aux_sym_3644.1, add_sub_cancel, AlgHom.commutes]; rfl⟩
  have aux_sym_5822 : ∀ a ∈ m.A V ⊤, Φ a ∈ m.A V ⊤ := m.aux_sym_4136 (S := (m.A V ⊤).comap Φ.toRingHom) (fun a v => show Φ _ ∈ m.A V ⊤ by
    obtain ⟨d, l, e⟩ := k a v
    rw [e]; exact m.aux_sym_3826 (add_mem v ((V.valuation_le_one_iff _).1 l.le))) fun i => show Φ _ ∈ m.A V ⊤ by rw [z]; exact m.aux_mem_lem_1810 V i
  have aux_sym_878 : ∀ f ∈ m.B V A, Φ f ∈ m.B V A := fun f b => m.aux_sym_7997.2 ⟨fun g a => by
    rw [← co f (m.aux_sym_7997.1 b).1 g (l.le a), (m.aux_sym_7997.1 b).1 g a], m.of_ring_hom_lem_82 Φ.toRingHom (fun a t =>
      isIntegral_algebraMap (x := (⟨_, aux_sym_5822 a t⟩ : m.A V ⊤))) (m.aux_sym_7997.1 b).2⟩
  obtain ⟨Ψ, h_step_21521⟩ : ∃ Ψ : m.B V A →+* m.B V A, ∀ b, (Ψ b).1 = Φ b := ⟨Φ.toRingHom.restrict _ _ aux_sym_878, fun _ => rfl⟩
  obtain ⟨w, u⟩ := h.aux_sym_3533
  obtain ⟨q, _, e⟩ := u.aux_sym_5619 A
  obtain ⟨d, _, e'⟩ := ideal_iff_lem_11 (A := A) c.1
  have aux_sym_5336 : ∀ (g : G) b, Ψ (g • b) = g • Ψ b := aux_sym_6786.forall.2 fun g b => Subtype.ext (by
    simp only [aux_sym_10448, h_step_21521]; exact co _ (m.aux_sym_7997.1 b.2).1 g g.2)
  have aux_sym_5555 : ∀ a : m.A V ⊤, Ψ (algebraMap _ _ a) - algebraMap _ _ a ∈ q := fun a => by
    obtain ⟨a', t, v⟩ := m.aux_sym_4136 (S := (((Ideal.Quotient.mk q).comp Ψ).eqLocus (Ideal.Quotient.mk q)).map (m.B V A).subtype)
      (fun a v => ⟨⟨_, m.aux_le_lem_1756 l.le (m.aux_sym_3826 v)⟩, Ideal.Quotient.eq.2 ((e _).2 (by
        obtain ⟨d, l, e⟩ := k a v
        simpa [h_step_21521, e] using (u.alg_hom_complex_iff_lem_2 d).2 l)), rfl⟩)
      (fun i => ⟨⟨_, m.aux_le_lem_1756 l.le (m.aux_mem_lem_1810 V i)⟩, congrArg (Ideal.Quotient.mk q) (Subtype.ext ((h_step_21521 _).trans (z i))), rfl⟩) a.2
    rw [← (Subtype.ext v : a' = algebraMap _ _ a)]
    exact Ideal.Quotient.eq.1 t
  have aux_sym_3657 : ∀ g : G, (∀ b, g • b - b ∈ d) → g = 1 := aux_sym_6786.forall.2 fun g i => (o g).2 (A.inv_mem_iff.1 (h.aux_decl_202 hp l.op l.le aux_sym_4369
    (inv_mem g.2) ⟨c.smul (inv_mem g.2), c, fun b t => by simpa [aux_sym_10448, aux_eq_lem_303] using (e' _).1 (i ⟨b, t⟩)⟩))
  have aux_sym_9236 : ∀ b, Ψ b - b ∈ d := fun b => (e' _).2 (by
    simpa [h_step_21521, mv _ (m.aux_sym_7997.1 b.2).1] using aux_sym_8025 _ (aux_lem_29301 r _) (aux_mem_lem_769 c.1 b.2))
  have key : ∀ y : Ideal (m.B V A), y.IsPrime → m.aux_sym_251 V ⊤ ≤ y.under _ → ⟨_, sub_mem (aux_sym_878 f b) b⟩ ∈ y := fun y _ t => by
    rw [show (⟨_, sub_mem (aux_sym_878 f b) b⟩ : m.B V A) = Ψ ⟨f, b⟩ - ⟨f, b⟩ from Subtype.ext (by simp [h_step_21521])]
    exact AuxNs462.T.star (A := m.A V ⊤) q d y (fun a t => (of_ideal_lem_55 l.le).2 ((e' _).2 (aux_lem_33271 c.1 ((u a).2.1 ((e _).1 ((of_ideal_lem_55 l.le).1 t))))))
      (fun a v => t ((u a).2.1 ((e _).1 ((of_ideal_lem_55 l.le).1 v)))) Ψ aux_sym_5336 aux_sym_5555 aux_sym_3657 aux_sym_9236 ⟨f, b⟩
  refine ⟨aux_sym_878 f b, fun w u => ?_, fun x c => ?_⟩
  · obtain ⟨y, i, e⟩ := u.aux_sym_5619 A
    exact (e _).1 (key y i fun a t => (of_ideal_lem_55 l.le).2 ((e _).2 ((u a).2.2 t)))
  · obtain ⟨y, i, e⟩ := ideal_iff_lem_11 (A := A) c.1
    exact (e _).1 (key y i fun a t => (of_ideal_lem_55 l.le).2 ((e _).2 (aux_lem_33271 c.1 t)))
end aux_sym_8606

end aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412
