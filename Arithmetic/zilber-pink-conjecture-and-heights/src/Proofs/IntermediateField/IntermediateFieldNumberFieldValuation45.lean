import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq20
import Proofs.MvPolynomial.MvpolyPolyLocalizationLt3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T aux_sym_6671.AuxNs64 MvPowerSeries
variable {σ : Type} {V : ValuationSubring ℂ} {p : ℕ}

local instance {k : Type} [Field k] : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
abbrev AuxNs78 (σ : Type) := Algebra.adjoin ℤ (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
theorem aux_lem_462 {O k : Type} [CommRing O] [CommRing k] {j : O →+* k} (i : Function.Injective j) : Function.Injective (map (σ := σ) j) :=
  fun _ _ q => MvPowerSeries.ext fun m => i (congrArg (coeff m) q)
theorem ring_hom_complex_eq_lem_16 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {φ : MvPowerSeries σ ℂ} (h : IsAlgebraic (AuxNs78 σ) φ) : (∀ a, IsAlgebraic ℚ (coeff a φ)) ∧
    ∃ s : Finset ℂ, ∀ g : ℂ ≃+* ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → ∀ a, g (coeff a φ) = coeff a φ := by
  classical
  obtain ⟨P, p0, e⟩ := h
  have aux_sym_638 : ∀ g : ℂ ≃+* ℂ, map g.toRingHom φ ∈ P.rootSet (MvPowerSeries σ ℂ) := fun g => by
    have c : ∀ a ∈ AuxNs78 σ, map g.toRingHom a = a := fun a q => by
      induction q using Algebra.adjoin_induction with
      | mem a q => obtain ⟨i, rfl⟩ := q; exact map_X _ i
      | algebraMap n => simp
      | add a b _ _ i j => rw [map_add, i, j]
      | mul a b _ _ i j => rw [map_mul, i, j]
    refine Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0, ?_⟩
    have := congrArg (map g.toRingHom) e
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, show (map g.toRingHom).comp (algebraMap (AuxNs78 σ) _) = algebraMap (AuxNs78 σ) _ from
      RingHom.ext fun a => c a a.2] at this
  have aux_sym_4494 := P.rootSet_finite (MvPowerSeries σ ℂ)
  have al : ∀ a, IsAlgebraic ℚ (coeff a φ) := fun a => aux_lem_11204 aux_sym_1524 (aux_sym_4494.image (coeff a)).countable fun g _ => ⟨_, aux_sym_638 g, coeff_map _ a φ⟩
  choose d hd using fun ψ : MvPowerSeries σ ℂ => show ∃ d, coeff d ψ = coeff d φ → ψ = φ by
    by_contra! c; exact (c 0).2 (MvPowerSeries.ext fun d => (c d).1)
  exact ⟨al, aux_sym_4494.toFinset.image fun ψ => coeff (d ψ) φ, fun g f a => (coeff_map g.toRingHom a φ).symm.trans (congrArg (coeff a)
    (hd _ ((coeff_map _ _ φ).trans (f _ (Finset.mem_image_of_mem (fun ψ => coeff (d ψ) φ) (aux_sym_4494.mem_toFinset.2 (aux_sym_638 g))) (al _)))))⟩
theorem aux_sym_6495 (hp : p.Prime) (h : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k] : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧
    ∀ a, IsAlgebraic ℚ a → (∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a) → V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  obtain ⟨π, aux_sym_8905, p0, p1, hπ⟩ := aux_sym_4795 hp V h k
  refine ⟨π, aux_sym_8905, p0, p1, fun a al f lt => not_lt.1 fun c => ?_⟩
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  obtain ⟨g, i, -, ne⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4978 k (aux_sym_9078.aux_sym_6397.aux_lem_11536 aux_sym_9078.F.aux_lem_3728) V hp.ne_zero h al fun b m e => by
    obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
    rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
    rw [← e, e', ← not_le] at c
    exact c (by simpa using zpow_le_zpow_right_of_le_one₀ z p1.le (show 1 ≤ t from lt))
  exact ne (f g i)
theorem aux_sym_4787 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hp : p.Prime) (h : V.valuation p < 1) {R : Type} [CommRing R] [Algebra aux_sym_4014 R]
    (τ τ' : R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) (y : ∀ i, ∃ y, τ y = .X i ∧ τ' y = .X i)
    (al : ∀ b, IsAlgebraic (AuxNs78 σ) (τ b) ∧ IsAlgebraic (AuxNs78 σ) (τ' b)) (aux_sym_8025 : ∀ b, aux_sym_4592 V (τ b) → aux_sym_4592 V (τ' b) → aux_sym_10453 V (τ' b - τ b))
    (b : R) (i : aux_sym_4592 V (τ b)) (i' : aux_sym_4592 V (τ' b)) : τ' b = τ b := by
  classical
  obtain ⟨a1, s, f⟩ := ring_hom_complex_eq_lem_16 aux_sym_1524 (al b).1
  obtain ⟨a2, s', f'⟩ := ring_hom_complex_eq_lem_16 aux_sym_1524 (al b).2
  obtain ⟨k, _, hk⟩ := aux_sym_4696 (s ∪ s')
  obtain ⟨π, aux_sym_8905, p0, p1, hπ⟩ := aux_sym_6495 hp h k
  have pa := aux_sym_9078.aux_sym_6397.of_complex_lem_325 k aux_sym_8905
  obtain ⟨Λ, mem⟩ : ∃ Λ : Subfield ℂ, ∀ a, a ∈ Λ ↔ IsAlgebraic ℚ a ∧ ∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a :=
    ⟨aux_sym_4014.toSubfield ⊓ ⨅ g : {g : ℂ ≃+* ℂ // ∀ b ∈ k, g b = b}, g.1.toRingHom.eqLocusField (.id ℂ), fun a =>
      and_congr mem_algebraicClosure_iff (Subfield.mem_iInf.trans Subtype.forall)⟩
  let O := V.toSubring ⊓ Λ.toSubring
  let ρ := (IsLocalRing.residue V).comp (O.subtype.codRestrict V fun a => a.2.1)
  have aux_sym_6612 : ∀ a, ρ a = 0 ↔ V.valuation a.1 < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have pl := (mem π).2 ⟨pa, fun g q => q π aux_sym_8905⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast ρ p).symm.trans ((aux_sym_6612 _).2 h))
  have aux_sym_9412 := aux_lem_462 (σ := σ) O.subtype_injective
  have key := fun N => aux_lem_4004 (p := p) ρ (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩) (fun z => p0 (congrArg Subtype.val z))
    (fun a => (aux_sym_6612 a).trans ⟨fun l => ⟨⟨a / π, (V.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hπ a ((mem _).1 a.2.2).1 ((mem _).1 a.2.2).2 l) zero_le), Λ.div_mem a.2.2 pl⟩,
      Subtype.ext (mul_div_cancel₀ _ p0).symm⟩, by
        rintro ⟨c, rfl⟩
        exact (map_mul V.valuation π c).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le p1 ((V.valuation_le_one_iff _).2 c.2.1))⟩)
    ((τ.toRingHom.prod τ'.toRingHom).range.comap ((map O.subtype).prodMap (map O.subtype)))
    (fun i => (y i).imp fun _ e => Prod.ext (e.1.trans (map_X O.subtype i).symm) (e.2.trans (map_X O.subtype i).symm)) (fun a b ⟨c, e⟩ => by
      have k : ∀ (t : R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) a, t c = map O.subtype (C ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩ * a) →
          t ((⟨π, mem_algebraicClosure_iff.2 pa⟩ : aux_sym_4014)⁻¹ • c) = map O.subtype a := fun t a e => by
        rw [map_smul, inv_smul_eq_iff₀ fun z => p0 (congrArg Subtype.val z), e, map_mul, map_C, Algebra.smul_def]; rfl
      exact ⟨_, Prod.ext (k τ a (congrArg Prod.fst e)) (k τ' b (congrArg Prod.snd e))⟩) (fun t ⟨c, e⟩ => by
      have e1 : τ c = map O.subtype t.1 := congrArg Prod.fst e
      have e2 : τ' c = map O.subtype t.2 := congrArg Prod.snd e
      have := aux_sym_8025 c (fun a => e1 ▸ (coeff a t.1).2.1) fun a => e2 ▸ (coeff a t.2).2.1
      rw [e1, e2, ← map_sub] at this
      rw [← sub_eq_zero, ← map_sub]
      exact MvPowerSeries.ext fun a => (aux_sym_6612 _).2 (this a)) (fun t ⟨c, e⟩ => by
      by_contra! q
      exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun f z => by_contra fun n => q f n (aux_sym_9412 (by
        rw [aeval_eq_of_mvpoly_ring_hom_lem_25, map_zero, ← show τ c = map O.subtype t.1 from congrArg Prod.fst e]; exact z)))).2 (al c).1) N
    (fun a => ⟨_, i a, (mem _).2 ⟨a1 a, fun g q => f g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩,
      fun a => ⟨_, i' a, (mem _).2 ⟨a2 a, fun g q => f' g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩) ⟨b, rfl⟩
  refine MvPowerSeries.ext fun a => by_contra fun n => ?_
  obtain ⟨N, l⟩ := aux_decl_198 hp V h ((a2 a).sub (a1 a)) pa (sub_ne_zero.2 n) p1
  obtain ⟨η, e⟩ := key N
  rw [← map_pow] at e
  rw [show coeff a (τ' b) - coeff a (τ b) = π ^ N * (coeff a η).1 from congrArg Subtype.val ((congrArg (coeff a) e).trans
    (coeff_C_mul a η _)), map_mul, map_pow] at l
  exact l.not_ge (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (coeff a η).2.1))

variable {T : aux_sym_6157} {m : T.aux_sym_6412} {K : IntermediateField ℚ ℂ} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {A : Subgroup T.G} {x : T.X}
  {I : Fin (T.n + 1) → m.κ} {τ : T.R →ₐ[aux_sym_4014] MvPowerSeries (Fin T.n) ℂ}
theorem aux_sym_8780 (φ : MvPowerSeries σ V) : map (IsLocalRing.residue V) φ = 0 ↔ aux_sym_10453 V (map V.subtype φ) :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun _ => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _))
theorem iff_of_alg_hom_complex_lem (V : ValuationSubring ℂ) (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries σ ℂ) : ∃ w : ValuationSubring T.Ω, ∀ f, aux_sym_4592 V (τ f) →
    T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ aux_sym_10453 V (τ f)) := by
  obtain ⟨t, e⟩ := ring_hom_eq_lem_5 (aux_lem_462 V.subtype_injective) (τ.toRingHom.comp ((map V.subtype).range.comap τ.toRingHom).subtype) fun a => a.2
  haveI := RingHom.ker_isPrime ((map (IsLocalRing.residue V)).comp t)
  obtain ⟨w, u⟩ := aux_sym_195 (f := T.ι.comp ((map V.subtype).range.comap τ.toRingHom).subtype) (aux_injective_lem_259.comp Subtype.val_injective)
    (RingHom.ker ((map (IsLocalRing.residue V)).comp t))
  exact ⟨w, fun f i => (u ⟨f, fun a => ⟨_, i a⟩, rfl⟩).imp_right (·.trans ((aux_sym_8780 _).trans (by rw [e]; rfl)))⟩
theorem poly_finset_eq_lem_7 (f : T.R) : f = ∑ j ∈ Finset.range ((T.aux_sym_9676 f).natDegree + 1), (T.aux_sym_9676 f).coeff j := by
  simpa [Polynomial.eval_eq_sum_range] using (eval_eq_lem_118 f).symm
variable (h : m.aux_sym_8606 V K π s p) (c : m.aux_sym_3628 V x) (u : V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1)
  (ty : T.aux_decl_553 x (m.z (I 0)) (fun b => m.z (I b.succ)) τ)
include h c u
theorem mvpoly_localization_eq_lem_5 : ∃ a : m.A V ⊤, V.valuation (T.ev x a.1) = 1 ∧ ((algebraMap (m.A V ⊤) (Localization.Away a)).comp
    (MvPolynomial.eval₂Hom (Subring.inclusion (m.aux_sym_1813 V)) fun b => ⟨_, m.aux_mem_lem_1810 V (I b)⟩)).Etale :=
  let ⟨d, k, v⟩ := c.2
  ⟨⟨_, mul_mem (m.aux_mem_lem_1651 V d) (mul_mem (m.aux_mem_lem_1810 V _) (m.aux_le_lem_2611 (h.gen.1 I)))⟩, by rw [map_mul, map_mul V.valuation, v, u, one_mul],
    h.aux_sym_4369 ⊤ le_top d k I _ _ _ rfl fun _ => rfl⟩
theorem aux_eq_lem_2233 : V.valuation (T.ev x (m.z (I 0))) = 1 := (aux_sym_9078.aux_sym_6397.aux_sym_6978 _ ((V.valuation_le_one_iff _).2 (c.1 _))
  ((V.valuation_le_one_iff _).2 (m.aux_mem_lem_930 c.1 _ (h.gen.1 I))) (map_mul (T.ev x) _ _ ▸ u)).1
include ty
theorem aux_lem_15318 (r : m.AuxNs243 aux_sym_4014 x) (f : T.R) : IsAlgebraic (AuxNs78 (Fin T.n)) (τ f) := by
  obtain ⟨a, v, e⟩ := mvpoly_localization_eq_lem_5 h c u
  let U := Subalgebra.algebraicClosure (AuxNs78 (Fin T.n)) (MvPowerSeries (Fin T.n) ℂ)
  haveI := charZero_of_injective_ringHom (C_injective (σ := Fin T.n) (R := ℂ))
  have k : ∀ a ∈ aux_sym_4014, C a ∈ U := fun a q => show IsAlgebraic (AuxNs78 (Fin T.n)) (algebraMap ℂ (MvPowerSeries (Fin T.n) ℂ) a) from
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q)).algebraMap.extendScalars (RingHom.injective_int _)
  have k' : ∀ a : aux_sym_4014, τ (algebraMap aux_sym_4014 T.R a) ∈ U := fun a => by rw [AlgHom.commutes]; exact k a a.2
  have := aux_sym_5595 (S₀ := AuxNs78 (Fin T.n)) e (τ.toRingHom.comp (m.A V ⊤).subtype) (fun z => by
    rw [← ty.1, show τ a.1 = 0 from z] at v; simp at v) fun P => show _ ∈ U by
      induction P using MvPolynomial.induction_on with
      | C a => obtain ⟨_, a, q, rfl⟩ := a; rw [MvPolynomial.eval₂Hom_C]; exact k' a
      | add a b i j => simpa only [map_add] using add_mem i j
      | mul_X a i j =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine mul_mem j (show τ (m.z (I i)) ∈ U from i.cases (ty.2.1 ▸ k _ (r _)) fun b => ?_)
        rw [ty.2.2 b]
        exact add_mem (k _ (r _)) (U.algebraMap_mem ⟨_, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  haveI ia := (Subalgebra.isAlgebraic_iff U).1 fun _ => id
  exact ((m.aux_lem_5776 f).map_of_comp_eq (T := U) ((τ.toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict U fun a => m.aux_sym_4136
    (S := U.toSubring.comap τ.toRingHom) (fun a _ => k' a) (fun i => this ⟨_, m.aux_mem_lem_1810 V i⟩) a.2) τ.toRingHom rfl).trans_isAlgebraic _
theorem coeff_iff_of_prime_lem (hp : p.Prime) (le : A ≤ m.Γ) (aux_sym_6690 : ∀ f ∈ m.B V A, aux_sym_4592 V (τ f)) : ∃ w, m.AuxNs417 V w ∧ ∀ b ∈ m.B V A,
    w.valuation (T.ι b) < 1 ↔ ∀ j, aux_sym_10453 V (τ ((T.aux_sym_9676 b).coeff j)) := by
  obtain ⟨a, v, e⟩ := mvpoly_localization_eq_lem_5 h c u
  obtain ⟨t, aux_sym_4369⟩ := ring_hom_eq_lem_5 (aux_lem_462 V.subtype_injective) (τ.toRingHom.comp (m.B V A).subtype) fun b => ⟨fun a => ⟨_, aux_sym_6690 _ b.2 a⟩, rfl⟩
  obtain ⟨γ, eg⟩ := ring_hom_eq_lem_5 (j := Polynomial.mapRingHom (m.B V A).subtype) (Polynomial.map_injective _ Subtype.val_injective)
    ((T.aux_sym_9676 : T.R →+* _).comp (m.B V A).subtype) fun b => (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, coeff_mem_lem_5 b.2 j⟩, rfl⟩
  obtain ⟨χ, aux_sym_4538⟩ : ∃ χ : m.B V A →+* Polynomial (MvPowerSeries (Fin T.n) (IsLocalRing.ResidueField V)), ∀ b j β,
      map V.subtype β = τ ((T.aux_sym_9676 b.1).coeff j) → (χ b).coeff j = map (IsLocalRing.residue V) β :=
    ⟨(Polynomial.mapRingHom ((map (IsLocalRing.residue V)).comp t)).comp γ, fun b j β q => (Polynomial.coeff_map _ j).trans (congrArg
      (map (IsLocalRing.residue V)) (aux_lem_462 V.subtype_injective ((aux_sym_4369 _).trans ((congrArg τ ((Polynomial.coeff_map _ j).symm.trans
        (congrArg (·.coeff j) (eg b)))).trans q.symm))))⟩
  have aux_sym_5270 : ∀ b, χ b = 0 ↔ ∀ j, aux_sym_10453 V (τ ((T.aux_sym_9676 b.1).coeff j)) := fun b => Polynomial.ext_iff.trans (forall_congr' fun j => by
    rw [aux_sym_4538 b j _ (aux_sym_4369 ⟨_, coeff_mem_lem_5 b.2 j⟩), Polynomial.coeff_zero, aux_sym_8780, aux_sym_4369]; rfl)
  have aux_sym_5336 : ∀ b q j β, T.aux_sym_235 j b → map V.subtype β = τ b → χ ⟨b, q⟩ = .monomial j (map (IsLocalRing.residue V) β) := fun b q j β d e =>
    Polynomial.ext fun i => by
      rw [Polynomial.coeff_monomial, aux_sym_4538 _ i (if j = i then β else 0) (by rw [aux_eq_lem_15515 d, Polynomial.coeff_monomial]; split_ifs <;> simp [e])]
      split_ifs <;> simp
  let ψ := χ.comp (Subring.inclusion (m.aux_le_lem_1756 le))
  have aux_sym_5555 : ∀ a, ψ a = χ ⟨a.1, m.aux_le_lem_1756 le a.2⟩ := fun a => congrArg χ (aux_eq_lem_4490 _ a)
  haveI := RingHom.ker_isPrime χ
  haveI := RingHom.ker_isPrime ψ
  haveI := h.aux_sym_9431
  let φ := ((T.ev x : T.R →+* ℂ).comp (T.aux_sym_2745 V ⊤).subtype).codRestrict V fun a => m.aux_mem_lem_930 c.1 _ (m.aux_sym_1813 V a.2)
  have aux_sym_6612 : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a.1 < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have q := aux_sym_9137 e (m.aux_sym_251 V ⊤) (RingHom.ker ψ) (h.aux_sym_2810 hp _ (by
      rw [RingHom.mem_ker, map_natCast, ← map_natCast ((Polynomial.C.comp C).comp (IsLocalRing.residue V)), RingHom.comp_apply,
        (aux_sym_6612 p).2 h.aux_sym_4978.1, map_zero])) (fun z => by
      rw [poly_finset_eq_lem_7 a.1, map_sum] at v
      exact (Valuation.map_sum_lt _ one_ne_zero fun j _ => ty.1 _ ▸ (aux_sym_5270 _).1 ((aux_sym_5555 a).symm.trans z) j 0).ne v) fun P z => by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have := (aux_sym_6612 _).1 (aux_lem_4418 ((IsLocalRing.residue V).comp φ) (fun b => IsLocalRing.residue V ⟨_, c.1 (I b)⟩)
      (mt (aux_sym_6612 _).1 (aux_eq_lem_2233 h c u).not_lt) (ψ.comp _) (by
        rintro ⟨_, a, q, rfl⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, aux_eq_lem_4490, aux_sym_5555, aux_sym_5336 _ _ 0 (C (φ ⟨_, a, q, rfl⟩)) (alg_hom_lem_50 a) (by
          rw [map_C, AlgHom.commutes]; exact congrArg C ((T.ev x).commutes a)), map_C]; rfl)
      (by rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', aux_sym_5555, aux_sym_5336 _ _ 1 (C ⟨_, c.1 (I 0)⟩) (m.aux_sym_7014 _) (by rw [map_C, ty.2.1]; rfl), map_C])
      (fun b => by
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', aux_sym_5555, aux_sym_5336 _ _ 1 (C ⟨_, c.1 (I b.succ)⟩ + .X b) (m.aux_sym_7014 _) (by
          rw [map_add, map_C, map_X, ty.2.2 b]; rfl), map_add, map_C, map_X]) z d)
    generalize P.coeff d = y at this
    obtain ⟨_, a, q, rfl⟩ := y
    exact Ideal.mul_mem_right _ _ (mem_of_alg_hom_complex_lem_3 ((congrArg V.valuation ((T.ev x).commutes a)).symm.trans_lt this) _ rfl)
  obtain ⟨w, o⟩ := iff_of_ideal_lem_35 (RingHom.ker χ)
  exact ⟨w, fun a => (o ⟨_, m.aux_le_lem_1756 le a.2⟩).imp_right (·.trans (by rw [← q, RingHom.mem_ker, RingHom.mem_ker, aux_sym_5555])),
    fun b t => (o ⟨b, t⟩).2.trans (aux_sym_5270 _)⟩
theorem of_prime_lem_69 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hp : p.Prime) (l : m.AuxNs34 A) (r : m.AuxNs243 aux_sym_4014 x) (aux_sym_6690 : ∀ f ∈ m.B V A, aux_sym_4592 V (τ f)) : m.aux_sym_9612 V A := by
  obtain ⟨w, g1, g2⟩ := coeff_iff_of_prime_lem h c u ty hp l.le aux_sym_6690
  obtain ⟨v, aux_sym_6589⟩ := iff_of_alg_hom_complex_lem V τ
  have aux_sym_7015 := fun b (t : b ∈ m.B V A) j => aux_sym_6589 _ (aux_sym_6690 _ (coeff_mem_lem_5 t j))
  replace g2 : ∀ b ∈ m.B V A, w.valuation (T.ι b) < 1 ↔ ∀ j, v.valuation (T.ι ((T.aux_sym_9676 b).coeff j)) < 1 := fun b t =>
    (g2 b t).trans (forall_congr' fun j => (aux_sym_7015 b t j).2.symm)
  have aux_sym_2765 : ∀ {a b}, v.valuation a < 1 → b ∈ v → v.valuation (a * b) < 1 := fun i j => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le i ((v.valuation_le_one_iff _).2 j))
  suffices key : ∀ g ∈ m.Γ, (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A by
    refine h.aux_lem_23727 hp l fun g a w' u' i => ?_
    letI := aux_sym_299 V l.le
    obtain ⟨G, _, _, _, _, _, _, κ, aux_sym_6786, -, -, aux_sym_10448⟩ := l.aux_sym_7594 fun _ => h.aux_decl_130
    obtain ⟨q, _, e⟩ := g1.aux_sym_5619 A
    obtain ⟨q', _, e'⟩ := u'.aux_sym_5619 A
    obtain ⟨t, k⟩ := aux_decl_44 (G := G) (A := m.A V ⊤) q' q fun a z =>
      (of_ideal_lem_55 l.le).2 ((e _).2 ((g1 a).2.2 ((u' a).2.1 ((e' _).1 ((of_ideal_lem_55 l.le).1 z)))))
    obtain ⟨t, rfl⟩ := aux_sym_6786 t
    have := key (t * g * t.1⁻¹) (mul_mem (mul_mem t.2 a) (inv_mem t.2)) fun b o => by
      have o' := l.aux_sym_472 V (inv_mem t.2) o
      have := (e _).1 (k ⟨_, sub_mem (l.aux_sym_472 V a o') o'⟩ ((e' _).2 (i _ o')))
      rw [aux_sym_10448] at this
      replace this : w.valuation (T.ι (T.ρ t (T.ρ g (T.ρ t.1⁻¹ b) - T.ρ t.1⁻¹ b))) < 1 := this
      rwa [map_sub (T.ρ t), aux_eq_lem_28, ← aux_eq_lem_12397, ← aux_eq_lem_12397] at this
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using l.aux_sym_2804.conj_mem' ⟨_, l.le this⟩ this t
  intro g a i
  replace i : ∀ b ∈ m.B V A, v.valuation (T.ι (T.ρ g b - b)) < 1 := fun b t => by
    rw [poly_finset_eq_lem_7 (T.ρ g b - b), map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (g2 _ (sub_mem (l.aux_sym_472 V a t) t)).1 (i b t) j
  have hom : ∀ j, ∀ b ∈ T.aux_sym_35 A, T.aux_sym_235 j b → T.ι b ∈ v → T.ι (T.ρ g b) ∈ v → v.valuation (T.ι (T.ρ g b - b)) < 1 := fun j b t d o o' => by
    have aux_sym_2567 : T.ι b / T.ι 1 ∈ w := by
      rw [map_one, div_one]
      by_contra n
      obtain ⟨s, s1, y, aux_sym_2778, e, q⟩ := h.aux_decl_367 l.le g1 (aux_sym_4831 A).one_mem t (fun z => n (by simp [z])) (by
        simpa using (w.mem_or_inv_mem _).resolve_left n)
      obtain rfl : s = y * b := (mul_one s).symm.trans q
      have y2 := (g2 y aux_sym_2778).1 (not_not.1 fun z => n (by
        rw [map_mul, map_mul, (aux_iff_lem_1376 w (g1.int (m.aux_sym_7997.1 aux_sym_2778).2)).2 z, one_mul] at e
        exact (w.valuation_le_one_iff _).1 e.le))
      refine ((g2 _ s1).2 fun n => ?_).ne e
      rw [map_mul, aux_eq_lem_15515 d, Polynomial.coeff_mul, map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun z _ => ?_
      rw [map_mul, Polynomial.coeff_monomial]
      exact aux_sym_2765 (y2 _) (by split_ifs; exacts [o, by simp])
    obtain ⟨s, s1, y, aux_sym_2778, e, q⟩ := h.aux_decl_367 l.le g1 t (aux_sym_4831 A).one_mem one_ne_zero aux_sym_2567
    obtain ⟨n, z⟩ := not_forall.1 (mt (g2 s s1).2 e.not_lt)
    have q' := congrArg (fun y => (T.aux_sym_9676 y).coeff (n + j)) q
    simp only [mul_one, map_mul, aux_eq_lem_15515 d, Polynomial.coeff_mul_monomial] at q'
    have := Valuation.map_sub_lt _ (i _ (coeff_mem_lem_5 aux_sym_2778 (n + j))) (aux_sym_2765 (i _ (coeff_mem_lem_5 s1 n)) o')
    rwa [← q', ← map_mul, ← map_sub, map_mul (T.ρ g), show ∀ a a' b b' : T.R, a' * b' - a * b - (a' - a) * b' = a * (b' - b) from
      fun _ _ _ _ => by ring, map_mul, map_mul, (aux_iff_lem_1376 v (aux_sym_7015 s s1 n).1).2 z, one_mul] at this
  have z0 : (⟨_, r (I 0)⟩ : aux_sym_4014) ≠ 0 := fun z => by simpa [show T.ev x _ = 0 from congrArg Subtype.val z] using aux_eq_lem_2233 h c u
  have aux_sym_8275 := fun i t (k : t ∈ A) => m.aux_sym_961 i t (l.le k)
  have eq := aux_sym_4787 aux_sym_1524 hp h.aux_sym_4978.1 (τ.comp (aux_sym_4831 A).val) ((τ.comp (T.ρ g).toAlgHom).comp (aux_sym_4831 A).val) (fun b =>
    ⟨⟨_, aux_sym_8275 (I b.succ)⟩ - algebraMap aux_sym_4014 _ ⟨_, r (I b.succ)⟩, by
      simp only [map_sub, AlgHom.commutes]
      exact ⟨sub_eq_of_eq_add' (ty.2.2 b), sub_eq_of_eq_add' ((congrArg τ (m.aux_sym_961 _ g a)).trans (ty.2.2 b))⟩⟩)
    (fun b => ⟨aux_lem_15318 h c u ty r _, aux_lem_15318 h c u ty r _⟩) fun ⟨b, t⟩ o o' => by
      replace o : aux_sym_4592 V (τ b) := o
      replace o' : aux_sym_4592 V (τ (T.ρ g b)) := o'
      let z := (⟨_, r (I 0)⟩ : aux_sym_4014)⁻¹ • m.z (I 0)
      let b' := ∑ j ∈ Finset.range ((T.aux_sym_9676 b).natDegree + 1), (T.aux_sym_9676 b).coeff j * z ^ ((T.aux_sym_9676 b).natDegree - j)
      have e : ∀ t ∈ m.Γ, τ (T.ρ t b') = τ (T.ρ t b) := fun t k => by
        have : τ (T.ρ t z) = 1 := by
          rw [map_smul, map_smul, m.aux_sym_961 _ t k, inv_smul_eq_iff₀ z0, ty.2.1, Algebra.smul_def, mul_one]; rfl
        conv_rhs => rw [poly_finset_eq_lem_7 b]
        simp only [b', map_sum, map_mul, map_pow, this, one_pow, mul_one]
      have e1 : τ b' = τ b := by simpa using e 1 (one_mem _)
      rw [← e1] at o
      rw [← e g a] at o'
      change aux_sym_10453 V (τ (T.ρ g b) - τ b)
      rw [← e1, ← e g a, ← map_sub]
      refine (aux_sym_6589 _ fun d => by rw [map_sub, map_sub]; exact sub_mem (o' d) (o d)).2.1 (hom (T.aux_sym_9676 b).natDegree b' ((aux_sym_4831 A).sum_mem fun j _ =>
        mul_mem (coeff_mem_lem_58 t j) (pow_mem ((aux_sym_4831 A).smul_mem (aux_sym_8275 _) _) _)) (fun s y => ?_) (aux_sym_6589 _ o).1 (aux_sym_6589 _ o').1)
      simp only [b', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j q => ?_
      have := aux_lem_10103 (coeff_lem_24 b j) (aux_lem_17953 (f := z) (j := 1) (fun s y => by simp [z, aux_sym_4673]) ((T.aux_sym_9676 b).natDegree - j)) s y
      rwa [one_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q))] at this
  refine A.inv_mem_iff.1 (m.aux_sym_10556 (x := x) l.op l.le (inv_mem a) fun f t => ?_)
  obtain ⟨n, q⟩ := h.aux_mem_lem_1027 hp t
  have : τ (T.ρ g (p ^ n * f)) = τ (p ^ n * f) := eq ⟨_, (m.aux_sym_7997.1 q).1⟩ (aux_sym_6690 _ q) (aux_sym_6690 _ (l.aux_sym_472 V a q))
  have := (ty.1 _).symm.trans ((congrArg constantCoeff this).trans (ty.1 _))
  rw [aux_eq_lem_303] at this
  simpa [hp.ne_zero] using this
omit h c u ty
theorem aux_lem_276 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) : primeCoeffDef_6 := fun _ _ _ _ _ _ _ hp _ h _ o le n k => k.elim (h.aux_sym_939 hp ⟨o, le, n⟩)
  fun ⟨_, _, _, c, r, u, ty, aux_sym_6690⟩ => of_prime_lem_69 h c u ty aux_sym_1524 hp ⟨o, le, n⟩ r aux_sym_6690

end aux_sym_6671.aux_sym_7922
