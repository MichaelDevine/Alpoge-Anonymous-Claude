import Proofs.MvPolynomial.MvpolyPowerSeriesSubmoduleEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.R
open aux_sym_6390.E IsLocalRing Polynomial
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)

variable {p n : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
theorem aux_sym_6615 {α : Type} (h : IsHausdorff (I p B) B) (D : α → B) (s : ∀ r, ∃ w, D r = p * D w) (r : α) : D r = 0 := eq_zero_of_ideal_lem_2 h pm fun k => by
  induction k generalizing r with
  | zero => simp
  | succ k ih => obtain ⟨w, e⟩ := s r; rw [e, pow_succ']; exact mul_dvd_mul_left _ (ih w)
theorem eq_zero_of_ring_hom_lem_7 {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (r : A →+* B) (z : (p : B) = 0) (e : r a = r b) :
    ∃ G, G * (a - b) = 0 ∧ IsUnit (r G) := ⟨_ - 1, by rw [sub_mul, (Commute.all a b).geom_sum₂_mul q, ha, hb, one_mul, sub_self], by
  obtain ⟨k, rfl⟩ := d
  simp [e, geom_sum₂_self, z]⟩
theorem eq_of_ring_hom_lem_56 [IsDomain A] [Nontrivial B] {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (r : A →+* B) (z : (p : B) = 0)
    (e : r a = r b) : a = b :=
  let ⟨_, g, u⟩ := eq_zero_of_ring_hom_lem_7 d ha hb r z e
  sub_eq_zero.1 ((mul_eq_zero.1 g).resolve_left fun o => u.ne_zero (o ▸ map_zero r))
theorem aux_eq_lem_13401 (c : aux_sym_1951 p A) {q : ℕ} (d : p ∣ q) {a b : A} (ha : a ^ q = a) (hb : b ^ q = b) (e : mk (I p A) a = mk _ b) : a = b :=
  let ⟨_, g, u⟩ := eq_zero_of_ring_hom_lem_7 d ha hb _ (aux_decl_421 pm) e
  sub_eq_zero.1 ((aux_sym_303 c u).mul_right_eq_zero.1 g)
theorem aux_lem_30136 (hp : p.Prime) : (I p ℤ).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
theorem aux_sym_818 (hp : p.Prime) : Nat.card (ℤ ⧸ I p ℤ) = p := (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
theorem aux_decl_332 {N : ℕ} (l : 1 < N) : (X ^ N - X : A[X]).Monic := monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast l))
theorem aux_decl_597 (hp : p.Prime) {t : Fin n → S} (h : aux_sym_9612 p (ev t)) [IsDomain (S ⧸ I p S)] {r : S} (d : ¬ (p : S) ∣ r) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (y : S →+* k), y r ≠ 0 ∧ (p : k) = 0 := by
  have := aux_lem_30136 hp
  let := Ideal.Quotient.field (I p ℤ)
  have := Nat.finite_of_card_ne_zero ((aux_sym_818 hp).trans_ne hp.ne_zero)
  have n : mk (I p S) r ∉ (⊥ : Ideal _) := mt aux_lem_436.1 d
  rw [← isJacobsonRing_iff.1 (aux_sym_8806 h).isJacobsonRing ⊥ Ideal.isRadical_bot, Ideal.jacobson, Ideal.mem_sInf] at n
  push Not at n
  obtain ⟨M, ⟨-, m⟩, n⟩ := n
  let := Ideal.Quotient.field M
  have f := RingHom.finite_iff_finiteType_of_isJacobsonRing.2 ((aux_sym_8806 h).comp_surjective (mk_surjective (I := M)))
  algebraize [(mk M).comp (aux_sym_27 p (Int.castRingHom S))]
  exact ⟨_, inferInstance, Module.finite_of_finite (ℤ ⧸ I p ℤ), (mk M).comp (mk _), mt eq_zero_iff_mem.1 n,
    by rw [← map_natCast (mk M), aux_decl_421 pm, map_zero]⟩
theorem aux_decl_111 (hp : p.Prime) {K : Type} [Field K] [Finite K] [IsDomain A] (z : (p : K) = 0) (u u' : K →+* A) : ∃ m, ∀ c, u' c = u c ^ p ^ m := by
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  let := ZMod.algebra K p
  let i := algebraMap A (FractionRing A)
  algebraize [i.comp u, (i.comp u).comp (algebraMap (ZMod p) K)]
  let v : K →ₐ[ZMod p] FractionRing A := ⟨i.comp u', DFunLike.congr_fun (RingHom.ext_zmod ((i.comp u').comp (algebraMap _ K)) _)⟩
  obtain ⟨m, e⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p K (v.restrictNormal' K)
  refine ⟨m, fun c => IsFractionRing.injective A (FractionRing A) ((v.restrictNormal_commutes K c).symm.trans ?_)⟩
  rw [Nat.card_zmod] at e
  rw [← map_pow, ← e]; rfl
theorem aux_sym_6199 (hp : p.Prime) {t : Fin n → S} (h : aux_sym_9612 p (ev t)) (c : aux_sym_6279 p S) [IsDomain (S ⧸ I p S)] (C : Subring S)
    (c1 : ∀ r : S, p * r ∈ C → r ∈ C) (c2 : ∀ r ∈ C, ∃ f : ℤ[X], f.IsPrimitive ∧ (p : S) ∣ aeval r f)
    (aux_sym_10146 : ∀ q τ, p ∣ q → 1 < q → τ ^ q = τ → τ ∈ C) :
    (∀ (B : Type) [CommRing B] (g g' : C →+* B), IsHausdorff (I p B) B → (∀ q τ, p ∣ q → τ ^ q = τ → g τ = g' τ) → ∀ r, g r = g' r) ∧
    ∀ (L : Type) [CommRing L] [IsDomain L] (u u' : C →+* L), (p : L) = 0 → ∃ m, ∀ r, u' r = u r ^ p ^ m := by
  have := aux_lem_30136 hp
  let := Ideal.Quotient.field (I p ℤ)
  have s : ∀ r : C, (p : S) ∣ r → (p : C) ∣ r := fun r ⟨w, e⟩ => ⟨⟨w, c1 w (e ▸ r.2)⟩, Subtype.ext e⟩
  have : IsDomain (C ⧸ I p C) := Function.Injective.isDomain (aux_sym_27 p C.subtype) ((injective_iff_map_eq_zero _).2 fun a e => by
    obtain ⟨a, rfl⟩ := mk_surjective a
    exact aux_lem_436.2 (s a (aux_lem_436.1 e)))
  let := (aux_sym_27 p (Int.castRingHom C)).toAlgebra
  have : Algebra.IsIntegral (ℤ ⧸ I p ℤ) (C ⧸ I p C) := ⟨fun a => IsAlgebraic.isIntegral (by
    obtain ⟨a, rfl⟩ := mk_surjective a
    obtain ⟨f, f1, f2⟩ := c2 a a.2
    refine ⟨f.map (mk _), fun z => (Nat.prime_iff_prime_int.1 hp).not_unit (f1 _ ((C_dvd_iff_dvd_coeff _ _).2 fun i =>
      aux_lem_436.1 ((coeff_map _ i).symm.trans (z ▸ coeff_zero i)))), ?_⟩
    rw [aeval_def, eval₂_map]
    exact (hom_eval₂ f (Int.castRingHom C) (mk _) a).symm.trans (aux_lem_436.2 (s _ (f2.trans (aeval_algHom_apply C.subtype.toIntAlgHom a f).dvd))))⟩
  let := (isField_of_isIntegral_of_isField' (S := C ⧸ I p C) (Field.toIsField (ℤ ⧸ I p ℤ))).toField
  have F : ∀ {L : Type} [CommRing L] (u : C →+* L), (p : L) = 0 → ∃ v : C ⧸ I p C →+* L, v.comp (mk _) = u := fun u z =>
    aux_sym_111 _ mk_surjective u fun r q => zero_dvd_iff.1 (z ▸ aux_sym_3308 u (aux_lem_436.1 q))
  obtain ⟨k, _, _, y, -, z⟩ := aux_decl_597 hp h (r := 1) (mt aux_lem_436.2 one_ne_zero)
  obtain ⟨v, -⟩ := F (y.comp C.subtype) z
  have := Finite.of_injective v v.injective
  refine ⟨fun B _ g g' b e r => sub_eq_zero.1 (aux_sym_6615 b (fun r => g r - g' r) (fun r => ?_) r), fun L _ _ u u' z => ?_⟩
  · cases nonempty_fintype (C ⧸ I p C)
    have := (CharP.charP_iff_prime_eq_zero hp).2 (aux_decl_421 (pm (A := C)))
    have d : p ∣ Fintype.card (C ⧸ I p C) := (CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero _)
    have l := Fintype.one_lt_card (α := C ⧸ I p C)
    have := c.2
    obtain ⟨τ, a, b⟩ := HenselianRing.is_henselian (I := I p S) _ (aux_decl_332 l) r
      (by simpa using aux_sym_6346.2 (aux_sym_3308 C.subtype (aux_iff_lem_164.1 ((map_pow _ _ _).trans (FiniteField.pow_card (mk (I p C) r)))))) (by
        obtain ⟨k, e⟩ := d
        simp [e, derivative_X_pow, aux_decl_421 (pm (A := S))])
    replace a : τ ^ Fintype.card (C ⧸ I p C) = τ := by simpa [sub_eq_zero] using a
    obtain ⟨w, b⟩ := s (r - ⟨τ, aux_sym_10146 _ τ d l a⟩) (dvd_sub_comm.1 (aux_sym_6346.1 b))
    exact ⟨w, by rw [eq_add_of_sub_eq b]; simp [e _ ⟨τ, _⟩ d (Subtype.ext a), mul_sub]⟩
  obtain ⟨u, rfl⟩ := F u z
  obtain ⟨u', rfl⟩ := F u' z
  exact (aux_decl_111 hp (aux_decl_421 pm) u u').imp fun m e r => e _

def ringHomPrimeComplexDef : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ : ℂ ≃+* ℂ, ∀ a ∈ V, IsAlgebraic ℚ a →
  V.valuation (σ a - a ^ p) < 1
variable {V : ValuationSubring ℂ}
theorem aux_lem_4304 : IsAlgClosed (ResidueField V) := .of_exists_root _ fun f m i => by
  obtain ⟨g, rfl, d, m'⟩ := lifts_and_degree_eq_and_monic (map_surjective _ residue_surjective f) m
  obtain ⟨z, e⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (d ▸ (degree_pos_of_irreducible i).ne')
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (⟨g, m', e⟩ : IsIntegral V z)
  rw [aeval_algebraMap_eq_zero_iff] at e
  exact ⟨residue V a, by rw [eval_map, eval₂_at_apply, show g.eval a = 0 from e, map_zero]⟩
theorem aux_lem_21176 {a : V} : residue V a = 0 ↔ V.valuation a < 1 := (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)
theorem aux_sym_638 {N : ℕ} (l : 1 < N) {c : ResidueField V} (e : c ^ N = c) : ∃ a : V, IsAlgebraic ℚ (a : ℂ) ∧ residue V a = c := by
  obtain ⟨c, rfl⟩ := residue_surjective c
  have : V.valuation (eval (c : ℂ) (X ^ N - X)) < 1 := by simpa using aux_lem_21176.1 (show residue V (c ^ N - c) = 0 by simp [e])
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (aux_decl_332 l), map_multiset_prod, Multiset.map_map] at this
  obtain ⟨a, a1, a2⟩ : ∃ a ∈ (X ^ N - X : ℂ[X]).roots, V.valuation (c - a) < 1 := by_contra fun q => this.not_ge
    (Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul) le_rfl (Multiset.forall_mem_map_iff.2 fun a m => not_lt.1 fun z => q ⟨a, m, z⟩))
  refine ⟨c - ⟨_, (V.valuation_le_one_iff _).1 a2.le⟩, ⟨X ^ N - X, (aux_decl_332 l).ne_zero, by simpa using (mem_roots'.1 a1).2⟩, ?_⟩
  rw [map_sub, sub_eq_self]; exact aux_lem_21176.2 a2
theorem aux_sym_560 {x : R →+* V} {a : R} (h : IsAlgebraic ℤ a) : IsAlgebraic ℚ (x a : ℂ) :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (h.algHom (V.subtype.comp x).toIntAlgHom)
def aux_sym_2504 (V : ValuationSubring ℂ) (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a : V, IsAlgebraic ℚ (a : ℂ) → ∃ m : σ a ∈ V, residue V ⟨_, m⟩ = residue V a ^ q
theorem aux_lem_27691 (σ : ℂ ≃+* ℂ) {a : ℂ} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) := h.algHom σ.toRingHom.toRatAlgHom
theorem aux_sym_2504.aux_sym_7769 {q : ℕ} {σ : ℂ ≃+* ℂ} (h : aux_sym_2504 V q σ) (z : q ≠ 0) : AuxNs399 V σ := fun a i => ⟨fun m => by_contra fun n => by
  obtain ⟨c, d⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (V.inv_mem_nonunits_iff.2 (.inr n))
  obtain ⟨b, e⟩ := h ⟨_, c⟩ i.inv
  rw [(residue_eq_zero_iff _).2 d, zero_pow z, aux_lem_21176, ← V.mem_nonunits_iff] at e
  simp only [map_inv₀, V.inv_mem_nonunits_iff, map_eq_zero] at e
  exact e.elim (fun z => n (z ▸ zero_mem V)) (· m), fun m => (h ⟨a, m⟩ i).1⟩

variable (hp : p.Prime) (aux_sym_6589 : V.valuation p < 1)
include hp aux_sym_6589
theorem aux_sym_53 (ex : ringHomPrimeComplexDef) (m : ℕ) : ∃ σ, aux_sym_2504 V (p ^ m) σ := by
  obtain ⟨σ, s⟩ := ex p V hp aux_sym_6589
  induction m with
  | zero => exact ⟨.refl _, fun a _ => ⟨a.2, by simp⟩⟩
  | succ m ih =>
    obtain ⟨τ, u⟩ := ih
    refine ⟨τ.trans σ, fun a i => ?_⟩
    obtain ⟨b, e⟩ := u a i
    have := s _ b (aux_lem_27691 τ i)
    refine ⟨by simpa using add_mem ((V.valuation_le_one_iff _).1 this.le) (pow_mem b p), ?_⟩
    rw [pow_succ, pow_mul, ← e, ← map_pow (residue V), ← sub_eq_zero, ← map_sub (residue V)]
    exact aux_lem_21176.2 this
omit hp in
theorem aux_sym_8905 : (p : ResidueField V) = 0 := map_natCast (residue V) p ▸ aux_lem_21176.2 aux_sym_6589
variable {t : Fin n → R} (g : AuxStruct114 p t)
include g
theorem aux_sym_4985 {r : R} (d : ¬ (p : R) ∣ r) : ∃ x : R →+* V, IsUnit (x r) ∧ (∀ a, IsAlgebraic ℚ (x a : ℂ)) ∧
    ∃ N, 1 < N ∧ ∀ a, residue V (x a) ^ N = residue V (x a) := by
  obtain ⟨h, -, _⟩ := g
  obtain ⟨k, _, _, y, aux_sym_2778, z⟩ := aux_decl_597 hp (aux_lem_14480 h) d
  cases nonempty_fintype k
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have := (CharP.charP_iff_prime_eq_zero hp).2 (aux_sym_8905 aux_sym_6589)
  let := ZMod.algebra k p
  let := ZMod.algebra (ResidueField V) p
  have := aux_lem_4304 (V := V)
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  let l := (IsAlgClosed.lift : k →ₐ[ZMod p] ResidueField V).toRingHom
  have e : ∀ c, l c ^ Fintype.card k = l c := fun c => by rw [← map_pow, FiniteField.pow_card]
  choose a a1 a2 using fun i => aux_sym_638 Fintype.one_lt_card (e (y (t i)))
  obtain ⟨x, ⟨x1, aux_sym_9368⟩, -⟩ := ring_hom_eq_lem_44 h V (ev a) (l.comp y) (eq_of_mvpoly_ring_hom_lem_14 (by simp [a2]))
  replace aux_sym_9368 : ∀ a, residue V (x a) = l (y a) := DFunLike.congr_fun aux_sym_9368
  obtain ⟨w, -, aux_sym_2416⟩ := aux_sym_8060 h (ev fun i => (⟨a i, mem_algebraicClosure_iff.2 (a1 i)⟩ : aux_sym_4014)) (RingHom.ker_isPrime (V.subtype.comp x)) (by
    rw [RingHom.comap_ker, RingHom.comp_assoc, x1, ← RingHom.ker_comp_of_injective _ (algebraMap aux_sym_4014 ℂ).injective, aux_lem_29786, aux_lem_29786]; rfl)
  refine ⟨x, (residue_ne_zero_iff_isUnit _).1 (aux_sym_9368 r ▸ (map_ne_zero l).2 aux_sym_2778), fun s => ?_, _, Fintype.one_lt_card, fun s => aux_sym_9368 s ▸ e _⟩
  obtain ⟨f, f1, f2⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ aux_sym_4014).2 (Algebra.IsAlgebraic.isAlgebraic (w s))
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨f, f1, (aeval_algHom_apply (V.subtype.comp x).toIntAlgHom s f).trans
    (aux_sym_2416.le ((aeval_algHom_apply w.toIntAlgHom s f).symm.trans f2))⟩
omit aux_sym_6589 in
theorem of_ring_hom_lem_79 {ι : R →+* S} (c : aux_sym_6279 p S) (i : AuxNs199 p ι) : let C := (have := g.2.2; have := aux_sym_9991 i; Subalgebra.algebraicClosure ℤ S).toSubring
    (∀ (B : Type) [CommRing B] (g g' : C →+* B), IsHausdorff (I p B) B → (∀ q τ, p ∣ q → τ ^ q = τ → g τ = g' τ) → ∀ r, g r = g' r) ∧
    ∀ (L : Type) [CommRing L] [IsDomain L] (u u' : C →+* L), (p : L) = 0 → ∃ m, ∀ r, u' r = u r ^ p ^ m := by
  have := g.2.2
  have := aux_sym_9991 i
  obtain ⟨j, _, -⟩ := (aux_sym_7045 p n R t hp g).2 S ι (aux_iff_lem_1207.2 ⟨c, i⟩)
  have := g.2.1
  have : CharZero S := charZero_of_inj_zero fun q e => by_contra fun z => (aux_lem_6309 g.1 (Nat.pos_of_ne_zero z)).ne_zero (j (by simp [e]))
  exact aux_sym_6199 hp (aux_lem_29786 ι t ▸ (aux_lem_14480 g.1).comp i.aux_sym_4369) c _ (fun r => .of_mul c.1.mem_nonZeroDivisors (isAlgebraic_natCast p))
    (fun r ⟨f, a, b⟩ => ⟨_, f.isPrimitive_primPart, aeval_primPart_eq_zero a b ▸ dvd_zero _⟩)
    fun q τ _ l e => ⟨_, (aux_decl_332 l).ne_zero, by simp [e]⟩
theorem aux_sym_4255 (ex : ringHomPrimeComplexDef) (v : aux_sym_1951 p V) {ι : R →+* S} (c : aux_sym_6279 p S) (i : AuxNs199 p ι) (x x' : S →+* V) :
    ∃ σ, AuxNs399 V σ ∧ ∀ a, IsAlgebraic ℤ a → (x' a : ℂ) = σ (x a) := by
  obtain ⟨a, b⟩ := of_ring_hom_lem_79 hp g c i
  obtain ⟨m, b⟩ := b _ (((residue V).comp x).comp (Subring.subtype _)) (((residue V).comp x').comp (Subring.subtype _)) (aux_sym_8905 aux_sym_6589)
  obtain ⟨σ, s⟩ := aux_sym_53 hp aux_sym_6589 ex m
  exact ⟨σ, s.aux_sym_7769 (pow_ne_zero _ hp.ne_zero), fun r l => congrArg Subtype.val (a V (x'.comp (Subring.subtype _))
    (((σ.toRingHom.comp (V.subtype.comp x)).comp (Subring.subtype _)).codRestrict V fun r => (s _ (aux_sym_560 r.2)).1) v.toIsHausdorff
    (fun q τ d e => eq_of_ring_hom_lem_56 d (by rw [← map_pow, e]) (by rw [← map_pow, e]) (residue V) (aux_sym_8905 aux_sym_6589) ((b τ).trans (s _ (aux_sym_560 τ.2)).2.symm)) ⟨r, l⟩)⟩
omit hp aux_sym_6589 g
theorem aux_sym_10180 (ex : ringHomPrimeComplexDef) : auxDef_2223 := fun p V n R _ t hp aux_sym_6589 v g x => ⟨fun Q _ η r g' d => by
  obtain ⟨y, aux_sym_2778, y2, -⟩ := aux_sym_4985 hp aux_sym_6589 g' d
  obtain ⟨S, _, ι, c, i⟩ := aux_sym_6390.E.aux_sym_7045 (aux_lem_6309 g.1 hp.pos)
  obtain ⟨x, rfl, -⟩ := aux_sym_383 c.1 i v pm x
  obtain ⟨z, b, -⟩ := aux_sym_383 c.1 i v pm (y.comp η)
  obtain ⟨σ, s, e⟩ := aux_sym_4255 hp aux_sym_6589 g ex v c i z x
  obtain ⟨w, u⟩ := aux_sym_2778.exists_right_inv
  replace u : (y r : ℂ) * w = 1 := congrArg Subtype.val u
  exact ⟨(σ.toRingHom.comp (V.subtype.comp y)).codRestrict V fun a => (s _ (y2 a)).2 (y a).2, .of_mul_eq_one
    ⟨σ w, (s _ (eq_inv_of_mul_eq_one_right u ▸ (y2 r).inv)).2 w.2⟩ (Subtype.ext ((map_mul σ _ _).symm.trans (u ▸ map_one σ))),
    fun a => aux_lem_27691 σ (y2 a), fun a l => Subtype.ext ((e _ (l.algHom ι.toIntAlgHom)).trans (congrArg (σ ·.1) (DFunLike.congr_fun b a))).symm⟩,
  fun _ _ _ y y' c => aux_sym_4255 hp aux_sym_6589 g ex v (aux_iff_lem_1207.1 c).1 (aux_iff_lem_1207.1 c).2 y y'⟩

end aux_sym_6671.aux_sym_2206.R
