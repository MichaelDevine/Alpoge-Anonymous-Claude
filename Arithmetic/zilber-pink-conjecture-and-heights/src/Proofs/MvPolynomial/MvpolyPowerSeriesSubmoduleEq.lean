import Proofs.Derivation.DerivationMvpolyMatrixEq57

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.R
open aux_sym_6390.E IsLocalRing
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)

variable {p n : ℕ} {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
theorem aux_lem_6361 [IsDomain A] {e : Fin n → R} (c : CompleteOrthogonalIdempotents e) (x : R →+* A) : ∃ i, x (e i) = 1 := by
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((c.map x).complete ▸ one_ne_zero)
  exact ⟨i, (IsIdempotentElem.iff_eq_zero_or_one.1 ((c.map x).idem i)).resolve_left h⟩
theorem aux_decl_45 {J P : Ideal R} (a : P.IsPrime) {h : R} (n : h ∉ P) (l : J ≤ P) (m : ∀ x ∈ P, h * x ∈ J) :
    (J.map (algebraMap R (Localization.Away h))).IsPrime := by
  convert IsLocalization.isPrime_of_isPrime_disjoint (.powers h) (Localization.Away h) P a ((Ideal.disjoint_powers_iff_notMem h a.isRadical).2 n)
    using 1
  exact le_antisymm (Ideal.map_mono l) (Ideal.map_le_iff_le_comap.2 fun x q => Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _
    (IsLocalization.Away.algebraMap_isUnit h)).1 (map_mul (algebraMap R (Localization.Away h)) h x ▸ Ideal.mem_map_of_mem _ (m x q))))
theorem aux_sym_158 : auxDef_10406 := fun n R _ t h p hp => by
  classical
  have : (I p ℤ).IsPrime := hp.elim (fun e => by simpa [I, e] using Ideal.isPrime_bot) fun a =>
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 a.ne_zero)).2 (Nat.prime_iff_prime_int.1 a)
  have := IsPrincipalIdealRing.of_surjective (mk (I p ℤ)) mk_surjective
  obtain ⟨-, m, e, e1, e2⟩ := aux_decl_481 (eval_iff_lem_8.1 (aux_lem_14480 (p := p) h))
  obtain ⟨-, m', f, f1, f2⟩ := aux_decl_481 h
  have : ∀ i, ∃ a, mk (I p R) a = e i ∧ AuxStruct114 p (algebraMap R (Localization.Away a) ∘ t) := fun i => by
    have := e2 i
    obtain ⟨a, ha⟩ := mk_surjective (e i)
    obtain ⟨j, b⟩ := aux_lem_6361 f1 ((mk (span {1 - e i})).comp (mk (I p R)))
    have k : ∀ x ∈ span {1 - e i}, e i * x = 0 := fun x q => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 q
      rw [← mul_assoc, (e1.idem i).mul_one_sub_self, zero_mul]
    replace b : 1 - mk (I p R) (f j) ∈ span {1 - e i} := Ideal.Quotient.eq.1 b.symm
    have c : mk (I p R) (a * f j) = e i := by rw [map_mul, ha]; linear_combination -k _ b
    have d : a * f j ∉ (span {1 - e i}).comap (mk (I p R)) := fun q => this.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have := add_mem (Ideal.mem_span_singleton_self (1 - e i)) (Ideal.mem_comap.1 q)
      rwa [c, sub_add_cancel] at this))
    have d1 := aux_decl_45 (f2 j) (fun q => d ((Ideal.span_singleton_le_iff_mem (Ideal.comap (mk (I p R)) _)).2 b q)) bot_le fun x q => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 q
      rw [mul_assoc, ← mul_assoc (f j), (f1.idem j).mul_one_sub_self]; simp
    have d2 := aux_decl_45 (J := I p R) (this.comap _) d (fun x q => by simp [eq_zero_iff_mem.2 q]) fun x q =>
      eq_zero_iff_mem.1 (by rw [map_mul, c, k _ q])
    rw [Ideal.map_bot] at d1
    rw [eq_of_ring_hom_lem_316] at d2
    exact ⟨_, c, (iff_of_ring_hom_lem_34 h _).2 (RingHom.etale_algebraMap.2 inferInstance), IsDomain.of_bot_isPrime _, inferInstance⟩
  choose a a1 a2 using this
  refine ⟨Finset.univ.image a, Finset.forall_mem_image.2 fun i _ => ⟨aux_iff_lem_164.1 (by rw [map_mul, a1, (e1.idem i).eq]), a2 i⟩, fun k _ _ x z => ?_⟩
  obtain ⟨y, rfl⟩ := aux_sym_111 (mk (I p R)) mk_surjective x fun r q => zero_dvd_iff.1 (z ▸ map_dvd x (aux_lem_436.1 q))
  obtain ⟨i, b⟩ := aux_lem_6361 e1 y
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (congrArg y (a1 i)).trans b⟩
theorem push : auxDef_11580 := fun n R _ t h p S R' A _ _ _ ψ ψ' J ξ aux_sym_444 hp e _ m u c => by
  obtain ⟨Q, _, η, η', aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_9620, -⟩ := aux_sym_5310 S R R' ψ ψ'
  obtain ⟨ζ, rfl, rfl⟩ := aux_sym_9620 A ξ aux_sym_444 c
  obtain ⟨E, a, b⟩ := aux_sym_158 n Q (η ∘ t) ((iff_of_ring_hom_lem_34 h η).2 (aux_sym_4257 e)) p (.inr hp)
  obtain ⟨g, g1, g2⟩ := b (A ⧸ J) ((mk J).comp ζ) (by rw [map_natCast, aux_decl_421 m])
  have u : IsUnit (ζ g) := by simpa using u _ (Ideal.Quotient.eq.1 g2)
  let l := algebraMap Q (Localization.Away g)
  have z := IsLocalization.Away.lift_comp (S := Localization.Away g) g u
  refine ⟨_, _, l.comp η, l.comp η', IsLocalization.Away.lift g u, (a g g1).2, congrArg l.comp aux_sym_1323, congrArg (·.comp η) z,
    congrArg (·.comp η') z, fun q => ?_⟩
  obtain ⟨k, s, e⟩ := IsLocalization.Away.surj g q
  refine ⟨l s, by rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, aux_sym_1492]; exact ⟨s, trivial, rfl⟩, ?_⟩
  rw [← e, ← mul_one_sub]
  refine (Dvd.dvd.trans ?_ (one_sub_dvd_one_sub_pow _ k)).mul_left q
  rw [← (IsLocalization.Away.algebraMap_isUnit g).dvd_mul_left, mul_one_sub, ← map_mul, ← map_sub]
  exact aux_sym_3308 _ (dvd_sub_comm.1 (a g g1).1)
theorem aux_sym_229 : auxDef_9209 := fun F _ P S S' h h' _ _ e e' => by
  obtain ⟨Q, _, η, η', aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_9620, -⟩ := aux_sym_5310 P S S' (Subring.inclusion h) (Subring.inclusion h')
  obtain ⟨m, m1, aux_sym_1112⟩ := aux_sym_9620 ↥(S ⊔ S') (Subring.inclusion le_sup_left) (Subring.inclusion le_sup_right) rfl
  have s : Function.Surjective m := fun y => by
    obtain ⟨q, e⟩ : y.1 ∈ ((S ⊔ S').subtype.comp m).range := sup_le (c := RingHom.range _)
      (fun a b => ⟨η ⟨a, b⟩, congrArg Subtype.val (DFunLike.congr_fun m1 _)⟩)
      (fun a b => ⟨η' ⟨a, b⟩, congrArg Subtype.val (DFunLike.congr_fun aux_sym_1112 _)⟩) y.2
    exact ⟨q, Subtype.ext e⟩
  have E := aux_sym_10632 e (aux_sym_4257 e')
  obtain ⟨-, n, f, f1, f2⟩ := aux_decl_481 E
  obtain ⟨i, b⟩ := aux_lem_6361 f1 m
  have k : span {1 - f i} = RingHom.ker m := aux_decl_62 E (f2 i) (RingHom.ker_isPrime m) ((Ideal.span_singleton_le_iff_mem _).2 (by simp [b]))
    fun a q => by
      obtain rfl : a = 0 := Subtype.ext (congrArg (S ⊔ S').subtype ((DFunLike.congr_fun m1 _).symm.trans q))
      exact zero_mem _
  have : m.Etale := by
    algebraize [m]
    refine ⟨(Algebra.FormallyEtale.iff_of_surjective s).2 ?_, RingHom.FinitePresentation.of_surjective m s (k ▸ Submodule.fg_span_singleton _)⟩
    rw [RingHom.algebraMap_toAlgebra, ← k, IsIdempotentElem, Ideal.span_singleton_mul_span_singleton, (f1.idem i).one_sub.eq]
  refine ⟨m1 ▸ aux_sym_10632 (aux_sym_4257 e') this, fun R κ _ _ _ μ μ' x ε _ c c1 c2 => ?_⟩
  obtain ⟨ν, rfl, rfl⟩ := aux_sym_9620 R μ μ' c
  have a : ⊤ ≤ (x.comp ν).eqLocus (ε.comp m) := aux_sym_1492 ▸ sup_le (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun (m1 ▸ c1) a)
    (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun (aux_sym_1112 ▸ c2) a)
  have d : ν (f i) = 1 := (IsIdempotentElem.iff_eq_zero_or_one.1 ((f1.idem i).map ν)).resolve_left fun z => by
    simpa [z, b] using show x (ν (f i)) = ε (m (f i)) from a trivial
  obtain ⟨g, rfl⟩ := aux_sym_111 m s ν fun z q => (Ideal.span_singleton_le_iff_mem (RingHom.ker ν)).2 (by simp [d]) (k.ge q)
  exact ⟨g, m1 ▸ rfl, aux_sym_1112 ▸ rfl⟩

theorem aux_sym_8060 {φ : S →+* R} (h : φ.Etale) {k : Type} [Field k] [IsAlgClosed k] (x : S →+* k) {q : Ideal R} (a : q.IsPrime)
    (e : q.comap φ = RingHom.ker x) : ∃ y : R →+* k, y.comp φ = x ∧ RingHom.ker y = q := by
  have := RingHom.ker_isPrime x
  algebraize [φ]
  let := (Ideal.ResidueField.map _ q φ e.symm).toAlgebra
  let := (Ideal.ResidueField.lift (RingHom.ker x) x le_rfl fun s m => Ne.isUnit m).toAlgebra
  have : IsScalarTower S (RingHom.ker x).ResidueField q.ResidueField :=
    .of_algebraMap_eq fun s => (Ideal.ResidueField.map_algebraMap _ q φ e.symm s).symm
  have := Algebra.QuasiFinite.iff_of_isArtinianRing.1 (.of_restrictScalars S (RingHom.ker x).ResidueField q.ResidueField)
  let l : q.ResidueField →ₐ[(RingHom.ker x).ResidueField] k := IsAlgClosed.lift
  refine ⟨l.toRingHom.comp (algebraMap R _), RingHom.ext fun s => (congrArg l (Ideal.ResidueField.map_algebraMap _ q φ e.symm s).symm).trans
    ((l.commutes _).trans (Ideal.ResidueField.lift_algebraMap _ _ _ _ s)), ?_⟩
  rw [← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 l.toRingHom.injective]
  exact q.ker_algebraMap_residueField
theorem eq_of_ring_hom_lem_348 {φ : S →+* R} (h : φ.Etale) [IsDomain A] [Nontrivial B] (r : A →+* B) {x y : R →+* A} (e : x.comp φ = y.comp φ)
    (e' : ∀ s, r (x s) = r (y s)) : x = y := RingHom.ext fun s => by
  obtain ⟨_, a, b, c, d⟩ := aux_decl_401 φ h
  refine sub_eq_zero.1 ((mul_eq_zero.1 (d A x y e s)).resolve_left fun z => ?_)
  have := congrArg r z
  simp only [map_sum, map_mul, e'] at this
  simp only [← map_mul, ← map_sum, c, map_one, map_zero, one_ne_zero] at this
theorem power_series_ring_hom_eq_lem_4 : RingHom.ker (PowerSeries.constantCoeff (R := A)) = span {PowerSeries.X} :=
  Ideal.ext fun _ => (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff).symm
theorem power_series_ring_hom_eq_lem_6 {φ : S →+* R} (h : φ.Etale) (ε : S →+* PowerSeries A) (x : R →+* A) (e : x.comp φ = PowerSeries.constantCoeff.comp ε) :
    ∃ θ : R →+* PowerSeries A, (∀ a, PowerSeries.constantCoeff (θ a) = x a) ∧ θ.comp φ = ε :=
  aux_sym_3519 h _ PowerSeries.constantCoeff_surj (power_series_ring_hom_eq_lem_4 (A := A) ▸ inferInstance) ε x e
theorem ring_hom_eq_lem_44 {φ : S →+* R} (h : φ.Etale) {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) (ε : S →+* V)
    (x : R →+* ResidueField V) (e : x.comp φ = (residue V).comp ε) : ∃! x' : R →+* V, x'.comp φ = ε ∧ (residue V).comp x' = x := by
  refine existsUnique_of_exists_of_unique ?_ fun x y a b => eq_of_ring_hom_lem_348 h (residue V) (a.1.trans b.1.symm) (DFunLike.congr_fun (a.2.trans b.2.symm))
  obtain ⟨Q, _, η, η', aux_sym_1323, -, aux_sym_4257, -, aux_sym_9620, -⟩ := aux_sym_5310 S V R ε φ
  obtain ⟨ζ, z, rfl⟩ := aux_sym_9620 _ _ _ e.symm
  replace z : ∀ a, ζ (η a) = residue V a := DFunLike.congr_fun z
  have E := aux_sym_4257 h
  have := RingHom.ker_isPrime ζ
  obtain ⟨P, l, a, b⟩ : ∃ P ≤ RingHom.ker ζ, P.IsPrime ∧ ⊥ = P.comap η := by
    algebraize [η]
    obtain ⟨P, l, a, b⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := ⊥) (q := .under V (RingHom.ker ζ)) (RingHom.ker ζ) bot_le
    exact ⟨P, l, a, b.1⟩
  obtain ⟨y, aux_sym_2778, rfl⟩ := aux_sym_8060 E V.subtype a (b.symm.trans ((RingHom.injective_iff_ker_eq_bot _).1 V.subtype_injective).symm)
  replace aux_sym_2778 : ∀ a, y (η a) = a := DFunLike.congr_fun aux_sym_2778
  have m : ∀ τ, y τ ∈ V := fun τ => by_contra fun q => by
    obtain ⟨c, d⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.1 (V.inv_mem_nonunits_iff.2 (.inr q))
    have : ζ (τ * η ⟨_, c⟩ - 1) = 0 := l (show y _ = 0 by
      rw [map_sub, map_mul, aux_sym_2778, map_one, mul_inv_cancel₀ fun z : y τ = 0 => q (z ▸ zero_mem V), sub_self])
    simp [z, (residue_eq_zero_iff _).2 d] at this
  refine ⟨(y.codRestrict V m).comp η', RingHom.ext fun s => Subtype.ext ((congrArg y (DFunLike.congr_fun aux_sym_1323 s).symm).trans (aux_sym_2778 _)),
    RingHom.ext fun r => (z _).symm.trans ((RingHom.sub_mem_ker_iff _).1 (l ((RingHom.sub_mem_ker_iff _).2 (aux_sym_2778 _))))⟩
theorem aux_sym_9403 : powerSeriesRingHomComplexDef := fun _ _ _ _ _ h => ⟨ring_hom_eq_lem_44 h, fun _ _ ε x e => (power_series_ring_hom_eq_lem_6 h ε x e).imp fun _ => And.right⟩
theorem aux_sym_10587 {g : A →+* B} (h : g.Etale) (f : B) (q : Ideal B) (a : q.IsPrime) (n : f ∉ q) : ∃ b, g b ∉ q ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] (x : A →+* k), x b ≠ 0 → ∃ y : B →+* k, y.comp g = x ∧ y f ≠ 0 := by
  algebraize [g]
  obtain ⟨_, ⟨b, rfl⟩, m, l⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_image_of_mem _ (show (⟨q, a⟩ : PrimeSpectrum B) ∈ (PrimeSpectrum.basicOpen f).1 from n))
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) _ (PrimeSpectrum.basicOpen f).2)
  refine ⟨b, m, fun k _ _ x z => ?_⟩
  obtain ⟨Q, c, d⟩ := l (show ⟨_, RingHom.ker_isPrime x⟩ ∈ PrimeSpectrum.basicOpen b from z)
  obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_8060 h x Q.2 (congrArg PrimeSpectrum.asIdeal d)
  exact ⟨y, aux_sym_2778, fun z => c (y2.le z)⟩
theorem aux_sym_5928 : auxDef_10081 := fun S ι _ R _ φ h => ⟨fun i => aux_sym_10587 (h i), fun J c => by
  classical
  choose i q aux_sym_1323 aux_sym_1492 using fun m : {m : Ideal S // m.IsMaximal ∧ J ≤ m} => c m m.2.1 m.2.2
  choose b aux_sym_8407 aux_sym_6691 using fun m => aux_sym_10587 (h (i m)) 1 (q m) (aux_sym_1323 m) ((Ideal.ne_top_iff_one _).1 (aux_sym_1323 m).ne_top)
  have : J ⊔ span (Set.range b) = ⊤ := by_contra fun n =>
    let ⟨m, a, l⟩ := Ideal.exists_le_maximal _ n
    aux_sym_8407 ⟨m, a, le_sup_left.trans l⟩ ((aux_sym_1492 _).ge (l (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))))
  obtain ⟨a, a1, d, d1, e⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨u, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 d1
  refine ⟨u.support.image i, fun k _ _ x z => ?_⟩
  have := congrArg x e
  rw [map_add, z a a1, zero_add, map_one, Finsupp.sum, map_sum] at this
  obtain ⟨m, m1, aux_sym_1112⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
  exact ⟨i m, Finset.mem_image_of_mem _ m1, (aux_sym_6691 m k x (right_ne_zero_of_mul (map_mul x _ _ ▸ aux_sym_1112))).imp fun _ => And.left⟩⟩

end aux_sym_6671.aux_sym_2206.R
