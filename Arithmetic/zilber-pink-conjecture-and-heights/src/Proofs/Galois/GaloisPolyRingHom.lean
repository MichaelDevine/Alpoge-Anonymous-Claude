import Proofs.IntermediateField.IntermediateFieldValuationDerivation25

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N
open Polynomial aux_sym_9078.aux_sym_3096
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] {j : R →+* L} {π : R} {O W : ValuationSubring L}

def aux_sym_4578 (j : R →+* L) (W O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over j π O) ∧
  ∀ a, j.IsIntegralElem a → O.valuation a < 1 → W.valuation a < 1
def aux_sym_9554 (j : R →+* L) (W : ValuationSubring L) (f : L) : Prop :=
  ∃ a, j.IsIntegralElem a ∧ W.valuation a = 1 ∧ j.IsIntegralElem (a * f)
def AuxStruct101 (j : R →+* L) (O : ValuationSubring L) (g : L → L) : Prop := ∀ a, j.IsIntegralElem a → O.valuation (g a - a) < 1

theorem aux_lt_lem_969 {a b : O.ValueGroup} (h : a ≤ 1) (l : b < 1) : a * b < 1 := (mul_le_of_le_one_left' h).trans_lt l
theorem aux_sym_911 {S : Type} [SetLike S L] [SubringClass S L] {A : S} (h : ∀ x, j x ∈ A) {b : L} (hb : b ∈ A) (P : R[X]) :
    P.eval₂ j b ∈ A := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h _) (pow_mem hb _)
theorem aux_lem_25636 (P : R[X]) (b : L) : P.divX.eval₂ j b * b = P.eval₂ j b - j (P.coeff 0) := by
  conv_rhs => rw [← P.divX_mul_X_add]
  simp
@[elab_as_elim] theorem of_poly_coeff_lem_29 {p : R[X] → Prop} (h : ∀ P, (π ∣ P.coeff 0 → p P.divX) → p P) (P : R[X]) (hP : ¬ C π ∣ P) : p P := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with | _ n ih => ?_
  refine h P fun d => ?_
  have n0 : ¬ C π ∣ P.divX := fun e => hP (P.divX_mul_X_add ▸ (e.mul_right X).add (map_dvd C d))
  refine ih _ ?_ _ n0 rfl
  have : P.natDegree ≠ 0 := fun e => n0 (by rw [divX_eq_zero_iff.2 (eq_C_of_natDegree_eq_zero e)]; exact dvd_zero _)
  rw [natDegree_divX_eq_natDegree_tsub_one]
  omega

theorem poly_eval_lt_lem (h : Over j π O) {b : L} (hb : b ∈ O) (P : R[X]) (hP : ¬ C π ∣ P) : j.IsIntegralElem (P.eval₂ j b) →
    O.valuation (P.eval₂ j b) < 1 → ∃ Q : R[X], j.IsIntegralElem (Q.eval₂ j b) ∧ O.valuation (Q.eval₂ j b) = 1 ∧
      j.IsIntegralElem (Q.eval₂ j b * b) := by
  refine of_poly_coeff_lem_29 (fun P ih i l => ?_) P hP
  have aux_sym_7635 : j.IsIntegralElem (P.divX.eval₂ j b * b) := aux_lem_25636 P b ▸ i.sub j (j.isIntegralElem_map)
  have aux_sym_4725 : j.IsIntegralElem (P.divX.eval₂ j b) := (aux_sym_10118 j).2 fun V hV => (V.mem_or_inv_mem b).elim (aux_sym_911 hV · _) fun e => by
    obtain rfl | aux_sym_3389 := eq_or_ne b 0
    · exact aux_sym_911 hV (zero_mem _) _
    · exact mul_inv_cancel_right₀ aux_sym_3389 (P.divX.eval₂ j b) ▸ mul_mem ((aux_sym_10118 j).1 aux_sym_7635 V hV) e
  obtain e | e := ((O.valuation_le_one_iff _).2 (aux_sym_911 (fun x => (h x).1) hb P.divX)).eq_or_lt
  · exact ⟨_, aux_sym_4725, e, aux_sym_7635⟩
  refine ih ((h _).2.1 ?_) aux_sym_4725 e
  rw [← sub_sub_cancel (P.eval₂ j b) (j _), ← aux_lem_25636]
  exact O.valuation.map_sub_lt l (by rw [map_mul]; exact mul_lt_one_of_lt_of_le e ((O.valuation_le_one_iff _).2 hb))

theorem eval_le_of_poly_lem (h : Over j π O) {a : L} (ha : O.valuation a < 1) (P : R[X]) (hP : ¬ C π ∣ P) : ∀ n,
    O.valuation (a ^ n * P.eval₂ j a) ≤ O.valuation (j π) → ∃ m, O.valuation (a ^ m) ≤ O.valuation (j π) := by
  refine of_poly_coeff_lem_29 (fun P ih n l => ?_) P hP
  by_cases d : π ∣ P.coeff 0
  · refine ih d (n + 1) ?_
    obtain ⟨c, hc⟩ := d
    rw [pow_succ, mul_assoc, mul_comm a, aux_lem_25636, mul_sub, hc]
    refine O.valuation.map_sub_le l ?_
    rw [map_mul j, map_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_left' (pow_le_one' ha.le n)).trans (mul_le_of_le_one_right' (h.le c))
  · refine ⟨n, ?_⟩
    rwa [← sub_add_cancel (P.eval₂ j a) (j (P.coeff 0)), ← aux_lem_25636, map_mul, O.valuation.map_add_eq_of_lt_right (by
      rw [h.aux_sym_303 d, map_mul]
      exact aux_lt_lem_969 ((O.valuation_le_one_iff _).2 (aux_sym_911 (fun x => (h x).1)
        ((O.valuation_le_one_iff _).1 ha.le) _)) ha), h.aux_sym_303 d, mul_one] at l

theorem comap_lem_18 (hF : aux_sym_907 K j) (h : Over j π O) (g : L ≃ₐ[K] L) : Over j π (O.comap (g : L →+* L)) ∧
    ∀ a, (O.comap (g : L →+* L)).valuation a < 1 ↔ O.valuation (g a) < 1 := by
  have e : ∀ a, (O.comap (g : L →+* L)).valuation a < 1 ↔ O.valuation (g a) < 1 := fun a => by
    simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap,
      RingHom.coe_coe, map_inv₀, map_eq_zero]
  exact ⟨fun x => ⟨ValuationSubring.mem_comap.2 (by rw [RingHom.coe_coe, hF.aux_decl_416]; exact (h x).1), by
    rw [e, hF.aux_decl_416]; exact (h x).2⟩, e⟩

variable [IsDomain R] [Algebra.IsAlgebraic K L]

theorem poly_eval_ne_zero_lem_8 (hF : aux_sym_907 K j) (b : L) : ∃ P : R[X], P ≠ 0 ∧ P.eval₂ j b = 0 := by
  have : ∀ p : K[X], ∃ y, y ≠ 0 ∧ ∃ P : R[X], P.map j = C (j y) * p.map (algebraMap K L) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b =>
      obtain ⟨y, aux_sym_3129, P, a⟩ := a
      obtain ⟨z, z0, Q, b⟩ := b
      refine ⟨y * z, mul_ne_zero aux_sym_3129 z0, C z * P + C y * Q, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, a, b, map_mul]
      ring
    | monomial n c =>
      obtain ⟨x, y, aux_sym_3129, e⟩ := hF.aux_sym_4111 c
      exact ⟨y, aux_sym_3129, monomial n x, by rw [map_monomial, map_monomial, C_mul_monomial, ← e, mul_comm]⟩
  obtain ⟨p, p0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) b
  obtain ⟨y, aux_sym_3129, P, e⟩ := this p
  refine ⟨P, fun h => mul_ne_zero (C_ne_zero.2 (hF.aux_sym_82 aux_sym_3129)) (map_ne_zero p0) (by rw [← e, h, Polynomial.map_zero]), ?_⟩
  rw [← eval_map, e, eval_mul, eval_map_algebraMap, hp, mul_zero]

theorem aux_ne_zero_lem_1032 (hF : aux_sym_907 K j) (b : L) : ∃ d, d ≠ 0 ∧ j.IsIntegralElem (j d * b) :=
  let ⟨P, a, h⟩ := poly_eval_ne_zero_lem_8 hF b
  ⟨_, leadingCoeff_ne_zero.2 a, j.isIntegralElem_leadingCoeff_mul P b h⟩

omit [IsDomain R] in
theorem aux_sym_904 (a : L) : IsLocallyConstant fun g : L ≃ₐ[K] L => g a :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, (stabilizer_isOpen_of_isIntegral a).preimage
    (continuous_const_mul g⁻¹), by simp, fun h e => by
      rw [← mul_inv_cancel_left g h]; exact congrArg g e⟩

variable [UniqueFactorizationMonoid R]

theorem poly_eval_eq_zero_of_prime_lem (hF : aux_sym_907 K j) (hπ : Prime π) (b : L) : ∃ P : R[X], ¬ C π ∣ P ∧ P.eval₂ j b = 0 := by
  obtain ⟨P, p0, h⟩ := poly_eval_ne_zero_lem_8 hF b
  obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor p0 (prime_C_iff.2 hπ).irreducible
  rw [eval₂_mul, eval₂_pow, eval₂_C] at h
  exact ⟨Q, nd, (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (hF.aux_sym_82 hπ.ne_zero))⟩

theorem aux_decl_367 (hF : aux_sym_907 K j) (hπ : Prime π) (h : Over j π O) {b : L} (hb : b ∈ O) : ∃ Q : R[X],
    j.IsIntegralElem (Q.eval₂ j b) ∧ O.valuation (Q.eval₂ j b) = 1 ∧ j.IsIntegralElem (Q.eval₂ j b * b) :=
  let ⟨P, nd, e⟩ := poly_eval_eq_zero_of_prime_lem hF hπ b
  poly_eval_lt_lem h hb P nd (e ▸ j.isIntegralElem_zero) (by rw [e, map_zero]; exact zero_lt_one)

theorem aux_decl_198 (hF : aux_sym_907 K j) (hπ : Prime π) (h : Over j π O) {a : L} (ha : O.valuation a < 1) (f : L) :
    ∃ m, a ^ m * f ∈ O := by
  obtain ⟨P, nd, e⟩ := poly_eval_eq_zero_of_prime_lem hF hπ a
  obtain ⟨m, hm⟩ := eval_le_of_poly_lem h ha P nd 0 (by rw [e, mul_zero, map_zero]; exact zero_le)
  obtain ⟨d, d0, i⟩ := aux_ne_zero_lem_1032 hF f
  obtain ⟨n, u, nd, rfl⟩ := WfDvdMonoid.max_power_factor d0 hπ.irreducible
  refine ⟨m * n, O.mem_of_valuation_le_one _ (le_trans ?_ ((O.valuation_le_one_iff _).2 ((aux_sym_10118 j).1 i O fun x => (h x).1)))⟩
  rw [map_mul, map_mul, map_mul j, map_mul, h.aux_sym_303 nd, mul_one, map_pow j, pow_mul, map_pow, map_pow _ (j π)]
  exact mul_le_mul_left (pow_le_pow_left' hm n) _

variable [CharZero K] [IsAlgClosed L]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem aux_sym_2496 : IsGalois K L := have := aux_lem_24799 (K := K) (L := L); ⟨⟩

theorem aux_sym_9145 (hF : aux_sym_907 K j) (hW : ∀ x, j x ∈ W) {f : L} (H : ∀ O, aux_sym_4578 j W O → f ∈ O) : aux_sym_9554 j W f := by
  classical
  have := aux_sym_2496 (K := K) (L := L)
  have key : ∀ π, ∃ a, (j.IsIntegralElem a ∧ W.valuation a = 1) ∧
      (Prime π → ∃ O, Over j π O ∧ ∀ g : L ≃ₐ[K] L, g (a * f) ∈ O) := fun π => by
    refine (em (Prime π)).elim (fun hπ => ?_) fun h => ⟨1, ⟨j.isIntegralElem_one, map_one _⟩, fun e => (h e).elim⟩
    obtain ⟨O, h⟩ := aux_lem_6812 R L j π hF.inj hπ
    have : Nonempty {a // j.IsIntegralElem a ∧ W.valuation a = 1} := ⟨⟨1, j.isIntegralElem_one, map_one _⟩⟩
    have m : ∀ (g : L ≃ₐ[K] L) a x, j.IsIntegralElem a → g x ∈ O → g (a * x) ∈ O := fun g a x i hx =>
      map_mul g a x ▸ mul_mem ((aux_sym_10118 j).1 (hF.of_alg_hom_lem_70 g i) O fun x => (h x).1) hx
    obtain ⟨a, ha⟩ := isCompact_univ.elim_directed_cover (fun a : {a // j.IsIntegralElem a ∧ W.valuation a = 1} =>
      {g : L ≃ₐ[K] L | g (a * f) ∈ O}) (fun a => aux_sym_904 (a * f) O) (fun g _ => Set.mem_iUnion.2 (by
        obtain ⟨o, e⟩ := comap_lem_18 hF h g
        by_cases t : aux_sym_4578 j W (O.comap (g : L →+* L))
        · exact ⟨⟨1, j.isIntegralElem_one, map_one _⟩, m g _ _ j.isIntegralElem_one (H _ t)⟩
        obtain ⟨a, i, l, u⟩ : ∃ a, j.IsIntegralElem a ∧ (O.comap (g : L →+* L)).valuation a < 1 ∧ ¬ W.valuation a < 1 := by
          by_contra! h
          exact t ⟨⟨π, hπ, o⟩, h⟩
        obtain ⟨n, hn⟩ := aux_decl_198 hF hπ o l f
        exact ⟨⟨a ^ n, (aux_sym_10118 j).2 fun V hV => pow_mem ((aux_sym_10118 j).1 i V hV) n, by
          rw [map_pow, ((W.valuation_le_one_iff _).2 ((aux_sym_10118 j).1 i W hW)).eq_or_lt.resolve_right u, one_pow]⟩, hn⟩))
      fun a b => ⟨⟨a * b, a.2.1.mul j b.2.1, by rw [map_mul, a.2.2, b.2.2, mul_one]⟩,
        fun g e => show g (a * b * f) ∈ O by rw [mul_comm a.1, mul_assoc]; exact m g _ _ b.2.1 e,
        fun g e => show g (a * b * f) ∈ O by rw [mul_assoc]; exact m g _ _ a.2.1 e⟩
    exact ⟨a, a.2, fun _ => ⟨O, h, fun g => ha (Set.mem_univ g)⟩⟩
  choose a ha H using key
  obtain ⟨d, d0, i⟩ := aux_ne_zero_lem_1032 hF f
  have pi : ∀ s : Finset R, j.IsIntegralElem (∏ π ∈ s, a π) := fun s =>
    (aux_sym_10118 j).2 fun V hV => prod_mem fun π _ => (aux_sym_10118 j).1 (ha π).1 V hV
  refine ⟨∏ π ∈ (UniqueFactorizationMonoid.factors d).toFinset, a π, pi _, by
    rw [map_prod]; exact Finset.prod_eq_one fun π _ => (ha π).2, hF.aux_lem_4247 d 1 (by
      rw [pow_one, mul_left_comm]; exact (pi _).mul j i) fun π hπ aux_sym_3308 => ?_⟩
  obtain ⟨ρ, hρ, as⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd d0 hπ.irreducible aux_sym_3308
  obtain ⟨O, h, H⟩ := H ρ (as.prime hπ)
  refine ⟨O, h.aux_lem_58 (as.prime hπ) hπ as.dvd, fun g => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Multiset.mem_toFinset.2 hρ), mul_assoc, map_mul]
  exact mul_mem ((aux_sym_10118 j).1 (hF.of_alg_hom_lem_70 g (pi _)) O fun x => (h x).1) (H g)

def aux_sym_7793 {A : Subring L} (hF : ∀ g : L ≃ₐ[K] L, ∀ a ∈ A, g a ∈ A) (g : L ≃ₐ[K] L) : A →+* A :=
  ((g : L →+* L).comp A.subtype).codRestrict _ fun a => hF g a a.2

theorem eq_of_ring_hom_alg_hom_lem_33 {A : Subring L} (hF : ∀ g : L ≃ₐ[K] L, ∀ a ∈ A, g a ∈ A) {F : Type} [CommRing F] [IsDomain F] (φ ψ : A →+* F)
    (h : ∀ b : A, b.1 ∈ Set.range (algebraMap K L) → φ b = ψ b) : ∃ g, ∀ b, ψ b = φ (aux_sym_7793 hF g b) := by
  classical
  have := aux_sym_2496 (K := K) (L := L)
  have lc : ∀ b, IsLocallyConstant fun g => aux_sym_7793 hF g b := fun b => .desc _ Subtype.val (aux_sym_904 b.1) Subtype.val_injective
  have key : ∀ c : A[X], ∃ g, c.map ψ = (c.map (aux_sym_7793 hF g)).map φ := fun c => by
    have fin : IsLocallyConstant fun g => c.map (aux_sym_7793 hF g) := by
      induction c using Polynomial.induction_on' with
      | add p q a b =>
        simp only [Polynomial.map_add]
        exact a.add b
      | monomial n b =>
        simp only [map_monomial]
        exact (lc b).comp (monomial n)
    have m : ∀ g g', (c.map (aux_sym_7793 hF g')).map (aux_sym_7793 hF g) = c.map (aux_sym_7793 hF (g * g')) := fun g g' => Polynomial.map_map _ _ _
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ y ∈ fin.range_finite.toFinset, (X - C y) := ⟨_, rfl⟩
    have e : P.map (mapRingHom φ) = P.map (mapRingHom ψ) := Polynomial.ext fun a => Polynomial.ext fun b => by
      have hk := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) ((P.coeff a).coeff b).1).2 fun g => by
        have : P.map (mapRingHom (aux_sym_7793 hF g)) = P := by
          rw [hP, Polynomial.map_prod]
          refine Finset.prod_nbij' (·.map (aux_sym_7793 hF g)) (·.map (aux_sym_7793 hF g⁻¹)) ?_ ?_ ?_ ?_ (by simp) <;>
            simp only [Set.Finite.mem_toFinset, Set.forall_mem_range, m, Set.mem_range_self, implies_true,
              inv_mul_cancel_left, mul_inv_cancel_left]
        conv_rhs => rw [← this, coeff_map, coe_mapRingHom, coeff_map]
        rfl
      simp only [coeff_map, coe_mapRingHom, h _ hk]
    have := congrArg (eval (c.map ψ)) e
    simp only [hP, Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C,
      coe_mapRingHom] at this
    obtain ⟨_, hy, e⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero (i := c)
      (fin.range_finite.mem_toFinset.2 ⟨1, map_id⟩) (sub_self _)))
    obtain ⟨g, rfl⟩ := fin.range_finite.mem_toFinset.1 hy
    exact ⟨g, sub_eq_zero.1 e⟩
  by_contra! H
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => {g | ψ b ≠ φ (aux_sym_7793 hF g b)})
    (fun b => lc b {y | ψ b ≠ φ y}) fun g _ => Set.mem_iUnion.2 (H g)
  obtain ⟨g, hg⟩ := key (∑ i : Fin t.card, monomial i (t.equivFin.symm i).1)
  obtain ⟨b, hb, ne⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ g))
  have := congrArg (coeff · (t.equivFin ⟨b, hb⟩)) hg
  simp only [coeff_map, finset_sum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Equiv.symm_apply_apply] at this
  exact ne this

end aux_sym_6671.N
