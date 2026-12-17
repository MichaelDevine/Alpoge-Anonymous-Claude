import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMapIff

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs2691
open IntermediateField AuxNs2369 aux_sym_7962 aux_sym_6463.V Module CategoryTheory AlgebraicGeometry

section
variable {k M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field M] [Algebra k M] [aux_sym_6047 k M]

theorem aux_iff_lem_1041 (h : AuxNs99.AuxNs101) {t : M} (ht : Transcendental k t) (x : M) :
    IsIntegral (Algebra.adjoin k {t}) x ↔ ∀ Q : aux_sym_360 k M, Q.1 t ≤ 1 → Q.1 x ≤ 1 := by
  rw [← (h k M ⊤ (fun _ => trivial) t ht).2.2.2.1 x, subring_eq_lem_5]
  exact Iff.rfl

theorem aux_sym_6068 (h : AuxNs99.AuxNs101) {t : M} (ht : Transcendental k t) (m : ℕ) :
    aux_sym_1962 k t m = aux_sym_2217 (m • (aux_sym_3308 k t)⁻) := by
  have t0 : t ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  refine (congrArg (Submodule.span k) (Set.ext fun f => ?_)).trans (Submodule.span_eq _)
  rw [Set.mem_ofPred, aux_iff_lem_1041 h ht, aux_iff_lem_1041 h (fun c => ht (IsAlgebraic.inv_iff.1 c)), SetLike.mem_coe,
    exp_iff_lem_10, ← forall_and]
  refine forall_congr' fun P => ?_
  have p0 : 0 < P.1 t := zero_lt_iff.2 (by simpa using t0)
  rw [Finsupp.smul_apply, WithZero.exp_nsmul, aux_lem_26630 t0 P, map_inv₀, inv_le_one₀ p0, map_div₀, map_pow,
    div_le_one₀ (pow_pos p0 _)]
  rcases lt_trichotomy (P.1 t) 1 with c | c | c
  · simp [c.le, c.not_ge]
  · simp [c]
  · simp [c.le, c.not_ge]

theorem aux_sym_9579 (h : AuxNs99.AuxNs101) {g : ℕ} (hg : auxDef_11259 k M g) : aux_sym_6463.V.aux_sym_2928 k M = g := by
  obtain ⟨⟨t, ht⟩, hg⟩ := hg
  obtain ⟨ht, _, hg⟩ := hg t ht
  obtain ⟨N, hN⟩ := aux_lem_13607 (k := k) (F := M)
  obtain ⟨m, h1, h2⟩ := (hg.and (Filter.eventually_ge_atTop N.toNat)).exists
  have hd : (m • (aux_sym_3308 k t)⁻).degree = m * finrank k⟮t⟯ M := by rw [map_nsmul, finrank_eq_lem_58 ht, nsmul_eq_mul]
  have hp : 0 < finrank k⟮t⟯ M := finrank_pos
  have h3 := hN (m • (aux_sym_3308 k t)⁻) (by rw [hd]; nlinarith [Int.toNat_le.1 h2])
  rw [aux_sym_6068 h ht] at h1
  rw [hd, aux_sym_284] at h3
  have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
  push_cast at h4
  omega

end

variable {F E E' : Type} [Field F] [Field E] [Field E']

theorem aux_lem_1217 [PerfectField E] [Algebra E E'] [Algebra.IsAlgebraic E E'] (C : AuxNs2369 E) :
    ∃ (C' : AuxNs2369 E') (p : C'.X ⟶ C.X) (i : C.field →+* C'.field) (e : C.AuxStruct13 → C'.AuxStruct13), schemeAlgHomDef p ∧
      C'.aux_sym_2928 = C.aux_sym_2928 ∧ (∀ a, i (algebraMap E _ a) = algebraMap E' _ (algebraMap E E' a)) ∧
      adjoin E' (Set.range i) = ⊤ ∧ (∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415}) ∧
      ∀ x (O : ValuationSubring C'.field), Over E' O →
        (O.toSubring = aux_sym_5398 (e x).aux_decl_415 ↔ ∀ f, i f ∈ O ↔ f ∈ aux_sym_5398 x.aux_decl_415) := by
  obtain ⟨⟨C', p, hp⟩, hC⟩ := aux_sym_9413 E E' C
  obtain ⟨hg, e, he, -⟩ := hC C' p hp
  obtain ⟨i, h1, h2, h3⟩ := aux_lem_2201.fld_113 E E' C C' p hp
  obtain ⟨-, u, hu⟩ := aux_lem_2201.aux_sym_9771 E C
  obtain ⟨-, v, aux_sym_6589⟩ := aux_lem_2201.aux_sym_9771 E' C'
  refine ⟨C', p, i, e, hp, hg, h1, h2, he, fun x O hO => ⟨fun h f => ?_, fun h => ?_⟩⟩
  · have : p (e x).aux_decl_415 = x.aux_decl_415 := (he x).ge rfl
    rw [← this, ← (h3 _ f).1, ← h]
    exact Iff.rfl
  · obtain ⟨y, hy⟩ := v.surjective ⟨O, hO⟩
    have a : O.toSubring = aux_sym_5398 y := by rw [← (aux_sym_6589 y).1, hy]
    have b : p y = x.aux_decl_415 := u.injective (Subtype.ext (SetLike.ext fun f => by
      change f ∈ (u _).1.toSubring ↔ f ∈ (u _).1.toSubring
      rw [(hu _).1, (hu _).1, ← h, ← (h3 _ f).1, ← a]
      exact Iff.rfl))
    rw [a, show y = (e x).aux_decl_415 from (he x).le b]

def schemeDef_224 [Algebra F E] [Algebra E E'] [Algebra F E'] [IsScalarTower F E E'] {P : Pair F} {m : ℕ}
    (τ : P.AuxStruct11 E m) {C' : AuxNs2369 E'} {p : C'.X ⟶ τ.C.X} (e : τ.C.AuxStruct13 → C'.AuxStruct13) (hp : schemeAlgHomDef p)
    (he : ∀ x, p ⁻¹' {x.aux_decl_415} = {(e x).aux_decl_415}) : P.AuxStruct11 E' m where
  C := C'
  p := p ≫ τ.p
  x := e τ.x
  y j := e (τ.y j)
  change := by
    have := IsPullback.paste_horiz hp τ.change
    rwa [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] at this
  point := by rw [Scheme.Hom.comp_apply, show p (e τ.x).aux_decl_415 = τ.x.aux_decl_415 from (he _).ge rfl, τ.point]
  injective j j' h := τ.injective ((aux_lem_2201.fld_705 E ⟨τ.C, τ.x, ∅, by simp, by simp⟩ 0).1 (by
    have a : ∀ x, p (e x).aux_decl_415 = x.aux_decl_415 := fun x => (he x).ge rfl
    change (τ.y j).aux_decl_415 = (τ.y j').aux_decl_415
    rw [← a, ← a (τ.y j')]
    exact congrArg (fun z => p z.aux_decl_415) h))
  divisor := by
    ext w
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, τ.divisor]
    exact exists_congr fun j => ⟨fun h => ((he _).le h.symm).symm, fun h => ((he _).ge h.symm).symm⟩

theorem aux_lem_24376 {k : Type} [Field k] [IsAlgClosed k] (C : AuxNs2369 k) [aux_sym_6047 k C.field] : ∃ y : C.AuxStruct13 →
    aux_sym_360 k C.field, Function.Injective y ∧ ∀ x, (y x).1.valuationSubring.toSubring = aux_sym_5398 x.aux_decl_415 := by
  obtain ⟨-, -, ⟨⟨t, ht⟩, -⟩, e, he⟩ := aux_sym_4681 k C
  have : ∀ x, ∃ P : aux_sym_360 k C.field, ∀ f, f ∈ (e x).1 ↔ P.1 f ≤ 1 := fun x => aux_lem_11728 _ (fun c => by
    obtain ⟨a, ha⟩ := (e x).2.2 t (by rw [c]; trivial)
    rcases (aux_sym_59 _ _).1 ha with d | d
    · exact ht ⟨a, (sub_eq_zero.1 d).symm⟩
    · exact d (by rw [c]; trivial)) (e x).2.1
  choose y hy using this
  refine ⟨y, fun x x' h => e.injective (Subtype.ext (SetLike.ext fun f => by rw [hy, hy, h])), fun x => ?_⟩
  rw [← he]
  exact SetLike.ext fun f => (hy x f).symm

end aux_sym_5167.AuxNs99.AuxNs2691
