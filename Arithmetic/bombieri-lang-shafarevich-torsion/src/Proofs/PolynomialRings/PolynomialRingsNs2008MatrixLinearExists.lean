import Proofs.MatrixLinear.ProjectiveVarietiesDefsFlat
import Proofs.MatrixLinear.MatrixLinearNs2PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.W.PolynomialRingsNs2008
open MvPolynomial IsLocalRing
theorem matrix_linear_exists_of_mvpoly_poly_lem_62 {B : Type} [CommRing B] [IsNoetherianRing B] {J : Ideal B} (pr : J.IsPrime) {x p f : B} (h : ∀ k : ℕ, ∃ (e : ℕ) (g : B), x ^ e * f - p ^ k * g ∈ J) (n : f ∉ J) :
    ∃ e : ℕ, x ^ e ∈ J ⊔ Ideal.span {p} := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Ideal B, ∀ k g, g ∈ A k ↔ ∃ (e : ℕ) (c : B), x ^ e * p ^ k * g - f * c ∈ J :=
    ⟨fun k => ⟨⟨⟨{g | ∃ (e : ℕ) (c : B), x ^ e * p ^ k * g - f * c ∈ J}, fun ⟨e, c, a⟩ ⟨e', c', b⟩ => ⟨e + e', x ^ e' * c + x ^ e * c', by
      convert J.add_mem (J.mul_mem_left (x ^ e') a) (J.mul_mem_left (x ^ e) b) using 1
      ring⟩⟩, 0, 0, by simp⟩, fun r g ⟨e, c, a⟩ => ⟨e, r * c, by
        convert J.mul_mem_left r a using 1
        rw [smul_eq_mul]
        ring⟩⟩, fun _ _ => Iff.rfl⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian B B) ⟨A, monotone_nat_of_le_succ fun k g m => by
    obtain ⟨e, c, a⟩ := (hA _ _).1 m
    refine (hA _ _).2 ⟨e, p * c, ?_⟩
    convert J.mul_mem_left p a using 1
    ring⟩
  obtain ⟨e, g, a⟩ := h (k + 1)
  obtain ⟨e', c, b⟩ := (hA k g).1 ((hk _ k.le_succ).ge ((hA (k + 1) g).2 ⟨0, x ^ e, by
    convert J.neg_mem a using 1
    ring⟩))
  have q : (x ^ (e' + e) - c * p) * f ∈ J := by
    convert J.add_mem (J.mul_mem_left (x ^ e') a) (J.mul_mem_left p b) using 1
    ring
  exact ⟨e' + e, Submodule.mem_sup.2 ⟨_, (pr.mem_or_mem q).resolve_right n, _, Ideal.mem_span_singleton'.2 ⟨c, rfl⟩, sub_add_cancel _ _⟩⟩
variable {N n d a b : ℕ} {K : Type} [Field K] {I : Ideal (CombinatoricsGraphNs8 N K)}
theorem ideal_abs_mem_lem (m : IsModel n d a b I) {f : CombinatoricsGraphNs8 N K} (hf : f ∈ I) (k : ℕ) : homogeneousComponent k f ∈ I := by
  have s : ∀ g ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}, ∀ q k, homogeneousComponent k (q * g) ∈ Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := fun g h => by
    induction h using Submodule.span_induction with
    | mem g h => exact fun q k => (ProjectiveVarieties.MatrixLinearNs2.IsPolyCoeffNatDegNeZeroPred q h.2 k).symm ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span h)
    | zero => exact fun q k => by simp
    | add g g' _ _ u v => exact fun q k => by rw [mul_add, map_add]; exact add_mem (u q k) (v q k)
    | smul r g _ u => exact fun q k => by rw [smul_eq_mul, ← mul_assoc]; exact u _ k
  refine (m.cut _).2 fun l => ((m.cut f).1 hf l).imp fun e he => ?_
  have := s _ he 1 (k + e)
  rwa [one_mul, mul_comm, ProjectiveVarieties.MatrixLinearNs2.IsPolyCoeffNatDegNeZeroPred f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left e k), Nat.add_sub_cancel, mul_comm] at this
theorem prod_eq_lem_460 (artin_galois_le_lem_2234 : IsIdealIffPred12) (m : IsModel n d a b I) : I.IsPrime ∧ IsAbsExistsPred10 I = I ∧ ∀ l, X l ∉ I := by
  have e : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have s : IsAbsExistsPred10 I = I := (congrArg IsAbsExistsPred10 e).trans ((artin_galois_le_lem_2234 N K _).2.1.trans e.symm)
  obtain ⟨P, pp, hP, h1⟩ := m.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (CombinatoricsGraphNs8 N K) from RingHom.ext map_id, Ideal.map_id] at hP
  obtain rfl : P = I := (Ideal.ext hP : P = IsAbsExistsPred10 I).trans s
  exact ⟨pp, s, fun l h => X_ne_zero l (h1 _ h (isHomogeneous_X K l))⟩
theorem matrix_linear_prop_of_matrix_lem (artin_galois_le_lem_2234 : IsIdealIffPred12) (O : ValuationSubring K) [IsDiscreteValuationRing O] (m : IsModel n d a b I) {J : Ideal (CombinatoricsGraphNs8 N O)} (matrix_eq_zero_lem_168 : J = I.comap (map O.subtype))
    (int : ∃ P : Ideal (CombinatoricsGraphNs8 N (ResidueField O)), P.IsPrime ∧ (∀ f, f ∈ P ↔ IsSaturated (J.map (map (residue O))) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0) (π : O) (ir : Irreducible π) :
    J.IsPrime ∧ Flat J ∧ (IsAbsExistsPred10 (J ⊔ Ideal.span {C π})).IsPrime ∧ ∀ l, X l ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) ∧ ∀ (f : CombinatoricsGraphNs8 N O) (m : ℕ), f ∉ J →
      f.IsHomogeneous m → ∃ (k e : ℕ) (f₀ : CombinatoricsGraphNs8 N O), f₀.IsHomogeneous (e + m) ∧ f₀ ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) ∧ X l ^ e * f - C π ^ k * f₀ ∈ J := by
  have polynomial_rings_eq_lem_4420 := (prod_eq_lem_460 artin_galois_le_lem_2234 m).1
  have h_step_hyp_22870 : ∀ f, f ∈ J ↔ map O.subtype f ∈ I := fun f => matrix_eq_zero_lem_168 ▸ Iff.rfl
  have h_step_hyp_44194 : J.IsPrime := matrix_eq_zero_lem_168 ▸ Ideal.comap_isPrime _ _
  have hom : ∀ f ∈ J, ∀ k, homogeneousComponent k f ∈ J := fun f h k => (h_step_hyp_22870 _).2 (by
    convert ideal_abs_mem_lem m ((h_step_hyp_22870 f).1 h) k using 1
    ext α
    rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite O.subtype, map_zero])
  obtain ⟨P, pp, hP, h1⟩ := int
  have e : (J.map (map (residue O))).comap (map (residue O)) = J ⊔ Ideal.span {C π} := by
    rw [Ideal.comap_map_of_surjective _ (map_surjective _ residue_surjective), ← RingHom.ker_eq_comap_bot, ker_map, ker_residue, ir.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have coreArithmeticDef_660 : IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) = P.comap (map (residue O)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, hP, ← e]
    exact forall_congr' fun l => exists_congr fun k => by rw [Ideal.mem_comap, map_mul, map_pow, map_X]
  have p0 : (IsAbsExistsPred10 (J ⊔ Ideal.span {C π})).IsPrime := coreArithmeticDef_660 ▸ Ideal.comap_isPrime _ _
  have prop_fld_2348 : ∀ l, X l ∉ IsAbsExistsPred10 (J ⊔ Ideal.span {C π}) := fun l h => by
    rw [coreArithmeticDef_660, Ideal.mem_comap, map_X] at h
    exact X_ne_zero l (h1 _ h (isHomogeneous_X _ l))
  refine ⟨h_step_hyp_44194, fun u f u0 h => (h_step_hyp_44194.mem_or_mem h).resolve_left fun c => polynomial_rings_eq_lem_4420.ne_top (I.eq_top_of_isUnit_mem ((h_step_hyp_22870 _).1 c) ?_), p0, fun l => ⟨prop_fld_2348 l, fun f r sum_exists_of_lin_indep_lem hf => by_contra fun no => ?_⟩⟩
  · rw [map_C]
    exact (Ne.isUnit fun z => u0 (Subtype.ext z)).map C
  have st : ∀ k : ℕ, ∃ (e : ℕ) (g : CombinatoricsGraphNs8 N O), g.IsHomogeneous (e + r) ∧ X l ^ e * f - C π ^ k * g ∈ J := fun k => by
    induction k with
    | zero => exact ⟨0, f, by rwa [zero_add], by simp⟩
    | succ k ih =>
      obtain ⟨e, g, hg, q⟩ := ih
      obtain ⟨e', s⟩ := (by_contra fun c => no ⟨k, e, g, hg, c, q⟩ : g ∈ IsAbsExistsPred10 _) l
      obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
      have s' := congrArg (homogeneousComponent (e' + (e + r))) s
      rw [map_add, mul_comm t, homogeneousComponent_C_mul, homogeneousComponent_of_mem ((isHomogeneous_X_pow l e').mul hg), if_pos rfl] at s'
      refine ⟨e' + e, homogeneousComponent (e' + (e + r)) t, add_assoc e' e r ▸ homogeneousComponent_isHomogeneous _ _, ?_⟩
      convert J.add_mem (J.mul_mem_left (X l ^ e') q) (J.mul_mem_left (C π ^ k) (hom j jJ (e' + (e + r)))) using 1
      linear_combination (-C π ^ k) * s'
  obtain ⟨e, q⟩ := matrix_linear_exists_of_mvpoly_poly_lem_62 h_step_hyp_44194 (fun k => (st k).imp fun _ h => h.imp fun _ h => h.2) sum_exists_of_lin_indep_lem
  exact prop_fld_2348 l (p0.mem_of_pow_mem e ((artin_galois_le_lem_2234 N O _).1 q))
end ProjectiveVarieties.W.PolynomialRingsNs2008
