import Proofs.Polynomial.PolyMatrixLinearMap4
import Proofs.Galois.GaloisPadicPolyEq2

open aux_sym_4781.AuxNs326
namespace AuxNs4304.AuxNs2639

variable {s n : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (aux_sym_5890 f)} {φ : aux_sym_5890 f →+* aux_sym_7787}

private theorem ring_hom_prime_iff_lem_3 {z : aux_sym_7787} :
    IsIntegral ℤ z ↔ ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_7787 →+* PadicAlgCl p), ‖ι z‖ ≤ 1 := by
  refine ⟨fun h p _ ι => (Valuation.integer.integers (PadicAlgCl.valued p).v).mem_of_integral
    (h.map ι.toIntAlgHom).tower_top, fun h => ?_⟩
  have alg := AlgebraicClosure.isAlgebraic ℚ
  have monic := minpoly.monic (alg.isAlgebraic z).isIntegral
  have lift : minpoly ℚ z ∈ Polynomial.lifts (algebraMap ℤ ℚ) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun k => by
    by_contra hk
    have den : ((minpoly ℚ z).coeff k).den ≠ 1 := fun e => hk ⟨_, (Rat.den_eq_one_iff _).1 e⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd den
    have := Fact.mk hp
    let ι : aux_sym_7787 →+* PadicAlgCl p := (IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] PadicAlgCl p)
    let S := (PadicAlgCl.valued p).v.integer.comap ι
    have mem := (IsAlgClosed.splits
      ((minpoly ℚ z).map (algebraMap ℚ aux_sym_7787))).mem_lift_of_roots_mem_range (monic.map _)
      S.subtype fun a ha => by
        obtain ⟨σ, rfl⟩ :=
          minpoly.exists_algEquiv_of_root' (alg.isAlgebraic z) (Polynomial.mem_aroots.1 ha).2
        exact ⟨⟨σ z, h p (ι.comp σ)⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 mem k
    have le : ‖ι c‖ ≤ 1 := c.2
    rw [show (c : aux_sym_7787) = _ from hc, Polynomial.coeff_map, eq_ratCast, map_ratCast,
      ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
      Padic.norm_rat_le_one_iff_padicValuation_le_one, Rat.padicValuation_le_one_iff] at le
    exact le dvd
  obtain ⟨P, hP, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic lift monic
  exact ⟨P, hm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, hP, minpoly.aeval]⟩

private theorem aux_ne_zero_lem_574 {L κ : Type} [Field L] [Algebra ℚ L] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℚ L)
    (hb : ∀ i, IsIntegral ℤ (b i)) : ∃ D : ℤ, D ≠ 0 ∧ Algebra.discr ℚ b = D ∧
      ∀ z, IsIntegral ℤ z → ∀ i, ∃ m : ℤ, D * b.repr z i = m := by
  have := Module.Finite.of_basis b
  have int : ∀ {x : L}, IsIntegral ℤ x → ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ L x := fun h =>
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace h)
  choose A hA using fun i j => int ((hb i).mul (hb j))
  have e : Algebra.traceMatrix ℚ b = (Int.castRingHom ℚ).mapMatrix (Matrix.of A) :=
    Matrix.ext fun i j => (hA i j).symm
  have det : Algebra.discr ℚ b = (Matrix.of A).det := by
    rw [Algebra.discr_def, e, ← RingHom.map_det, eq_intCast]
  refine ⟨_, Int.cast_ne_zero.1 (det ▸ Algebra.discr_not_zero_of_basis ℚ b), det, fun z hz i => ?_⟩
  choose t ht using fun j => int (hz.mul (hb j))
  refine ⟨(Matrix.of A).adjugate.mulVec t i, ?_⟩
  have k := congrArg (fun v => (Algebra.traceMatrix ℚ b).adjugate.mulVec v i)
    (Algebra.traceMatrix_of_basis_mulVec b z)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← ht] at k
  rw [← det, Algebra.discr_def]
  refine k.trans ?_
  rw [e, ← RingHom.map_adjugate]
  exact ((Int.castRingHom ℚ).map_mulVec _ t i).symm

open Polynomial in
private theorem aux_lem_26676 : IsIntegral ℤ (aux_sym_196 f) := by
  have monic : (X ^ (s + 1) - ∑ i : Fin (s + 1), C (f i) * X ^ (i : ℕ) : ℤ[X]).Monic :=
    monic_X_pow_sub (degree_sum_fin_lt f)
  refine ⟨_, monic, ?_⟩
  rw [← aeval_def]
  simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, aux_lem_3189, Algebra.smul_def,
    sub_self]

theorem AuxNs1843.aux_iff_lem_56 (h : AuxNs1843 Z φ) {x : aux_sym_5890 f} :
    IsIntegral ℤ (φ x) ↔ x ∈ AddSubgroup.closure (Set.range (finsetSumDef_137 Z)) := by
  have int : ∀ {y}, IsIntegral ℤ (φ y) ↔ IsIntegral ℤ y :=
    isIntegral_algHom_iff φ.toIntAlgHom h.injective
  have below : ∀ y, AuxNs1162 Z (fun _ : Unit => 0) (fun _ => 1) y ↔ IsIntegral ℤ y := fun y => by
    rw [h.aux_iff_lem_1178 (Function.injective_of_subsingleton _), ← int, ring_hom_prime_iff_lem_3]
    simp [ringHomPrimeNormDef_3]
  rw [int]
  refine ⟨fun hx => ?_, fun hx => AddSubgroup.closure_induction ?_ isIntegral_zero (fun _ _ _ _ =>
    .add)
    (fun _ _ => .neg) hx⟩
  swap
  · rintro _ ⟨v, rfl⟩
    rw [finsetSumDef_137]
    split_ifs with aux_sym_6589
    exacts [(below _).1 aux_sym_6589, isIntegral_zero]
  obtain ⟨b, hb, matrix⟩ := aux_lem_44 (f := f)
  have := h.injective.isDomain
  have := Module.Finite.of_basis b
  obtain ⟨D, D₀, hD, coord⟩ :=
    @aux_ne_zero_lem_574 _ _ (IsField.of_isDomain_of_finite ℚ (aux_sym_5890 f)).toField _ _ _ b
    fun i => hb i ▸ aux_lem_26676.pow _
  replace hD : Algebra.discr ℚ b = D := hD
  have den : aux_decl_360 f = D.natAbs := by
    rw [aux_decl_360, ← Rat.num_intCast D, ← hD, Algebra.discr_def]
    congr 3
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace b, matrix,
      hb, hb, ← pow_add]
    rfl
  have d₀ : (aux_decl_360 f : ℤ) ≠ 0 := by rw [den]; positivity
  have d₁ : (aux_decl_360 f : ℚ) ≠ 0 := by exact_mod_cast d₀
  have aux_sym_7090 : ∀ (v : Fin (s + 1) → Fin (aux_decl_360 f + 1)) y, y = ∑ i,
    ((v i : ℕ) / aux_decl_360 f : ℚ) • aux_sym_196 f ^ i.1 →
      IsIntegral ℤ y → y ∈ AddSubgroup.closure (Set.range (finsetSumDef_137 Z)) := fun v y e hy =>
    AddSubgroup.subset_closure ⟨v, by rw [finsetSumDef_137, ← e, ite_eq_left ((below y).2 hy)]⟩
  choose m hm using fun i => show ∃ m : ℤ, aux_decl_360 f * b.repr x i = m by
    obtain ⟨m, hm⟩ := coord x hx i
    refine ⟨D.sign * m, ?_⟩
    rw [den, ← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, mul_assoc, hm,
      Int.cast_mul]
  have lt : ∀ i, (m i % aux_decl_360 f).toNat < aux_decl_360 f + 1 := fun i => by
    have := Int.emod_lt_of_pos (m i) (Int.natCast_nonneg _ |>.lt_of_ne' d₀)
    omega
  rw [← sub_add_cancel x (∑ i, (m i / aux_decl_360 f) • aux_sym_196 f ^ i.1)]
  refine add_mem (aux_sym_7090 (fun i => ⟨_, lt i⟩) _ ?_ (hx.sub (IsIntegral.sum _ fun i _ =>
    (aux_lem_26676.pow _).zsmul _)))
    (sum_mem fun i _ => zsmul_mem (aux_sym_7090 (Pi.single i (Fin.last _)) _ ?_ (aux_lem_26676.pow _)) _)
  · rw [← b.sum_repr x]
    refine (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have sub (q : ℚ) (k : ℤ) (y : aux_sym_5890 f) : q • y - k • y = (q - k) • y :=
      Subtype.ext (show q • y.1 - k • y.1 = (q - k) • y.1 by rw [sub_smul, Int.cast_smul_eq_zsmul])
    rw [hb, sub, Fin.val_mk, ← Int.cast_natCast (Int.toNat _),
      Int.toNat_of_nonneg (Int.emod_nonneg _ d₀),
      Int.emod_def, Int.cast_sub, ← hm, Int.cast_mul, Int.cast_natCast, ← mul_sub,
        mul_div_cancel_left₀ _ d₁]
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [d₁]

end AuxNs4304.AuxNs2639
