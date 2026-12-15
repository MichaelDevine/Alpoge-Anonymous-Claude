module
public import Proofs.ArtinGalois.CurvesMvpolyPolyCoeff
public import Proofs.SchemesCurves.CurvesValuationSchemesCurvesNe

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Arithmetic2.V

namespace PolynomialRingsPointNs2

section Point
variable {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F)

private theorem polynomial_rings_eq_lem_4206 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

private theorem artin_galois_mem_lem_24 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_mul]
  rfl

private theorem artin_galois_mem_lem_14 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.sub_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_sub]
  rfl

private theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, polynomial_rings_eq_lem_4206 z z.A.one_mem]
    exact map_one z.φ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      artin_galois_mem_lem_24 z (h i (Finset.mem_insert_self i s))
        (z.A.prod_mem fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private theorem coeff_eq_of_mvpoly_poly_lem_60 {A : Type} (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (absZmodDef_42 z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [absZmodDef_42, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, artin_galois_eq_zero_lem_6]

private theorem mvpoly_poly_eq_lem_238 {A : Type} (p : MvPolynomial A z.A) :
    absZmodDef_42 z (MvPolynomial.map z.A.subtype p) = MvPolynomial.map z.φ p := by
  ext β
  rw [coeff_eq_of_mvpoly_poly_lem_60, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact polynomial_rings_eq_lem_4206 z (p.coeff β).2

end Point

private theorem polynomial_rings_eq_lem_3412 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ → R)
    (D : ℕ) :
    f (matrixDetDef_28 a D) = matrixDetDef_28 (fun m => f (a m)) D := by
  rw [matrixDetDef_28, matrixDetDef_28, RingHom.map_det]
  congr 1

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_962 {L F E A : Type} [Field L] [Field F] [Field E] [Algebra F E]
    (z : CoreArithmeticNs62 L F) (v : A → E) (a : ℕ → MvPolynomial A L)
    (ha : ∀ m, a m ∈ (MvPolynomial.map (σ := A) z.A.subtype).range) (D : ℕ) :
    MvPolynomial.aeval v (absZmodDef_42 z (matrixDetDef_28 a D)) =
      matrixDetDef_28 (fun m => MvPolynomial.aeval v (absZmodDef_42 z (a m))) D := by
  choose a' ha' using fun m => RingHom.mem_range.1 (ha m)
  have h1 : matrixDetDef_28 a D = MvPolynomial.map z.A.subtype (matrixDetDef_28 a' D) := by
    rw [polynomial_rings_eq_lem_3412]
    simp only [ha']
  let Ψ : MvPolynomial A z.A →+* E :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map z.φ)
  have h2 : ∀ p, MvPolynomial.aeval v (absZmodDef_42 z (MvPolynomial.map z.A.subtype p)) = Ψ p :=
      fun p => by
    rw [mvpoly_poly_eq_lem_238]
    rfl
  rw [h1, h2, polynomial_rings_eq_lem_3412]
  congr 1
  funext m
  rw [← ha' m, h2]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K}
  {P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ Empty)} {z : CoreArithmeticNs62 P.L F}

omit [NumberField F] in
private theorem witt_subspace_mem_of_supp_lem (h_mem_hyp_1350 : ∀ a, ∀ f ∈ z.A, cont_has_deriv_mem_of_compact_lem P a f ∈ z.A)
    (hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    absDef_358 P f m ∈ (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype).range := by
  have step : ∀ p ∈ (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype).range,
      mvpolyPolySuppDef_22 P p ∈ (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype).range := by
    rintro _ ⟨p, rfl⟩
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
        (Subring.sum_mem _ fun β _ => ?_)
    have hc : cont_has_deriv_mem_of_compact_lem P a ((MvPolynomial.map z.A.subtype p).coeff β) ∈ z.A := by
      rw [MvPolynomial.coeff_map]
      exact h_mem_hyp_1350 a _ (p.coeff β).2
    exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, MvPolynomial.map_monomial _ _ _⟩
  have it : ∀ n, (mvpolyPolySuppDef_22 P)^[n] (MvPolynomial.C f) ∈
      (MvPolynomial.map (σ := 𝓑.WittSubspaceNs16) z.A.subtype).range := by
    intro n
    induction n with
    | zero => exact ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.map_C _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  rw [absDef_358, MvPolynomial.smul_eq_C_mul]
  exact Subring.mul_mem _ ⟨MvPolynomial.C ⟨_, hinv m⟩, MvPolynomial.map_C _ _⟩ (it m)

end PolynomialRingsPointNs2

open PolynomialRingsPointNs2 in
theorem coeff_mem_lem_44 : PolynomialRingsPointNs2 := by
  intro F K _ _ _ _ 𝓑 y H q P z v S h_step_hyp_25914 h_eq_hyp_5920 heval hcoeff diff_deriv_eq_lem_12
  have h_mem_hyp_1350 : ∀ a, ∀ f ∈ z.A, cont_has_deriv_mem_of_compact_lem P a f ∈ z.A := fun a f hf => (diff_deriv_eq_lem_12 ⟨f, hf⟩).choose a
  have h_eq_hyp_7538 : ∀ (f : P.L) (hf : f ∈ z.A),
      PowerSeries.derivative (R := AlgebraicClosure F) (S ⟨f, hf⟩) =
        ∑ a, PowerSeries.C (v a) * S ⟨_, h_mem_hyp_1350 a f hf⟩ :=
    fun f hf => (diff_deriv_eq_lem_12 ⟨f, hf⟩).choose_spec
  have hx : ∀ j, ∀ f ∈ (q j).1,
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = value_2 (q j) f :=
    fun j f hf => heval.mem (.inl j) f hf
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((h_step_hyp_25914 j).2.2 𝓑.t (Or.inl rfl)).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _)
      ((h_step_hyp_25914 j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have log_height_abs_le_lem : ∀ n : ℕ, (n : P.L) ∈ z.A ∧ z.val (n : P.L) = n := fun n => by
    have := heval.const (n : F)
    rwa [map_natCast] at this
  have h_step_hyp_9356 : ∀ e,
      deriv_eq_lem_12 P e ∈ z.A ∧ z.val (deriv_eq_lem_12 P e) = ∏ j, ((e : F) - value_2 (q j) 𝓑.t) := fun e => by
    have hm : ∀ j ∈ Finset.univ, (e : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j _ =>
      z.A.sub_mem (log_height_abs_le_lem e).1 (hx j _ (ht j)).1
    refine ⟨z.A.prod_mem hm, ?_⟩
    rw [deriv_eq_lem_12, prod_mem_lem_162 z _ _ hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [artin_galois_mem_lem_14 z (log_height_abs_le_lem e).1 (hx j _ (ht j)).1, (log_height_abs_le_lem e).2, (hx j _ (ht j)).2]
  have h_step_hyp_8582 : z.val (deriv_eq_lem_12 P 0) ≠ 0 := by
    rw [(h_step_hyp_9356 0).2]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      sub_ne_zero.2 (h_eq_hyp_5920.2.1 j 0 (Nat.zero_le _)).symm
  have h0 : deriv_eq_lem_12 P 0 ≠ 0 := fun h => h_step_hyp_8582 (by rw [h, artin_galois_eq_zero_lem_6])
  have hquot : ∀ e, deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0 ∈ z.A := fun e => by
    rw [div_eq_mul_inv]
    exact z.A.mul_mem (h_step_hyp_9356 e).1 (heval.inv _ (h_step_hyp_9356 0).1 h_step_hyp_8582)
  have hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A := fun m =>
    heval.inv _ (log_height_abs_le_lem _).1 (by rw [(log_height_abs_le_lem _).2]; exact_mod_cast Nat.factorial_ne_zero m)
  let ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F) := fun j => S.comp
    { toFun := fun f => ⟨P.x (.inl j) f, (hx j f f.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ j (f : (q j).1), ψ j f = S ⟨P.x (.inl j) f, (hx j f f.2).1⟩ := fun j f => rfl
  let u : 𝓑.WittSubspaceNs16 → PowerSeries (AlgebraicClosure F) := fun j => ψ j ⟨𝓑.t, ht j⟩
  let φ : ℕ → PowerSeries (AlgebraicClosure F) := fun e => S ⟨_, hquot e⟩
  set V : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun j b => suppCoeffDef P (.inl j) b with hV
  have diff_det_eq_of_matrix_lem_6 : V.det ≠ 0 := by
    let IsMvpolyPolyIdealLePred6 : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 z.A :=
      Matrix.of fun j b => ⟨P.x (.inl j) (𝓑.s b), (hx j _ (hs j b)).1⟩
    have e1 : V.det = z.A.subtype IsMvpolyPolyIdealLePred6.det := by
      rw [RingHom.map_det]
      rfl
    have e2 : z.φ IsMvpolyPolyIdealLePred6.det = (Matrix.of fun j b => value_2 (q j) (𝓑.s b)).det := by
      rw [RingHom.map_det]
      congr 1
      ext j b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, IsMvpolyPolyIdealLePred6]
      rw [← polynomial_rings_eq_lem_4206 z, (hx j _ (hs j b)).2]
    intro h
    apply h_eq_hyp_5920.2.2
    rw [← e2, e1] at *
    have : IsMvpolyPolyIdealLePred6.det = 0 := by simpa using h
    rw [this, map_zero]
  have h_mem_hyp_2980 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit diff_det_eq_of_matrix_lem_6)
  have h_step_hyp_56528 : ∀ a j, cont_has_deriv_mem_of_compact_lem P a (P.x (.inl j) 𝓑.t) = V⁻¹ a j := fun a j => by
    rw [SchemesCurvesValuationNs.matrix_eq_lem_2194, 𝓑.prop_fld_716, map_one, mul_one]
  have hdu : ∀ j, PowerSeries.derivative (R := AlgebraicClosure F) (u j) =
      ∑ a, PowerSeries.C (v a) * S ⟨_, h_mem_hyp_1350 a _ (hx j _ (ht j)).1⟩ := fun j => h_eq_hyp_7538 _ _
  refine ⟨ψ, u, φ, fun j h => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    have : absDef_358 P (P.x (.inl j) f) 0 =
        MvPolynomial.map z.A.subtype (MvPolynomial.C ⟨_, (hx j f f.2).1⟩) := by
      simp [absDef_358]
    rw [this, mvpoly_poly_eq_lem_238, MvPolynomial.map_C, MvPolynomial.aeval_C, ← polynomial_rings_eq_lem_4206 z,
      (hx j f f.2).2]
  · intro j f h
    rw [hψ, hψ, h_eq_hyp_7538, hdu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (⟨_, h_mem_hyp_1350 a _ (hx j f f.2).1⟩ : z.A) =
        ⟨_, (hx j _ h).1⟩ * ⟨_, h_mem_hyp_1350 a _ (hx j _ (ht j)).1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [h_step_hyp_56528, SchemesCurvesValuationNs.matrix_eq_lem_2194, mul_comm]
    rw [this, map_mul]
    ring
  · intro b h
    have hsum : ∀ a,
        (∑ j, (⟨_, h_mem_hyp_1350 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) =
          if a = b then 1 else 0 := by
      intro a
      apply Subtype.ext
      have : (V⁻¹ * V) a b = ∑ j, V⁻¹ a j * P.x (.inl j) (𝓑.s b) := by
        simp [Matrix.mul_apply, hV, suppCoeffDef]
      rw [h_mem_hyp_2980, Matrix.one_apply] at this
      push_cast
      simp only [h_step_hyp_56528]
      rw [← this]
      split_ifs <;> rfl
    calc ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)
        = ∑ a, PowerSeries.C (v a) * S (∑ j,
            (⟨_, h_mem_hyp_1350 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) := by
          simp_rw [hdu, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hψ]
          ring
      _ = PowerSeries.C (v b) := by
          simp_rw [hsum, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro e _
    have hS : ∀ e, S ⟨_, (h_step_hyp_9356 e).1⟩ =
        ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j) := fun e => by
      have : (⟨_, (h_step_hyp_9356 e).1⟩ : z.A) = ∏ j, ((e : z.A) - ⟨_, (hx j _ (ht j)).1⟩) := by
        apply Subtype.ext
        simp [deriv_eq_lem_12]
      rw [this, map_prod]
      simp only [map_sub, map_natCast]
      rfl
    have h1 : ∏ j, -u j = S ⟨_, (h_step_hyp_9356 0).1⟩ := by
      rw [hS]
      simp
    rw [h1, ← map_mul, ← hS]
    congr 1
    apply Subtype.ext
    exact div_mul_cancel₀ _ h0
  · intro e _ D
    rw [mvpolyPolyDef_744, polynomial_rings_prop_of_mvpoly_poly_lem_962 z v _ (fun m => witt_subspace_mem_of_supp_lem h_mem_hyp_1350 hinv (hquot e) m)]
    congr 1
    funext m
    exact (hcoeff ⟨_, hquot e⟩ m).symm

end Corollaries.Curves
