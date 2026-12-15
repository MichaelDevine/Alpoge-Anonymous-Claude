module
public import Proofs.MatrixLinear.PolynomialRingsNs1744MatrixLinear838

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1744
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def schemesCurvesDef_130 : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem schemes_curves_eq_lem_920 (t : A) : schemesCurvesDef_130 (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev schemesCurvesDef_236 : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def mvpolyPolyDetDef_2 : letI := schemesCurvesDef_236 φ; Derivation k A R :=
  letI := schemesCurvesDef_236 φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def schemesCurvesDef_200 : Ω[A⁄k] →+ R :=
  letI := schemesCurvesDef_236 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (mvpolyPolyDetDef_2 φ)).toAddMonoidHom

theorem schemes_curves_eq_lem_1866 (t : A) : schemesCurvesDef_200 φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := schemesCurvesDef_236 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (mvpolyPolyDetDef_2 φ) t

theorem schemes_curves_eq_lem_1504 (a : A) (w : Ω[A⁄k]) : schemesCurvesDef_200 φ (a • w) = (φ a).fst * schemesCurvesDef_200 φ w := by
  letI := schemesCurvesDef_236 φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (mvpolyPolyDetDef_2 φ)).map_smul a w

def schemesCurvesDef_218 : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (schemesCurvesDef_200 φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [schemes_curves_eq_lem_1504] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem schemes_curves_lt_lem_74 (t : A) : schemesCurvesDef_218 φ (schemesCurvesDef_130 t) = φ t := by
  ext <;> simp [schemesCurvesDef_218, schemes_curves_eq_lem_920, schemes_curves_eq_lem_1866]

theorem submodule_lt_lem_12 (t : A) : schemesCurvesDef_218 φ (inl t) = inl (φ t).fst := by
  ext <;> simp [schemesCurvesDef_218]

theorem submodule_mem_lem_110 {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : PolynomialRingsNs1094 ρ)

theorem polynomial_rings_exists_lem_268 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.ArtinGaloisNs1958 (0 : T.ArtinGaloisNs1088 k) o e) {b : Fin (r + 1)}
    (hb : T.IsChart b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.ArtinGaloisNs1088 (DualNumber R)),
        T.ArtinGaloisNs1958 P b (fun l => inl (x l) + inr (y l)) → T.ArtinGaloisNs1958 Q b (fun l => inl (x l)) →
        T.ArtinGaloisNs1958 (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have artin_galois_eq_lem_782 : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := matrix_linear_eq_of_mvpoly_poly_lem_552 (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have combinatoricsGraphDef_132 : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_norm_le_hyp_126 : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [artin_galois_eq_lem_782, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨MatrixLinearNs746, h_val_hyp_196⟩ := T.schemes_curves_exists_lem_120 hb combinatoricsGraphDef_132 h_norm_le_hyp_126
  let Z := T.map schemesCurvesDef_130 MatrixLinearNs746 - T.map (inlAlgHom k A Ω[A⁄k]) MatrixLinearNs746
  have h_diff_hyp : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, matrix_linear_eq_lem_5392 T _ _ (AlgHom.id k A) (fun t => by simp [schemes_curves_eq_lem_920]),
      matrix_linear_eq_lem_5392 T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := matrix_linear_exists_of_surj_lem_6 T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => matrix_linear_prop_lem_616 hs) Z ⟨_, by rw [h_diff_hyp]; exact matrix_linear_eq_lem_2198 T h0 A⟩
  have h_step_hyp_21406 : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (matrix_linear_eq_lem_7070 T (T.abelian_heights_iff_lem_144 _ hz) (by rw [h_diff_hyp]; exact matrix_linear_eq_lem_2198 T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (submodule_mem_lem_110 u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have det_exists_lem_30 : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.matrix_linear_iff_lem_538 hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.matrix_linear_iff_lem_538 hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => det_exists_lem_30 hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := matrix_linear_eq_of_mvpoly_poly_lem_552 (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have h_eq_zero_hyp_102 : T.map φ MatrixLinearNs746 = P :=
    polynomial_rings_eq_lem_5064 T (T.abelian_heights_iff_lem_144 φ h_val_hyp_196) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have h_ne_zero_hyp_1690 : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) MatrixLinearNs746 = Q :=
    polynomial_rings_eq_lem_5064 T (T.abelian_heights_iff_lem_144 _ h_val_hyp_196) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (schemesCurvesDef_218 φ) Z = P - Q := by
    rw [map_sub, matrix_linear_eq_lem_5392 T _ _ φ (schemes_curves_lt_lem_74 φ),
      matrix_linear_eq_lem_5392 T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => submodule_lt_lem_12 φ t),
      h_eq_zero_hyp_102, h_ne_zero_hyp_1690]
  refine hPQ ▸ tensor_liouville_eq_lem_584 T (T.abelian_heights_iff_lem_144 _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [h_step_hyp_21406]
    · simp [hc']
  rw [hza]
  ext
  · simp [schemesCurvesDef_218, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [schemesCurvesDef_218, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, schemes_curves_eq_lem_1504, schemes_curves_eq_lem_1866]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end Corollaries.LogCotangent.PolynomialRingsNs1744
