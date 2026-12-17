module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs2543

open Polynomial
open scoped Differential

namespace AuxNs3702

abbrev polyLocalizationDef : Type := FractionRing ℚ[X]

def ringHomDef_3 : ℚ[X] →+* TrivSqZeroExt polyLocalizationDef polyLocalizationDef where
  toFun p := TrivSqZeroExt.inl (algebraMap ℚ[X] polyLocalizationDef p) +
    TrivSqZeroExt.inr (algebraMap ℚ[X] polyLocalizationDef (derivative p))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, map_mul])
    (by simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, derivative_mul, map_add, map_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' p q := TrivSqZeroExt.ext
    (by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add,
      add_zero])
    (by simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      map_add, zero_add])

theorem poly_alg_hom_eq_lem_27 (p : ℚ[X]) : (ringHomDef_3 p).fst = algebraMap ℚ[X] polyLocalizationDef p := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt polyLocalizationDef polyLocalizationDef).fst = _
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

theorem poly_alg_hom_eq_lem_48 (p : ℚ[X]) : (ringHomDef_3 p).snd = algebraMap ℚ[X] polyLocalizationDef (derivative p) := by
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inr _ : TrivSqZeroExt polyLocalizationDef polyLocalizationDef).snd = _
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

theorem of_poly_lem_282 (y : nonZeroDivisors ℚ[X]) : IsUnit (ringHomDef_3 y) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, poly_alg_hom_eq_lem_27]
  exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit

def localizationRingHomDef : polyLocalizationDef →+* TrivSqZeroExt polyLocalizationDef polyLocalizationDef := IsLocalization.lift of_poly_lem_282

theorem poly_alg_hom_eq_lem_18 (p : ℚ[X]) : localizationRingHomDef (algebraMap ℚ[X] polyLocalizationDef p) = ringHomDef_3 p :=
  IsLocalization.lift_eq _ p

theorem aux_eq_lem_5490 (z : polyLocalizationDef) : (localizationRingHomDef z).fst = z := by
  let fst : TrivSqZeroExt polyLocalizationDef polyLocalizationDef →+* polyLocalizationDef :=
    { toFun := fun w => w.fst
      map_one' := rfl
      map_mul' := fun v w => TrivSqZeroExt.fst_mul v w
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : fst.comp localizationRingHomDef = RingHom.id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors ℚ[X]) (RingHom.ext fun p => by
      change (localizationRingHomDef (algebraMap ℚ[X] polyLocalizationDef p)).fst = algebraMap ℚ[X] polyLocalizationDef p
      rw [poly_alg_hom_eq_lem_18, poly_alg_hom_eq_lem_27])
  exact RingHom.congr_fun h z

@[instance_reducible]
def derivDef_2 : Differential polyLocalizationDef :=
  letI : Algebra ℤ polyLocalizationDef := Ring.toIntAlgebra polyLocalizationDef
  { deriv :=
    { toFun := fun z => (localizationRingHomDef z).snd
      map_add' := fun a b => by simp
      map_smul' := fun n z => by
        simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, aux_eq_lem_5490]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (localizationRingHomDef (a * b)).snd = a * (localizationRingHomDef b).snd + b * (localizationRingHomDef a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, aux_eq_lem_5490, aux_eq_lem_5490, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring } }

theorem poly_alg_hom_eq_lem_2 (p : ℚ[X]) :
    derivDef_2.deriv (algebraMap ℚ[X] polyLocalizationDef p) = algebraMap ℚ[X] polyLocalizationDef (derivative p) := by
  change (localizationRingHomDef (algebraMap ℚ[X] polyLocalizationDef p)).snd = _
  rw [poly_alg_hom_eq_lem_18, poly_alg_hom_eq_lem_48]

def polyAlgHomDef_16 : polyLocalizationDef := algebraMap ℚ[X] polyLocalizationDef X

theorem deriv_eq_lem_25 : derivDef_2.deriv polyAlgHomDef_16 = 1 := by
  rw [polyAlgHomDef_16, poly_alg_hom_eq_lem_2, derivative_X, map_one]

theorem alg_hom_deriv_eq_zero_lem (q : ℚ) : derivDef_2.deriv (algebraMap ℚ polyLocalizationDef q) = 0 := by
  rw [RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ polyLocalizationDef) ((algebraMap ℚ[X] polyLocalizationDef).comp C)) q,
    RingHom.comp_apply, poly_alg_hom_eq_lem_2, derivative_C, map_zero]

def derivationDef_100 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun q z => by simp [Algebra.smul_def, D.leibniz, hD] }
    fun a b => D.leibniz a b

theorem eq_of_derivation_alg_hom_lem_9 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℤ K K)
    (hD : ∀ q : ℚ, D (algebraMap ℚ K q) = 0) (z : K) : derivationDef_100 D hD z = D z := rfl

theorem coeff_eq_lem_195 (g : aux_sym_3199) (n : ℕ) : (aux_decl_278 g).coeff n = derivative (g.coeff n) := by
  classical
  simp only [aux_decl_278, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem aux_eq_lem_9432 (g h : aux_sym_3199) : aux_decl_278 (g + h) = aux_decl_278 g + aux_decl_278 h := by
  ext1 n; simp [coeff_eq_lem_195]

theorem aux_eq_lem_4309 (g h : aux_sym_3199) : aux_decl_278 (g - h) = aux_decl_278 g - aux_decl_278 h := by
  ext1 n; simp [coeff_eq_lem_195]

theorem eq_of_poly_lem_58 (n : ℕ) (p : ℚ[X]) : aux_decl_278 (monomial n p) = monomial n (derivative p) := by
  ext1 m; simp only [coeff_eq_lem_195, coeff_monomial]; split_ifs <;> simp

theorem aux_eq_zero_lem_832 (a : ℚ) : aux_decl_278 (C (C a)) = 0 := by
  ext1 n; simp only [coeff_eq_lem_195, coeff_C]; split_ifs <;> simp

theorem eq_of_derivation_lem_493 {K : Type*} [CommRing K] [Algebra ℚ K] (D : Derivation ℚ K K)
    (x y : K) (g : aux_sym_3199) :
    D (aevalAeval x y g) = aevalAeval x y (aux_decl_278 g) * D x + aevalAeval x y (derivative g) * D y := by
  have mono : ∀ (m : ℕ) (q : ℚ[X]), aevalAeval x y (monomial m q) = aeval x q * y ^ m := by
    intro m q; simp
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simp only [map_add, aux_eq_lem_9432, hg, hh]; ring
  | monomial n p =>
    rw [eq_of_poly_lem_58, derivative_monomial, mono, mono, mono, D.leibniz, D.leibniz_pow, D.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def polyAlgHomDef_17 (g : aux_sym_3199) : polyLocalizationDef[X][X] := g.map (mapRingHom (algebraMap ℚ polyLocalizationDef))

theorem eq_of_poly_ring_hom_lem_56 {K : Type*} [CommRing K] [Algebra ℚ K] (φ : polyLocalizationDef[X][X] →+* K) (g : aux_sym_3199) :
    φ (polyAlgHomDef_17 g) = aevalAeval (φ (C X)) (φ X) g := by
  set F := φ.comp (mapRingHom (mapRingHom (algebraMap ℚ polyLocalizationDef)))
  set G := (aevalAeval (R := ℚ) (φ (C X)) (φ X)).toRingHom
  have h₀ : (F.comp C).comp C = (G.comp C).comp C := RingHom.ext_rat _ _
  have h₁ : F.comp C = G.comp C :=
    Polynomial.ringHom_ext (fun c => RingHom.congr_fun h₀ c) (by simp [F, G])
  have h₂ : F = G := Polynomial.ringHom_ext (fun p => RingHom.congr_fun h₁ p) (by simp [F, G])
  exact RingHom.congr_fun h₂ g

theorem aux_eq_lem_81 (f : aux_sym_3199) :
    Ideal.span {polyAlgHomDef_17 (aux_decl_278 f), polyAlgHomDef_17 (derivative f), polyAlgHomDef_17 f - C (C polyAlgHomDef_16)} = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
  let : Field (polyLocalizationDef[X][X] ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType polyLocalizationDef (polyLocalizationDef[X][X] ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ polyLocalizationDef m)
      (Ideal.Quotient.mkₐ_surjective polyLocalizationDef m)
  have : FiniteDimensional polyLocalizationDef (polyLocalizationDef[X][X] ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing polyLocalizationDef _
  let : Differential polyLocalizationDef := derivDef_2
  let := Differential.differentialFiniteDimensional polyLocalizationDef (polyLocalizationDef[X][X] ⧸ m)
  have := Differential.differentialAlgebraFiniteDimensional (F := polyLocalizationDef) (K := polyLocalizationDef[X][X] ⧸ m)
  have hL : ∀ l : polyLocalizationDef, (algebraMap polyLocalizationDef (polyLocalizationDef[X][X] ⧸ m) l)′ = algebraMap polyLocalizationDef _ l′ :=
    fun l => DifferentialAlgebra.deriv_algebraMap l
  have hQ : ∀ q : ℚ, (algebraMap ℚ (polyLocalizationDef[X][X] ⧸ m) q)′ = 0 := by
    intro q
    rw [show algebraMap ℚ (polyLocalizationDef[X][X] ⧸ m) q = algebraMap polyLocalizationDef _ (algebraMap ℚ polyLocalizationDef q) from
      RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap polyLocalizationDef _).comp (algebraMap ℚ polyLocalizationDef))) q,
      hL, alg_hom_deriv_eq_zero_lem, map_zero]
  have mem : ∀ g ∈ ({polyAlgHomDef_17 (aux_decl_278 f), polyAlgHomDef_17 (derivative f), polyAlgHomDef_17 f - C (C polyAlgHomDef_16)} : Set _),
      Ideal.Quotient.mk m g = 0 :=
    fun g hg => Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.subset_span hg))
  have h1 := mem _ (Set.mem_insert _ _)
  have h2 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, sub_eq_zero] at h3
  have key := eq_of_derivation_lem_493 (derivationDef_100 _ hQ) (Ideal.Quotient.mk m (C X))
    (Ideal.Quotient.mk m X) f
  rw [← eq_of_poly_ring_hom_lem_56, ← eq_of_poly_ring_hom_lem_56, ← eq_of_poly_ring_hom_lem_56, h1, h2, h3] at key
  have ht : Ideal.Quotient.mk m (C (C polyAlgHomDef_16)) = algebraMap polyLocalizationDef _ polyAlgHomDef_16 := rfl
  rw [ht, eq_of_derivation_alg_hom_lem_9] at key
  rw [hL, deriv_eq_lem_25, map_one] at key
  simp at key

def auxDef_4307 (g : aux_sym_3199) : ℚ[X][X][X] := g.map (mapRingHom C)

section
attribute [local instance] Polynomial.algebra

theorem poly_ideal_ne_zero_lem (f : aux_sym_3199) : ∃ w : ℚ[X], w ≠ 0 ∧
    C (C w) ∈ Ideal.span {auxDef_4307 (aux_decl_278 f), auxDef_4307 (derivative f), auxDef_4307 f - C (C X)} := by
  have : IsLocalization ((nonZeroDivisors ℚ[X]).map C) polyLocalizationDef[X] := Polynomial.isLocalization _ _
  have : IsLocalization (((nonZeroDivisors ℚ[X]).map C).map C) polyLocalizationDef[X][X] :=
    Polynomial.isLocalization _ _
  have aux_sym_5060 : ∀ g, algebraMap ℚ[X][X][X] polyLocalizationDef[X][X] (auxDef_4307 g) = polyAlgHomDef_17 g := by
    intro g
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom, auxDef_4307, polyAlgHomDef_17,
      Polynomial.map_map, mapRingHom_comp, RingHom.ext_rat ((algebraMap ℚ[X] polyLocalizationDef).comp C)]
  have hX : algebraMap ℚ[X][X][X] polyLocalizationDef[X][X] (C (C X)) = C (C polyAlgHomDef_16) := by
    simp [Polynomial.algebraMap_def, polyAlgHomDef_16]
  have htop : Ideal.map (algebraMap ℚ[X][X][X] polyLocalizationDef[X][X])
      (Ideal.span {auxDef_4307 (aux_decl_278 f), auxDef_4307 (derivative f), auxDef_4307 f - C (C X)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, aux_sym_5060, aux_sym_5060,
      map_sub, aux_sym_5060, hX]
    exact aux_eq_lem_81 f
  have h1 : (1 : polyLocalizationDef[X][X]) ∈ Ideal.map (algebraMap ℚ[X][X][X] polyLocalizationDef[X][X])
      (Ideal.span {auxDef_4307 (aux_decl_278 f), auxDef_4307 (derivative f), auxDef_4307 f - C (C X)}) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨⟨⟨j, hj⟩, ⟨s, hs⟩⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff
    (((nonZeroDivisors ℚ[X]).map C).map C) polyLocalizationDef[X][X]).mp h1
  have inj : Function.Injective (algebraMap ℚ[X][X][X] polyLocalizationDef[X][X]) := by
    rw [Polynomial.algebraMap_def, Polynomial.algebraMap_def, coe_mapRingHom]
    exact map_injective _ (by
      rw [coe_mapRingHom]; exact map_injective _ (IsFractionRing.injective ℚ[X] polyLocalizationDef))
  rw [one_mul] at h
  obtain ⟨s', hs', rfl⟩ := Submonoid.mem_map.mp hs
  obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hs'
  refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
  have hsj : C (C w) = j := inj h
  rw [hsj]
  exact hj

end

end AuxNs3702

open AuxNs3702 in
theorem aux_sym_8629 : AuxNs3702 := by
  intro f
  obtain ⟨w, hw, hmem⟩ := poly_ideal_ne_zero_lem f
  refine (Polynomial.finite_setOfPred_isRoot hw).subset fun a ha => ?_
  by_contra aux_sym_5102
  apply ha
  obtain ⟨p, z, hz, hsum⟩ := Ideal.mem_span_insert.mp hmem
  obtain ⟨q, z', hz', rfl⟩ := Ideal.mem_span_insert.mp hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz'
  let σ : ℚ[X][X][X] →+* aux_sym_3199 := mapRingHom (mapRingHom (evalRingHom a))
  have h0 : (evalRingHom a).comp C = RingHom.id ℚ := RingHom.ext_rat _ _
  have hσ : ∀ g : aux_sym_3199, σ (auxDef_4307 g) = g := by
    intro g
    rw [auxDef_4307, RingHom.coe_mk]
    simp [Polynomial.map_map, mapRingHom_comp, h0]
  have h_step_52860 : σ (C (C X)) = C (C a) := by simp [σ]
  have h_step_38827 : σ (C (C w)) = C (C (w.eval a)) := by simp [σ]
  have e := congrArg σ hsum
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, hσ, hσ, hσ, h_step_52860, h_step_38827] at e
  have aux_sym_8036 : w.eval a ≠ 0 := aux_sym_5102
  refine ⟨C (C (w.eval a)⁻¹) * σ p, C (C (w.eval a)⁻¹) * σ q, C (C (w.eval a)⁻¹) * σ r, ?_⟩
  rw [aux_eq_lem_4309, aux_eq_zero_lem_832, sub_zero, derivative_sub, derivative_C, sub_zero]
  calc _ = C (C (w.eval a)⁻¹) * (σ p * aux_decl_278 f + (σ q * derivative f + σ r * (f - C (C a)))) := by
          ring
    _ = 1 := by rw [← e, ← map_mul, ← map_mul, inv_mul_cancel₀ aux_sym_8036, map_one, map_one]

end aux_sym_5167.AuxNs288.AuxNs2543
