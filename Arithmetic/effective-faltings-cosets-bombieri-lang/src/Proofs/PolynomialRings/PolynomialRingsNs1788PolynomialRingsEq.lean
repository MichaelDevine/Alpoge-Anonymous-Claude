module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1788
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : MvpolyPolyStruct308 law V) {q : ℕ} {π : Module.End ℤ V}

theorem polynomial_rings_eq_lem_6410 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem abs_eq_lem_880 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have coeff_ne_zero_of_val_lem : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v core_arithmetic_eq_lem_15176 w hw => c.ext core_arithmetic_eq_lem_15176 hw)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨x, hx⟩ := c.polynomial_rings_prop_lem_754 v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.schemes_curves_iff_lem_138 hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := polynomial_rings_eq_lem_6410 c hπ j hx'
  rw [show (π ^ j) v = v from core_arithmetic_eq_lem_15176] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.schemes_curves_iff_lem_138 hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots coeff_ne_zero_of_val_lem]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem polynomial_rings_eq_zero_lem_240 {W : Type} [AddCommGroup W] (φ : W →+ V) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := log_height_le_lem_26 (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem mvpoly_poly_exists_of_coeff_lem_2 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end Corollaries.LogCotangent.PolynomialRingsNs1788

namespace Corollaries.LogCotangent
open Polynomial PolynomialRingsNs1788

theorem nat_deg_exists_lem_20 : PolynomialRingsNs1788 := by
  intro h_step_hyp_15192 κ _ _ r n law V _ c q π hq hπ W _ s f hf log_height_le_lem_26 h_exists_hyp_262 hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, h_step_hyp_10708⟩ := h_step_hyp_15192 κ r n law V c q π hq hπ W s f hf log_height_le_lem_26 h_exists_hyp_262 hfin
    exact ⟨_, F, hF, rfl, h_step_hyp_10708⟩
  obtain ⟨F, hF0, h_diff_hyp_104, h_step_hyp_10708⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG h_eq_hyp_838
    rw [h_diff_hyp_104]
    exact Nat.find_min' hex ⟨G, hG, rfl, h_eq_hyp_838⟩
  refine ⟨F, fun j hj => ?_, h_step_hyp_10708⟩
  have h_inj_hyp_128 : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ h_inj_hyp_128
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, matrixLinearDef_800, hka, ha⟩ := mvpoly_poly_exists_of_coeff_lem_2 a'
    obtain ⟨b, coreArithmeticDef_352, abs_eq_lem_1206, hb⟩ := mvpoly_poly_exists_of_coeff_lem_2 b'
    refine ⟨C coreArithmeticDef_352 * a, C matrixLinearDef_800 * b, matrixLinearDef_800 * coreArithmeticDef_352, mul_ne_zero hka abs_eq_lem_1206, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ matrixLinearDef_800) * C (algebraMap ℤ ℚ coreArithmeticDef_352)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, h_step_hyp_21172, ⟨F₁', h_step_hyp_15090⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz h_step_hyp_21172 h_step_hyp_12176 => H z hz h_step_hyp_21172 h_step_hyp_12176)
    have h_ne_zero_hyp_808 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [h_step_hyp_15090, mul_zero])
    have h_nat_deg_lt_hyp_22 : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => h_step_hyp_21172 (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := mvpoly_poly_exists_of_coeff_lem_2 F₁'
    obtain ⟨H, val_fld_1420, h_ne_hyp_194, hH⟩ := mvpoly_poly_exists_of_coeff_lem_2 h'
    have hrel : C val_fld_1420 * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [h_step_hyp_15090, hh']
      ring
    have h_ne_zero_hyp_200 : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (h_inj_hyp_128 (by rw [h, map_zero]))
    have h_finrank_ne_zero_hyp : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 h_ne_zero_hyp_200) h_ne_zero_hyp_808 hF₁.symm
    set G := C val_fld_1420 * F₁
    have h_ne_zero_hyp_1506 : G ≠ 0 := mul_ne_zero (C_ne_zero.2 h_ne_hyp_194) h_finrank_ne_zero_hyp
    have h_supp_le_hyp_2 : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_inj_hyp_128 F₁, hF₁, natDegree_C_mul h_ne_zero_hyp_200]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_inj_hyp_128 F, h_step_hyp_15090, natDegree_mul h_step_hyp_21172 h_ne_zero_hyp_808]
      have matrix_linear_eq_lem_9940 : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, h_step_hyp_10708, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have h_prod_hyp_16 : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (abs_eq_lem_880 c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have h_eq_hyp_838 : ∀ w, aeval π G (f w) = 0 := fun w =>
      polynomial_rings_eq_zero_lem_240 _ log_height_le_lem_26 h_prod_hyp_16 w
    exact absurd (artin_galois_exists_of_submodule_matrix_lem G h_ne_zero_hyp_1506 h_eq_hyp_838) (not_le.2 h_supp_le_hyp_2)

end Corollaries.LogCotangent
