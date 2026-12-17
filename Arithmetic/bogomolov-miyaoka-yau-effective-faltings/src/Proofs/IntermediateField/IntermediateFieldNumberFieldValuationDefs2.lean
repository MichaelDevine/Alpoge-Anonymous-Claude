module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation28
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly89
import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

variable (η l) in
structure AuxNs4021 (W : ValuationSubring K) (y : K) (G : F[X][Y]) : Prop where
  aux_sym_3472 : AuxNs2547 η.T y G
  aux_sym_5914 : ∀ c : F, l.valuation F c ≤ 1 → algebraMap F K c ∈ W
  aux_sym_6431 : η.T ∈ W
  aux_sym_5524 : y ∈ W
  poly_fld_3 : ∀ A : F[X][Y], A.natDegree < η.aux_sym_327 → aevalAeval η.T y A ∈ W →
    ∀ j, polyCoeffDef_8 l (A.coeff j)
  fld_1143 : (aevalAeval η.T y (derivative G))⁻¹ ∈ W

variable {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem AuxNs4021.aux_le_lem_241 (h : η.AuxNs4021 l W y G) : η.algHomSubringDef_7 l ≤ W.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨c, hc, rfl⟩ | rfl)
  · exact h.aux_sym_5914 c hc
  · exact h.aux_sym_6431

theorem AuxNs4021.aux_mem_lem_2403 (h : η.AuxNs4021 l W y G) {u : K} (hu : u ∈ η.aux_decl_438 l) : u ∈ W := by
  obtain ⟨p, hm, hp⟩ := aux_lem_19938.1 hu
  have hW : IsIntegral W u :=
    ⟨p.map (Subring.inclusion h.aux_le_lem_241), hm.map _, by rw [eval₂_map]; exact hp⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  exact hw ▸ w.2

private theorem aux_iff_lem_41 (x : F) :
    l.valuation F x ≤ 1 ↔ NumberField.HeightOneSpectrum.adicAbv F l x ≤ 1 := by
  rw [NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

private theorem number_field_iff_of_poly_lem (Q : F[X]) :
    polyCoeffDef_8 l Q ↔ Q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 ≤ 1 := by
  refine ⟨fun h => ?_, fun h i => (aux_iff_lem_41 _).2 ?_⟩
  · obtain ⟨i, hi⟩ := Q.exists_eq_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1
    rw [hi, one_pow, mul_one]
    exact (aux_iff_lem_41 _).1 (h i)
  · simpa using (Q.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i).trans h

private theorem of_poly_coeff_lem_23 {D q : F[X]} (hD : polyCoeffDef_8 l D) {i : ℕ} (hi : D.coeff i = 1)
    (e : ℕ) (h : polyCoeffDef_8 l (D ^ e * q)) : polyCoeffDef_8 l q := by
  have hna := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv F l
  have h1 : D.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 = 1 :=
    le_antisymm ((number_field_iff_of_poly_lem D).1 hD) (by simpa [hi] using D.le_gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) zero_le_one i)
  have key : ∀ e, (D ^ e * q).gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 =
      q.gaussNorm (NumberField.HeightOneSpectrum.adicAbv F l) 1 := by
    intro e
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, gaussNorm_mul hna one_pos, h1, one_mul, ih]
  rw [number_field_iff_of_poly_lem] at h ⊢
  rwa [key] at h

private theorem card_coeff_eq_of_matrix_lem {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L)
    (c : L) (j : ℕ) : (c • M).charpoly.coeff j = c ^ (Fintype.card ι - j) * M.charpoly.coeff j := by
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · have h_step_28251 : (c • M).charpoly.reverse = M.charpoly.reverse.comp (C c * X) := by
      rw [Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
        ← coe_compRingHom_apply, RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b <;> simp [hab, sub_comp, mul_comp, C_mul] <;> ring
    have := congrArg (coeff · (Fintype.card ι - j)) h_step_28251
    simp only [coeff_reverse, comp_C_mul_X_coeff, Matrix.charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj] at this
    rw [this, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt, mul_zero] <;>
      rwa [Matrix.charpoly_natDegree_eq_dim]

private theorem coeff_aeval_eq_of_poly_lem_2 {D : F[X]} {u : K} (hu : η.AuxNs19 u) (aux_sym_6589 : η.AuxNs19 (aeval η.T D * u))
    (j : ℕ) : (η.polyFinsetCoeffDef (aeval η.T D * u)).coeff j = D ^ (η.aux_sym_327 - j) * (η.polyFinsetCoeffDef u).coeff j := by
  have hinj : Function.Injective (aeval (AdjoinSimple.gen F η.T) : F[X] →ₐ[F] F⟮η.T⟯) := by
    refine Function.Injective.of_comp (f := algebraMap F⟮η.T⟯ K) ?_
    convert transcendental_iff_injective.1 η.transcendental using 1
    ext p
    exact (aeval_algebraMap_apply K _ p).symm.trans (by rw [AdjoinSimple.algebraMap_gen])
  have e : ∀ {w : K}, η.AuxNs19 w → ∀ j, aeval (AdjoinSimple.gen F η.T) ((η.polyFinsetCoeffDef w).coeff j) =
      (Algebra.lmul F⟮η.T⟯ K w).charpoly.coeff j := fun hw j => by
    rw [← hw.aeval_lem_73, coeff_map]
    rfl
  have h_step_32482 : aeval η.T D * u = aeval (AdjoinSimple.gen F η.T) D • u := by
    rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  let b := Module.finBasis F⟮η.T⟯ K
  apply hinj
  rw [e aux_sym_6589, h_step_32482, map_smul, ← LinearMap.charpoly_toMatrix _ b, map_smul, card_coeff_eq_of_matrix_lem, Fintype.card_fin,
    LinearMap.charpoly_toMatrix, map_mul, map_pow, e hu]
  rfl

omit [NumberField F] in
private theorem aux_lem_20534 (hp : AuxNs2547 η.T y G) (u : K) :
    ∃ D : F[X], aeval η.T D ≠ 0 ∧ ∃ A : F[X][Y], aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨pb, hgen, -⟩ := hp.aux_lem_24493
  have hu : u ∈ Algebra.adjoin F⟮η.T⟯ {y} := by rw [← hgen, pb.adjoin_gen_eq_top]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, by simp, Y, by simp⟩
  | algebraMap r =>
    obtain ⟨a, b, hr⟩ := (mem_adjoin_simple_iff _ _).1 r.2
    by_cases hb : aeval η.T b = 0
    · exact ⟨1, by simp, 0, by simp [IntermediateField.algebraMap_apply, hr, hb]⟩
    · exact ⟨b, hb, C a, by rw [aevalAeval_C, IntermediateField.algebraMap_apply, hr, mul_div_cancel₀ _ hb]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', C D' * A + C D * A', ?_⟩
    simp only [map_add, map_mul, aevalAeval_C]
    rw [← hA, ← hA']
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨D, hD, A, hA⟩ := hx
    obtain ⟨D', hD', A', hA'⟩ := hx'
    refine ⟨D * D', by rw [map_mul]; exact mul_ne_zero hD hD', A * A', ?_⟩
    rw [map_mul, map_mul, ← hA, ← hA']
    ring

private theorem coeff_aeval_lem_2 (hp : AuxNs2547 η.T y G) (u : K) :
    ∃ D : F[X], polyCoeffDef_8 l D ∧ (∃ i, D.coeff i = 1) ∧
      ∃ A : F[X][Y], A.natDegree < η.aux_sym_327 ∧ aeval η.T D * u = aevalAeval η.T y A := by
  obtain ⟨D, hD, A, hA⟩ := aux_lem_20534 hp u
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨i, hi, hmax⟩ := D.support.exists_max_image (fun i => l.valuation F (D.coeff i))
    (nonempty_support_iff.2 hD0)
  have hci : D.coeff i ≠ 0 := mem_support_iff.1 hi
  have aux_sym_3024 : ∀ B : F[X][Y], aevalAeval η.T y (B %ₘ G) = aevalAeval η.T y B := fun B => by
    conv_rhs => rw [← modByMonic_add_div B G]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]
  refine ⟨C (D.coeff i)⁻¹ * D, fun j => ?_, ⟨i, by simp [hci]⟩, (C (C (D.coeff i)⁻¹) * A) %ₘ G, ?_, ?_⟩
  · rw [coeff_C_mul, map_mul, map_inv₀, mul_comm, ← div_eq_mul_inv,
      div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hci))]
    by_cases hj : j ∈ D.support
    · exact hmax j hj
    · rw [notMem_support_iff.1 hj, map_zero]
      exact zero_le
  · have aux_sym_4939 : G ≠ 1 := fun h1 => by simpa [h1] using hp.poly_lt_lem
    exact (natDegree_modByMonic_lt _ hp.monic aux_sym_4939).trans_eq hp.natDegree_eq
  · rw [aux_sym_3024, map_mul, map_mul, aevalAeval_C, aeval_C, mul_assoc, hA]

private theorem mem_of_poly_coeff_lem_17 (hy : y ∈ η.aux_decl_438 l) {A : F[X][Y]}
    (hA : ∀ j, polyCoeffDef_8 l (A.coeff j)) : aevalAeval η.T y A ∈ η.aux_decl_438 l := by
  rw [A.as_sum_range_C_mul_X_pow, map_sum]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact Subring.mul_mem _ (aeval_mem_of_poly_lem_13 (hA j)) (Subring.pow_mem _ hy _)

private theorem AuxNs4021.aux_mem_lem_999 (h : η.AuxNs4021 l W y G) : y ∈ η.aux_decl_438 l := by
  have hG := h.aux_sym_3472.monic
  refine poly_coeff_iff_lem_4.2 ⟨G, hG, fun j => ?_, h.aux_sym_3472.aeval_eq_zero⟩
  rcases eq_or_ne j G.natDegree with rfl | hj
  · intro i
    rw [hG.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · have aux_sym_1515 : aevalAeval η.T y G.eraseLead = -(y ^ G.natDegree) := by
      have e := congrArg (aevalAeval η.T y) G.eraseLead_add_monomial_natDegree_leadingCoeff
      rw [map_add, h.aux_sym_3472.aeval_eq_zero, hG.leadingCoeff, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
        aevalAeval_C, aevalAeval_Y, map_one, one_mul] at e
      linear_combination e
    have aux_sym_8921 : G.eraseLead.natDegree < η.aux_sym_327 := by
      refine lt_of_lt_of_eq ?_ h.aux_sym_3472.natDegree_eq
      rcases G.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hlt | h0
      · exact hlt
      · rw [h0, natDegree_zero]
        exact h.aux_sym_3472.poly_lt_lem
    have := h.poly_fld_3 _ aux_sym_8921 (by rw [aux_sym_1515]; exact neg_mem (pow_mem h.aux_sym_5524 _)) j
    rwa [eraseLead_coeff_of_ne _ hj] at this

theorem AuxNs4021.aux_lem_19938 (h : η.AuxNs4021 l W y G) {u : K} (hu : η.AuxNs19 u) (hW : u ∈ W) :
    u ∈ η.aux_decl_438 l := by
  obtain ⟨D, hD, ⟨i, hi⟩, A, h_step_29732, hA⟩ := coeff_aeval_lem_2 (l := l) h.aux_sym_3472 u
  have h_step_5674 : aeval η.T D ∈ W := h.aux_mem_lem_2403 (aeval_mem_of_poly_lem_13 hD)
  have h_step_30459 := h.poly_fld_3 A h_step_29732 (by rw [← hA]; exact mul_mem h_step_5674 hW)
  have aux_sym_6589 : aeval η.T D * u ∈ η.aux_decl_438 l := hA ▸ mem_of_poly_coeff_lem_17 h.aux_mem_lem_999 h_step_30459
  refine poly_coeff_iff_lem_4.2 ⟨η.polyFinsetCoeffDef u, poly_lem_139 u, fun j => ?_, hu.aux_eq_zero_lem_331⟩
  have := coeff_lem_76 aux_sym_6589 j
  rw [coeff_aeval_eq_of_poly_lem_2 hu (aux_lem_7314 aux_sym_6589)] at this
  exact of_poly_coeff_lem_23 hD hi _ this

theorem AuxNs4021.aux_mem_lem_2516 (h : η.AuxNs4021 l W y G) : y ∈ η.aux_decl_438 l :=
  h.aux_lem_19938 (aux_iff_lem_7.2 ⟨G, h.aux_sym_3472.monic, h.aux_sym_3472.aeval_eq_zero⟩) h.aux_sym_5524

end Frame

end aux_sym_5167.aux_sym_3096
