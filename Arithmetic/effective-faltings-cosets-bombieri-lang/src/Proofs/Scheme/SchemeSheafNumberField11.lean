module
public import Proofs.Sheaf.SheafNumberFieldPlace
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs2183

variable {k : Type} [Field k] [NumberField k]

private def aux_sym_8476 (V : AuxNs4306 k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem aeval_of_mvpoly_lem_40 {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have aux_sym_8921 : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]

omit [NumberField k] in
private theorem of_mvpoly_lem_457 (V : AuxNs4306 k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.aux_sym_7565 b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    AuxNs1037 x (aux_sym_8476 V b g) := by
  refine (V.aux_sym_7518 b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem aeval_eq_lem_55 (V : AuxNs4306 k) {F : Type} [Field F] [Algebra k F]
    (P : (auxDef_13438 V).AuxStruct13 F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, AuxNs1037 P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    AuxNs1037 P.pt (aeval t p) ∧ P.aux_sym_42 (aeval t p) = aeval (fun i => P.aux_sym_42 (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨alg_hom_lem_211 (V := auxDef_13438 V) P.pt a, P.aux_lem_450 a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(aux_sym_5398 P.pt).add_mem hp.1 hq.1, by rw [P.aux_lem_4782 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(aux_sym_5398 P.pt).mul_mem hp.1 (ht i), by rw [P.aux_lem_10141 hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem alg_hom_aeval_of_mvpoly_lem_11 (V : AuxNs4306 k) {F : Type} [Field F] [Algebra k F]
    (P : (auxDef_13438 V).AuxStruct13 F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.aux_sym_7565 b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.aux_sym_42 (aux_sym_8476 V b g) =
      aeval (fun i => P.aux_sym_42 (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (aeval_eq_lem_55 V P _ (fun i => (V.aux_sym_5640 b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem aux_ne_lem_91 (V : AuxNs4306 k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.aux_sym_7565 b).1 := by
  refine ⟨⟨((V.aux_sym_7565 b).1 : Set V.X)ᶜ, (V.aux_sym_7565 b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.aux_sym_7565 b).1 :=
      (V.aux_sym_5640 b _).2 fun i => aux_sym_8540 _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem aux_sym_4179 (V : AuxNs4306 k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.mvpolyDef_336 D (g i)) ∧
      ∀ G, V.mvpolyDef_336 D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, h_step_26873⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.mvpolyDef_336 D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.mvpolyDef_336 D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.mvpolyDef_336 D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [h_step_26873] at hmem
  exact hmem

omit [NumberField k] in
private theorem aeval_le_lem {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem alg_hom_aeval_lt_of_number_field_lem {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_le_lem w z hz c)) hx

omit [NumberField k] in
private theorem alg_hom_aeval_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set aux_sym_2617 := aeval y (G.map (algebraMap (𝓞 k) k)) with h_step_17485
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) aux_sym_2617⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [aeval_of_mvpoly_lem_40 G hG y (y b), ← h_step_17485, map_div₀, map_pow] at hlt
  have h_step_24547 : 1 ≤ w.valuation F aux_sym_2617 := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F aux_sym_2617 ≤ w.valuation F aux_sym_2617 / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (h_step_24547.trans this) (not_le.2 hlt)

private theorem norm_iff_lem_25 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    aux_sym_9762.norm (.inr w) x ≤ aux_sym_9762.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem of_sheaf_lem_36 (V : AuxNs4306 k) {D : V.X.IdealSheafData}
    {D' : (auxDef_13438 V).AuxNs84} (hD : AuxNs4531 D) (h_step_26491 : sheafIdealAlgHomDef_2 D' D) {x : V.X}
    (hx : x ∉ D'.aux_decl_382) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, h_step_21540⟩ := hD x
  have hu := h_step_26491 U (∏ i ∈ J, f i) x hxU h_step_21540
  have hx' : AuxNs5534 (V := auxDef_13438 V) x (D'.eqn x) := by
    simpa [AuxNs84.aux_decl_382] using hx
  have hunit : AuxNs5534 (V := auxDef_13438 V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (AuxNs84.aux_ne_zero_lem_859 _ _)] at this
  rw [alg_hom_iff_lem_8] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (h_step_21540 ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem exists_of_sheaf_mvpoly_lem (V : AuxNs4306 k) {D : V.X.IdealSheafData}
    {D' : (auxDef_13438 V).AuxNs84} (hD : AuxNs4531 D) (h_step_26491 : sheafIdealAlgHomDef_2 D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (aux_sym_6589 : V.mvpolyDef_336 D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.aux_sym_7565 b).1) :
    ∃ e : ℕ, AuxNs1037 x (aux_sym_8476 V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, h_step_21540⟩ := hD x
  obtain ⟨s, aux_sym_8090, hxs⟩ := U.2.exists_basicOpen_le (V := (V.aux_sym_7565 b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have h_step_20768 : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE h_step_20768).op).hom (∏ i ∈ J, f i) with hh'
  have h_step_30888 : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal h_step_20768, h_step_21540, Ideal.map_span, Set.image_singleton]
  have h_step_10222 : x ∈ U'.1 := hxs
  have h_step_34983 : ∀ z ∈ U'.1, z ∈ (V.aux_sym_7565 b).1 := fun z hz => aux_sym_8090 hz
  have : Nonempty U'.1 := ⟨⟨x, h_step_10222⟩⟩
  obtain ⟨sq, hsq⟩ := (aux_sym_9764 U'.2 (aux_sym_8476 V b g)).2
    fun z hz => of_mvpoly_lem_457 V (h_step_34983 z hz) g
  have h_step_3470 : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := aux_mem_lem_2780 U'.2 P
    have h_step_11302 : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [h_step_30888] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, h_step_9736⟩ := aux_sym_6589.2 _ h_step_11302 b (h_step_34983 _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have h_step_41252 : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply alg_hom_injective_lem_6 (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact h_step_9736.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (h_step_41252 ▸ hc)
  obtain ⟨e, he⟩ := h_step_3470
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have h_step_50155 := h_step_26491 U' h' x h_step_10222 h_step_30888
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x h_step_10222 h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_step_10222 h'
  have hq : aux_sym_8476 V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (aux_sym_5398 x).mul_mem ⟨V.X.presheaf.germ U'.1 x h_step_10222 a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_step_10222 a⟩ h_step_50155.2.1

private theorem eq_of_mvpoly_lem_196 (V : AuxNs4306 k) {A : (auxDef_13438 V).AuxNs84}
    (hA : auxDef_13500 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.aux_sym_7565 b).1) :
    ∃ u : V.K, AuxNs1037 x u ∧ aux_sym_8476 V 0 g * A.eqn x ^ d = aux_sym_8476 V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.aux_sym_10820 0
  have hb : V.coord b ≠ 0 := V.aux_sym_10820 b
  have hAx : A.eqn x ≠ 0 := A.aux_ne_zero_lem_859 x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : aux_sym_8476 V b g = aux_sym_8476 V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [aux_sym_8476, aux_sym_8476, ← aeval_of_mvpoly_lem_40 g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem of_mvpoly_lem_215 (V : AuxNs4306 k)
    {D' A : (auxDef_13438 V).AuxNs84} (hA : auxDef_13500 V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : AuxNs1037 x (aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    AuxNs1037 x
      (aux_sym_8476 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.fld_1630 x
  obtain ⟨u, hu, h_step_19954⟩ := eq_of_mvpoly_lem_196 V hA g hg hb
  have hreg : AuxNs1037 x (aux_sym_8476 V 0 g * A.eqn x ^ d) := by
    rw [h_step_19954]
    exact (aux_sym_5398 x).mul_mem (of_mvpoly_lem_457 V hb g) ((aux_sym_5398 x).pow_mem hu d)
  have : aux_sym_8476 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (aux_sym_8476 V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (aux_sym_5398 x).mul_mem h hreg

private theorem exists_of_sheaf_mvpoly_lem_2 (V : AuxNs4306 k) {D : V.X.IdealSheafData}
    {D' A : (auxDef_13438 V).AuxNs84} (hD : AuxNs4531 D) (h_step_26491 : sheafIdealAlgHomDef_2 D' D)
    (hA : auxDef_13500 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (aux_sym_6589 : V.mvpolyDef_336 D g) (x : V.X) :
    ∃ e : ℕ, AuxNs1037 x
      (aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.fld_1630 x
  obtain ⟨e, he⟩ := exists_of_sheaf_mvpoly_lem V hD h_step_26491 g aux_sym_6589 x b hb
  obtain ⟨u, hu, h_step_19954⟩ := eq_of_mvpoly_lem_196 V hA g hg hb
  refine ⟨e, ?_⟩
  have : aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      aux_sym_8476 V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : aux_sym_8476 V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (aux_sym_8476 V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, h_step_19954]
    ring
  rw [this]
  exact (aux_sym_5398 x).mul_mem he ((aux_sym_5398 x).pow_mem ((aux_sym_5398 x).pow_mem hu d) e)

omit [NumberField k] in
private theorem mem_of_mvpoly_lem_123 (V : AuxNs4306 k)
    {D' A : (auxDef_13438 V).AuxNs84} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : AuxNs1037 x (aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      AuxNs1037 y (aux_sym_8476 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := aux_mem_lem_2562 h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, h_step_41241⟩ := hy
  obtain ⟨h_step_14152, h_step_12033, hAx, h_step_43492⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.aux_ne_zero_lem_859 x, D'.aux_ne_zero_lem_859 y, A.aux_ne_zero_lem_859 x, A.aux_ne_zero_lem_859 y⟩
  have : aux_sym_8476 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (aux_sym_5398 y).mul_mem ((aux_sym_5398 y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((aux_sym_5398 y).pow_mem (h₃ y h_step_41241).2.2 _)

private theorem exists_of_sheaf_mvpoly_lem_3 (V : AuxNs4306 k) {D : V.X.IdealSheafData}
    {D' A : (auxDef_13438 V).AuxNs84} (hD : AuxNs4531 D) (h_step_26491 : sheafIdealAlgHomDef_2 D' D)
    (hA : auxDef_13500 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (aux_sym_6589 : V.mvpolyDef_336 D g) :
    ∃ e : ℕ, ∀ x, AuxNs1037 x
      (aux_sym_8476 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    AuxNs1037 y (aux_sym_8476 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact of_mvpoly_lem_215 V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := exists_of_sheaf_mvpoly_lem_2 V hD h_step_26491 hA g hg aux_sym_6589 x
    obtain ⟨U, hx, hU⟩ := mem_of_mvpoly_lem_123 V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end AuxNs2183

open AuxNs2183 in
theorem aux_lem_3415 : AuxNs2183 := by
  intro hPL h_step_36064 h_step_25124 h_step_14151 hSB hHG h_step_38576 k _ _ V D D' l hD h_step_26491 hl
  classical
  obtain ⟨A, hA, -⟩ := h_step_14151 k V
  obtain ⟨aux_sym_966, h_step_22731⟩ := h_step_25124 k (auxDef_13438 V) A
  obtain ⟨r, g, h_step_13826, h_step_26873⟩ := aux_sym_4179 V D
  choose d hd using fun i => (h_step_13826 i).1
  choose e he using fun i => exists_of_sheaf_mvpoly_lem_3 V hD h_step_26491 hA (g i) (hd i) (h_step_13826 i)
  obtain ⟨aux_sym_1100, hZc, h_step_47481⟩ := aux_ne_lem_91 V 0
  have h_step_6366 : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (auxDef_13438 V).AuxStruct13 F) (w : aux_sym_9762 F), P.pt ∉ Z → aux_sym_8476 V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.aux_sym_42 (aux_sym_8476 V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * aux_sym_966 F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : aux_sym_8476 V 0 (g i) = 0
    · exact ⟨aux_sym_1100, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, aux_sym_5944, hb⟩ := hSB k (auxDef_13438 V) (Fin 2) ![D', A] ![l, aux_sym_966]
      ![-1, ((e i * d i : ℕ) : ℤ)] (aux_sym_8476 V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, aux_sym_5944, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose aux_sym_4529 aux_sym_8837 h_step_44884 h_step_38299 using h_step_6366
  have h_step_25880 : ∀ x b, x ∈ (V.aux_sym_7565 b).1 → ∃ u : V.K, AuxNs5534 (V := auxDef_13438 V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.aux_decl_130, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.aux_sym_10820 0) (V.aux_sym_10820 b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨aux_sym_3974, aux_sym_7888, CA, h_step_8684, hgen⟩ := hHG k (auxDef_13438 V) A aux_sym_966 (V.M + 1)
    (fun j => V.coord j / V.coord 0) h_step_22731
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.fld_1630 x
      obtain ⟨u, hu, h_step_54074⟩ := h_step_25880 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, h_step_54074]
        field_simp [V.aux_sym_10820 0, V.aux_sym_10820 b]
      change AuxNs1037 x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (aux_sym_5398 x).mul_mem ((V.aux_sym_5640 b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.fld_1630 x
      obtain ⟨u, hu, h_step_54074⟩ := h_step_25880 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [h_step_54074]
        field_simp [V.aux_sym_10820 0, V.aux_sym_10820 b]
      rw [this]
      exact hu)
  obtain ⟨aux_sym_9564, h_step_3931, h_step_273⟩ := (h_step_38576 k (auxDef_13438 V)).2.1 D'
  obtain ⟨aux_sym_10725, aux_sym_1266, h_step_46196⟩ := (h_step_38576 k (auxDef_13438 V)).2.2 (Fin r) aux_sym_4529 h_step_44884
  obtain ⟨Z, aux_sym_5944, h_step_43784⟩ := (h_step_38576 k (auxDef_13438 V)).2.2 (Fin 4) ![aux_sym_10725, aux_sym_3974, aux_sym_1100, aux_sym_9564]
    (by intro j; fin_cases j <;> simpa)
  have h_step_43700 : aux_sym_10725 ≤ Z := by simpa using h_step_43784 0
  have h_step_24871 : aux_sym_3974 ≤ Z := by simpa using h_step_43784 1
  have h_step_30328 : aux_sym_1100 ≤ Z := by simpa using h_step_43784 2
  have h_step_35838 : aux_sym_9564 ≤ Z := by simpa using h_step_43784 3
  refine ⟨Z, ∏ i, (aux_sym_7888 ^ (e i * d i) * aux_sym_8837 i), aux_sym_5944, ?_⟩
  intro F _ _ _ P c h_step_8033 hc
  have hP0 : P.pt ∈ (V.aux_sym_7565 0).1 := h_step_47481 _ fun h => h_step_8033 (h_step_30328 h)
  have h_step_49761 : P.pt ∉ D'.aux_decl_382 := fun h => h_step_8033 (h_step_35838 (h_step_273 h))
  have h_step_13420 : P.pt ∉ aux_sym_3974 := fun h => h_step_8033 (h_step_24871 h)
  have hPs : ∀ i, P.pt ∉ aux_sym_4529 i := fun i h => h_step_8033 (h_step_43700 (h_step_46196 i h))
  set u : Fin (V.M + 1) → F := fun j => P.aux_sym_42 (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.aux_sym_10820 0)]
    rw [← map_one (algebraMap k V.K), AuxStruct13.aux_lem_450, map_one]
  have h_step_241 : (c • fun i => P.aux_sym_42 (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [h_step_241]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := of_sheaf_lem_36 V hD h_step_26491 h_step_49761
    obtain ⟨G, h_step_37178, h_step_52989, h_step_22868, h_step_38913⟩ := h_step_36064 k V D P.pt hxD
    obtain ⟨cc, hcc, h_step_37088⟩ := h_step_38913 0 hP0
    have h_step_55823 : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← alg_hom_aeval_of_mvpoly_lem_11 V P hP0 G, AuxStruct13.aux_sym_6882]
      have : aux_sym_8476 V 0 G = algebraMap _ V.K cc := h_step_37088.symm
      rw [this]
      exact alg_hom_iff_lem_8.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply h_step_55823
      have := aeval_of_mvpoly_lem_40 G h_step_52989 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (alg_hom_aeval_ne_zero_of_number_field_lem G h_step_37178 h_step_52989 _ hy).subset ?_
    intro w hw
    exact hw G h_step_22868
  · intro w hnot
    simp only [AuxNs4306.sheafNumberFieldAlgHomDef_2] at hnot
    push Not at hnot
    obtain ⟨G, h_step_22868, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with aux_sym_6589
    set wp : aux_sym_9762 F := .inr w with hwp
    obtain ⟨aux_sym_3389, -, aux_sym_989⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have h_step_44736 : c * u aux_sym_3389 ≠ 0 := by
      intro h
      have := aux_sym_989 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have h_step_12111 : u aux_sym_3389 ≠ 0 := right_ne_zero_of_mul h_step_44736
    have aux_sym_4939 := hG aux_sym_3389 h_step_44736 (fun j => aux_sym_989 j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u aux_sym_3389) with hz
    have h_step_39864 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_step_44736))).2
        (aux_sym_989 j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (alg_hom_aeval_lt_of_number_field_lem g G (h_step_26873 G h_step_22868) w.maximalIdeal z h_step_39864 hcon)
        (not_lt.2 aux_sym_4939)
    obtain ⟨hmul, aux_sym_7917, -, -, -⟩ := hPL F
    have h_step_15 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have h_step_27426 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, h_step_15, ih, pow_succ]
    have h_step_1299 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (aux_sym_7917 wp N N').1
      have h2 := (aux_sym_7917 wp N' N).1
      rw [(aux_sym_7917 wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have h_step_41523 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (aux_sym_7917 wp N N).1
    have h_step_11772 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := h_step_1299 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, h_step_1299, ih]; push_cast; ring
    have h_step_2624 : ∀ (f : V.K) (m : ℕ), AuxNs1037 P.pt f →
        P.aux_sym_42 (f ^ m) = P.aux_sym_42 f ^ m ∧ AuxNs1037 P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), AuxStruct13.aux_lem_450, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact alg_hom_lem_211 _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.aux_lem_10141 ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (aux_sym_5398 P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u aux_sym_3389 := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have h_step_22834 : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u aux_sym_3389 ^ d i := by
      rw [hzu, aeval_of_mvpoly_lem_40 (g i) (hd i) u (u aux_sym_3389), div_mul_cancel₀ _ (pow_ne_zero _ h_step_12111)]
    have aux_sym_1515 : P.aux_sym_42 (aux_sym_8476 V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      alg_hom_aeval_of_mvpoly_lem_11 V P hP0 (g i)
    have h_step_14400 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero h_step_22834 (pow_ne_zero _ h_step_12111)
    have h_step_31586 : aux_sym_8476 V 0 (g i) ≠ 0 := ((AuxStruct13.aux_sym_6882 P).1 (aux_sym_1515 ▸ h_step_14400)).1
    have aux_sym_8090 := h_step_38299 i F P wp (hPs i) h_step_31586
    rw [(h_step_2624 _ (e i) (of_mvpoly_lem_457 V hP0 (g i))).1, aux_sym_1515, h_step_27426, hgu, h_step_15, h_step_27426,
      Real.log_pow, Real.log_mul (hnpos _ h_step_22834).ne' (pow_pos (hnpos _ h_step_12111) _).ne',
      Real.log_pow] at aux_sym_8090
    have h_step_34805 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (norm_iff_lem_25 w 1 _).2 (by rw [map_one]; exact hi)
    have h_step_5291 : ∀ j, wp.norm (u j) ≤ wp.norm (u aux_sym_3389) := by
      intro j
      have h := (norm_iff_lem_25 w (c * u j) (c * u aux_sym_3389)).2 (aux_sym_989 j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u aux_sym_3389) at h
      rw [h_step_15, h_step_15] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u aux_sym_3389) :=
      le_antisymm (ciSup_le h_step_5291)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove aux_sym_3389)
    have hA' := ((hgen F P h_step_13420).1 wp)
    change |aux_sym_966 F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have h_step_49142 := (abs_le.1 hA').2
    have aux_sym_8200 : Real.log (wp.bound (aux_sym_7888 ^ (e i * d i) * aux_sym_8837 i)) ≤
        Real.log (wp.bound (∏ i, (aux_sym_7888 ^ (e i * d i) * aux_sym_8837 i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        h_step_1299 (aux_sym_7888 ^ (e i * d i) * aux_sym_8837 i)]
      linarith [h_step_41523 (∏ j ∈ Finset.univ.erase i, (aux_sym_7888 ^ (e j * d j) * aux_sym_8837 j))]
    rw [h_step_1299, h_step_11772] at aux_sym_8200
    have key : ((e i * d i : ℕ) : ℝ) * aux_sym_966 F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u aux_sym_3389)) + Real.log (wp.bound aux_sym_7888)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key aux_sym_8200 aux_sym_8090
    have h_step_11887 : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) h_step_34805
    change l F P wp ≤ _
    nlinarith [aux_sym_8090, key, aux_sym_8200, h_step_11887]

end aux_sym_5167.AuxNs416
