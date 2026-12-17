module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace82
public import Proofs.Galois.GaloisIntermediateFieldDerivation4
public import Proofs.NumberField.NumberFieldDerivationPolyLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem Frame.aeval_of_poly_lem_21 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.AuxNs314 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.AuxNs314 D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.sum_mem_of_finset_lem_45 _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem of_poly_ring_hom_lem_30 {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, aux_sym_7848⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, aux_sym_7848, hu⟩

private theorem Frame.of_poly_coeff_lem_3 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.AuxNs314 ((p.natDegree - j) * D) (p.coeff j)) : η.AuxNs314 D u := by
  refine ⟨of_poly_ring_hom_lem_30 hp (fun i => (hc i).1) hu, ?_⟩
  have aux_sym_5102 : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine of_poly_ring_hom_lem_30 ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) aux_sym_5102
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem aeval_eval_eq_lem_2 {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem le_of_number_field_place_lem_24 {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem poly_card_le_lem_15 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : aux_sym_5642 ι → R)
    (v : auxDef_58 ι) : (polyDef_109 r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold AuxNs150.polyFinsetDef_3
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.alg_hom_lem_152 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.AuxNs314 D (algebraMap F K c) := by
  simpa using Frame.aeval_of_poly_lem_19 (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e)

theorem aux_eq_lem_11154 (η : s.auxDef_1933) : (C.aux_sym_288 η).aux_sym_327 = s.σ.auxDef_1669 * s.auxDef_922 η :=
  C.finrank_eq_lem_73 η

theorem aux_le_lem_10172 (η : s.auxDef_1933) : (C.aux_sym_288 η).aux_sym_327 ≤ s.σ.auxDef_1669 * s.β.d := by
  rw [C.aux_eq_lem_11154]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem poly_eq_lem_28 : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem aux_lem_15726 (η : s.auxDef_1933) : (C.aux_sym_288 η).AuxNs314 1 (C.aux_sym_10431 (s.auxDef_10157 η)) := by
  rcases η with c | w
  · have h := Frame.aeval_of_poly_lem_19 (η := C.aux_sym_288 (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.aux_sym_288 (.inr w)).T
  set x := C.aux_sym_10431 s.σ.aux_decl_918
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.poly_eq_lem_28
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have aux_sym_8921 := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.of_poly_coeff_lem_3 (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [aux_sym_8921, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.aux_sym_288 (.inr w)).AuxNs314 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.aeval_of_poly_lem_19 (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.alg_hom_lem_152 _ _

theorem aux_lem_18278 (η : s.auxDef_1933) : (C.aux_sym_288 η).AuxNs314 1 (C.aux_sym_2797 (s.auxDef_10157 η)) := by
  have hx := C.aux_lem_15726 η
  have aux_sym_7039 := (C.aux_sym_4741 (s.auxDef_10157 η)).aux_lem_11925
  have hd := (C.aux_sym_4741 (s.auxDef_10157 η)).aux_sym_7283 s.σ.two_le
  have hn := (C.aux_sym_4741 (s.auxDef_10157 η)).poly_eq_lem_2 s.σ.two_le
  refine Frame.of_poly_coeff_lem_3
    (p := (C.G (s.auxDef_10157 η)).map (aeval (C.aux_sym_10431 (s.auxDef_10157 η))).toRingHom) (aux_sym_7039.monic.map _) ?_ fun j => ?_
  · rw [← aeval_eval_eq_lem_2]
    exact aux_sym_7039.aeval_eq_zero
  · rw [aux_sym_7039.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.aeval_of_poly_lem_21 hx (hd.poly_coeff_le_lem_37 j)

theorem aux_lem_26975 (η : s.auxDef_1933) : (C.aux_sym_288 η).AuxNs314 s.aux_decl_836 (C.auxDef_12983 η) := by
  rcases η with c | w
  · have hd := ((C.aux_sym_4741 c).aux_sym_7283 s.σ.two_le).aux_lem_224
    have hp : (C.aux_sym_288 (.inl c)).AuxNs314 (8 * s.σ.g - 8 - 1) (C.aux_sym_382 c) :=
      Frame.of_poly_coeff_lem_18 (C.aux_lem_18278 (.inl c)) hd
    refine (hp.pow s.σ.auxDef_1669).mono ?_
    unfold AuxNs1294.aux_decl_836 AuxNs38.auxDef_1669
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.aeval_of_poly_lem_19 ((poly_card_le_lem_15 _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem aux_mem_lem_1046 {l : HeightOneSpectrum (𝓞 X.F)} {η : s.auxDef_1933}
    (hη : η ∈ auxDef_6876 (C.placeDef_8 l)) : C.auxDef_12983 η ∈ (C.aux_sym_288 η).aux_decl_438 l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : polyDef_109 (AuxNs150.auxDef_3910 C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold AuxNs150.polyFinsetDef_3
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact le_of_number_field_place_lem_24 (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact le_of_number_field_place_lem_24 (hw.2.2.2.2 m hm).2
  refine Frame.aeval_mem_of_poly_lem_13 (η := C.aux_sym_288 (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem le_of_place_lem_66 {v : InfinitePlace X.F} {η : s.auxDef_1933} (hη : η ∈ auxDef_6876 (C.placeCardDef v))
    (B : ℕ) : (C.aux_sym_288 η).aux_sym_109 v B (C.auxDef_12983 η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.aux_sym_288 (.inr w)).norm_eq_lem_99 (v := v) (B := B) (C.auxDef_12983 (.inr w))
  obtain ⟨j, -, hφ1, h_step_39044⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : aux_sym_5642 (Fin s.β.r)) (hq : q ∈ C.placeCardDef v) : v (AuxNs150.auxDef_3910 C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.aux_sym_288 (.inr w)).T (polyDef_109 (AuxNs150.auxDef_3910 C.a) w))‖ ≤ _
  rw [polyDef_109, AuxNs150.auxDef_8968, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := norm_le_lem_218 j
  unfold AuxNs150.polyFinsetDef_3
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, h_step_39044, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, h_step_39044, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem alg_hom_aeval_eq_zero_lem_3 (w : auxDef_58 (Fin s.β.r)) (P : aux_sym_360 X.aux_sym_354 X.L)
    (hP : P.1 (algebraMap X.K X.L (C.aux_sym_288 (.inr w)).T) ≤ 1) :
    P.aux_sym_61 (algebraMap X.K X.L (C.aux_sym_288 (.inr w)).T -
        algebraMap X.aux_sym_354 X.L (P.ev (algebraMap X.K X.L (C.aux_sym_288 (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.aux_sym_288 (.inr w)).T)) (polyDef_109 (AuxNs150.auxDef_3910 C.a) w) = 0 := by
  set x := C.aux_sym_10431 s.σ.aux_decl_918
  set aux_sym_2321 := algebraMap X.K X.L (C.aux_sym_288 (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.aux_sym_354 X.L
  set κ := algebraMap X.F X.aux_sym_354
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have aux_sym_9897 (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have aux_sym_8036 (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (aux_sym_8036 _ _ (Ne.symm w.2.1))
  have hT : aux_sym_2321 = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, aux_sym_9897, aux_sym_9897]
  have hconst (z : X.aux_sym_354) : P.1 (ι z) ≤ 1 := (P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * aux_sym_2321 + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.poly_eq_lem_28
    have hlt : (Polynomial.C (Polynomial.X : X.aux_sym_354[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine le_of_poly_lem_2 P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [aeval_eval_eq_lem_2, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have h_step_2030 : aux_sym_2321 - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have aux_sym_398 : P.ev aux_sym_2321 = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.aux_sym_4299 ?_
    rw [h_step_2030, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.aux_lem_12156 htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [aux_sym_398, hi, polyDef_109, AuxNs150.auxDef_8968, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold AuxNs150.polyFinsetDef_3 AuxNs150.auxDef_3910
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := aux_sym_8036 i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have h_step_34372 := aux_sym_8036 _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii h_step_34372 ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.aux_sym_61 (t - ι (P.ev t)) = 1 at h1
    have aux_sym_9449 : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [aux_sym_360.aux_sym_61] at h1
    rw [aux_sym_398, h_step_2030, P.aux_lem_136 (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) aux_sym_9449, P.alg_hom_eq_zero_lem_20, zero_add, h1]

private theorem aux_lem_8727 (η : s.auxDef_1933) {k : ℕ} {f : X.K} (hf : f ∈ X.aux_sym_4787 k) :
    (C.aux_sym_288 η).AuxNs314 (k * s.aux_decl_836) ((C.aux_sym_288 η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.of_alg_hom_lem_103 X.aux_sym_354 X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.aux_eq_lem_15035, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | aux_sym_706
      · simp [aux_sym_360.aux_sym_61]
      have h := (aux_iff_lem_1617 ((_root_.map_ne_zero _).2 aux_sym_706)).1 (aux_lem_49.1 hf)
      simpa [aux_eq_lem_1001] using h P
    obtain ⟨N, hN⟩ := (C.aux_sym_4741 c).aux_exists_lem_324 s.σ.two_le hk hf
    have hd : aux_sym_1376 X.F X.x (C.aux_sym_10431 c) * aux_sym_1376 X.F (C.aux_sym_10431 c) X.x = 1 := by
      rw [mul_comm]
      exact (C.aux_ne_zero_lem_1107 (.inl c)).2
    have aux_sym_8846 : (C.aux_sym_288 (.inl c)).triv k f = aevalAeval (C.aux_sym_10431 c) (C.aux_sym_2797 c) N := by
      change f * (C.aux_sym_382 c ^ s.σ.auxDef_1669 * aux_sym_1376 X.F (C.aux_sym_10431 c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.auxDef_1669 k, ← mul_assoc]
      change f * C.aux_sym_382 c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [aux_sym_8846]
    refine (Frame.of_poly_coeff_lem_18 (C.aux_lem_18278 (.inl c)) hN.aux_sym_7283).mono ?_
    unfold AuxNs1294.aux_decl_836 AuxNs38.auxDef_1669
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.of_poly_alg_hom_lem_2 X.aux_sym_354 X.L X.transcendental (Λ := polyDef_109 (AuxNs150.auxDef_3910 C.a) w)
      rfl ?_ (C.alg_hom_aeval_eq_zero_lem_3 w) hf
    refine (poly_card_le_lem_15 _ w).trans ?_
    rw [Fintype.card_fin]
    unfold AuxNs1294.aux_decl_836
    omega

theorem aux_lem_24653 (hT : AuxStruct81) (k : ℕ) :
    (C.aux_sym_2690 hT).SubmoduleStruct (X.aux_sym_4787 k) k (s.σ.auxDef_1669 * s.β.d) (k * s.aux_decl_836) :=
  ⟨C.aux_le_lem_10172, fun η _ hf => C.aux_lem_8727 η hf⟩

theorem aux_lem_7610 {f : auxDef_13761 s.σ.g → X.K} (hf : ∀ i, f i ∈ X.aux_sym_4787 i.1.1) (η : s.auxDef_1933)
    (c : auxDef_12251 s.σ.g) :
    (C.aux_sym_288 η).AuxNs314 ((8 * s.σ.auxDef_1669 + 2) * s.aux_decl_836) (C.aux_decl_524 f η c) := by
  have hp : 1 ≤ s.aux_decl_836 := by
    unfold AuxNs1294.aux_decl_836
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.auxDef_1669 + 2 := by omega
  rcases c with i | b
  · refine (C.aux_lem_8727 η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.aux_lem_18278 η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.aux_lem_26975 η).mono (Nat.le_mul_of_pos_left _ (by omega))

end AuxNs3311

end aux_sym_5167.aux_sym_3096
