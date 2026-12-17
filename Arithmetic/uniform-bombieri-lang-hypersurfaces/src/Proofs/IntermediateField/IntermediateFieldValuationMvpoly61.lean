import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2661.W
open IntermediateField Set AuxNs2186.W Polynomial
open aux_sym_9017 (AuxNs5301 ht AuxNs15 aux_le_lem_338 aux_le_lem_7029 aux_sym_2116 aux_ne_zero_lem_662)
open aux_sym_10583 (Over)
open scoped Classical
section
variable (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι]
def aux_sym_8252 (z : ι → K) (m : ℕ) (w : K) : Prop := ∀ O, Over k O → O.valuation w ≤ ht z O ^ m
variable {k} {z : ι → K} {m m' : ℕ} {w w' φ : K}
theorem aux_sym_8252.mono (h : aux_sym_8252 k z m w) (l : m ≤ m') : aux_sym_8252 k z m' w := fun O o => (h O o).trans (pow_le_pow_right₀ (aux_le_lem_338 _ _) l)
theorem aux_sym_8252.aux_sym_60 (h : aux_sym_8252 k z m (φ * w)) (h' : aux_sym_8252 k z m (φ * w')) : aux_sym_8252 k z m (φ * (w - w')) := fun O o => by
  rw [mul_sub]
  exact O.valuation.map_sub_le (h O o) (h' O o)
theorem aux_sym_8252.mul (h : aux_sym_8252 k z m w) (h' : aux_sym_8252 k z m' w') : aux_sym_8252 k z (m + m') (w * w') := fun O o => by
  rw [map_mul, pow_add]
  exact mul_le_mul' (h O o) (h' O o)
theorem aux_sym_8252.pow (h : aux_sym_8252 k z m w) (e : ℕ) : aux_sym_8252 k z (m * e) (w ^ e) := fun O o => by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left' (h O o) e
theorem aux_lem_15047 (i : ι) : aux_sym_8252 k z 1 (z i) := fun O _ => (aux_le_lem_7029 z O i).trans_eq (pow_one _).symm
theorem mvpoly_aeval_lem_46 (q : MvPolynomial ι k) : aux_sym_8252 k z q.totalDegree (MvPolynomial.aeval z q) := fun O o => by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine O.valuation.map_sum_le fun α hα => ?_
  rw [map_mul, map_prod]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o _))).trans ((Finset.prod_le_prod (g := fun i => ht z O ^ α i) fun i _ => ?_).trans ?_)
  · rw [map_pow]
    exact pow_le_pow_left' (aux_le_lem_7029 z O i) _
  · rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (aux_le_lem_338 _ _) (MvPolynomial.le_totalDegree hα)
variable {F κ : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype κ]
theorem alg_hom_comap_lem_3 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c
theorem aux_sym_8252.up {y : κ → F} {a : F} (s : ∀ i, algebraMap F K (y i) ∈ range z) (h : aux_sym_8252 k y m a) : aux_sym_8252 k z m (algebraMap F K a) := fun O o => by
  obtain ⟨β, hβ, -, e⟩ := aux_ne_zero_lem_662 (b := y) (O := O.comap (algebraMap F K))
  have := h _ (alg_hom_comap_lem_3 o)
  rw [← e, ← map_pow, ValuationSubring.valuation_le_iff] at this
  obtain ⟨c, rfl⟩ := this
  rw [map_mul, map_mul, map_pow, map_pow]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)).trans (pow_le_pow_left' ?_ _)
  rcases hβ with rfl | ⟨i, rfl⟩
  · rw [map_one, map_one]
    exact aux_le_lem_338 _ _
  · obtain ⟨j, e⟩ := s i
    exact e ▸ aux_le_lem_7029 z O j

theorem aux_sym_4565 {O : ValuationSubring K} {g : K[X]} : g ∈ liftsRing (algebraMap O K) ↔ ∀ i, g.coeff i ∈ O := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  exact forall_congr' fun i => ⟨fun ⟨y, e⟩ => e ▸ y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
theorem alg_hom_mem_lem_64 {O : ValuationSubring K} {a : K} (h : a ∈ O) : C a ∈ liftsRing (algebraMap O K) := ⟨C ⟨a, h⟩, map_C _⟩
theorem aux_sym_911 {O : ValuationSubring K} (g : O[X]) (x : O) : O.valuation ((g.map (algebraMap O K)).eval (x : K)) ≤ 1 := by
  have : (g.map (algebraMap O K)).eval (x : K) = algebraMap O K (g.eval x) := (eval_map_algebraMap g _).trans (aeval_algebraMap_apply_eq_algebraMap_eval x g)
  rw [this]
  exact O.valuation_le_one _
theorem aux_lem_14276 {O : ValuationSubring K} {g : K[X]} {x : K} (h : g ∈ liftsRing (algebraMap O K)) (aux_sym_1403 : g.Monic) (e : g.eval x = 0) : x ∈ O := by
  obtain ⟨g₀, rfl, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 h) aux_sym_1403
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (x := x) ⟨g₀, m₀, by rwa [eval₂_eq_eval_map]⟩
  exact y.2
theorem eval_eq_of_poly_alg_hom_lem {O : ValuationSubring K} {g G : K[X]} {x : K} (hx : x ∈ O) (h : g ∈ liftsRing (algebraMap O K)) (H : G ∈ liftsRing (algebraMap O K))
    (l : O.valuation g.leadingCoeff = 1) (d : g ∣ G) (u : O.valuation (G.eval x) = 1) : O.valuation (g.eval x) = 1 := by
  have aux_sym_7933 : g.leadingCoeff ≠ 0 := fun e => by simp [e] at l
  have li : O.valuation g.leadingCoeff⁻¹ = 1 := by rw [map_inv₀, l, inv_one]
  obtain ⟨g₀, e₀, -, m₀⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_liftsRing _ _).2 (mul_mem h (alg_hom_mem_lem_64 ((O.valuation_le_one_iff _).1 li.le))))
    (monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.1 aux_sym_7933))
  obtain ⟨G₀, rfl⟩ := H
  obtain ⟨q, rfl⟩ := (map_dvd_map (algebraMap O K) Subtype.val_injective (y := G₀) m₀).1 (by
    rw [e₀]
    exact ((isUnit_C.2 (inv_ne_zero aux_sym_7933).isUnit).mul_right_dvd).2 d)
  have a := aux_sym_911 g₀ ⟨x, hx⟩
  rw [coe_mapRingHom, Polynomial.map_mul, eval_mul, map_mul] at u
  have b := le_antisymm a (u.ge.trans (mul_le_of_le_one_right' (aux_sym_911 q ⟨x, hx⟩)))
  rwa [e₀, eval_mul, eval_C, map_mul, li, mul_one] at b
end

theorem aux_sym_373 (x : ℕ) (h : 2 ≤ x) : x ≤ x ^ 4 ∧ (x ^ 4 + 1) ^ (3 * x ^ 4 + 2) ≤ x ^ x ^ 9 := by
  have a : x ≤ x ^ 4 := Nat.le_self_pow (by omega) x
  have b : x ^ 4 + 1 ≤ x ^ 5 := by rw [pow_succ x 4]; nlinarith
  have c : 2 ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left h 5
  refine ⟨a, (Nat.pow_le_pow_left b _).trans ((pow_mul x _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) ?_))⟩
  rw [show x ^ 9 = x ^ 5 * x ^ 4 from pow_add x 5 4]
  nlinarith

theorem aux_iff_lem_501 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {z : ι → K} {m : ℕ} {w : K} : aux_sym_9049 k z m ![w] ↔ ∃ φ ≠ 0, aux_sym_8252 k z m φ ∧ aux_sym_8252 k z m (φ * w) := by
  refine exists_congr fun φ => and_congr_right fun _ => ⟨fun h => ⟨fun O o => (le_mul_of_one_le_right' (aux_le_lem_338 _ _)).trans (h O o), fun O o => ?_⟩, fun ⟨a, b⟩ O o => ?_⟩
  · rw [map_mul]
    exact (mul_le_mul' le_rfl (aux_le_lem_7029 ![w] O 0)).trans (h O o)
  · obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := aux_ne_zero_lem_662 (b := ![w]) (O := O)
    · rw [← e, map_one, mul_one]
      exact a O o
    · rw [← e, ← map_mul, Subsingleton.elim i 0]
      exact b O o

theorem aux_sym_216 (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) (aux_sym_1776 : AuxNs2186.W.auxDef_13312) (aux_sym_5928 : AuxNs2186.W.auxDef_10081) (aux_sym_6961 : AuxNs2186.W.finsetDef_203) (eta : aux_sym_9017.auxDef_8522) {k F K : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] {n d S B : ℕ} (al : aux_sym_1701 n S B) (d2 : 2 ≤ d) (nd : n ≤ d) (hS : (d + 1) ^ (3 * d + 2) ≤ S) {z : Fin (n + 1) → K} {y : Fin n → F}
    (e : ∀ i, algebraMap F K (y i) = z i.succ) (tb : IsTranscendenceBasis k z) (fg : AuxNs15 k K) (top : adjoin k (range y) = ⊤) (tr : Transcendental F (z 0)) {T : Set K}
    {p : MvPolynomial (Fin (n + 1)) k} (p0 : p ≠ 0) (pd : p.totalDegree ≤ d) (hp : ∀ O, Over k O → (∀ i, z i ∈ O) → O.valuation (MvPolynomial.aeval z p) = 1 →
      aux_sym_3254 (adjoin k (range z) : Set K) O ∧ ∀ τ ∈ T, O.valuation τ = 1) :
    ∃ Ξ : Finset K, Ξ.card ≤ (B + S) ^ 2 ∧ (∀ ξ ∈ Ξ, aux_sym_9049 k z ((B + S) ^ 2) ![ξ]) ∧ aux_sym_8690 k (Fin (n + 1)) T Ξ := by
  have := aux_sym_9017.aux_sym_7755 k K
  have := aux_sym_9017.aux_sym_7755 k F
  obtain ⟨P, aux_sym_2418, aux_sym_6279, aux_sym_8100⟩ : ∃ P : F[X], aeval (z 0) P = MvPolynomial.aeval z p ∧ P.natDegree ≤ d ∧ ∀ i, aux_sym_8252 k y d (P.coeff i) := by
    let Φ : MvPolynomial (Fin (n + 1)) k →ₐ[k] F[X] := (mapAlgHom (MvPolynomial.aeval y)).comp (MvPolynomial.finSuccEquiv k n).toAlgHom
    have h : ((aeval (z 0) : F[X] →ₐ[F] K).restrictScalars k).comp Φ = MvPolynomial.aeval z := MvPolynomial.algHom_ext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [Φ, MvPolynomial.finSuccEquiv_X_zero]
      · simp [Φ, MvPolynomial.finSuccEquiv_X_succ, e]
    refine ⟨Φ p, DFunLike.congr_fun h p, natDegree_map_le.trans (((MvPolynomial.natDegree_finSuccEquiv p).trans_le (MvPolynomial.degreeOf_le_totalDegree p 0)).trans pd), fun i => ?_⟩
    have : (Φ p).coeff i = MvPolynomial.aeval y ((MvPolynomial.finSuccEquiv k n p).coeff i) := coeff_map _ i
    rw [this]
    refine (mvpoly_aeval_lem_46 _).mono ?_
    rcases eq_or_ne ((MvPolynomial.finSuccEquiv k n p).coeff i) 0 with h | h
    · rw [h]; exact Nat.zero_le _
    · exact ((Nat.le_add_right _ i).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)).trans pd
  have P0 : P ≠ 0 := fun h => p0 (tb.1.eq_zero_of_aeval_eq_zero p (by rw [← aux_sym_2418, h, map_zero]))
  obtain ⟨c, aux_sym_4538⟩ : ∃ c, P.leadingCoeff = c := ⟨_, rfl⟩
  have c0 : c ≠ 0 := aux_sym_4538 ▸ leadingCoeff_ne_zero.2 P0
  have aux_sym_3044 : aux_sym_8252 k y d c := aux_sym_4538 ▸ aux_sym_8100 _
  obtain ⟨f, A, N, aux_sym_4243, aux_sym_1305, fd, ne, aux_sym_10311, aux_sym_3308, hb⟩ := aux_sym_6961 k F d (P * C c⁻¹) (aux_sym_4538 ▸ monic_mul_leadingCoeff_inv P0) ((natDegree_mul_C_le _ _).trans aux_sym_6279)
  obtain ⟨u, aux_sym_538⟩ : ∃ u, (d + 1) ^ (3 * d) = u := ⟨_, rfl⟩
  have u1 : d.factorial ≤ u := (Nat.factorial_le_pow d).trans ((Nat.pow_le_pow_left (Nat.le_succ d) d).trans (aux_sym_538 ▸ Nat.pow_le_pow_right (by omega) (by omega)))
  have aux_sym_8753 : d ≤ u := (Nat.self_le_factorial d).trans u1
  have aux_sym_10939 : (d + 1) ^ 6 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans hS
  have u4 : 2 * (d * u + u) ≤ S := by
    rw [pow_add, aux_sym_538] at hS
    nlinarith [Nat.zero_le (d * d * u), Nat.mul_le_mul_right u (Nat.mul_le_mul d2 d2)]
  have h_step_45198 : (d + 1) + (d + 1) * (d + 1) + 1 ≤ (d + 1) ^ 3 := by nlinarith [Nat.mul_le_mul d2 d2, Nat.zero_le (d * d * d)]
  have h_step_16111 : (d + 1) ^ 3 ≤ S := (Nat.pow_le_pow_right (by omega) (by omega)).trans aux_sym_10939
  rw [aux_sym_538] at hb
  have aux_sym_5027 : c ^ u ≠ 0 := pow_ne_zero _ c0
  have aux_sym_3389 := aux_sym_3044.pow u
  have aux_sym_8407 : ∀ a ∈ ↑A ∪ range f.coeff, aux_sym_8252 k y (d * u) (c ^ u * a) := fun a ha O o => by
    have v0 : 0 < O.valuation c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 c0)
    have := hb O o (ht y O ^ d / O.valuation c) ((one_le_div₀ v0).2 (aux_sym_3044 O o)) (fun i => by
      rw [coeff_mul_C, map_mul, map_inv₀, div_eq_mul_inv]
      exact mul_le_mul' (aux_sym_8100 i O o) le_rfl) a ha
    rwa [div_pow, le_div_iff₀ (pow_pos v0 _), ← pow_mul, ← map_pow, ← map_mul, mul_comm a] at this
  have ind : AlgebraicIndependent k y := .of_comp (IsScalarTower.toAlgHom k F K) (by
    convert tb.1.comp _ (Fin.succ_injective n) using 1
    exact funext e)
  have aux_sym_5884 : ∀ {w : F}, aux_sym_8252 k y (d * u + u) (c ^ u * w) → aux_sym_9049 k y S ![w] := fun h => aux_iff_lem_501.2 ⟨_, aux_sym_5027, aux_sym_3389.mono (by omega), h.mono (by omega)⟩
  obtain ⟨Ξ, h_step_36382, h_step_29214, aux_sym_3836⟩ := al k F y 1 (insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2)) ⟨by omega,
    ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, top.ge mem_top⟩ : adjoin k (range y)))⟩,
    eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (subset_insert _ _))), by rw [top, IntermediateField.finrank_top]; omega, by
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans ?_)
        (Finset.card_image_le.trans ?_))) 1) (h_step_45198.trans h_step_16111))
      · rw [Finset.card_univ, Fintype.card_fin]; omega
      · rw [Finset.offDiag_card]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul aux_sym_10311 aux_sym_10311), by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      rintro (h | ⟨i, -, h⟩ | ⟨q, h, h'⟩)
      · exact c0 h.symm
      · exact ind.ne_zero i h
      · exact h.2.2 (sub_eq_zero.1 h'), fun τ hτ => aux_sym_5884 (by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag] at hτ
      rcases hτ with rfl | rfl | ⟨i, -, rfl⟩ | ⟨q, h, rfl⟩
      · rw [mul_one]; exact aux_sym_3389.mono (by omega)
      · exact (aux_sym_3389.mul aux_sym_3044).mono (by omega)
      · exact (aux_sym_3389.mul (aux_lem_15047 i)).mono (by omega)
      · exact ((aux_sym_8407 _ (.inl h.1)).aux_sym_60 (aux_sym_8407 _ (.inl h.2.1))).mono (by omega))⟩
  obtain ⟨t, aux_sym_4369⟩ : ∃ t, aeval (z 0) f = t := ⟨_, rfl⟩
  have tt : Transcendental F t := aux_sym_4369 ▸ tr.aeval f aux_sym_1305.ne' (by rw [aux_sym_4243.leadingCoeff]; exact one_mem _)
  have := aux_sym_9017.aux_sym_7755 F F⟮t⟯
  have : IsScalarTower k F⟮t⟯ K := .of_algebraMap_eq fun _ => rfl
  have c1 := aux_sym_1776 k F F⟮t⟯ n (AdjoinSimple.gen F t) A _ _ ((transcendental_algebraMap_iff (algebraMap F⟮t⟯ K).injective).1 tt)
    (lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)) ne
    (fun a ha a' ha' h => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_offDiag]
      exact .inr (.inr ⟨(a, a'), ⟨ha, ha', h⟩, rfl⟩)) aux_sym_3836
  have h_step_6355 : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).Monic := (aux_sym_4243.map _).sub_of_left (degree_C_le.trans_lt (by
    rw [aux_sym_4243.degree_map]
    exact natDegree_pos_iff_degree_pos.1 aux_sym_1305))
  have aux_sym_551 : aeval (z 0) (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)) = 0 := by
    rw [map_sub, aeval_map_algebraMap, aeval_C, aux_sym_4369, AdjoinSimple.algebraMap_gen, sub_self]
  have aux_sym_9719 : (f.map (algebraMap F F⟮t⟯) - C (AdjoinSimple.gen F t)).map (algebraMap F⟮t⟯ K) = f.map (algebraMap F K) - C t := by
    rw [Polynomial.map_sub, Polynomial.map_map, map_C, AdjoinSimple.algebraMap_gen, ← IsScalarTower.algebraMap_eq]
  have aux_sym_6682 : ∀ M : IntermediateField F⟮t⟯ K, z 0 ∈ M → adjoin k (range z) ≤ (M.restrictScalars F).restrictScalars k := fun M h => adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    refine Fin.cases h (fun i => ?_) i
    rw [← e]
    exact (M.restrictScalars F).algebraMap_mem _)
  have : Algebra.IsAlgebraic F⟮t⟯ K := ⟨fun a => by
    have h1 := (tb.isAlgebraic_field.isAlgebraic a).tower_top_of_subalgebra_le (A := (adjoin k (range z)).toSubalgebra)
      (B := (((algebraicClosure F⟮t⟯ K).restrictScalars F).restrictScalars k).toSubalgebra) (aux_sym_6682 _ (mem_algebraicClosure_iff'.2 ⟨_, h_step_6355, aux_sym_551⟩))
    have h2 : IsAlgebraic (algebraicClosure F⟮t⟯ K) a := h1
    exact h2.restrictScalars _⟩
  have c2 := aux_sym_5928 k F⟮t⟯ K (aux_sym_9017.AuxNs15.fin (aux_sym_9017.AuxNs15.top (k := k) (Ω := F⟮t⟯) (K := K) fg)) _ _ _ T c1 fun O o hu => by
    have h1 : ∀ τ ∈ insert c (Finset.univ.image y ∪ A.offDiag.image fun q => q.1 - q.2), O.valuation (algebraMap F K τ) = 1 := fun τ h => hu _ (.inl ⟨τ, h, rfl⟩)
    have h2 : ∀ a ∈ A, O.valuation (t - algebraMap F K a) = 1 := fun a h => hu _ (.inr ⟨a, h, rfl⟩)
    have h3 : ∀ i, algebraMap F K (y i) ∈ O := fun i => (O.valuation_le_one_iff _).1 (h1 _ (by simp)).le
    have h4 := h1 c (Finset.mem_insert_self _ _)
    have h5 : ∀ {m a}, aux_sym_8252 k y m a → O.valuation (algebraMap F K a) ≤ 1 := fun h =>
      (h.up (z := algebraMap F K ∘ y) (fun i => ⟨i, rfl⟩) O o).trans (pow_le_one' (aux_sym_2116 le_rfl fun i => (O.valuation_le_one_iff _).2 (h3 i)) _)
    have aux_sym_10106 : ∀ a ∈ ↑A ∪ range f.coeff, algebraMap F K a ∈ O := fun a ha => by
      have := h5 (aux_sym_8407 a ha)
      rwa [map_mul, map_mul, map_pow, map_pow, h4, one_pow, one_mul, O.valuation_le_one_iff] at this
    have h7 : t ∈ O := by
      obtain ⟨a, ha⟩ := ne
      simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (h2 a ha).le) (aux_sym_10106 a (.inl ha))
    have l1 : f.map (algebraMap F K) ∈ liftsRing (algebraMap O K) := aux_sym_4565.2 fun i => by rw [coeff_map]; exact aux_sym_10106 _ (.inr ⟨i, rfl⟩)
    have aux_sym_1247 := sub_mem l1 (alg_hom_mem_lem_64 h7)
    rw [← aux_sym_9719] at aux_sym_1247
    have z0 : z 0 ∈ O := aux_lem_14276 aux_sym_1247 (h_step_6355.map _) (by rwa [eval_map_algebraMap])
    have h_step_37178 : ((∏ a ∈ A, (f - C a)) ^ N).map (algebraMap F K) = (∏ a ∈ A, (f.map (algebraMap F K) - C (algebraMap F K a))) ^ N := by
      simp only [Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, map_C]
    have aux_sym_6553 := pow_mem (prod_mem fun a (ha : a ∈ A) => sub_mem l1 (alg_hom_mem_lem_64 (aux_sym_10106 a (.inl ha)))) N
    rw [← h_step_37178] at aux_sym_6553
    have un : ∀ g : F[X], (∀ i, algebraMap F K (g.coeff i) ∈ O) → O.valuation (algebraMap F K g.leadingCoeff) = 1 → g ∣ P * C c⁻¹ * derivative f →
        O.valuation (aeval (z 0) g) = 1 := fun g a b h => by
      rw [← eval_map_algebraMap]
      refine eval_eq_of_poly_alg_hom_lem z0 (aux_sym_4565.2 fun i => by rw [coeff_map]; exact a i) aux_sym_6553
        (by rwa [leadingCoeff_map]) (Polynomial.map_dvd _ (h.trans aux_sym_3308)) ?_
      rw [h_step_37178, eval_pow, eval_prod, map_pow, map_prod, Finset.prod_eq_one, one_pow]
      intro a ha
      rw [eval_sub, eval_C, eval_map_algebraMap, aux_sym_4369, h2 a ha]
    obtain ⟨r1, r2⟩ := hp O o (fun i => Fin.cases z0 (fun i => e i ▸ h3 i) i)
      (aux_sym_2418 ▸ un P (fun i => (O.valuation_le_one_iff _).1 (h5 (aux_sym_8100 i))) (aux_sym_4538 ▸ h4) ((dvd_mul_right _ _).mul_right _))
    refine ⟨fun δ hδ => r1 δ fun a ha => eta F⟮t⟯ K O (z 0) _ δ ⟨h_step_6355, aux_sym_551, fun i => by rw [← coeff_map]; exact aux_sym_4565.1 aux_sym_1247 i, ?_⟩ hδ a
      (aux_sym_6682 F⟮t⟯⟮z 0⟯ (mem_adjoin_simple_self _ _) ha :), r2⟩
    rw [derivative_sub, derivative_C, sub_zero, derivative_map, aeval_map_algebraMap]
    refine un _ (fun i => ?_) ?_ (dvd_mul_left _ _)
    · rw [coeff_derivative, map_mul]
      refine O.mul_mem _ _ (aux_sym_10106 _ (.inr ⟨_, rfl⟩)) ?_
      rw [map_add, map_natCast, map_one]
      exact O.add_mem _ _ (natCast_mem O i) O.one_mem
    · rw [leadingCoeff_derivative, aux_sym_4243.leadingCoeff, one_mul, map_natCast]
      have a := (O.valuation_le_one_iff _).2 (o (f.natDegree : k)⁻¹)
      rw [map_inv₀, map_natCast, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 aux_sym_1305.ne')))] at a
      exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) a
  obtain ⟨G, hG⟩ : ∃ G : Finset K, G = insert 1 (A.image (fun a => t - algebraMap F K a) ∪ Finset.image₂ (fun a a' => algebraMap F K (a - a')) A A) := ⟨_, rfl⟩
  have cG : G.card ≤ (d + 1) ^ 3 := ((congrArg Finset.card hG).trans_le (Finset.card_insert_le _ _)).trans ((Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_image_le.trans aux_sym_10311) ((Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul aux_sym_10311 aux_sym_10311)))) 1).trans h_step_45198)
  have sz : ∀ i, algebraMap F K (y i) ∈ range z := fun i => ⟨_, (e i).symm⟩
  have aux_sym_5336 : ∀ a ∈ ↑A ∪ range f.coeff, aux_sym_8252 k z (d * u) (algebraMap F K (c ^ u) * algebraMap F K a) := fun a ha => by rw [← map_mul]; exact (aux_sym_8407 a ha).up sz
  have aux_sym_5555 : aux_sym_8252 k z (d * u + u) (algebraMap F K (c ^ u) * t) := fun O o => by
    rw [← aux_sym_4369, aeval_eq_sum_range, Finset.mul_sum]
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    have := Finset.mem_range.1 hi
    exact ((aux_sym_5336 _ (.inr ⟨i, rfl⟩)).mul ((aux_lem_15047 (k := k) (z := z) 0).pow i)).mono (by omega) O o
  have aux_sym_3888 : ∀ g ∈ G, aux_sym_9049 k z (d * u + u) ![g] := fun g hg => aux_iff_lem_501.2 ⟨_, (_root_.map_ne_zero _).2 aux_sym_5027, (aux_sym_3389.up sz).mono (by omega), by
    simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂] at hg
    rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
    · rw [mul_one]; exact (aux_sym_3389.up sz).mono (by omega)
    · exact aux_sym_5555.aux_sym_60 ((aux_sym_5336 a (.inl h)).mono (by omega))
    · rw [map_sub]; exact ((aux_sym_5336 a (.inl h)).aux_sym_60 (aux_sym_5336 a' (.inl h'))).mono (by omega)⟩
  refine ⟨(insert 1 Ξ ×ˢ G ×ˢ G).image fun q => algebraMap F K q.1 * q.2.1 / q.2.2, Finset.card_image_le.trans ?_, fun ξ hξ => ?_, fun O o => ?_⟩
  · rw [Finset.card_product, Finset.card_product, pow_two]
    refine Nat.mul_le_mul ((Finset.card_insert_le _ _).trans (by omega)) ((Nat.mul_le_mul cG cG).trans ?_)
    rw [← pow_add]
    exact aux_sym_10939.trans (Nat.le_add_left _ _)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hξ
    simp only [Finset.mem_product] at hq
    have a : aux_sym_9049 k z B ![algebraMap F K q.1] := by
      rcases Finset.mem_insert.1 hq.1 with h | h
      · have : aux_sym_8252 k z B 1 := fun O _ => by rw [map_one]; exact one_le_pow₀ (aux_le_lem_338 _ _)
        exact aux_iff_lem_501.2 ⟨1, one_ne_zero, this,   by rwa [h, map_one, mul_one]⟩
      · obtain ⟨φ, a1, a2, a3⟩ := aux_iff_lem_501.1 (h_step_29214 _ h)
        exact aux_iff_lem_501.2 ⟨_, (_root_.map_ne_zero _).2 a1, a2.up sz, by rw [← map_mul]; exact a3.up sz⟩
    have b := ((aux_sym_10414 k K _ _ z z _ _).2.2.2 _ _ ((aux_sym_10414 k K _ _ z z _ _).2.2.2 _ _ a (aux_sym_3888 _ hq.2.1)).1 (aux_sym_3888 _ hq.2.2)).2.1
    exact ((aux_sym_10414 k K _ (Fin 1) z _ _ _).2.1 b).1 (le_trans (by omega) (Nat.le_self_pow two_ne_zero _))
  · obtain ⟨A', β, h, s, r⟩ := c2 O o
    refine ⟨A', β, h, s.trans ?_, r⟩
    have mG : ∀ g ∈ insert 1 ((fun a => AdjoinSimple.gen F t - algebraMap F F⟮t⟯ a) '' A ∪ image2 (fun a a' => algebraMap F F⟮t⟯ (a - a')) A A),
        algebraMap F⟮t⟯ K g ∈ G := fun g hg => by
      simp only [hG, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂]
      rcases hg with rfl | ⟨a, h, rfl⟩ | ⟨a, h, a', h', rfl⟩
      · exact .inl (map_one _)
      · exact .inr (.inl ⟨a, h, rfl⟩)
      · exact .inr (.inr ⟨a, h, a', h', rfl⟩)
    rintro _ ⟨_, ⟨c', h1, g, h2, g', h3, rfl⟩, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(c', algebraMap F⟮t⟯ K g, algebraMap F⟮t⟯ K g'), Finset.mem_product.2 ⟨Finset.mem_insert.2 h1, Finset.mem_product.2 ⟨mG g h2, mG g' h3⟩⟩, ?_⟩)
    rw [map_div₀, map_mul]
    rfl

theorem aux_sym_2807 (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) (aux_sym_1776 : AuxNs2186.W.auxDef_13312) (aux_sym_5928 : AuxNs2186.W.auxDef_10081) (aux_sym_6961 : AuxNs2186.W.finsetDef_203) (aux_sym_2866 : AuxNs2186.W.mvpolyAevalDef_38) (eta : aux_sym_9017.auxDef_8522) : AuxNs2186.W.auxDef_8501 := by
  intro n s B al k K _ _ _ _ z θ T aux_sym_572
  obtain ⟨p, p0, pd, hp⟩ := aux_sym_2866 k K n s z θ T aux_sym_572
  obtain ⟨aux_sym_1793, tb, top, -⟩ := aux_sym_572
  obtain ⟨a, b⟩ := aux_sym_373 (s + 2) (Nat.le_add_left _ _)
  refine aux_sym_216 aux_sym_10414 aux_sym_1776 aux_sym_5928 aux_sym_6961 eta (F := adjoin k (range (z ∘ Fin.succ))) al (by omega) (by omega) b (y := fun i => ⟨z i.succ, subset_adjoin _ _ ⟨i, rfl⟩⟩) (fun _ => rfl) tb
    (fg_def.2 ⟨_, (finite_range z).insert θ, top⟩) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (transcendental_adjoin_iff.2 ?_) p0 pd hp
  rw [range_comp]
  exact tb.1.transcendental_adjoin fun ⟨i, h⟩ => Fin.succ_ne_zero i h
end AuxNs2186.AuxNs2661.W
