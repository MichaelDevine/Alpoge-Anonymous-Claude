module
public import Proofs.MatrixLinear.PolynomialRingsNs1904WittSubspaceMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

namespace MatrixLinearNs720

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem ideal_le_of_mvpoly_poly_lem_4 [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (h_exists_hyp_278 : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using h_exists_hyp_278
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem matrix_linear_mem_of_ideal_lem_22 {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem ideal_mem_of_mvpoly_poly_lem_16 {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have schemes_curves_eq_lem_3492 : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) schemes_curves_eq_lem_3492
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have matrix_eq_zero_lem_168 : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ matrix_eq_zero_lem_168

private theorem weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem weighted_homog_matrix_exists_of_mvpoly_poly_lem {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have coeff_ne_zero_of_val_lem : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem (hq (τ i)) (v i)).2 (coeff_ne_zero_of_val_lem i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem (hq (τ i)) (v i)).1

private def IsMvpolyPolySuppLePred8 [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem tot_deg_le_of_mvpoly_poly_lem_304 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem coeff_le_of_mvpoly_poly_lem_60 {d : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem abs_le_lem_1410 [Fintype σ] (d : ℕ) : Set.InjOn (IsMvpolyPolySuppLePred8 (σ := σ) d) {p | Bounded2 d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases h_finrank_le_hyp_74 : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (h_finrank_le_hyp_74 i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (h_finrank_le_hyp_74 i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [IsMvpolyPolySuppLePred8, hm, Fin.mk.injEq] at h
    have h1 := coeff_le_of_mvpoly_poly_lem_60 hp m
    have h2 := coeff_le_of_mvpoly_poly_lem_60 hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at h_finrank_le_hyp_74
    obtain ⟨i, hi⟩ := h_finrank_le_hyp_74
    have hz : ∀ r : MvPolynomial σ ℤ, Bounded2 d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := tot_deg_le_of_mvpoly_poly_lem_304 (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem polynomial_rings_le_lem_766 (hG : CoreArithmeticNs3170 G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem matrix_linear_le_lem_1518 (hG : CoreArithmeticNs3170 G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (polynomial_rings_le_lem_766 hG le_rfl))

private theorem witt_subspace_le_lem_1302 (hG : CoreArithmeticNs3170 G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (polynomial_rings_le_lem_766 hG le_rfl))

private theorem matrix_linear_le_lem_1652 (hG : CoreArithmeticNs3170 G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (polynomial_rings_le_lem_766 hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact witt_subspace_le_lem_1302 hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem matrix_linear_le_lem_1138 (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem matrix_linear_le_lem_1372 (hG : CoreArithmeticNs3170 G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine witt_subspace_le_lem_1302 hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) : Bounded2 g' p := (combinatorics_graph_eq_lem_6106 σ σ g g' p p).1 h hp
private theorem mvpoly_poly_tot_deg_eq_lem_20 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) : Bounded2 g (-p) := (combinatorics_graph_eq_lem_6106 σ σ g g p p).2.2.2.2.1 hp
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g q) : Bounded2 (g + 1) (p + q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded2 g p) (hq : Bounded2 g' q) : Bounded2 (g + g') (p * q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i
private theorem mvpoly_poly_tot_deg_le_lem_60 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm
private theorem deriv_prop_of_mvpoly_poly_lem_30 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) (i : σ) : Bounded2 (2 * g) (pderiv i p) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : Bounded2 g p) : Bounded2 g (rename f p) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem det_card_prop_of_mvpoly_poly_lem_8 {g : ℕ} [Fintype τ] [DecidableEq τ] (CombinatoricsGraphNs978 : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded2 g (CombinatoricsGraphNs978 i j)) :
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) CombinatoricsGraphNs978.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 CombinatoricsGraphNs978 h


end MatrixLinearNs720

open MatrixLinearNs720

variable {g M : ℕ}
theorem matrix_linear_prop_of_mvpoly_poly_lem_340 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M}
    {s B A S : ℕ} (hP : PolynomialRingsNs894 P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (h_step_hyp_146 : G^[3] A ≤ S)
    (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M)
    (f : Fin B → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hf : ∀ j, f j ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.mvpolyPolyIdealDef e)
    (h_exists_hyp_278 : ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (h_step_hyp_44912 : ∀ f, Bounded2 B (W f)) (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    (h_step_hyp_52604 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n))
    (h_step_hyp_27886 : ∀ k, Bounded2 B (ch k))
    (h_step_hyp_24238 : ∀ f, (W f).IsWeightedHomogeneous P.mvpolyPolyIdealDef (abelianHeightsDef_282 g))
    (h_eq_hyp_6942 : ∀ E, (D E).IsWeightedHomogeneous P.mvpolyPolyIdealDef (g + 2))
    (h_step_hyp_61516 : ∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g))
 :
    ∃ (m : ℕ) (artin_galois_eq_lem_7100 : Fin m → Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M))
      (eqn : ∀ α, schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 → MvPolynomial P.WittSubspaceNs16 ℤ) (Δ : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.mvpolyPolyIdealDef_2) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.mvpolyPolyIdealDef e) ∧
      (∀ α, (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.mvpolyPolyIdealDef_2, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (artin_galois_eq_lem_7100 α).2.1 ∉ P.mvpolyPolyIdealDef_2 ∧ D (artin_galois_eq_lem_7100 α).2.2 ∉ P.mvpolyPolyIdealDef_2 ∧
        C (A ! : ℤ) * (ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.WittSubspaceNs16 ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ Bounded2 S Δ' ∧
        (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => pderiv (j : P.WittSubspaceNs16) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have h_le_hyp_9670 : 3 ≤ B := by have := hP.level; have := h_step_hyp_58940.1; have := h_step_hyp_58940.2.1; omega
  have hIs : Fintype.card P.WittSubspaceNs16 ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.WittSubspaceNs16 ≤ B := hIs.trans hsB
  have h_eq_hyp_5226 : Fintype.card (CoreArithmeticNs3768 g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have core_arithmetic_le_of_exp_norm_lem : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.core_arithmetic_le_lem_2330 h le_rfl
  have h_norm_hyp_136 : B ≤ A := (core_arithmetic_le_of_exp_norm_lem (Nat.zero_le 7)).trans hBA
  have h_le_hyp_12154 : A ≤ S := (hG.core_arithmetic_le_lem_262 3 A).trans h_step_hyp_146
  have h_step_hyp_17336 : G^[7] B ≤ S := hBA.trans h_le_hyp_12154
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.mvpolyPolyIdealDef_2, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := ideal_le_of_mvpoly_poly_lem_4 P.mvpolyPolyIdealDef_2 f (B !) h_exists_hyp_278
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial h_norm_hyp_136
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have h_step_hyp_49012 : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have h_step_hyp_24674 : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have h_step_hyp_24386 : ∀ k, rep (rep k) = rep k := fun k => h_step_hyp_24674 _ _ (h_step_hyp_49012 k)
  let minor : ∀ fr : Frame g M, (schemesCurvesDef_116 P fr → Fin B) → MvPolynomial P.WittSubspaceNs16 ℤ := fun fr IsCoreArithmeticExistsPred526 =>
    (Matrix.of fun i j : schemesCurvesDef_116 P fr => pderiv (j : P.WittSubspaceNs16) (f (IsCoreArithmeticExistsPred526 i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M),
      (schemesCurvesDef_116 P t.2.1 → Fin B) × MvPolynomial P.WittSubspaceNs16 ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.mvpolyPolyIdealDef_2 ∧ D x.1.2.2 ∉ P.mvpolyPolyIdealDef_2 ∧ Bounded2 (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.mvpolyPolyIdealDef e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.WittSubspaceNs16 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → CoreArithmeticNs3768 g M) ×
    (P.WittSubspaceNs16 → Option (Fin B)) × ((P.WittSubspaceNs16 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (IsMvpolyPolySuppLePred8 B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ schemesCurvesDef_116 P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, IsMvpolyPolySuppLePred8 (G^[2] B) x.1.2.2)
  have h_step_hyp_16682 : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, IsCoreArithmeticExistsPred526, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, h_fin_place_finite_hyp_4, h'⟩, hx'⟩ he
    have matrix_linear_eq_zero_lem_1192 : (IsMvpolyPolySuppLePred8 B (ch k), fr, E, _, IsMvpolyPolySuppLePred8 (G^[2] B) h) = (IsMvpolyPolySuppLePred8 B (ch k'), fr', E', _, IsMvpolyPolySuppLePred8 (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at matrix_linear_eq_zero_lem_1192
    obtain ⟨h1, h2, h3, h4, h5⟩ := matrix_linear_eq_zero_lem_1192
    subst h2 h3
    have hk : ch k = ch k' := abs_le_lem_1410 B (h_step_hyp_27886 k) (h_step_hyp_27886 k') h1
    have h_le_hyp_916 : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := h_step_hyp_24674 _ _    hk
      _ = k' := hx'.1
    subst h_le_hyp_916
    have hh : h = h' := abs_le_lem_1410 _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : IsCoreArithmeticExistsPred526 = h_fin_place_finite_hyp_4 := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let core_arithmetic_le_lem_4728 : Fintype ((P.WittSubspaceNs16 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let core_arithmetic_le_lem_2850 : Fintype (Frame g M) := inferInstance
  let core_arithmetic_le_lem_3670 : Fintype (Fin g → CoreArithmeticNs3768 g M) := inferInstance
  let core_arithmetic_le_lem_3792 : Fintype (P.WittSubspaceNs16 → Option (Fin B)) := inferInstance
  let core_arithmetic_le_lem_5312 : Fintype ((P.WittSubspaceNs16 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc h_step_hyp_16682
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have h_le_hyp_8760 : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.core_arithmetic_le_lem_2840 B).trans (core_arithmetic_le_of_exp_norm_lem (by norm_num)))
  have h_step_hyp_18880 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (core_arithmetic_le_of_exp_norm_lem (i := 1) (by norm_num))
  have h_step_hyp_16908 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (core_arithmetic_le_of_exp_norm_lem (i := 2) (by norm_num))
  have h_exp_le_hyp_28 : Nat.card P.WittSubspaceNs16 = Fintype.card P.WittSubspaceNs16 := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.WittSubspaceNs16 → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_exp_le_hyp_28]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact h_step_hyp_16908 (matrix_linear_le_lem_1652 hG hIB)
  have norm_le_lem_26 : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (matrixDef_580 g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := CoreArithmeticNs3768 g M),
      Nat.card_eq_fintype_card (α := matrixDef_580 g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := matrix_linear_le_lem_1518 hG (by nlinarith)
    refine h_step_hyp_16908 ((witt_subspace_le_lem_1302 hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → CoreArithmeticNs3768 g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := CoreArithmeticNs3768 g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact h_step_hyp_18880 (witt_subspace_le_lem_1302 hG (by omega) (by omega) le_rfl)
  have h_eq_hyp_1426 : Nat.card (P.WittSubspaceNs16 → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, h_exp_le_hyp_28, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact h_step_hyp_18880 (witt_subspace_le_lem_1302 hG (by omega) (by omega) le_rfl)
  have h_eq_hyp_3754 : Nat.card ((P.WittSubspaceNs16 → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, h_exp_le_hyp_28]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact matrix_linear_le_lem_1652 hG (hIB.trans (core_arithmetic_le_of_exp_norm_lem (Nat.zero_le 2)))
  have h_dvd_hyp_100 : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc h_step_hyp_16682).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact matrix_linear_le_lem_1372 hG h_le_hyp_8760 hc1 norm_le_lem_26 hc3 h_eq_hyp_1426 h_eq_hyp_3754
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let artin_galois_eq_lem_7100 : Fin m → Fin r × Frame g M × (Fin g → CoreArithmeticNs3768 g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 → MvPolynomial P.WittSubspaceNs16 ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ := fun α => ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1 *
    minor (artin_galois_eq_lem_7100 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.WittSubspaceNs16 ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.WittSubspaceNs16 ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have h_step_hyp_45762 : ∀ α, Bounded2 (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have artin_galois_exists_of_submodule_matrix_lem := det_card_prop_of_mvpoly_poly_lem_8 (Matrix.of fun i j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 =>
      pderiv (j : P.WittSubspaceNs16) (f ((eq.symm α).1.2.1 i))) fun i j => deriv_prop_of_mvpoly_poly_lem_30 (hf _).2.1 _
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (h_step_hyp_27886 (artin_galois_eq_lem_7100 α).1) (h_step_hyp_52604 (artin_galois_eq_lem_7100 α).2.2))
      (h_step_hyp_44912 (artin_galois_eq_lem_7100 α).2.1)) artin_galois_exists_of_submodule_matrix_lem) (eq.symm α).2.2.2.2.1
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ h1
    have h_step_hyp_47216 : B + B + B + Fintype.card (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1) *
        (2 * B + Fintype.card (schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.core_arithmetic_le_lem_36 B).le)
      refine witt_subspace_le_lem_1302 hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := matrix_linear_le_lem_1518 hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right h_step_hyp_47216 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := core_arithmetic_le_of_exp_norm_lem (by norm_num)
  refine ⟨m, artin_galois_eq_lem_7100, eqn, Δ, h_dvd_hyp_100.trans ((core_arithmetic_le_of_exp_norm_lem (by norm_num)).trans h_step_hyp_17336), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨artin_galois_eq_lem_8148, h_step_hyp_53952⟩ := (eq.symm α).2.2.2.2.2.1
    choose coreArithmeticDef_570 hef using fun j => (hf j).2.2
    obtain ⟨matrixLinearDef_510, hdm⟩ := weighted_homog_matrix_exists_of_mvpoly_poly_lem (w := P.mvpolyPolyIdealDef)
      (fun j : schemesCurvesDef_116 P (artin_galois_eq_lem_7100 α).2.1 => (j : P.WittSubspaceNs16)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => coreArithmeticDef_570 ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + abelianHeightsDef_282 g + matrixLinearDef_510 + artin_galois_eq_lem_8148), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((h_step_hyp_61516 _).mul (h_eq_hyp_6942 _)).mul (h_step_hyp_24238 _)).mul hdm |>.mul h_step_hyp_53952)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1 *
        minor (artin_galois_eq_lem_7100 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (artin_galois_eq_lem_7100 α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.WittSubspaceNs16 ℤ := Sum.elim f Δ'
    let IsCoreArithmeticExistsPred90 : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.WittSubspaceNs16) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have core_arithmetic_eq_lem_23628 : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have h_eq_hyp_5020 : B ≤ G^[6] B := core_arithmetic_le_of_exp_norm_lem (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.WittSubspaceNs16) ℤ) ∈ Ideal.span (Set.range IsCoreArithmeticExistsPred90) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.WittSubspaceNs16) (Option (Fin B ⊕ Fin m)) IsCoreArithmeticExistsPred90 ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have val_fld_2448 : B ≤ G^[5] B := core_arithmetic_le_of_exp_norm_lem (Nat.zero_le 5)
        rw [← core_arithmetic_eq_lem_23628]
        refine matrix_linear_le_lem_1518 hG (le_trans ?_ (matrix_linear_le_lem_1138 _))
        omega
      · intro o
        cases o with
        | none =>
          have combinatoricsGraphDef_132 : Bounded2 (B + B + B) u := polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (h_step_hyp_27886 k) (h_step_hyp_52604 E)) (h_step_hyp_44912 fr)
          have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (none : Option P.WittSubspaceNs16)) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 some combinatoricsGraphDef_132)
          have h2 : Bounded2 (1 + (B + B + B)) (1 : MvPolynomial (Option P.WittSubspaceNs16) ℤ) := by
            rw [← C_1]; exact mvpoly_poly_tot_deg_le_lem_60 1 (by simp [Nat.one_le_two_pow])
          have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 h2 (mvpoly_poly_tot_deg_eq_lem_20 h1)
          show Bounded2 _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := matrix_linear_le_lem_1518 hG (by have := matrix_linear_le_lem_1138 B; omega)
          exact witt_subspace_prop_of_mvpoly_poly_lem_190 (hB1.trans (core_arithmetic_le_of_exp_norm_lem (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 some (witt_subspace_prop_of_mvpoly_poly_lem_190 h_eq_hyp_5020 (hf j).2.1)
          | inr α => exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 some (witt_subspace_prop_of_mvpoly_poly_lem_190 (core_arithmetic_le_of_exp_norm_lem (by norm_num)) (h_step_hyp_45762 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.WittSubspaceNs16 → ℂ := fun i => x (some i)
        have h_eq_hyp_9790 : ∀ p : MvPolynomial P.WittSubspaceNs16 ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.mvpolyPolyIdealDef_2, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := h_exists_hyp_278 F hF
          have det_exists_lem_30 : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.WittSubspaceNs16 ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [IsCoreArithmeticExistsPred90, Option.elim, q, Sum.elim_inl, h_eq_hyp_9790] at this
            exact this
          have h1 := det_exists_lem_30 ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have coeff_ne_zero_of_val_lem : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (IsCoreArithmeticExistsPred90 none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [IsCoreArithmeticExistsPred90, Option.elim, map_sub, map_one, map_mul, aeval_X, h_eq_hyp_9790, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', IsCoreArithmeticExistsPred526, h, hW', hD', hne', hb, hhom, h_mem_hyp_2074, artin_galois_exists_of_submodule_matrix_lem⟩ := matrix_linear_prop_of_mvpoly_poly_lem_238 hG hT hP hsB
          h_step_hyp_58940 f hf h_exists_hyp_278 hc W hW h_step_hyp_44912 D hD h_step_hyp_52604 ch hch h_step_hyp_27886 h_step_hyp_24238 h_eq_hyp_6942 h_step_hyp_61516 x' hx' coeff_ne_zero_of_val_lem
        let y : Idx := ⟨⟨(rep k', fr', E'), IsCoreArithmeticExistsPred526, h⟩, h_step_hyp_24386 k', hW', hD', hb, hhom, h_mem_hyp_2074⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [IsCoreArithmeticExistsPred90, Option.elim, q, Sum.elim_inr, h_eq_hyp_9790] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have zmodDef_48 : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' IsCoreArithmeticExistsPred526 * h := by
          simp only [Δ', artin_galois_eq_lem_7100]
          rw [hy]
        rw [zmodDef_48, h_step_hyp_49012] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' IsCoreArithmeticExistsPred526 * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' IsCoreArithmeticExistsPred526) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' artin_galois_exists_of_submodule_matrix_lem hz
    have h_integral_hyp_2 := ideal_mem_of_mvpoly_poly_lem_16 q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.WittSubspaceNs16 ℤ)
          (C (n : ℤ) : MvPolynomial P.WittSubspaceNs16 ℤ)) (P.mvpolyPolyIdealDef_2 ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := matrix_linear_mem_of_ideal_lem_22 hJK h_integral_hyp_2
    obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [polynomial_rings_eq_lem_1442]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial h_le_hyp_12154) _⟩, rfl,
      witt_subspace_prop_of_mvpoly_poly_lem_190 ((core_arithmetic_le_of_exp_norm_lem (by norm_num)).trans h_step_hyp_17336) (h_step_hyp_45762 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (artin_galois_eq_lem_7100 α).1 * D (artin_galois_eq_lem_7100 α).2.2 * W (artin_galois_eq_lem_7100 α).2.1 *
        minor (artin_galois_eq_lem_7100 α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
