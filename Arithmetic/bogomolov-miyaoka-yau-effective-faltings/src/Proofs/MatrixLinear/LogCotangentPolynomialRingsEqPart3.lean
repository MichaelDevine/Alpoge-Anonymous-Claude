module
public import Proofs.PolynomialRings.LogCotangentWittSubspaceNs16
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {σ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R]
    {q : MvPolynomial σ k} {n : ℕ} (hq : q.IsHomogeneous n) (a : R) (z : σ → R) :
    aeval (fun l => a * z l) q = a ^ n * aeval z q := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private def supp_coeff_deg_le_lem {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) : MvPolynomial τ k :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), X c ^ (p.totalDegree - n) * rename w (homogeneousComponent n p)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1004 {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) :
    (supp_coeff_deg_le_lem c w p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h := (isHomogeneous_X_pow (R := k) c (p.totalDegree - n)).mul
    ((homogeneousComponent_isHomogeneous n p).rename_isHomogeneous (f := w))
  rwa [Nat.sub_add_cancel hn'] at h

private theorem tot_deg_eq_of_mvpoly_poly_lem_36 {σ τ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R] (c : τ)
    (w : σ → τ) (p : MvPolynomial σ k) (y : τ → R) (a : R) (z : σ → R) (hw : ∀ l, y (w l) = a * z l)
    (hc : y c = a) : aeval y (supp_coeff_deg_le_lem c w p) = a ^ p.totalDegree * aeval z p := by
  have hz : aeval z p = ∑ n ∈ Finset.range (p.totalDegree + 1), aeval z (homogeneousComponent n p) := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
  rw [hz, Finset.mul_sum, supp_coeff_deg_le_lem, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_pow, aeval_X, hc, aeval_rename, show y ∘ w = fun l => a * z l from funext hw,
    polynomial_rings_eq_of_mvpoly_poly_lem_662 (homogeneousComponent_isHomogeneous n p), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hn']

private theorem mvpoly_poly_eq_zero_lem_294 (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ S : Finset (MvPolynomial (Fin (r + 1)) k), ↑S ⊆ Set.range ρ ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), (∀ q ∈ S, aeval x q = 0) →
        ∀ i, aeval x (ρ i) = 0 := by
  classical
  obtain ⟨S, hS, h_mem_hyp_2074⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin (r + 1)) k) (Set.range ρ)))
  refine ⟨S, hS, fun R _ _ x hx i => ?_⟩
  have hle : Submodule.span (MvPolynomial (Fin (r + 1)) k) (↑S : Set (MvPolynomial (Fin (r + 1)) k)) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) :=
    Submodule.span_le.2 fun q hq => hx q hq
  exact hle (h_mem_hyp_2074 ▸ Submodule.subset_span ⟨i, rfl⟩)

namespace PolynomialRingsNs1118
variable {T : PolynomialRingsNs1094 ρ} {t : ℕ} {E : PolynomialRingsNs1118 T t}

private def mvpolyPolyDef_1402 (k : Type) [Field k] {r t : ℕ} (c : WittSubspaceNs16 r t) : MvPolynomial (Fin (cardDef_44 r t + 1)) k :=
  X ((index r t).symm c)

private theorem matrix_linear_eq_lem_12822 (D : E.PolynomialRingsNs66) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.combinatorics_graph_eq_of_finrank_lem b x u ((index r t).symm (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * absDef_584 u ε := by
  simp [PolynomialRingsNs66.combinatorics_graph_eq_of_finrank_lem]

private theorem matrix_linear_eq_lem_774 (D : E.PolynomialRingsNs66) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyDef_1402 k (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * absDef_584 u ε := by
  simp [mvpolyPolyDef_1402, PolynomialRingsNs66.combinatorics_graph_eq_of_finrank_lem]

private theorem matrix_linear_eq_lem_2924 (D : E.PolynomialRingsNs66) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) :
    aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyDef_1402 k (b'', l, none)) = x l * x b'' ^ D.N := by
  rw [matrix_linear_eq_lem_774, D.mvpoly_poly_eq_fld, map_pow, aeval_X, polynomial_rings_eq_lem_5470, mul_one]

private def mvpolyPolyDef_784 (k : Type) [Field k] {r t : ℕ} (b' : Fin (r + 1)) (j : Fin t) :
    MvPolynomial (Fin (cardDef_44 r t + 1)) k :=
  mvpolyPolyDef_1402 k (b', b', some (j, true)) * mvpolyPolyDef_1402 k (b', b', some (j, false)) - mvpolyPolyDef_1402 k (b', b', none) ^ 2

private def mvpolyPolyDef_58 (D : E.PolynomialRingsNs66) (b' b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    MvPolynomial (Fin (cardDef_44 r t + 1)) k :=
  mvpolyPolyDef_1402 k (b'', l, ε) * mvpolyPolyDef_1402 k (b', b', none) ^ ((D.H b' b'' ε).totalDegree + 1) -
    mvpolyPolyDef_1402 k (b', l, none) *
      supp_coeff_deg_le_lem ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none)) (D.H b' b'' ε) *
      mvpolyPolyDef_1402 k (b', b', ε)

private def mvpolyPolyMvpolyDef_448 (k : Type) [Field k] {r t : ℕ} (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial (Fin (cardDef_44 r t + 1)) k :=
  rename (fun l => (index r t).symm (b, l, none)) q

private theorem matrix_linear_eq_lem_10216 (hT : ∀ j, T.IsChart j) (D : E.PolynomialRingsNs66) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} {v : R} (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (core_arithmetic_eq_lem_15176 : v * x b' = 1) :
    ∃ s : Fin t → Rˣ, (∀ b'' ε, aeval x (D.H b b'' ε) = x b' ^ D.N * aeval (v • x) (D.H b' b'' ε) * absDef_584 s ε) ∧
      ∀ ε, aeval (v • x) (D.H b' b' ε) = 1 := by
  obtain ⟨Q, hQ⟩ := T.schemes_curves_exists_lem_120 (hT b) hb hx
  have hQ' := T.smul (hT b') hQ core_arithmetic_eq_lem_15176
  have h1 : E.proj (D.sec b R ⟨x, T.matrix_linear_iff_lem_538 hQ⟩) = Q := T.ext (D.prop_fld_1938 b R _) hQ
  have h2 : E.proj (D.sec b' R ⟨v • x, T.matrix_linear_iff_lem_538 hQ'⟩) = Q := T.ext (D.prop_fld_1938 b' R _) hQ'
  obtain ⟨w, hw⟩ := (E.exact (D.sec b R ⟨x, T.matrix_linear_iff_lem_538 hQ⟩ - D.sec b' R ⟨v • x, T.matrix_linear_iff_lem_538 hQ'⟩)).1
    (by rw [map_sub, h1, h2, sub_self])
  exact ⟨w.toMul, fun b'' ε => D.prop_fld_158 b b' R Q x (v • x) hQ hQ' w.toMul hw.symm b'' ε,
    fun ε => D.prop_fld_78 b' R Q _ hQ' ε⟩

private theorem matrix_linear_eq_zero_lem_1336 (hT : ∀ j, T.IsChart j) (D : E.PolynomialRingsNs66) {R : Type} [CommRing R] [Algebra k R]
    {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (j : Fin t) (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (core_arithmetic_eq_lem_15176 : v * x b' = 1) : aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyDef_784 k b' j) = 0 := by
  obtain ⟨s, hs, ideal_mem_lem_130⟩ := matrix_linear_eq_lem_10216 hT D hb hx core_arithmetic_eq_lem_15176
  have hu : absDef_584 u (some (j, true)) * absDef_584 u (some (j, false)) = 1 := by simp [absDef_584]
  have hs1 : absDef_584 s (some (j, true)) * absDef_584 s (some (j, false)) = 1 := by simp [absDef_584]
  simp only [mvpolyPolyDef_784, map_sub, map_mul, map_pow, matrix_linear_eq_lem_2924]
  simp only [matrix_linear_eq_lem_774, hs, ideal_mem_lem_130]
  linear_combination ((x b' * x b' ^ D.N) ^ 2 * absDef_584 s (some (j, true)) * absDef_584 s (some (j, false))) * hu +
    (x b' * x b' ^ D.N) ^ 2 * hs1

private theorem matrix_linear_eq_zero_lem_1538 (hT : ∀ j, T.IsChart j) (D : E.PolynomialRingsNs66) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (b'' l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) (hb : x b = 1) (hx : ∀ i, aeval x (ρ i) = 0) (core_arithmetic_eq_lem_15176 : v * x b' = 1) :
    aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyDef_58 D b' b'' l ε) = 0 := by
  obtain ⟨s, hs, ideal_mem_lem_130⟩ := matrix_linear_eq_lem_10216 hT D hb hx core_arithmetic_eq_lem_15176
  have hh := tot_deg_eq_of_mvpoly_poly_lem_36 ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none))
    (D.H b' b'' ε) (D.combinatorics_graph_eq_of_finrank_lem b x u) (x b' * x b' ^ D.N) (v • x)
    (fun l' => by
      rw [matrix_linear_eq_lem_12822, D.mvpoly_poly_eq_fld, map_pow, aeval_X, polynomial_rings_eq_lem_5470, mul_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(x l' * x b' ^ D.N)) * core_arithmetic_eq_lem_15176)
    (by rw [matrix_linear_eq_lem_12822, D.mvpoly_poly_eq_fld, map_pow, aeval_X, polynomial_rings_eq_lem_5470, mul_one])
  simp only [mvpolyPolyDef_58, map_sub, map_mul, map_pow, matrix_linear_eq_lem_2924, hh]
  simp only [matrix_linear_eq_lem_774, hs, ideal_mem_lem_130]
  ring

private theorem matrix_linear_eq_of_mvpoly_poly_lem_386 (D : E.PolynomialRingsNs66) (b : Fin (r + 1)) {R S : Type} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
    (p : MvPolynomial (Fin (cardDef_44 r t + 1)) k) :
    aeval (D.combinatorics_graph_eq_of_finrank_lem b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) p =
      f (aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) p) := by
  have hc : (D.combinatorics_graph_eq_of_finrank_lem b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) =
      fun c => f (D.combinatorics_graph_eq_of_finrank_lem b x u c) := by
    funext c
    have hH : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => f (x l)) q = f (aeval x q) := fun q =>
      (AlgHom.congr_fun (comp_aeval x f) q).symm
    have hU : ∀ ε, absDef_584 (fun j => Units.map (f : R →* S) (u j)) ε = f (absDef_584 u ε) := by
      rintro (_ | ⟨j, _ | _⟩) <;> simp [absDef_584]
    simp only [PolynomialRingsNs66.combinatorics_graph_eq_of_finrank_lem, hH, hU, map_mul]
  rw [hc]
  exact (AlgHom.congr_fun (comp_aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) f) p).symm

private theorem MvpolyPolyStruct136 (D : E.PolynomialRingsNs66) (b b' : Fin (r + 1))
    (p : MvPolynomial (Fin (cardDef_44 r t + 1)) k)
    (hp : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (v : R), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) p = 0) :
    ∃ M : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → x b' ^ M * aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) p = 0 := by
  classical
  let G : Set (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun j : Fin t => X (Sum.inr (j, true)) * X (Sum.inr (j, false)) - 1)
  let J : Ideal (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Ideal.span (insert (X (Sum.inl b) - 1) G)
  let A := MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k ⧸ J
  have hG : ∀ q ∈ G, Ideal.Quotient.mk J q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ hq))
  have artin_galois_eq_lem_782 : ∀ q, aeval (fun s => Ideal.Quotient.mk J (X s)) q = Ideal.Quotient.mk J q := fun q => by
    have h := AlgHom.congr_fun (comp_aeval (R := k) (X : _ → MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k)
      (Ideal.Quotient.mkₐ k J)) q
    rw [AlgHom.comp_apply, aeval_X_left_apply] at h
    simpa [Ideal.Quotient.mkₐ_eq_mk] using h.symm
  let xA : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X (Sum.inl l))
  have hinv : ∀ j : Fin t,
      Ideal.Quotient.mk J (X (Sum.inr (j, true))) * Ideal.Quotient.mk J (X (Sum.inr (j, false))) = 1 := fun j => by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact hG _ (Or.inr ⟨j, rfl⟩)
  let core_arithmetic_mem_lem_1174 : Fin t → Aˣ := fun j => ⟨_, _, hinv j, by rw [mul_comm]; exact hinv j⟩
  have hxb : xA b = 1 := by
    show Ideal.Quotient.mk J (X (Sum.inl b)) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h_lt_hyp_2280 : ∀ i, aeval xA (ρ i) = 0 := fun i => by
    have h : aeval xA (ρ i) = Ideal.Quotient.mk J (rename Sum.inl (ρ i)) := by
      rw [← artin_galois_eq_lem_782, aeval_rename]; rfl
    rw [h]
    exact hG _ (Or.inl ⟨i, rfl⟩)
  let L := Localization.Away (xA b')
  let g : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hgx : ∀ q, aeval (fun l => g (xA l)) q = g (aeval xA q) := fun q =>
    (AlgHom.congr_fun (comp_aeval xA g) q).symm
  have hL := hp L (fun l => g (xA l)) (fun j => Units.map (g : A →* L) (core_arithmetic_mem_lem_1174 j)) (IsLocalization.Away.invSelf (xA b'))
    (by show g (xA b) = 1; rw [hxb, map_one]) (fun i => by rw [hgx, h_lt_hyp_2280, map_zero])
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := L) (xA b'))
  rw [matrix_linear_eq_of_mvpoly_poly_lem_386] at hL
  have hL' : algebraMap A L (aeval (D.combinatorics_graph_eq_of_finrank_lem b xA core_arithmetic_mem_lem_1174) p) = 0 := hL
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (xA b')) L _).1 hL'
  have hn' : xA b' ^ n * aeval (D.combinatorics_graph_eq_of_finrank_lem b xA core_arithmetic_mem_lem_1174) p = 0 := hn
  refine ⟨n, fun R _ _ x u hb hx => ?_⟩
  let e : Fin (r + 1) ⊕ (Fin t × Bool) → R :=
    Sum.elim x fun matrix_linear_eq_lem_8048 => if matrix_linear_eq_lem_8048.2 then (u matrix_linear_eq_lem_8048.1 : R) else ((u matrix_linear_eq_lem_8048.1)⁻¹ : Rˣ)
  have det_exists_lem_30 : J ≤ RingHom.ker (aeval e : MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro q (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [e, hb]
    · simp [e, aeval_rename, hx]
    · simp [e]
  let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval e) fun q hq => det_exists_lem_30 hq
  have hφ : ∀ q, φ (Ideal.Quotient.mk J q) = aeval e q := fun q => rfl
  have h_step_hyp_52698 : ∀ l, φ (xA l) = x l := fun l => by
    show φ (Ideal.Quotient.mk J (X (Sum.inl l))) = x l
    rw [hφ, aeval_X]
    rfl
  have hx' : (fun l => φ (xA l)) = x := funext h_step_hyp_52698
  have hu' : (fun j => Units.map (φ : A →* R) (core_arithmetic_mem_lem_1174 j)) = u := funext fun j => Units.ext (by
    show φ (Ideal.Quotient.mk J (X (Sum.inr (j, true)))) = u j
    rw [hφ, aeval_X]
    rfl)
  have h := congrArg φ hn'
  rw [map_mul, map_pow, map_zero, ← matrix_linear_eq_of_mvpoly_poly_lem_386 D b φ xA core_arithmetic_mem_lem_1174 p, h_step_hyp_52698 b', hx', hu'] at h
  exact h

private theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_50 (D : E.PolynomialRingsNs66) (b' : Fin (r + 1))
    (G : MvPolynomial (Fin (cardDef_44 r t + 1)) k)
    (hG : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
      (v : R), x b = 1 → (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) G = 0) :
    ∃ m : ℕ, ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyDef_1402 k (b', b', none) ^ m * G) = 0 := by
  choose M hM using fun b => MvpolyPolyStruct136 D b b' G (hG b)
  refine ⟨∑ b, M b, fun b R _ _ x u hb hx => ?_⟩
  have hle : M b ≤ (D.N + 1) * ∑ b, M b :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [map_mul, map_pow, matrix_linear_eq_lem_2924, ← pow_succ', ← pow_mul, hd, pow_add, mul_comm (x b' ^ M b),
    mul_assoc, hM b R x u hb hx, mul_zero]

def PolynomialRingsNs66.WittSubspaceVanishingNs2 (D : E.PolynomialRingsNs66) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∀ i, aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (ρ' i) = 0

def PolynomialRingsNs66.CutOutInWeight (D : E.PolynomialRingsNs66) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (cardDef_44 r t + 1) → R),
    y ((index r t).symm (b, b, none)) = 1 → (∀ i, aeval y (ρ' i) = 0) →
    ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.combinatorics_graph_eq_of_finrank_lem b x u

theorem PolynomialRingsNs66.MvpolyPolyMvpolyStruct20 (hρ : Homogeneous2 ρ) (hT : ∀ j, T.IsChart j) (D : E.PolynomialRingsNs66) :
    ∃ (n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (cardDef_44 r t + 1)) k), Homogeneous2 ρ' ∧ D.WittSubspaceVanishingNs2 ρ' ∧ D.CutOutInWeight ρ' := by
  classical
  obtain ⟨S, h_step_hyp_23688, hS⟩ := mvpoly_poly_eq_zero_lem_294 ρ
  choose mU h_step_hyp_2074 using fun (b' : Fin (r + 1)) (j : Fin t) => matrix_linear_eq_zero_of_mvpoly_poly_lem_50 D b' (mvpolyPolyDef_784 k b' j)
    fun b R _ _ x u v hb hx core_arithmetic_eq_lem_15176 => matrix_linear_eq_zero_lem_1336 hT D u j hb hx core_arithmetic_eq_lem_15176
  choose matrix_linear_ne_zero_lem_350 h_le_hyp_7224 using fun (b' : Fin (r + 1)) (c : WittSubspaceNs16 r t) =>
    matrix_linear_eq_zero_of_mvpoly_poly_lem_50 D b' (mvpolyPolyDef_58 D b' c.1 c.2.1 c.2.2)
      fun b R _ _ x u v hb hx core_arithmetic_eq_lem_15176 => matrix_linear_eq_zero_lem_1538 hT D u c.1 c.2.1 c.2.2 hb hx core_arithmetic_eq_lem_15176
  let φ : (Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × WittSubspaceNs16 r t) →
      MvPolynomial (Fin (cardDef_44 r t + 1)) k := fun f => match f with
    | .inl (b, q) => mvpolyPolyMvpolyDef_448 k b q.1
    | .inr (.inl (b', j)) => mvpolyPolyDef_1402 k (b', b', none) ^ mU b' j * mvpolyPolyDef_784 k b' j
    | .inr (.inr (b', c)) => mvpolyPolyDef_1402 k (b', b', none) ^ matrix_linear_ne_zero_lem_350 b' c * mvpolyPolyDef_58 D b' c.1 c.2.1 c.2.2
  have hX : ∀ c : WittSubspaceNs16 r t, (mvpolyPolyDef_1402 k c).IsHomogeneous 1 := fun c => isHomogeneous_X k _
  have hhom : ∀ f, ∃ e, (φ f).IsHomogeneous e := by
    rintro (⟨b, q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩)
    · obtain ⟨i, rfl⟩ := h_step_hyp_23688 hq
      obtain ⟨e, he⟩ := hρ i
      exact ⟨e, he.rename_isHomogeneous⟩
    · have h2 : (mvpolyPolyDef_1402 k (b', b', none) ^ 2).IsHomogeneous (1 + 1) := (hX _).pow 2
      exact ⟨_, ((hX _).pow _).mul (((hX _).mul (hX _)).sub h2)⟩
    · have h1 := (hX (c.1, c.2.1, c.2.2)).mul ((hX (b', b', none)).pow ((D.H b' c.1 c.2.2).totalDegree + 1))
      have h2 := ((hX (b', c.2.1, none)).mul (polynomial_rings_prop_of_mvpoly_poly_lem_1004 ((index r t).symm (b', b', none))
        (fun l' => (index r t).symm (b', l', none)) (D.H b' c.1 c.2.2))).mul (hX (b', b', c.2.2))
      rw [show 1 + 1 * ((D.H b' c.1 c.2.2).totalDegree + 1) = 1 + (D.H b' c.1 c.2.2).totalDegree + 1 by ring] at h1
      exact ⟨_, ((hX _).pow _).mul (h1.sub h2)⟩
  have h_mem_hyp_1406 : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → ∀ f, aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (φ f) = 0 := by
    intro R _ _ b x u hb hx f
    rcases f with ⟨b', q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩
    · obtain ⟨i, rfl⟩ := h_step_hyp_23688 hq
      obtain ⟨e, he⟩ := hρ i
      have h : (D.combinatorics_graph_eq_of_finrank_lem b x u ∘ fun l => (index r t).symm (b', l, none)) = fun l => x b' ^ D.N * x l :=
        funext fun l => by
          rw [Function.comp_apply, matrix_linear_eq_lem_12822, D.mvpoly_poly_eq_fld, map_pow, aeval_X, polynomial_rings_eq_lem_5470, mul_one, mul_comm]
      show aeval (D.combinatorics_graph_eq_of_finrank_lem b x u) (mvpolyPolyMvpolyDef_448 k b' (ρ i)) = 0
      rw [mvpolyPolyMvpolyDef_448, aeval_rename, h, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hx i, mul_zero]
    · exact h_step_hyp_2074 b' j b R x u hb hx
    · exact h_le_hyp_7224 b' c b R x u hb hx
  have h_eq_hyp_4572 : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (cardDef_44 r t + 1) → R),
      y ((index r t).symm (b, b, none)) = 1 → (∀ f, aeval y (φ f) = 0) →
      ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.combinatorics_graph_eq_of_finrank_lem b x u := by
    intro R _ _ b y hy h
    have hY : ∀ c, aeval y (mvpolyPolyDef_1402 k c) = y ((index r t).symm c) := fun c => aeval_X _ _
    let x : Fin (r + 1) → R := fun l => y ((index r t).symm (b, l, none))
    have hU : ∀ j, y ((index r t).symm (b, b, some (j, true))) * y ((index r t).symm (b, b, some (j, false))) = 1 :=
      fun j => by
        have h' := h (.inr (.inl (b, j)))
        simp only [φ, mvpolyPolyDef_784, map_mul, map_sub, map_pow, hY, hy, one_pow, one_mul] at h'
        exact sub_eq_zero.1 h'
    let u : Fin t → Rˣ := fun j => ⟨_, _, hU j, by rw [mul_comm]; exact hU j⟩
    have hx : ∀ i, aeval x (ρ i) = 0 := hS R x fun q hq => by
      have h' := h (.inl (b, ⟨q, hq⟩))
      simp only [φ, mvpolyPolyMvpolyDef_448, aeval_rename] at h'
      exact h'
    have hu : ∀ ε, y ((index r t).symm (b, b, ε)) = absDef_584 u ε := by
      rintro (_ | ⟨j, _ | _⟩)
      · rw [polynomial_rings_eq_lem_5470]; exact hy
      · rfl
      · rfl
    have key : ∀ b'' l ε, y ((index r t).symm (b'', l, ε)) =
        y ((index r t).symm (b, l, none)) * aeval x (D.H b b'' ε) * absDef_584 u ε := by
      intro b'' l ε
      have h' := h (.inr (.inr (b, (b'', l, ε))))
      have hh := tot_deg_eq_of_mvpoly_poly_lem_36 ((index r t).symm (b, b, none)) (fun l' => (index r t).symm (b, l', none))
        (D.H b b'' ε) y 1 x (fun l' => (one_mul _).symm) hy
      simp only [φ, mvpolyPolyDef_58, map_mul, map_sub, map_pow, hY, hh, hu, polynomial_rings_eq_lem_5470, one_pow, one_mul,
        mul_one] at h'
      linear_combination h'
    refine ⟨x, u, hy, hx, funext fun c => ?_⟩
    have hc := key (index r t c).1 (index r t c).2.1 (index r t c).2.2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at hc
    rw [hc]
    rfl
  let e := Fintype.equivFin ((Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × WittSubspaceNs16 r t))
  refine ⟨_, fun i => φ (e.symm i), fun i => hhom _, fun R _ _ b x u hb hx i => h_mem_hyp_1406 R b x u hb hx _,
    fun R _ _ b y hy h => h_eq_hyp_4572 R b y hy fun f => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (e f)

end PolynomialRingsNs1118
end Corollaries.LogCotangent
