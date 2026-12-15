import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs966

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma polynomial_rings_le_lem_1586 (hg : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma combinatorics_graph_le_lem_1586 (hg : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (polynomial_rings_le_lem_1586 hg _)) hij)

private lemma core_arithmetic_le_lem_3804 (hg : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma polynomial_rings_le_lem_1650 (hg : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private lemma mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 h

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1126 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : Bounded2 g P) (h' : Bounded2 g P') :
    Bounded2 (g + 1) (P + P') :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 i

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_318 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma combinatorics_graph_prop_of_mvpoly_poly_lem_82 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma artin_galois_prop_lem_3028 {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : AlgOfSize g y u) : AlgOfSize g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private lemma mvpoly_poly_ne_lem_8 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : AlgOfSize 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1126 (mvpoly_poly_inj_le_lem_8 none) (mvpoly_poly_tot_deg_eq_lem_20 (mvpoly_poly_inj_le_lem_8 (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma polynomial_rings_prop_lem_384 {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ArtinGaloisNs1996 z e') : X.ArtinGaloisNs1996 z e :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private lemma polynomial_rings_eq_zero_lem_312 {K E : Type} [Field K] [Field E] (z : ArtinGaloisDefsNs6 K E) : z.val 0 = 0 := by
  unfold ArtinGaloisDefsNs6.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma polynomial_rings_le_lem_1326 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.PolynomialRingsNs10 s) : Q.PolynomialRingsNs10 s' :=
  ⟨hQ.1.trans h, fun i => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h (hQ.2 i).1,
    fun S => ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hQ.2 i).2 S).1, witt_subspace_prop_of_mvpoly_poly_lem_190 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_142 {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma polynomial_rings_eq_lem_60 {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def CoreArithmeticNs2252.artinGaloisDef_576 (X : CoreArithmeticNs2252 n) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma witt_subspace_eq_lem_3208 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.IsWittSubspacePropPred52 x) : Q.IsWittSubspacePropPred52 (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142, h0 i, map_zero], l, by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_142]; exact (map_ne_zero ρ).2 hl⟩

private lemma deriv_ne_zero_of_mvpoly_poly_lem_16 {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [polynomial_rings_eq_lem_60, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma mvpoly_poly_mem_lem_304 (hV : SchemesCurvesNs258 G) {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.ArtinGaloisNs1996 z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, AlgOfSize g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (Bounded2 g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_70 (hV : SchemesCurvesNs258 G) {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.ArtinGaloisNs1996 z (G (2 * g))) {u : X.K} (hu : AlgOfSize (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : Bounded2 g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), AlgOfSize (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact artin_galois_prop_lem_3028 h2 (mvpoly_poly_ne_lem_8 X.τ l)
  rw [polynomial_rings_eq_lem_60]
  refine ⟨by rw [← (mvpoly_poly_mem_lem_304 hV hn hz hw P).1, h0, polynomial_rings_eq_zero_lem_312], fun h => h1 ?_⟩
  exact (mvpoly_poly_mem_lem_304 hV hn hz hw _).2 (deriv_prop_of_mvpoly_poly_lem_30 hP none) h

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_402 (hS : IsMvpolyPolyDerivExistsPred8 G) {Q : System} {X : CoreArithmeticNs2252 n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.PolynomialRingsNs10 g) (hL : Q.CoreArithmeticNs134) (hn : n ≤ g)
    (matrix_linear_exists_lem_288 : Q.IsWittSubspacePropPred52 (θ ∘ x))
    (h_step_hyp_52034 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, AlgOfSize s₁ (θ ∘ X.τ) y → ∃ a, AlgOfSize s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.CoreArithmeticNs3540 (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, AlgOfSize s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn matrix_linear_exists_lem_288 h_step_hyp_52034 S b hb
  choose c hc hθ using fun l => hlift (b l) (artin_galois_prop_lem_3028 hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma polynomial_rings_prop_lem_1844 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.CoreArithmeticNs3540 (ρ ∘ x) S b) : Q.CoreArithmeticNs3540 x S c := by
  intro i
  apply ρ.injective
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma zmod_eq_lem_400 {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma polynomial_rings_ne_zero_lem_2 {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : AlgOfSize g t u) : ∃ y : M, y ^ k = ρ u ∧ AlgOfSize (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, combinatorics_graph_prop_of_mvpoly_poly_lem_82 hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have core_arithmetic_eq_lem_15176 : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [core_arithmetic_eq_lem_15176, ← polynomial_rings_eq_of_mvpoly_poly_lem_142] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 (none : Option (Fin n))) k
    · exact witt_subspace_prop_of_mvpoly_poly_lem_190 hk (mvpoly_poly_inj_le_lem_8 _)
  · rw [hf, hy, polynomial_rings_eq_lem_60, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, hz, map_zero]

private lemma ncard_le_lem_36 {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem polynomial_rings_eq_lem_4964 : IsWittSubspaceEqPred828 := by
  intro G G' hG h_step_hyp_45532 hC hV hS s
  have hg := hG.1
  have core_arithmetic_le_of_exp_norm_lem : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => combinatorics_graph_le_lem_1586 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => core_arithmetic_le_of_exp_norm_lem (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := polynomial_rings_le_lem_1586 hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (core_arithmetic_le_of_exp_norm_lem hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have h_step_hyp_27294 : G^[1] s ≤ G^[4] s := core_arithmetic_le_of_exp_norm_lem (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen h_step_hyp_41698 h_log_norm_hyp_2 matrix_linear_exists_lem_288
  have h_step_hyp_46490 : ∀ {e : ℕ}, e ≤ G^[5] s → X.ArtinGaloisNs1996 z e := fun h => polynomial_rings_prop_lem_384 (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, AlgOfSize s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have h_le_hyp_1760 : 2 * G s ≤ G^[2] s := by
    have := (polynomial_rings_le_lem_1650 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have h_step_hyp_40434 : G (G s) ≤ G^[4] s := core_arithmetic_le_of_exp_norm_lem (i := 2) (by norm_num)
  have hVs := mvpoly_poly_mem_lem_304 hV hn (h_step_hyp_46490 (core_arithmetic_le_of_exp_norm_lem (i := 1) (by norm_num))) hxs
  have h_step_hyp_27748 : Q.IsWittSubspacePropPred52 x := by
    obtain ⟨h0, l, hl⟩ := matrix_linear_exists_lem_288
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, polynomial_rings_eq_zero_lem_312]
  have h_step_hyp_52034 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => h_step_hyp_45532.2.2.2.2.2.2.1 X.artinGaloisDef_576 s (x p) (hxs p)
  have h_exists_hyp_98 : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := h_step_hyp_52034 p
    exact ⟨P, hb, polynomial_rings_eq_zero_of_mvpoly_poly_lem_70 hV (by omega) (by omega)
      (h_step_hyp_46490 ((core_arithmetic_le_lem_3804 hg h_le_hyp_1760).trans (core_arithmetic_le_of_exp_norm_lem (by norm_num)))) (artin_galois_prop_lem_3028 (by omega) (hxs p)) hb h0 h1⟩
  have h_le_hyp_2732 : Q.PolynomialRingsNs10 (G s) := polynomial_rings_le_lem_1326 (by omega) hQ
  have h_ne_zero_hyp_784 : n ≤ G s := by omega
  have sumDef_264 : ∀ S c, Q.CoreArithmeticNs3540 x S c → ∀ l, AlgOfSize (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x h_le_hyp_2732 hL h_ne_zero_hyp_784 h_step_hyp_27748 h_step_hyp_52034 S c h
  refine ⟨h_step_hyp_27748, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_402 hS ρ x h_le_hyp_2732 hL h_ne_zero_hyp_784 (witt_subspace_eq_lem_3208 ρ h_step_hyp_27748)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_step_hyp_52034 p; ⟨P, hP, deriv_ne_zero_of_mvpoly_poly_lem_16 ρ h0 h1⟩) h_step_hyp_40434
      (fun y hy => h_step_hyp_41698 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, zmod_eq_lem_400 ρ w hc⟩
    exact polynomial_rings_prop_lem_1844 ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_402 hS (ρ ∘ z.val) x h_le_hyp_2732 hL h_ne_zero_hyp_784 (witt_subspace_eq_lem_3208 ρ matrix_linear_exists_lem_288)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_exists_hyp_98 p; ⟨P, hP, deriv_ne_zero_of_mvpoly_poly_lem_16 ρ h0 h1⟩) h_step_hyp_40434
      (fun y hy => h_log_norm_hyp_2 L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, zmod_eq_lem_400 (ρ ∘ z.val) w hc⟩
    refine polynomial_rings_prop_lem_1844 ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.artinGaloisDef_576.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.artinGaloisDef_576 (G^[2] s) hn2
    refine (ncard_le_lem_36 hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact sumDef_264 w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := core_arithmetic_le_lem_3804 hg le_rfl
    have deriv_coeff_nat_deg_le_lem_6 : {f | AlgOfSize (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (polynomial_rings_le_lem_1650 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | AlgOfSize (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (polynomial_rings_le_lem_1650 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) deriv_coeff_nat_deg_le_lem_6).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_402 hS z.val x h_le_hyp_2732 hL h_ne_zero_hyp_784 matrix_linear_exists_lem_288 h_exists_hyp_98 h_step_hyp_40434
        (fun y hy => h_log_norm_hyp_2 E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (zmod_eq_lem_400 z.val (S, w) hc).symm⟩
      have hw : ∀ l, AlgOfSize (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact artin_galois_prop_lem_3028 (hs 4) (hxs p)
        · exact hcs l
      have hV4 := mvpoly_poly_mem_lem_304 hV (hn.trans (hs 4)) (h_step_hyp_46490 (core_arithmetic_le_lem_3804 hg le_rfl)) hw (Q.IsSubmoduleMatrixMatrixIffPred S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (witt_subspace_prop_of_mvpoly_poly_lem_190 (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, AlgOfSize (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact artin_galois_prop_lem_3028 (hs 2) (hxs p)
        · exact sumDef_264 S' _ hb l
      have hV2 := mvpoly_poly_mem_lem_304 hV (hn.trans (hs 2)) (h_step_hyp_46490 ((core_arithmetic_le_lem_3804 hg (i := 2) le_rfl).trans (core_arithmetic_le_of_exp_norm_lem (by norm_num)))) hw
        (Q.IsSubmoduleMatrixMatrixIffPred S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, polynomial_rings_eq_zero_lem_312]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, AlgOfSize (G^[2] s) X.τ (w.2 p) := fun p => sumDef_264 w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => artin_galois_prop_lem_3028 (core_arithmetic_le_of_exp_norm_lem (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have core_arithmetic_exists_lem_758 : 0 < k := by omega
    have matrix_linear_exists_of_surj_lem : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, core_arithmetic_eq_lem_9086⟩ := polynomial_rings_ne_zero_lem_2 ρ core_arithmetic_exists_lem_758 (hw p)
    have artin_galois_eq_lem_782 : G^[2] s * k ≤ G^[3] s := (polynomial_rings_le_lem_1650 hg (i := 2) le_rfl matrix_linear_exists_of_surj_lem).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (polynomial_rings_le_lem_1650 hg (i := 3) (core_arithmetic_le_of_exp_norm_lem (by norm_num)) artin_galois_eq_lem_782).1
    obtain ⟨a, ha, h_supp_subset_hyp_14⟩ := h_step_hyp_41698 (AlgebraicClosure X.K) ρ y (artin_galois_prop_lem_3028 hbound core_arithmetic_eq_lem_9086)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) h_supp_subset_hyp_14).trans hy

end Arithmetic2.MilnorWood.Cone
