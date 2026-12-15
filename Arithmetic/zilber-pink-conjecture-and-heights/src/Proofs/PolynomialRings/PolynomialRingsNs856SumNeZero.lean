import Proofs.ArtinGalois.NArtinGaloisEq
import Proofs.PolynomialRings.NIdealPrimeExists
import Proofs.PolynomialRings.CurveReductionPolynomialRings766

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.PolynomialRingsNs856
open Polynomial MatrixLinearNs2372.CurveReduction PureShimura.N
variable {K L R : Type} [Field K] [Field L] [CommRing R] {j : R →+* L} {π : R} {O : ValuationSubring L}

theorem sum_ne_zero_of_abs_lem {a b : L} (h : O.valuation (a - b) < 1) (hb : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem (O.mem_of_valuation_le_one _ h.le) hb
theorem val_le_lem_4 {a : L} (h : a ∈ O) : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem polynomial_rings_eq_lem_2546 {a : L} (h : a ∈ O) (h' : a⁻¹ ∈ O) (a0 : a ≠ 0) : O.valuation a = 1 :=
  (val_le_lem_4 h).eq_or_lt.resolve_right fun l => (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 l)).elim a0 (· h')
theorem val_lt_lem_110 {g : L ≃+* L} (a : ∀ b ∈ O, O.valuation (g b - b) < 1) (c : L) (hb : g c ∈ O) : c ∈ O := by_contra fun n => by
  have l : O.valuation c⁻¹ < 1 := O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))
  have := O.valuation.map_add_lt (a _ (O.mem_of_valuation_le_one _ l.le)) l
  rw [sub_add_cancel, map_inv₀ g, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or, inv_inv, inv_eq_zero, g.map_eq_zero_iff] at this
  exact this.elim (fun e => n (e ▸ zero_mem O)) (· hb)

def PolynomialRingsNs1006 (O : ValuationSubring L) : Subgroup (L ≃+* L) where
  carrier := {g | ∀ b ∈ O, O.valuation (g b - b) < 1}
  one_mem' b _ := show O.valuation (b - b) < 1 by rw [sub_self, map_zero]; exact zero_lt_one
  mul_mem' {g h} a c b hb := by
    have := O.valuation.map_add_lt (a (h b) (sum_ne_zero_of_abs_lem (c b hb) hb)) (c b hb)
    rwa [sub_add_sub_cancel] at this
  inv_mem' {g} a b hb := by
    obtain ⟨c, rfl⟩ := g.surjective b
    rw [O.valuation.map_sub_swap, show g⁻¹ (g c) = c from g.symm_apply_apply c]
    exact a c (val_lt_lem_110 a c hb)

theorem card_abs_le_lem_32 {g : L ≃+* L} {u : L} (h : g u = u) (i : ℕ) : (g ^ i) u = u := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ]; exact (congrArg (g ^ i) h).trans ih
theorem convex_measure_exists_lem_240 {g : L ≃+* L} {b : L} (s : Finset L) (h : ∀ i, (g ^ i) b ∈ s) {d : ℕ} (hd : s.card ≤ d) :
    (g ^ d.factorial) b = b := by
  have key : ∀ a c, a < c → c ∈ Finset.range (d + 1) → (g ^ a) b = (g ^ c) b → (g ^ d.factorial) b = b := fun a c l hc e => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    obtain ⟨q, hq⟩ := Nat.dvd_factorial r.succ_pos (show r + 1 ≤ d by have := Finset.mem_range.1 hc; omega)
    rw [add_assoc, pow_add] at e
    rw [hq, pow_mul]
    exact card_abs_le_lem_32 ((g ^ a).injective e).symm q
  obtain ⟨a, ha, c, hc, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (d + 1)) (t := s)
    (by rw [Finset.card_range]; omega) (f := fun i => (g ^ i) b) fun i _ => h i
  exact ne.lt_or_gt.elim (key a c · hc e) (key c a · ha e.symm)

theorem core_arithmetic_eq_lem_5498 (hn : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {g : L ≃+* L} (hg : g ∈ PolynomialRingsNs1006 O) {b u : L} (hu : g u = u) {r : ℕ}
    (abelianHeightsDef_526 : r ≠ 0) (hr : (g ^ r) b = b) (e : O.valuation (g b - b) = O.valuation u) : g b = b := by
  by_contra ne
  have u0 : O.valuation u ≠ 0 := e ▸ O.valuation.ne_zero_iff.2 (sub_ne_zero.2 ne)
  have c1 : O.valuation ((g b - b) / u) = 1 := by rw [map_div₀, e, div_self u0]
  have := O.valuation.map_sum_lt (s := Finset.range r) one_ne_zero fun i _ =>
    pow_mem hg i _ (O.mem_of_valuation_le_one _ c1.le)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show (g ^ i) ((g b - b) / u) = ((g ^ (i + 1)) b - (g ^ i) b) / u by
      rw [map_div₀, map_sub, card_abs_le_lem_32 hu, pow_succ]; rfl, ← Finset.sum_div, Finset.sum_range_sub fun i => (g ^ i) b, hr,
    show (g ^ 0) b = b by rw [pow_zero]; rfl, sub_self, zero_div, zero_sub, O.valuation.map_neg, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, hn r abelianHeightsDef_526, c1, mul_one] at this
  exact this.false

theorem polynomial_rings_exists_lem_688 {b : L} (h : b ∈ Subfield.closure (Set.range j)) : ∃ x y, j x / j y = b := by
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h
  exact ⟨x, y, e⟩
theorem polynomial_rings_eq_of_inj_lem_32 (hj : Function.Injective j) : ArtinGaloisClosureNs (Subfield.closure (Set.range j)) j := by
  refine ⟨hj, fun x => ⟨⟨_, Subfield.subset_closure ⟨x, rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := polynomial_rings_exists_lem_688 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_96 [Algebra K L] [IsDomain R] [Algebra.IsAlgebraic K L] [UniqueFactorizationMonoid R] (hF : ArtinGaloisClosureNs K j) (hπ : Prime π)
    (h : Over j π O) {g : L ≃+* L} (i : ArtinGaloisNs846 j O g) : g ∈ PolynomialRingsNs1006 O := fun _ hb =>
  ArtinGaloisNs846.lo (fun x => (h x).1) (g := (g : L →+* L)) i (let ⟨_, q⟩ := core_arithmetic_eq_lem_236 hF hπ h hb; ⟨_, q⟩)

variable [CharZero L] {σ : Type} {T : σ → L}

theorem polynomial_rings_mem_lem_582 {S : Subfield L} (h : ∀ i, T i ∈ S) {a : L} (ha : a ∈ CoreArithmeticNs98 T) : a ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (Set.range_subset_iff.2 h) ha
theorem artin_galois_prop_lem_2938 (hT : IsTranscendenceBasis ℚ T) {S : Subfield L} (h : ∀ i, T i ∈ S) : Algebra.IsAlgebraic S L :=
  have := hT.isAlgebraic_field
  ⟨fun a => IsIntegral.isAlgebraic ((artin_galois_iff_lem_806 (algebraMap S L)).2 fun O hO =>
    (artin_galois_iff_lem_806 (algebraMap (CoreArithmeticNs98 T) L)).1 (Algebra.IsIntegral.isIntegral (R := CoreArithmeticNs98 T) a) O fun x => hO ⟨_, polynomial_rings_mem_lem_582 h x.2⟩)⟩
def artinGaloisDef_258 (g : L ≃+* L) (h : ∀ i, g (T i) = T i) : L ≃ₐ[CoreArithmeticNs98 T] L :=
  .ofRingEquiv (f := g) fun x => polynomial_rings_mem_lem_582 (S := (g : L →+* L).eqLocusField (.id L)) h x.2

variable [IsAlgClosed L]

theorem mvpolyPolyDef_18 (f : K →+* L) (hK : ∀ x, f x ∈ O) {τ : L} (t0 : τ ≠ 0) (l : O.valuation τ < 1)
    (al : Algebra.IsAlgebraic (Subfield.closure (Set.range (eval₂RingHom f τ))) L) {ω : K} (polynomial_rings_lt_lem_158 : ω ≠ 0) :
    ∃ κ ∈ PolynomialRingsNs1006 O, κ τ = f ω * τ ∧ ∀ x, κ (f x) = f x := by
  have res : ∀ s, O.valuation s < 1 → ∀ P : K[X], O.valuation (P.eval₂ f s - f (P.coeff 0)) < 1 := fun s l P => by
    rw [← coeff_dvd_lem_14, map_mul]
    exact combinatorics_graph_lt_lem_574 (val_le_lem_4 (matrix_linear_mem_of_coeff_lem hK (O.mem_of_valuation_le_one _ l.le) _)) l
  have h : Over (eval₂RingHom f τ) X O := fun P => ⟨sum_ne_zero_of_abs_lem (res τ l P) (hK _), ⟨fun h => X_dvd_iff.2 <| by_contra fun n =>
    h.ne (val_mem_lem_50 (res τ l P) (polynomial_rings_eq_lem_2546 (hK _) (map_inv₀ f _ ▸ hK _) ((_root_.map_ne_zero f).2 n))), fun e => by
      have := res τ l P
      rwa [X_dvd_iff.1 e, map_zero, sub_zero] at this⟩⟩
  have inj : Function.Injective (eval₂RingHom f τ) := (injective_iff_map_eq_zero _).2 fun P e => by_contra fun p0 => by
    obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor p0 irreducible_X
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X] at e
    exact nd ((h Q).2.1 (by
      rw [coe_eval₂RingHom, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0), map_zero]; exact zero_lt_one))
  have hF := polynomial_rings_eq_of_inj_lem_32 inj
  obtain ⟨κ, hκ⟩ : ∃ κ : L ≃+* L, ∀ P, κ (eval₂RingHom f τ P) = P.eval₂ f (f ω * τ) := by
    letI := (eval₂RingHom f τ).toAlgebra
    haveI : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.2 inj
    haveI : IsAlgClosure K[X] L := ⟨inferInstance, ⟨artin_galois_exists_lem_842 hF⟩⟩
    letI := invertibleOfNonzero polynomial_rings_lt_lem_158
    refine ⟨IsAlgClosure.equivOfEquiv L L (algEquivCMulXAddC ω 0).toRingEquiv, fun P =>
      (IsAlgClosure.equivOfEquiv_algebraMap L L _ P).trans ?_⟩
    change eval₂ f τ (aeval (C ω * X + C 0) P) = _
    rw [← comp_eq_aeval, eval₂_comp]
    simp
  have l' : O.valuation (f ω * τ) < 1 := map_mul O.valuation _ _ ▸ combinatorics_graph_lt_lem_574 (val_le_lem_4 (hK _)) l
  obtain ⟨g, hg⟩ := artin_galois_eq_of_val_lem_24 (K := Subfield.closure (Set.range (eval₂RingHom f τ))) (fun x => (hF.mem x).imp fun _ => .symm)
    (fun x => (h x).1) (κ : L →+* L) (fun P => (hκ P).symm ▸ sum_ne_zero_of_abs_lem (res _ l' P) (hK _)) (by
      rintro _ ⟨b, rfl⟩ i
      obtain ⟨P, e⟩ := hF.matrix_linear_mem_lem_874 i
      rw [← e, RingHom.coe_coe, hκ, ← sub_sub_sub_cancel_right _ _ (f (P.coeff 0))]
      exact O.valuation.map_sub_lt (res _ l' P) (res τ l P))
  have e : ∀ P : K[X], (g.toRingEquiv.trans κ) (P.eval₂ f τ) = P.eval₂ f (f ω * τ) := fun P =>
    (congrArg κ (hF.polynomial_rings_eq_lem_90 g P)).trans (hκ P)
  exact ⟨g.toRingEquiv.trans κ, polynomial_rings_eq_of_mvpoly_poly_lem_96 hF prime_X h hg, by simpa only [eval₂_X] using e X,
    fun x => by simpa only [eval₂_C] using e (C x)⟩

omit [IsAlgClosed L] [CharZero L] in
theorem polynomial_rings_mem_of_mvpoly_poly_lem_10 [DecidableEq σ] {i₀ : σ} (h : Over (mvpolyPolyDef_146 T) (MvPolynomial.X i₀) O) {b : L}
    (hb : b ∈ Subfield.closure (Set.range (mvpolyPolyDef_146 (Function.update T i₀ 0)))) : b ∈ O := by
  have z : ∀ (T : σ → L) (y : MvPolynomial σ ℤ), mvpolyPolyDef_146 T (MvPolynomial.aeval (Function.update MvPolynomial.X i₀ 0) y) =
      mvpolyPolyDef_146 (Function.update T i₀ 0) y := fun T y => by
    rw [artin_galois_iff_of_mvpoly_poly_lem_54, artin_galois_iff_of_mvpoly_poly_lem_54, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    by_cases e : i = i₀ <;> simp [e]
  obtain ⟨x, y, rfl⟩ := polynomial_rings_exists_lem_688 hb
  by_cases sumDef_200 : mvpolyPolyDef_146 (Function.update T i₀ 0) y = 0
  · rw [sumDef_200, div_zero]; exact zero_mem _
  refine val_ne_zero_lem_78 (w := mvpolyPolyDef_146 (Function.update T i₀ 0) y) (z T y ▸ h.tensor_liouville_prop_lem_2 fun ⟨w, e⟩ => sumDef_200 ?_) ?_
  · have := z (Function.update T i₀ 0) y
    rw [e, Function.update_idem] at this
    rw [← this]
    simp
  · rw [mul_div_cancel₀ _ sumDef_200, ← z]
    exact (h _).1

theorem polynomial_rings_prop_of_mvpoly_poly_lem_814 : IsValProdExistsPred2 := by
  intro σ L _ _ _ _ _ T hT i₀ E O s ι PolynomialRingsNs1206 h hι h_step_hyp_33394
  classical
  have := hT.isAlgebraic_field
  have hF := mvpoly_poly_val_eq_lem hT.1
  have d := val_prop_of_mvpoly_poly_lem hT.1 h
  have := galois_finrank_exists_lem_2 (K := CoreArithmeticNs98 T) (L := L)
  have t0 : T i₀ ≠ 0 := hT.1.ne_zero i₀
  have l : O.valuation (T i₀) < 1 := d.lt
  have fin : (⋃ b ∈ (s : Set L), Set.range fun g : L ≃ₐ[CoreArithmeticNs98 T] L => g b - b).Finite :=
    s.finite_toSet.biUnion fun b _ => ((artin_galois_eventually_lem_20 b).comp (· - b)).range_finite
  choose! e k he using fun c (c0 : c ≠ 0) => d.nat_deg_exists_lem (Algebra.IsIntegral.isIntegral c) c0
  obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ∀ c ∈ fin.toFinset, c ≠ 0 → e c ∣ m := ⟨(fin.toFinset.sup e).factorial,
    Nat.factorial_pos _, fun c hc c0 => Nat.dvd_factorial (he c c0).1 (Finset.le_sup hc)⟩
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (T i₀) m0
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (ι τ / τ) PolynomialRingsNs1206
  have h_lt_hyp_930 : τ ≠ 0 := fun e => t0 (by rw [← hτ, e, zero_pow m0.ne'])
  have abelianHeightsDef_260 : ω ^ (E * m) = 1 := by rw [pow_mul, hω, div_pow, ← map_pow, hτ, hι, div_self t0]
  let linear_recurrence_eq_lem_476 := Subfield.closure (Set.range (mvpolyPolyDef_146 (Function.update T i₀ 0)))
  have hk : ∀ i, i ≠ i₀ → T i ∈ algebraicClosure linear_recurrence_eq_lem_476 L := fun i n =>
    algebraMap_mem (algebraicClosure linear_recurrence_eq_lem_476 L) ⟨T i, Subfield.subset_closure ⟨MvPolynomial.X i, by simp [n]⟩⟩
  obtain ⟨κ, h_step_hyp_41016, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mvpolyPolyDef_18 (O := O) (algebraMap (algebraicClosure linear_recurrence_eq_lem_476 L) L) (fun x =>
    (artin_galois_iff_lem_806 (algebraMap linear_recurrence_eq_lem_476 L)).1 (mem_algebraicClosure_iff'.1 x.2) O fun y => polynomial_rings_mem_of_mvpoly_poly_lem_10 h y.2) h_lt_hyp_930
    (not_le.1 fun n => l.not_ge (by rw [← hτ, map_pow]; exact one_le_pow_of_one_le' n m))
    (artin_galois_prop_lem_2938 hT fun i => Subfield.subset_closure (by
      obtain rfl | n := eq_or_ne i i₀
      exacts [⟨X ^ m, by simp [hτ]⟩, ⟨C ⟨_, hk i n⟩, eval₂_C _ _⟩]))
    (ω := ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos PolynomialRingsNs1206 m0) (abelianHeightsDef_260 ▸ isIntegral_one))⟩)
    fun e => zero_ne_one (α := L) (by rw [← abelianHeightsDef_260, show ω = 0 from congrArg Subtype.val e, zero_pow (mul_pos PolynomialRingsNs1206 m0).ne'])
  replace linear_recurrence_eq_lem_486 : κ τ = ω * τ := linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_320 : ∀ i, i ≠ i₀ → κ (T i) = T i := fun i n => linear_recurrence_eq_lem_500 ⟨_, hk i n⟩
  have linear_recurrence_eq_lem_844 : κ ω = ω := linear_recurrence_eq_lem_500 ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos PolynomialRingsNs1206 m0) (abelianHeightsDef_260 ▸ isIntegral_one))⟩
  have linear_recurrence_eq_lem_372 : ∀ i, (κ ^ i) τ = ω ^ i * τ := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', show (κ * κ ^ i) τ = κ ((κ ^ i) τ) from rfl, ih, map_mul, map_pow, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_486]
      ring
  refine ⟨κ, by rw [← hτ, ← pow_mul, map_pow, linear_recurrence_eq_lem_486, mul_pow, mul_comm m, abelianHeightsDef_260, one_mul], linear_recurrence_eq_lem_320, fun b hb => h_step_hyp_41016 b (h.polynomial_rings_mem_of_mvpoly_poly_lem_112 hb),
    fun b hb => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (κ ^ E)⁻¹ * ι := ⟨_, rfl⟩
  have q : ∀ b, g b = b ↔ ι b = (κ ^ E) b := fun b => hg ▸ (κ ^ E).symm_apply_eq
  have h_step_hyp_7500 : g τ = τ := (q _).2 (by rw [linear_recurrence_eq_lem_372, hω, div_mul_cancel₀ _ h_lt_hyp_930])
  have artinGaloisDef_1138 : ∀ i, g (T i) = T i := fun i => by
    obtain rfl | n := eq_or_ne i i₀
    exacts [by rw [← hτ, map_pow, h_step_hyp_7500], (q _).2 (by rw [hι, card_abs_le_lem_32 (linear_recurrence_eq_lem_320 i n)])]
  refine (q b).1 (by_contra fun ne => ne ?_)
  have c0 := sub_ne_zero.2 ne
  obtain ⟨r, hr⟩ := hm (g b - b) (fin.mem_toFinset.2 (Set.mem_biUnion hb ⟨artinGaloisDef_258 g artinGaloisDef_1138, rfl⟩)) c0
  have f := (artin_galois_eventually_lem_20 (K := CoreArithmeticNs98 T) b).range_finite
  refine core_arithmetic_eq_lem_5498 d.nat (hg ▸ mul_mem (inv_mem (pow_mem h_step_hyp_41016 E)) (polynomial_rings_eq_of_mvpoly_poly_lem_96 hF MvPolynomial.X_prime h fun a i => h_step_hyp_33394 a (poly_coeff_iff_lem_4.2 i)))
    (u := τ ^ (r * k (g b - b))) (by rw [map_zpow₀, h_step_hyp_7500]) (Nat.factorial_ne_zero _) (convex_measure_exists_lem_240 f.toFinset (fun i =>
      f.mem_toFinset.2 ⟨artinGaloisDef_258 (g ^ i) fun n => card_abs_le_lem_32 (artinGaloisDef_1138 n) i, rfl⟩) le_rfl)
    ((pow_left_inj₀ zero_le zero_le (Nat.one_le_iff_ne_zero.1 (he _ c0).1)).1 ((he _ c0).2.2.trans ?_))
  change O.valuation (T i₀) ^ _ = _
  rw [← hτ, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hr]
  congr 1
  push_cast
  ring

end PureShimura.H.PolynomialRingsNs856
