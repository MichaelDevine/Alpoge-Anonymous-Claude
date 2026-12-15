import Proofs.ArtinGalois.NCoreArithmeticNs1748

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open Polynomial MatrixLinearNs2372.CurveReduction
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] {j : R →+* L} {π : R} {O W : ValuationSubring L}

def IsArtinGaloisEqPred526 (K : Type) [Field K] [Algebra K L] (j : R →+* L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ g : L ≃ₐ[K] L, ArtinGaloisNs846 j O g → g a = a
def SchemesCurvesNs856 (K : Type) [Field K] [Algebra K L] (j : R →+* L) (W : ValuationSubring L) : Subring L :=
  ⨅ O : {O // CoreArithmeticNs1748 j W O}, O.1.toSubring ⊓ ⨅ g : {g : L ≃ₐ[K] L // ArtinGaloisNs846 j O.1 g}, (g.1 : L →+* L).eqLocus (RingHom.id L)
theorem val_iff_lem_378 {b : L} : b ∈ SchemesCurvesNs856 K j W ↔ ∀ O, CoreArithmeticNs1748 j W O → b ∈ O ∧ IsArtinGaloisEqPred526 K j O b := by
  simp only [SchemesCurvesNs856, Subring.mem_iInf, Subring.mem_inf, Subtype.forall]
  rfl
theorem abs_le_of_mono_lem_12 (h : ∀ x, j x ∈ O) {a : L} (i : j.IsIntegralElem a) : O.valuation a ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((artin_galois_iff_lem_806 j).1 i O h)
theorem val_mem_lem_50 {a b : L} (h : O.valuation (a - b) < 1) (e : O.valuation b = 1) : O.valuation a = 1 := by
  rw [← sub_add_cancel a b, O.valuation.map_add_eq_of_lt_right (e ▸ h), e]
theorem CoreArithmeticNs3500.convex_measure_mem_lem_12 (hW : ∀ x, j x ∈ W) {b : L} (h : CoreArithmeticNs3500 j W b) : b ∈ W :=
  let ⟨_, _, u, i⟩ := h
  val_ne_zero_lem_78 u ((artin_galois_iff_lem_806 j).1 i W hW)
theorem ArtinGaloisNs846.lo (hW : ∀ x, j x ∈ W) {g : L →+* L} (h : ArtinGaloisNs846 j W g) {b : L} (l : CoreArithmeticNs3500 j W b) : W.valuation (g b - b) < 1 := by
  obtain ⟨a, i, u, i'⟩ := l
  suffices W.valuation (g a * (g b - b)) < 1 by rwa [map_mul, val_mem_lem_50 (h a i) u, one_mul] at this
  rw [show g a * (g b - b) = g (a * b) - a * b - (g a - a) * b by rw [map_mul]; ring]
  exact W.valuation.map_sub_lt (h _ i') (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le (h a i) ((W.valuation_le_one_iff _).2 (CoreArithmeticNs3500.convex_measure_mem_lem_12 hW ⟨a, i, u, i'⟩)))

variable [Algebra.IsAlgebraic K L] [CharZero K] [IsAlgClosed L]

theorem artin_galois_eq_of_val_lem_24 (hK : ∀ x, j x ∈ Set.range (algebraMap K L)) (h : ∀ x, j x ∈ O) (κ : L →+* L) (hκ : ∀ x, κ (j x) ∈ O)
    (e : ∀ b ∈ Set.range (algebraMap K L), j.IsIntegralElem b → O.valuation (κ b - b) < 1) :
    ∃ g : L ≃ₐ[K] L, ArtinGaloisNs846 j O fun a => κ (g a) := by
  have m : ∀ κ : L →+* L, (∀ x, κ (j x) ∈ O) → ∀ a : IC (Set.range j), κ a ∈ O := fun κ h a =>
    (artin_galois_iff_lem_806 j).1 ((artin_galois_iff_lem_492 j).1 a.2) (O.comap κ) h
  have r : ∀ a b : O, IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨g, hg⟩ := artin_galois_exists_lem_626 (K := K) (A := IC (Set.range j)) (fun g a ha => val_iff_lem_282.2 fun V hV =>
      val_iff_lem_282.1 ha (V.comap (g : L →+* L)) (Set.forall_mem_range.2 fun x => by
        obtain ⟨k, e⟩ := hK x
        rw [ValuationSubring.mem_comap, RingHom.coe_coe, ← e, g.commutes, e]
        exact hV _ ⟨x, rfl⟩))
    ((IsLocalRing.residue O).comp ((κ.comp (Subring.subtype _)).codRestrict O (m κ hκ)))
    ((IsLocalRing.residue O).comp ((Subring.subtype _).codRestrict O (m (.id L) h))) fun b hb =>
      (r _ _).2 (e b hb ((artin_galois_iff_lem_492 j).1 b.2))
  exact ⟨g, fun a i => (r _ _).1 (hg ⟨a, (artin_galois_iff_lem_492 j).2 i⟩).symm⟩

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem artin_galois_mem_of_val_lem_36 (hF : ArtinGaloisClosureNs K j) (h : ∀ x, j x ∈ O) (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {η : L}
    (i : j.IsIntegralElem η) (H : ∀ g : L ≃ₐ[K] L, g η ≠ η → O.valuation (g η - η) = 1) : δ η ∈ O := by
  classical
  have := artin_galois_eq_lem_7774 (K := K) (L := L)
  have ii := Algebra.IsIntegral.isIntegral (R := K) η
  refine val_ne_zero_lem_78 (w := aeval η (derivative (minpoly K η))) ?_ ?_
  · have mvpolyPolyDef_182 := (minpoly.monic ii).map (algebraMap K L)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative mvpolyPolyDef_182
      ((mem_roots mvpolyPolyDef_182.ne_zero).2 (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])), map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K η))).mem_erase_iff, mem_roots mvpolyPolyDef_182.ne_zero, IsRoot,
      eval_map_algebraMap] at hr
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' ii.isAlgebraic hr.2
    exact (O.valuation.map_sub_swap _ _).trans (H g hr.1)
  · rw [deriv_eq_lem_614 (K := K) δ η, mul_div_cancel₀ _ (deriv_separable_ne_zero_lem η)]
    refine neg_mem (sum_mem fun k _ => mul_mem ?_ (pow_mem ((artin_galois_iff_lem_806 j).1 i O h) _))
    obtain ⟨x, hx⟩ := hF.matrix_linear_mem_lem_874 ((artin_galois_iff_lem_492 j).1 (witt_subspace_mem_of_submodule_lem (IC (Set.range j))
      (fun g => (artin_galois_iff_lem_492 j).2 (hF.prime_abs_exists_lem_2 g i)) k))
    exact hx ▸ hδ x

open IntermediateField in
theorem artin_galois_mem_lem_378 (hF : ArtinGaloisClosureNs K j) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n) (δ : Derivation ℤ L L)
    (hδ : ∀ x, δ (j x) ∈ O) {β : L} (i : j.IsIntegralElem β) (u : IsArtinGaloisEqPred526 K j O β) : δ β ∈ O := by
  classical
  have h' := fun x => (h x).1
  have fin := (artin_galois_eventually_lem_20 (K := K) β)
  have := galois_finrank_exists_lem_2 (K := K) (L := L)
  have IsCoreArithmeticLtPred24 : ∀ η c : L, j.IsIntegralElem c → ∃ m, ∀ g : L ≃ₐ[K] L, O.valuation (g η - η) = 1 ∨ O.valuation (g c - c) = 1 →
      ¬ O.valuation (g (η + j (x m) * c) - (η + j (x m) * c)) < 1 := fun η c matrix_linear_eq_of_matrix_lem_1332 => by
    have := ((artin_galois_eventually_lem_20 (K := K) η).prodMk (artin_galois_eventually_lem_20 c)).range_finite.to_subtype
    obtain ⟨m, hm⟩ := artin_galois_exists_lem_6 (fun (p : Set.range fun g : L ≃ₐ[K] L => (g η, g c)) m => (O.valuation (p.1.1 - η) = 1 ∨
        O.valuation (p.1.2 - c) = 1) ∧ O.valuation (p.1.1 - η + j (x m) * (p.1.2 - c)) < 1) (by
      rintro ⟨_, g, rfl⟩ m n ⟨a, b⟩ ⟨-, d⟩
      have w : O.valuation (g c - c) = 1 := a.elim (fun a => (abs_le_of_mono_lem_12 h' ((hF.prime_abs_exists_lem_2 g matrix_linear_eq_of_matrix_lem_1332).sub j matrix_linear_eq_of_matrix_lem_1332)).eq_or_lt.resolve_right
        fun l => b.ne (val_mem_lem_50 (by rw [add_sub_cancel_left, map_mul]; exact combinatorics_graph_lt_lem_574 (h.le _) l) a)) id
      have := O.valuation.map_sub_lt b d
      rw [add_sub_add_left_eq_sub, ← sub_mul, map_mul, w, mul_one, ← map_sub] at this
      exact hx m n ((h _).2.1 this))
    exact ⟨m, fun g a l => hm ⟨_, g, rfl⟩ ⟨a, by rwa [map_add, map_mul, hF.polynomial_rings_eq_lem_90, add_sub_add_comm, ← mul_sub] at l⟩⟩
  have un : ∀ {a}, j.IsIntegralElem a → ∀ g : L ≃ₐ[K] L, ¬ O.valuation (g a - a) < 1 → O.valuation (g a - a) = 1 :=
    fun i g => (abs_le_of_mono_lem_12 h' ((hF.prime_abs_exists_lem_2 g i).sub j i)).eq_or_lt.resolve_right
  have fx : ∀ c ∈ K⟮β⟯, ∀ g g' : L ≃ₐ[K] L, g β = g' β → g c = g' c := fun c hc g g' e =>
    (adjoin_simple_le_iff (K := ((g : L →+* L).eqLocusField g').toIntermediateField fun k =>
      (g.commutes k).trans (g'.commutes k).symm)).2 e hc
  have matrix_linear_ne_zero_lem_760 : ∀ y, j y ∈ K⟮β⟯ := fun y => (hF.mem y).elim fun k e => e ▸ _root_.algebraMap_mem _ k
  have key : ∀ s : Finset L, ∃ η ∈ K⟮β⟯, j.IsIntegralElem η ∧ ∀ g : L ≃ₐ[K] L, g β ∈ s → g β ≠ β →
      O.valuation (g η - η) = 1 := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, j.isIntegralElem_zero, by simp⟩
    | insert y s _ ih =>
      obtain ⟨η, m, h_step_hyp_9884, H⟩ := ih
      obtain ⟨c, polynomial_rings_eq_of_matrix_lem_166, matrix_linear_eq_of_matrix_lem_1332, hc⟩ : ∃ c ∈ K⟮β⟯, j.IsIntegralElem c ∧ ∀ g : L ≃ₐ[K] L, g β = y → g β ≠ β →
          O.valuation (g c - c) = 1 := by
        by_contra! H
        obtain ⟨g, rfl, ne, -⟩ := H 0 (zero_mem _) j.isIntegralElem_zero
        obtain ⟨g', hg⟩ := artin_galois_eq_of_val_lem_24 (K := K⟮β⟯) (fun y => ⟨⟨_, matrix_linear_ne_zero_lem_760 y⟩, rfl⟩) h' (g : L →+* L)
          (fun y => (hF.polynomial_rings_eq_lem_90 g y).symm ▸ h' y) (by
            rintro _ ⟨c, rfl⟩ matrix_linear_eq_of_matrix_lem_1332
            obtain ⟨g', e, -, l⟩ := H c c.2 matrix_linear_eq_of_matrix_lem_1332
            exact by_contra fun n => l (fx c c.2 _ _ e ▸ un matrix_linear_eq_of_matrix_lem_1332 g n))
        exact ne ((congrArg g (g'.commutes ⟨β, mem_adjoin_simple_self K β⟩)).symm.trans (u (g * g'.restrictScalars K) hg))
      obtain ⟨n, hn⟩ := IsCoreArithmeticLtPred24 η c matrix_linear_eq_of_matrix_lem_1332
      have i' := h_step_hyp_9884.add j ((j.isIntegralElem_map (x := x n)).mul j matrix_linear_eq_of_matrix_lem_1332)
      exact ⟨_, add_mem m (mul_mem (matrix_linear_ne_zero_lem_760 _) polynomial_rings_eq_of_matrix_lem_166), i', fun g a b => un i' g (hn g
        ((Finset.mem_insert.1 a).symm.imp (H g · b) (hc g · b)))⟩
  obtain ⟨η, m, h_step_hyp_9884, H⟩ := key fin.range_finite.toFinset
  replace H := fun g => H g (fin.range_finite.mem_toFinset.2 ⟨g, rfl⟩)
  obtain ⟨n, hn⟩ := IsCoreArithmeticLtPred24 β η h_step_hyp_9884
  have i' := i.add j ((j.isIntegralElem_map (x := x n)).mul j h_step_hyp_9884)
  have d := artin_galois_mem_of_val_lem_36 hF h' δ hδ i' fun g ne => un i' g (hn g (.inr (H g fun e => ne
    (fx _ (add_mem (mem_adjoin_simple_self K β) (mul_mem (matrix_linear_ne_zero_lem_760 _) m)) g 1 e))))
  rw [map_add, δ.leibniz] at d
  exact (add_mem_cancel_right (add_mem (mul_mem (h' _) (artin_galois_mem_of_val_lem_36 hF h' δ hδ h_step_hyp_9884 fun g ne => H g fun e => ne (fx _ m g 1 e)))
    (mul_mem ((artin_galois_iff_lem_806 j).1 h_step_hyp_9884 O h') (hδ _)))).1 d

theorem deriv_sum_eq_of_coeff_lem (hF : ArtinGaloisClosureNs K j) (hπ : Prime π) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n)
    (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {b : L} (hb : b ∈ O) (u : IsArtinGaloisEqPred526 K j O b) : δ b ∈ O := by
  obtain ⟨Q, i, e, i'⟩ := core_arithmetic_eq_lem_236 hF hπ h hb
  have u' : IsArtinGaloisEqPred526 K j O (Q.eval₂ j b) := fun g hg =>
    matrix_linear_mem_of_coeff_lem (A := (g : L →+* L).eqLocus (RingHom.id L)) (hF.polynomial_rings_eq_lem_90 g) (u g hg) Q
  have := artin_galois_mem_lem_378 hF h hx δ hδ i' fun g hg => by rw [map_mul, u g hg, u' g hg]
  rw [δ.leibniz] at this
  exact val_ne_zero_lem_78 e ((add_mem_cancel_right (mul_mem hb (artin_galois_mem_lem_378 hF h hx δ hδ i u'))).1 this)

theorem schemes_curves_exists_lem_60 (hF : ArtinGaloisClosureNs K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) {δ : Derivation ℤ L L}
    (hδ : ∀ x, ∃ y, δ (j x) = j y) {b : L} (hb : b ∈ SchemesCurvesNs856 K j W) : δ b ∈ SchemesCurvesNs856 K j W := val_iff_lem_378.2 fun O t => by
  obtain ⟨m, u⟩ := val_iff_lem_378.1 hb O t
  obtain ⟨π, hπ, h⟩ := t.1
  exact ⟨deriv_sum_eq_of_coeff_lem hF hπ h (hx π hπ).choose_spec δ (fun x => (hδ x).elim fun y e => e ▸ (h y).1) m u,
    fun g hg => by rw [← artin_galois_eq_lem_8300 δ (hF.deriv_sum_eq_of_coeff_lem δ hδ), u g hg]⟩

theorem artin_galois_mem_lem_1100 (hF : ArtinGaloisClosureNs K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) (hW : ∀ x, j x ∈ W)
    {g : L ≃ₐ[K] L} (hg : ArtinGaloisNs846 j W g) : ∃ 𝔟 : Ideal R, (∀ x ∈ 𝔟, W.valuation (j x) < 1) ∧
      (∀ δ : Derivation ℤ L L, (∀ x, ∃ y, δ (j x) = j y) → ∀ x ∈ 𝔟, ∀ y, δ (j x) = j y → y ∈ 𝔟) ∧
      ∀ η ∈ SchemesCurvesNs856 K j W, ∀ Q : R[X], Q.eval₂ j (g η - η) = 0 → Q.coeff 0 ∈ 𝔟 := by
  have matrix_linear_ne_zero_lem_760 : ∀ x, j x ∈ SchemesCurvesNs856 K j W := fun x => val_iff_lem_378.2 fun O ⟨⟨_, _, h⟩, _⟩ => ⟨(h x).1, fun g _ => hF.polynomial_rings_eq_lem_90 g x⟩
  have artinGaloisDef_1108 : ∀ b ∈ SchemesCurvesNs856 K j W, g b ∈ SchemesCurvesNs856 K j W := fun b hb => val_iff_lem_378.2 fun O ⟨⟨π, hπ, h⟩, t⟩ => by
    obtain ⟨o, e⟩ := matrix_linear_eq_lem_4860 hF h g
    refine (val_iff_lem_378.1 hb _ ⟨⟨π, hπ, o⟩, fun a i l => ?_⟩).imp_right fun u k hk => ?_
    · exact sub_sub_cancel (g a) a ▸ W.valuation.map_sub_lt (t _ (hF.prime_abs_exists_lem_2 g i) ((e a).1 l)) (hg a i)
    · simpa using congrArg g (u (g⁻¹ * k * g) fun a i => (e _).2 (by simpa using hk _ (hF.prime_abs_exists_lem_2 g i)))
  have lo : ∀ b ∈ SchemesCurvesNs856 K j W, CoreArithmeticNs3500 j W b := fun b hb => matrix_linear_exists_of_mvpoly_poly_lem_62 hF hW fun O t => (val_iff_lem_378.1 hb O t).1
  let 𝔞 : Ideal (SchemesCurvesNs856 K j W) := Ideal.span (Set.range fun b : SchemesCurvesNs856 K j W => ⟨g b, artinGaloisDef_1108 b b.2⟩ - b)
  have polynomial_rings_mem_lem_312 : ∀ {a b : SchemesCurvesNs856 K j W}, b ∈ 𝔞 → a.1 = b.1 → a ∈ 𝔞 := fun h e => Subtype.ext e ▸ h
  refine ⟨𝔞.comap (j.codRestrict _ matrix_linear_ne_zero_lem_760), fun x h => ?_, fun δ hδ x h y e => ?_, fun η hη Q e => ?_⟩
  · refine Submodule.span_induction (p := fun c _ => W.valuation c.1 < 1) ?_ (by simp) (fun _ _ _ _ => W.valuation.map_add_lt)
      (fun a c _ l => ?_) h
    · rintro _ ⟨b, rfl⟩
      exact ArtinGaloisNs846.lo hW (g := g) hg (lo b b.2)
    · exact (map_mul _ _ _).trans_lt (combinatorics_graph_lt_lem_574 ((W.valuation_le_one_iff _).2 ((lo a a.2).convex_measure_mem_lem_12 hW)) l)
  · refine Ideal.mem_comap.2 <| polynomial_rings_mem_lem_312 (Submodule.span_induction
      (p := fun (c : SchemesCurvesNs856 K j W) _ => (⟨δ c.1, schemes_curves_exists_lem_60 hF hx hδ c.2⟩ : SchemesCurvesNs856 K j W) ∈ 𝔞) ?_ ?_ (fun a c _ _ p q => ?_) (fun a c m p => ?_) h) e.symm
    · rintro _ ⟨b, rfl⟩
      exact Ideal.subset_span ⟨⟨_, schemes_curves_exists_lem_60 hF hx hδ b.2⟩, Subtype.ext
        ((map_sub δ _ _).trans (by rw [artin_galois_eq_lem_8300 δ (hF.deriv_sum_eq_of_coeff_lem δ hδ)]; rfl)).symm⟩
    · exact polynomial_rings_mem_lem_312 𝔞.zero_mem (map_zero δ)
    · exact polynomial_rings_mem_lem_312 (𝔞.add_mem p q) (map_add δ _ _)
    · exact polynomial_rings_mem_lem_312
        (𝔞.add_mem (𝔞.mul_mem_left a p) (Ideal.mul_mem_right ⟨_, schemes_curves_exists_lem_60 hF hx hδ a.2⟩ _ m)) (δ.leibniz _ _)
  · have := coeff_dvd_lem_14 (j := j) Q (g η - η)
    rw [e, zero_sub, ← neg_eq_iff_eq_neg] at this
    exact Ideal.mem_comap.2 <| polynomial_rings_mem_lem_312 (𝔞.neg_mem (𝔞.mul_mem_left
      ⟨_, matrix_linear_mem_of_coeff_lem matrix_linear_ne_zero_lem_760 (sub_mem (artinGaloisDef_1108 η hη) hη) Q.divX⟩ (Ideal.subset_span ⟨⟨η, hη⟩, rfl⟩))) this.symm

end PureShimura.N
