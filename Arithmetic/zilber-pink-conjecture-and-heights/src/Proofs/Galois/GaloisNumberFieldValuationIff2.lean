import Proofs.NumberField.NumberFieldPlaceValuationEq11

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs465
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

theorem aux_lem_1556 {O L K : Type} [CommRing O] [IsDomain O] [Field L] [Field K] [Algebra O L] [Algebra O K] [Algebra L K] [IsScalarTower O L K]
    [IsTorsionFree O L] [FiniteDimensional L K] [IsGalois L K] {I : Ideal O} (j : I ≤ Ideal.jacobson ⊥) (b : Basis Gal(K/L) L K)
    (e : ∀ g, b g = g (b 1)) (m : ∀ g h, b g * b h ∈ I • Submodule.span O (Set.range b)) : ∃ W : AddSubgroup (aux_sym_1905 K),
      (∀ x, x ∈ W ↔ u x - 1 ∈ Submodule.span O (Set.range b)) ∧ (∀ (g : Gal(K/L)) x y, u y = g (u x) → x ∈ W → y ∈ W) ∧
      ∀ x, (∀ (g : Gal(K/L)) y, u y = g (u x) → y - x ∈ W) → ∃ y c, u y = algebraMap L K c ∧ y - x ∈ W := by
  generalize hΛ : Submodule.span O (Set.range b) = Λ at m
  have aux_sym_2756 : ∀ g, b g ∈ Λ := fun g => hΛ.le (Submodule.subset_span ⟨g, rfl⟩)
  have mu : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ I • Λ := Submodule.mul_le.1 (by
    nth_rw 1 2 [← hΛ]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact m g h)
  have aux_sym_2375 : ∀ t : Gal(K/L) → K, (∀ g, t g - 1 ∈ Λ) → Λ ≤ Submodule.span O (Set.range fun g => t g * b g) := fun t h =>
    Submodule.le_of_le_smul_of_le_jacobson_bot (hΛ ▸ Submodule.fg_span (Set.finite_range b)) j (hΛ.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      rw [show b g = t g * b g - (t g - 1) * b g by ring]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩)) (Submodule.mem_sup_right (mu _ (h g) _ (aux_sym_2756 g))))))
  refine ⟨{ carrier := {x | u x - 1 ∈ Λ}
            zero_mem' := show (1 : K) - 1 ∈ Λ from (sub_self (1 : K)).symm ▸ zero_mem Λ
            add_mem' := fun {x y} p q => ?_
            neg_mem' := fun {x} p => ?_ }, fun _ => Iff.rfl, fun g x y q p => ?_, fun x h => ?_⟩
  · rw [Set.mem_setOf, aux_sym_4792, show u x * u y - 1 = (u x - 1) * (u y - 1) + (u x - 1) + (u y - 1) by ring]
    exact add_mem (add_mem (Submodule.smul_le_right (mu _ p _ q)) p) q
  · obtain ⟨z, q, r⟩ := (Submodule.span_le (p := Λ.map (LinearMap.mulLeft O (u x)))).2
      (by rintro _ ⟨g, rfl⟩; exact ⟨_, aux_sym_2756 g, rfl⟩) (aux_sym_2375 _ (fun _ => p) p)
    rw [Set.mem_setOf, ← zero_sub, aux_eq_lem_10330, div_sub_one (aux_sym_436 x), ← neg_sub, show u x - u 0 = u x * z from r.symm, neg_div,
      mul_div_cancel_left₀ _ (aux_sym_436 x)]
    exact neg_mem q
  · change u y - 1 ∈ Λ
    rw [q, ← map_one g, ← map_sub]
    exact (Submodule.span_le (p := Λ.comap (g.toLinearMap.restrictScalars O))).2
      (by rintro _ ⟨h, rfl⟩; exact show g (b h) ∈ Λ from ((e (g * h)).trans (congrArg g (e h).symm)) ▸ aux_sym_2756 (g * h)) (hΛ.ge p)
  have x0 := aux_sym_436 x
  have t : ∀ g : Gal(K/L), g (u x) / u x - 1 ∈ Λ := fun g => (aux_eq_lem_10330 (mk _ ((map_ne_zero g).2 x0)) x) ▸ h g _ rfl
  have le := aux_sym_2375 _ t
  obtain ⟨c, hc⟩ : ∃ c : Basis Gal(K/L) L K, ⇑c = fun g => g (u x) / u x * b g := ⟨_, coe_basisOfTopLeSpanOfCardEqFinrank _
    (b.span_eq.ge.trans (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.span_le_restrictScalars O L _ (le (aux_sym_2756 g)))))
    (finrank_eq_card_basis b).symm⟩
  rw [← hc] at le
  have aux_sym_822 : ∀ g, u x * c g = g (u x * b 1) := fun g => by rw [hc, map_mul, ← e]; field_simp
  have k : algebraMap L K (c.repr 1 1 * Algebra.trace L K (u x * b 1)) / u x - 1 ∈ Λ := by
    rw [map_mul, trace_eq_sum_automorphisms, ← Finset.sum_congr rfl fun g _ => aux_sym_822 g, ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ x0, ← Algebra.smul_def, Finset.smul_sum]
    nth_rw 2 [← c.sum_repr 1]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    obtain ⟨r, q⟩ := (c.mem_span_iff_repr_mem O _).1 (le (t g)) g
    have : g (u x) / u x = ∑ h, c.repr 1 h • c (g * h) := by
      rw [div_eq_iff x0, Finset.sum_mul, ← congrArg g (mul_one (u x)), ← congrArg (fun z => g (u x * z)) (c.sum_repr 1),
        Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [mul_smul_comm, map_smul, smul_mul_assoc, mul_comm (c _), aux_sym_822, aux_sym_822]; rfl
    rw [← sub_smul, show c.repr 1 1 - c.repr 1 g = algebraMap O L r by simp [q, this, Finsupp.single_apply], algebraMap_smul, hc]
    exact Λ.smul_mem r (Set.mem_of_eq_of_mem (by ring) <| add_mem (Submodule.smul_le_right (mu _ (t g) _ (aux_sym_2756 g))) (aux_sym_2756 g))
  refine ⟨mk _ fun z => b.ne_zero 1 ?_, _, rfl, (congrArg (· - 1 ∈ Λ) (aux_eq_lem_10330 _ x)).mpr k⟩
  rw [z, zero_div] at k
  simpa using aux_sym_2375 _ (fun _ => k) (aux_sym_2756 1)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →+* K) (w : aux_sym_360 K) {R : Set (aux_sym_360 L)} {k : ℕ}
def aux_sym_81 : aux_sym_360 L := letI := φ.toAlgebra; w.under (𝓞 L)
omit [NumberField L] [NumberField K] in
def aux_sym_7426 : aux_sym_1905 L →+ aux_sym_1905 K := (Units.map φ.toMonoidHom).toAdditive
theorem aux_ne_zero_lem_337 : ∃ e : ℕ, e ≠ 0 ∧ (∀ x, aux_sym_2124 w (φ x) = aux_sym_2124 (aux_sym_81 φ w) x ^ e) ∧ ∀ x, aux_sym_61 w (aux_sym_7426 φ x) = e * aux_sym_61 (aux_sym_81 φ w) x := by
  let _ := φ.toAlgebra
  have : w.asIdeal.LiesOver (aux_sym_81 φ w).asIdeal := ⟨rfl⟩
  have k := fun x : L => (valuation_liesOver K (aux_sym_81 φ w) w x).symm
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ne_bot _), k, fun x => aux_lem_198.2 ((k (u x)).trans (by
    rw [show valuation L (aux_sym_81 φ w) (u x) = _ from aux_lem_611, ← exp_nsmul, nsmul_eq_mul, mul_neg]))⟩
theorem aux_iff_lem_1929 (x : L) : (aux_sym_2124 w (φ x) < 1 ↔ aux_sym_2124 (aux_sym_81 φ w) x < 1) ∧ (aux_sym_2124 w (φ x) ≤ 1 ↔ aux_sym_2124 (aux_sym_81 φ w) x ≤ 1) := by
  obtain ⟨e, z, h, -⟩ := aux_ne_zero_lem_337 φ w
  rw [h]
  exact ⟨pow_lt_one_iff_of_nonneg zero_le' z, pow_le_one_iff_of_nonneg zero_le' z⟩
theorem aux_iff_lem_843 (x : aux_sym_1905 L) : aux_sym_61 w (aux_sym_7426 φ x) = 0 ↔ aux_sym_61 (aux_sym_81 φ w) x = 0 := by
  obtain ⟨e, z, -, h⟩ := aux_ne_zero_lem_337 φ w
  rw [h, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.2 z)]
theorem aux_eq_lem_12791 (v : aux_sym_360 L) : ∃ w, aux_sym_81 φ w = v := by
  let _ := φ.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, p, q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨Q, p.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext q.over.symm⟩
theorem aux_lem_28566 (f : R.Finite) : (aux_sym_81 φ ⁻¹' R).Finite := (aux_sym_3006 f 1 0).elim fun x h =>
  (aux_sym_3308 (aux_sym_7426 φ x)).hasFiniteSupport.subset fun w m z => one_ne_zero ((h _ m).1.symm.trans ((aux_iff_lem_843 φ w x).1 z))
theorem aux_mem_lem_2258 {x : aux_sym_1905 L} (h : x ∈ V R k) : aux_sym_7426 φ x ∈ V (aux_sym_81 φ ⁻¹' R) k := fun w m => by
  obtain ⟨e, z, p, -⟩ := aux_ne_zero_lem_337 φ w
  rw [show u (aux_sym_7426 φ x) - 1 = φ (u x - 1) by rw [map_sub, map_one]; rfl, p]
  exact (pow_le_of_le_one zero_le' ((h _ m).le.trans (aux_sym_8751 k)) z).trans_lt (h _ m)
def aux_sym_8272 : Prop := (∀ x, aux_sym_2124 w (φ x) = aux_sym_2124 (aux_sym_81 φ w) x) ∧ ∀ x, aux_sym_61 w (aux_sym_7426 φ x) = aux_sym_61 (aux_sym_81 φ w) x
variable {φ w} in
theorem aux_sym_783 {x : aux_sym_1905 L} (h : aux_sym_61 w (aux_sym_7426 φ x) = 1) : aux_sym_8272 φ w := by
  obtain ⟨e, -, p, q⟩ := aux_ne_zero_lem_337 φ w
  obtain rfl : e = 1 := Int.natCast_dvd_natCast.1 ⟨_, h.symm.trans (q x)⟩ |> Nat.dvd_one.1
  exact ⟨fun x => (p x).trans (pow_one _), fun x => (q x).trans (one_mul _)⟩
theorem aux_sym_10448 (f : R.Finite) {ι : Type} [Finite ι] (c : ι → L) : ∃ ρ : L, ρ ≠ 0 ∧ ∀ v ∈ R, aux_sym_2124 v ρ < 1 ∧ ∀ i, aux_sym_2124 v (ρ * c i) ≤ 1 := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) c
  obtain ⟨x, h⟩ := aux_sym_3006 f 1 0
  refine ⟨u x * aux_sym_3336 d.1, mul_ne_zero (aux_sym_436 x) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2), fun v m => ?_⟩
  have : aux_sym_2124 v (u x) < 1 := (aux_lem_198.1 (h v m).1).trans_lt (exp_lt_exp.2 (show (-1 : ℤ) < 0 by omega))
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' (aux_sym_6371 _)).trans_lt this, fun i => (e i).elim fun r q => ?_⟩
  rw [mul_assoc, ← q.trans (Algebra.smul_def _ _), map_mul]
  exact mul_le_one' this.le (aux_sym_6371 r)

variable [Algebra L K] (g : Gal(K/L))
variable (L) in
abbrev aux_sym_9054 : aux_sym_360 K → aux_sym_360 L := aux_sym_81 (algebraMap L K)
variable (K) in
abbrev up : aux_sym_1905 L →+ aux_sym_1905 K := aux_sym_7426 (algebraMap L K)
abbrev aux_decl_181 : aux_sym_1905 K →+ aux_sym_1905 K := aux_sym_7426 (g : K →+* K)
abbrev aux_sym_4713 : aux_sym_360 K → aux_sym_360 K := aux_sym_81 (g : K →+* K)
variable (L) in
def aux_sym_225 : aux_sym_1905 K →+ aux_sym_1905 L := (Units.map (Algebra.norm L)).toAdditive
theorem ring_hom_lem_26 : aux_sym_8272 (g : K →+* K) w := (aux_sym_3006 (Set.finite_singleton w) 1 0).elim fun x h =>
  aux_sym_783 (x := aux_decl_181 g⁻¹ x) ((congrArg (aux_sym_61 w) (aux_eq_lem_15539 (g.apply_symm_apply _))).trans (h w rfl).1)
theorem aux_eq_lem_10410 : aux_sym_9054 L (aux_sym_4713 g w) = aux_sym_9054 L w := congrArg (aux_sym_81 · w) g.toAlgHom.comp_algebraMap
theorem aux_eq_lem_8291 (h : Gal(K/L)) : aux_sym_4713 (g * h) w = aux_sym_4713 h (aux_sym_4713 g w) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem aux_eq_lem_8509 : aux_sym_4713 (1 : Gal(K/L)) w = w := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
variable (L K) in
omit [NumberField L] [NumberField K] in
def aux_sym_7793 : Gal(K/L) →* AddMonoid.End (aux_sym_1905 K) :=
  ⟨⟨fun g => aux_decl_181 g, AddMonoidHom.ext fun _ => aux_eq_lem_15539 rfl⟩, fun _ _ => AddMonoidHom.ext fun _ => aux_eq_lem_15539 rfl⟩
theorem aux_mem_lem_294 {y : aux_sym_1905 K} (h : y ∈ V (aux_sym_9054 L ⁻¹' R) k) : aux_decl_181 g y ∈ V (aux_sym_9054 L ⁻¹' R) k :=
  aux_sym_10141 (fun w m => show aux_sym_9054 L (aux_sym_4713 g w) ∈ R from (aux_eq_lem_10410 w g).symm ▸ m) le_rfl (aux_mem_lem_2258 _ h)
theorem aux_sym_3629 {y : aux_sym_1905 K} (h : y ∈ U (aux_sym_9054 L ⁻¹' R)) : aux_decl_181 g y ∈ U (aux_sym_9054 L ⁻¹' R) := fun w m =>
  ((ring_hom_lem_26 w g).2 y).trans (h _ (show aux_sym_9054 L (aux_sym_4713 g w) ∈ R from (aux_eq_lem_10410 w g).symm ▸ m))
variable [IsGalois L K]
theorem aux_lem_19000 (y : aux_sym_1905 K) : up K (aux_sym_225 L y) = ∑ g : Gal(K/L), aux_decl_181 g y := aux_eq_lem_15539 ((Algebra.norm_eq_prod_automorphisms L (u y)).trans
  ((congrArg Units.val (toMul_sum _ fun g => aux_decl_181 g y)).trans (Units.coe_prod _ _)).symm)
theorem sum_eq_lem_352 (y : aux_sym_1905 K) : aux_sym_61 w (up K (aux_sym_225 L y)) = ∑ g : Gal(K/L), aux_sym_61 (aux_sym_4713 g w) y := by
  rw [aux_lem_19000, map_sum]; exact Finset.sum_congr rfl fun g _ => (ring_hom_lem_26 w g).2 y
theorem aux_sym_347 (v : aux_sym_360 K) : ∃ y : aux_sym_1905 K, ∀ w, aux_sym_9054 L w = aux_sym_9054 L v → aux_sym_61 w (up K (aux_sym_225 L y)) = ∑ g : Gal(K/L), if aux_sym_4713 g w = v then 1 else 0 :=
  (aux_sym_3006 (aux_lem_28566 _ (Set.finite_singleton (aux_sym_9054 L v))) (fun w => if w = v then 1 else 0) 0).imp fun y h w e =>
    (sum_eq_lem_352 w y).trans (Finset.sum_congr rfl fun g _ => (h _ ((aux_eq_lem_10410 w g).trans e)).1)
variable {w} in
theorem aux_sym_10015 {v : aux_sym_360 K} (e : aux_sym_9054 L w = aux_sym_9054 L v) : ∃ g : Gal(K/L), aux_sym_4713 g w = v := by_contra fun n => (aux_sym_347 (L := L) v).elim fun y h => by
  have := (aux_iff_lem_843 _ v _).2 ((congrArg (aux_sym_61 · (aux_sym_225 L y)) e).symm.trans
    ((aux_iff_lem_843 _ w _).1 ((h w e).trans (Finset.sum_eq_zero fun g _ => if_neg fun z => n ⟨g, z⟩))))
  rw [h v rfl, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact one_ne_zero ((if_pos rfl).symm.trans (this 1 (Finset.mem_univ _)))
variable (K) in
theorem aux_decl_367 (f : R.Finite) : ∃ (W : AddSubgroup (aux_sym_1905 K)) (k : ℕ), V (aux_sym_9054 L ⁻¹' R) k ≤ W ∧ (∀ g : Gal(K/L), ∀ x ∈ W, aux_decl_181 g x ∈ W) ∧
    (∀ x, (∀ g : Gal(K/L), aux_decl_181 g x - x ∈ W) → ∃ c : aux_sym_1905 L, up K c - x ∈ W) ∧ W ≤ U (aux_sym_9054 L ⁻¹' R) := by
  obtain rfl | ⟨v₀, m₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨⊤, 0, le_top, fun _ _ _ => trivial, fun _ _ => ⟨0, trivial⟩, fun _ _ _ => False.elim⟩
  obtain ⟨O, hO⟩ : ∃ O : Subring L, ∀ x, x ∈ O ↔ ∀ v ∈ R, aux_sym_2124 v x ≤ 1 := ⟨⨅ v ∈ R, (aux_sym_2124 v).integer, fun x => by
    simp only [Subring.mem_iInf]; rfl⟩
  let n := IsGalois.normalBasis L K
  obtain ⟨ρ, z, h⟩ := aux_sym_10448 f fun p : Gal(K/L) × Gal(K/L) × Gal(K/L) => n.repr (n p.1 * n p.2.1) p.2.2
  let r : O := ⟨ρ, (hO ρ).2 fun v m => (h v m).1.le⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis Gal(K/L) L K, ∀ g, b g = (ρ * ρ) • n g :=
    ⟨n.isUnitSMul fun _ => (mul_ne_zero z z).isUnit, n.isUnitSMul_apply _⟩
  have mm : ∀ g i, b g * b i ∈ Ideal.span {r} • Submodule.span O (Set.range b) := fun g i => by
      rw [show b g * b i = r • ∑ p, (⟨_, (hO _).2 fun v m => (h v m).2 (g, i, p)⟩ : O) • b p by
        rw [hb, hb, smul_mul_smul_comm, ← n.sum_repr (n g * n i), Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [hb, Subring.smul_def, smul_smul, r, n.sum_repr]; congr 1; ring]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
        (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_lem_1556 (I := Ideal.span {r}) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => by
    have o : ∀ v ∈ R, aux_sym_2124 v (ρ * y + 1) = 1 := fun v m => aux_decl_395 _ (by
      rw [add_sub_cancel_right, map_mul]; exact (mul_le_of_le_one_right' ((hO _).1 y.2 v m)).trans_lt (h v m).1)
    exact IsUnit.of_mul_eq_one ⟨(ρ * y + 1)⁻¹, (hO _).2 fun v m => by rw [map_inv₀, o v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀
      ((Valuation.ne_zero_iff _).1 ((o v₀ m₀).trans_ne one_ne_zero)))))) b
    (fun g => by rw [hb, hb, Algebra.smul_def, Algebra.smul_def, map_mul g, g.commutes, ← IsGalois.normalBasis_apply]) mm
  obtain ⟨τ, z', h'⟩ := aux_sym_10448 (aux_lem_28566 (algebraMap L K) f) b.traceDual
  obtain ⟨k, hk⟩ := aux_sym_242 (aux_lem_28566 (algebraMap L K) f) fun w => aux_sym_1735 (v := w) z'
  refine ⟨W, k, fun x p => (aux_sym_3055 x).2 ((b.mem_span_iff_repr_mem O _).2 fun i => ⟨⟨b.repr (u x - 1) i, (hO _).2 fun v m => ?_⟩, rfl⟩),
    fun g x => aux_sym_2416 g x _ rfl, fun x p => ?_, fun x p w m => ?_⟩
  · obtain ⟨w, rfl⟩ := aux_eq_lem_12791 (algebraMap L K) v
    rw [← (aux_iff_lem_1929 _ w _).2, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_automorphisms]
    refine Valuation.map_sum_le _ fun g _ => (((ring_hom_lem_26 w g).1 _).trans (map_mul _ _ _)).trans_le ?_
    have q : aux_sym_9054 L (aux_sym_4713 g w) ∈ R := (aux_eq_lem_10410 w g).symm ▸ m
    exact (mul_le_mul' ((p _ q).le.trans (hk _ q)) le_rfl).trans ((map_mul _ _ _).ge.trans ((h' _ q).2 i))
  · obtain ⟨y, c, e, q⟩ := aux_sym_9490 x fun g y e => aux_eq_lem_15539 (y := aux_decl_181 g x) e ▸ p g
    exact ⟨mk c fun z => aux_sym_436 y (by rw [e, z, map_zero]), (congrArg (· - x ∈ W) (aux_eq_lem_15539 (x := y) (y := up K (mk c _)) e)).mp q⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => aux_sym_2124 w (b g)
  have aux_sym_5336 : ∀ z ∈ Submodule.span O (Set.range b), aux_sym_2124 w z ≤ aux_sym_2124 w (b g) := fun z q => by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun i e => e ▸ hg i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
    | smul a z _ q =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((aux_iff_lem_1929 (algebraMap L K) w a.1).2.2 ((hO _).1 a.2 _ m))).trans q
  have aux_sym_5555 : ∀ y ∈ W, -aux_sym_61 w y ≤ 0 := fun y q => exp_le_exp.1 (aux_lem_611.ge.trans (by
    rw [← sub_add_cancel (u y) 1]
    exact Valuation.map_add_le _ ((aux_sym_5336 _ ((aux_sym_3055 y).1 q)).trans ((mul_le_iff_le_one_right (zero_lt_iff.2 (aux_sym_1735 (b.ne_zero g)))).1
      ((map_mul _ _ _).ge.trans (aux_sym_5336 _ (Submodule.smul_le_right (mm g g)))))) (map_one _).le))
  have := aux_sym_5555 _ (neg_mem p)
  rw [map_neg] at this
  linarith [aux_sym_5555 x p]

end aux_sym_6671.AuxNs465
