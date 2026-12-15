import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.AbelianHeights.AbelianHeightsNs516TensorLiouville2

set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces Module
namespace ArtinGaloisNs812
variable {N n c D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (CombinatoricsGraphNs8 N K)}
theorem lin_indep_exists_lem {A : Type} [CommRing A] [IsNoetherianRing A] (J : Ideal (CombinatoricsGraphNs8 N A)) (D : ℕ) : ∃ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N A),
    ∀ f, f ∈ Submodule.span A (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D := by
  obtain ⟨q, G, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.of_le_of_isNoetherian (S := J.restrictScalars A ⊓ homogeneousSubmodule (Fin N) A D)
    (T := restrictTotalDegree (Fin N) A D) fun f m => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le m.2))
  exact ⟨q, G, fun f => by rw [e]; rfl⟩
theorem artin_galois_le_of_submodule_sum_lem {A J : Type} [CommRing A] {G : J → CombinatoricsGraphNs8 N A} {f : CombinatoricsGraphNs8 N A} (h : f ∈ Submodule.span A (Set.range G)) : f ∈ gen G := Submodule.span_le_restrictScalars A _ _ h
theorem ideal_le_lem_56 {A J J' : Type} [CommRing A] {G : J → CombinatoricsGraphNs8 N A} {G' : J' → CombinatoricsGraphNs8 N A} (h : ∀ j, ∃ i, G' i = G j) : gen G ≤ gen G' := Ideal.span_mono (Set.range_subset_iff.2 h)
variable (c D O I) in
def P : Prop := ∃ (q : ℕ) (G : Fin q → CombinatoricsGraphNs8 N O), (∀ j, map O.subtype (G j) ∈ I ∧ (G j).IsHomogeneous D) ∧ ConvexMeasureNs60 c G
variable (o : CoreArithmeticStruct364)
include o
theorem P.inj_exists_of_matrix_lem (h : P c D O I) {J : Type} [Fintype J] {G : J → CombinatoricsGraphNs8 N O} (s : ∀ f, map O.subtype f ∈ I ∧ f.IsHomogeneous D → f ∈ gen G) : ConvexMeasureNs60 c G := by
  obtain ⟨q, G₁, a, r⟩ := h
  refine (o.smooth N c O _ J (Sum.elim G G₁) G 1 ?_).1 fun k _ φ x p => ?_
  · rw [(o.move N O _ 1).1]
    exact le_antisymm (Ideal.span_mono fun _ ⟨j, e⟩ => ⟨.inl j, e⟩) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
      cases j; exacts [Ideal.subset_span ⟨_, rfl⟩, s _ (a _)]))
  · obtain ⟨ι, κ, e⟩ := r k φ x ⟨p.1, fun f m => p.2 f (ideal_le_lem_56 (G := G₁) (fun j => ⟨.inr j, rfl⟩) m)⟩
    exact ⟨.inr ∘ ι, κ, e⟩
theorem P.matrix_linear_eq_lem_120 (h : P c D O I) {g : GL (Fin N) K} (m : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) : P c D O (move g I) := by
  obtain ⟨q, G, a, r⟩ := h
  obtain ⟨g₀, e⟩ := AbelianHeightsNs516.lift O g m
  refine ⟨q, fun j => subst g₀.val (G j), fun j => ⟨?_, (o.subst N O _).2.2.1 _ _ (a j).2⟩, (o.smooth N c O _ _ G _ g₀ ((o.move N O ⊥ g₀).2.2.2.2.1 _ G)).1 r⟩
  rw [((o.subst N O _).2.2.2.2.2.1 K O.subtype).1, e]
  exact ((o.move N K I g).2.1 _).2 (a j).1
theorem mvpoly_poly_ideal_mem_lem_2 {q : ℕ} {G : Fin q → CombinatoricsGraphNs8 N K} (a : ∀ j, G j ∈ I ∧ (G j).IsHomogeneous D) (r : ConvexMeasureNs60 c G) : ∃ T : Finset K, ∀ O : ValuationSubring K, (∀ x ∈ T, x ∈ O) → P c D O I := by
  classical
  obtain ⟨u, e, u0, h⟩ := o.prop_fld_1726 N K _ K (Sum.elim G fun p : (Fin c → Fin q) × (Fin c → Fin N) => mvpolyPolyMvpolyDef G p.1 p.2) (Sum.elim (fun _ => D) fun _ => c * (D - 1)) (RingHom.id K)
    (fun j => by cases j; exacts [(a _).2, (o.gen N K _ G).2.2.1 D c (fun j => (a j).2) _ _]) fun k _ ψ x p => by
      obtain ⟨ι, κ, e⟩ := r k _ x ⟨p.1, fun f m => p.2 f (ideal_le_lem_56 (G := G) (fun j => ⟨.inl j, rfl⟩) m)⟩
      exact e (p.2 _ (Ideal.subset_span ⟨.inr (ι, κ), rfl⟩))
  choose w hw using fun l => Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit u0).map C)).1 (h l))
  refine ⟨Finset.univ.biUnion (fun j => (G j).coeffs) ∪ Finset.univ.biUnion fun l => Finset.univ.biUnion fun j => (w l j).coeffs, fun O m => ?_⟩
  have li : ∀ f : CombinatoricsGraphNs8 N K, (∀ x ∈ f.coeffs, x ∈ O) → ∃ f₀, map O.subtype f₀ = f := fun f k => mem_range_map_iff_coeffs_subset.2 fun x p => ⟨⟨x, k x p⟩, rfl⟩
  choose G₀ e₀ using fun j => li (G j) fun x p => m x (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, p⟩))
  choose w₀ e₁ using fun l j => li (w l j) fun x p => m x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, p⟩⟩))
  obtain rfl : complexAnalyticDef_134 O.subtype G₀ = G := funext e₀
  refine ⟨q, G₀, fun j => ⟨(a j).1, (a j).2.of_map O.subtype_injective⟩, fun k _ φ x p => by_contra fun z => p.1 (funext fun l => by_contra fun n => pow_ne_zero e n ?_)⟩
  have s : ∑ j, w₀ l j * Sum.elim G₀ (fun p : (Fin c → Fin q) × (Fin c → Fin N) => mvpolyPolyMvpolyDef G₀ p.1 p.2) j = X l ^ e := map_injective _ O.subtype_injective (by
    rw [map_pow, map_X, ← hw l, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, e₁]
    cases j; exacts [rfl, congrArg _ (((o.gen N O _ G₀).2.2.2 K O.subtype).2.1 _ _ _).symm])
  have := congrArg (eval₂Hom φ x) s
  rw [map_pow, eval₂Hom_X', map_sum] at this
  refine this.symm.trans (Finset.sum_eq_zero fun j _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ ?_))
  cases j; exacts [p.2 _ (Ideal.subset_span ⟨_, rfl⟩), by_contra fun b => z ⟨_, _, b⟩]
theorem prime_eq_lem_14 [CharZero K] (mvpolyPolySuppDef_90 : CoreArithmeticNs18) (m : IsModel n D 0 0 I) {J : Type} [Fintype J] {G : J → CombinatoricsGraphNs8 N K} (a : ∀ j, G j ∈ I ∧ (G j).IsHomogeneous D)
    (s : ∀ f, f ∈ I ∧ f.IsHomogeneous D → f ∈ gen G) : IsAbsExistsPred10 (gen G) = I ∧ ConvexMeasureNs60 (N - (n + 1)) G ∧ IsMatrixLinearExistsPred82 n D 0 0 G ∧ ∀ (L : Type) [Field L] [Algebra K L],
      (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap K L) G))).IsPrime := by
  have e : gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D} := le_antisymm (Ideal.span_mono (Set.range_subset_iff.2 a)) (Ideal.span_le.2 s)
  obtain rfl : IsAbsExistsPred10 (gen G) = I := Ideal.ext fun f => by rw [m.cut f, e]; rfl
  obtain ⟨s₁, s₂, -, -, s₅, s₆, -⟩ := o.sat N K (gen G)
  obtain ⟨e, γ, cn⟩ := m.canonical
  replace cn := (s₆ _ _ _ _ _).1 cn
  have f := fun (k : Type) [Field k] (φ : K →+* k) x (p : ArtinGaloisNs2186 (gen G) φ x) => (cn.2 k φ x p.1 p.2).elim fun w h => h.elim fun _ h =>
    ((((o.gen N K J G).1 k φ x).2 p).2 n w ⟨h.1, h.2.1⟩).2
  have pr : ∀ (L : Type) [Field L] [Algebra K L], (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap K L) G))).IsPrime := fun L _ _ => by
    obtain ⟨Q, q, b, -⟩ := m.integral L (algebraMap K L)
    rwa [((o.gen N K J G).2.2.2 L _).1, (o.field N K L _).2.1, ← s₂, ← (o.field N K L _).2.1, ← show Q = IsAbsExistsPred10 _ from Ideal.ext b]
  have p₀ : (IsAbsExistsPred10 (gen G)).IsPrime := by
    have := pr K
    rwa [show complexAnalyticDef_134 (algebraMap K K) G = G from funext fun j => map_id _] at this
  refine ⟨rfl, fun k _ φ x p => (f k φ x p).1, ⟨fun j => (a j).2, mvpolyPolySuppDef_90 N _ K J G (fun k _ φ x p => (f k φ x p).1) fun ι κ => s₂.le (fun l => ⟨1, ?_⟩ : IsSaturated _ _), e, γ, cn⟩, pr⟩
  obtain ⟨t, h⟩ := s₅ _ (fun k _ φ x p => (f k φ x p).2 ι κ) l
  rw [pow_one]
  exact p₀.mem_of_pow_mem t (s₁ h)
theorem artin_galois_prop_of_ideal_lem_22 {J R : Type} [Field R] [Algebra K R] {G : J → CombinatoricsGraphNs8 N K} {g : GL (Fin N) K} (e : IsAbsExistsPred10 (gen G) = move g I) {x : Fin N → R} (h : IsIdealPrimeSchemeEqPred G x) :
    BirationalCase.IsFunctionField I ((g.val.map (algebraMap K R)).mulVec x) := by
  obtain ⟨y, mvpolyPolyMvpolyDef_202⟩ : ∃ y, y = (g.val.map (algebraMap K R)).mulVec x := ⟨_, rfl⟩
  have ex : x = ((g⁻¹).val.map (algebraMap K R)).mulVec y := by
    rw [mvpolyPolyMvpolyDef_202, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  refine ⟨fun f m p => ?_, ?_⟩
  · rw [← (o.move N K I g).2.1, ← e]
    refine (h.1.2 _ m ((o.subst N K f).2.2.1 _ _ p)).trans (Eq.congr_left ?_)
    rw [subst, comp_aeval_apply]
    exact congrArg (aeval · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])
  obtain ⟨l, n⟩ := Function.ne_iff.1 (show y ≠ 0 from fun z => h.1.1 (by rw [ex, z, Matrix.mulVec_zero]))
  rw [← mvpolyPolyMvpolyDef_202]
  have b : ∀ i, x i / y l ∈ IntermediateField.adjoin K {w | ∃ i j, w = y i / y j} := fun i => by
    rw [congrFun ex i, Matrix.mulVec, dotProduct, Finset.sum_div]
    exact sum_mem fun j _ => by rw [mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨j, l, rfl⟩)
  refine top_unique (h.2.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ n]
  exact div_mem (b i) (b j)
end ArtinGaloisNs812
open ArtinGaloisNs812 in
theorem artin_galois_eq_lem_4262 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → IsIdealDiscrFinrankIffPred → IsPrimeSpectrumIdealNormIdealExistsPred54 := by
  classical
  intro o _ pt core_arithmetic_eq_lem_13698 N n d r
  have k := o.toCoreArithmeticNs14.toCoreArithmeticStruct302.toCoreArithmeticStruct364
  obtain ⟨CoreArithmeticNs2824, -, matrix_linear_exists_lem_470⟩ := o.val_fld_4270
  obtain ⟨core_arithmetic_lt_lem_528, matrix_linear_exists_lem_470⟩ := matrix_linear_exists_lem_470 (N + d)
  generalize CoreArithmeticNs2824 (N + d) = D at core_arithmetic_lt_lem_528 matrix_linear_exists_lem_470
  obtain ⟨c₁, g1⟩ := o.glue N r
  obtain ⟨c₂, g2⟩ := core_arithmetic_eq_lem_13698 N D r
  refine ⟨c₁ * c₂ + (c₁ + c₂), D, fun K _ _ hr S I ⟨matrix_linear_le_lem_2338, cut, gt, red⟩ => ?_⟩
  obtain ⟨-, D1, -⟩ := AbelianHeightsNs516.norm_integral_eq_of_measurable_lem S
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := o.val_fld_6310.2 K
  have m₀ : IsModel n d 0 0 I := ⟨cut, matrix_linear_le_lem_2338.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (matrix_linear_le_lem_2338.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans core_arithmetic_lt_lem_528)
  obtain ⟨q, F, hF⟩ := lin_indep_exists_lem I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := mvpoly_poly_ideal_mem_lem_2 k a (prime_eq_lem_14 k o.schemes_curves_ne_zero_lem_170 m₁ a fun f p => artin_galois_le_of_submodule_sum_lem ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := AbelianHeightsNs516.IsTensorLiouvilleLtPred T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := lin_indep_exists_lem ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (matrix_linear_exists_lem_470 N n d 0 0 K _ _ le_rfl ((k.val_fld_2112 N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 using ch
  obtain ⟨γ, t, t0, IsMatrixLinearExistsPred212, ht⟩ := g1 K hr S₀ g matrix_linear_le_lem_2040
  obtain ⟨t', G, h_eq_hyp_5686, tl', hG⟩ := g2 K hr (move γ I)
  have : Nonempty (Fin c₂) := ⟨⟨0, Nat.pos_of_ne_zero fun z => by
    rw [z, Nat.cast_zero, zero_mul] at tl'; exact tl'.not_gt (Nat.cast_pos.2 h_eq_hyp_5686)⟩⟩
  obtain ⟨p, sp⟩ : ∃ p : Fin (c₁ * c₂ + (c₁ + c₂)) → Fin c₂, Function.Surjective p := ⟨_, Function.invFun_surjective (Fin.castLE_injective (by omega))⟩
  have gp : ∀ {A : Type} [CommRing A] (G : Fin c₂ → CombinatoricsGraphNs8 N A), gen (G ∘ p) = gen G := fun G => congrArg Ideal.span (sp.range_comp G)
  have submoduleDef_184 := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤ (AbelianHeightsNs516.tensor_liouville_prop_lem_2 _ (Nat.cast_ne_zero.2 h_eq_hyp_5686.ne') (submoduleDef_184 _) (submoduleDef_184 _))
  obtain ⟨e, -, f, pr⟩ := prime_eq_lem_14 k o.schemes_curves_ne_zero_lem_170 ((k.val_fld_2112 N n 0 0 K I γ).2 D m₁) (G := complexAnalyticDef_134 (⊤ : ValuationSubring K).subtype G₀ ∘ p)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨p j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, submoduleDef_184 x⟩, rfl⟩) f
      rw [gp, ((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (artin_galois_le_of_submodule_sum_lem ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge⟩ := pt N n D K _ _ f (pr _)
  refine ⟨γ, t * t', _, Nat.mul_pos t0 h_eq_hyp_5686, ?_, e, ⟨f, R, _, _, x, polynomial_rings_eq_lem_4404, mvpolyPolyIdealDef_142, ge, gt R _ (artin_galois_prop_of_ideal_lem_22 k e polynomial_rings_eq_lem_4404)⟩, fun O u => ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul IsMatrixLinearExistsPred212 tl' (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 le_self_add) (pow_le_pow_right₀ D1 le_add_self) (by positivity) (Nat.cast_nonneg _)
  obtain ⟨u, core_arithmetic_ne_zero_lem_70⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ u
  obtain ⟨p1, p2⟩ := AbelianHeightsNs516.computable_abs_exists_lem _ u
  obtain ⟨G₁, b, e₁⟩ := hG O p2
  refine ⟨G₁ ∘ p, congrArg (· ∘ p) b, P.inj_exists_of_matrix_lem k (D := D) (I := move γ I) ?_ fun f h => by rw [gp]; exact artin_galois_le_of_submodule_sum_lem ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := core_arithmetic_le_lem_4728 O
  · exact (hT _ fun x _ => submoduleDef_184 x).matrix_linear_eq_lem_120 k fun _ _ => ⟨submoduleDef_184 _, submoduleDef_184 _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (polynomial_rings_le_lem_1078 v fun m => core_arithmetic_le_lem_2850 S v m core_arithmetic_ne_zero_lem_70).matrix_linear_eq_lem_120 k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact AbelianHeightsNs516.matrix_linear_eq_lem_3186 _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties.B
