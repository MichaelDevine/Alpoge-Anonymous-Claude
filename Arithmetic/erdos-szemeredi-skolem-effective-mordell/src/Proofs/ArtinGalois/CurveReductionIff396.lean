module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs112

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

theorem val_iff_lem_396 {f : L} : f ∈ R.W ↔ R.artinGaloisDef_2 f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem artin_galois_mem_lem_762 (f : L) (hf : f ∈ R.W) : R.combinatoricsGraphDef_30 f = R.zmodDef_186 ⟨f, hf⟩ := by
  simp [combinatoricsGraphDef_30, hf]

private theorem artin_galois_eq_lem_6226 (a : k) (ha : a ∈ R.matrixLinearDef_1540) :
    R.submoduleDef_212 a = R.polynomialRingsDef_1218 ⟨a, ha⟩ := by
  simp [submoduleDef_212, ha]

theorem artin_galois_eq_zero_lem_502 (f : R.W) : R.combinatoricsGraphDef_30 f = R.zmodDef_186 f :=
  artin_galois_mem_lem_762 _ f.2

theorem artin_galois_eq_zero_lem_152 {f : L} (hf : f ∉ R.W) : R.combinatoricsGraphDef_30 f = 0 := by
  simp [combinatoricsGraphDef_30, hf]

theorem artin_galois_eq_zero_lem_194 (a : R.matrixLinearDef_1540) : R.submoduleDef_212 a = R.polynomialRingsDef_1218 a :=
  artin_galois_eq_lem_6226 _ a.2

@[simp] theorem polynomial_rings_eq_zero_lem_280 : R.combinatoricsGraphDef_30 0 = 0 := by
  rw [artin_galois_mem_lem_762 0 (zero_mem _), ← map_zero R.zmodDef_186]
  rfl

@[simp] theorem val_le_lem_132 : R.combinatoricsGraphDef_30 1 = 1 := by
  rw [artin_galois_mem_lem_762 1 (one_mem _), ← map_one R.zmodDef_186]
  rfl

theorem polynomial_rings_eq_lem_3710 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.combinatoricsGraphDef_30 (f + g) = R.combinatoricsGraphDef_30 f + R.combinatoricsGraphDef_30 g := by
  rw [artin_galois_mem_lem_762 _ (add_mem hf hg), artin_galois_mem_lem_762 _ hf, artin_galois_mem_lem_762 _ hg, ← map_add]
  rfl

theorem val_iff_lem_212 (f : L) : R.combinatoricsGraphDef_30 (-f) = -R.combinatoricsGraphDef_30 f := by
  by_cases hf : f ∈ R.W
  · rw [artin_galois_mem_lem_762 _ (neg_mem hf), artin_galois_mem_lem_762 _ hf, ← map_neg]
    rfl
  · rw [artin_galois_eq_zero_lem_152 hf, artin_galois_eq_zero_lem_152 (by rwa [neg_mem_iff]), neg_zero]

theorem artin_galois_eq_lem_4492 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.combinatoricsGraphDef_30 (f - g) = R.combinatoricsGraphDef_30 f - R.combinatoricsGraphDef_30 g := by
  rw [sub_eq_add_neg, polynomial_rings_eq_lem_3710 hf (neg_mem hg), val_iff_lem_212, sub_eq_add_neg]

theorem polynomial_rings_eq_lem_2366 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.combinatoricsGraphDef_30 (f * g) = R.combinatoricsGraphDef_30 f * R.combinatoricsGraphDef_30 g := by
  rw [artin_galois_mem_lem_762 _ (mul_mem hf hg), artin_galois_mem_lem_762 _ hf, artin_galois_mem_lem_762 _ hg, ← map_mul]
  rfl

theorem abs_ne_zero_lem_310 (f : L) (n : ℕ) : R.combinatoricsGraphDef_30 (f ^ n) = R.combinatoricsGraphDef_30 f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [artin_galois_mem_lem_762 _ (pow_mem hf n), artin_galois_mem_lem_762 _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have deriv_coeff_nat_deg_le_lem_6 : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n core_arithmetic_eq_zero_lem_46),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [artin_galois_eq_zero_lem_152 deriv_coeff_nat_deg_le_lem_6, artin_galois_eq_zero_lem_152 hf, zero_pow n.succ_ne_zero]

theorem sum_mem_lem_1140 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.combinatoricsGraphDef_30 (∑ i ∈ s, f i) = ∑ i ∈ s, R.combinatoricsGraphDef_30 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      polynomial_rings_eq_lem_3710 (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem prod_mem_lem_6 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.combinatoricsGraphDef_30 (∏ i ∈ s, f i) = ∏ i ∈ s, R.combinatoricsGraphDef_30 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      polynomial_rings_eq_lem_2366 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem val_iff_lem_16 {f : L} (hf : f ∈ R.W) : R.combinatoricsGraphDef_30 f = 0 ↔ R.artinGaloisDef_2 f < 1 := by
  rw [artin_galois_mem_lem_762 _ hf, R.prop_fld_240]

theorem polynomial_rings_iff_of_val_lem_4 {f : L} : R.combinatoricsGraphDef_30 f ≠ 0 ↔ R.artinGaloisDef_2 f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, val_iff_lem_16 hf, not_lt]
    exact ⟨fun h => le_antisymm (val_iff_lem_396.1 hf) h, fun h => h.ge⟩
  · rw [artin_galois_eq_zero_lem_152 hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (val_iff_lem_396.2 h.le) hf⟩

private theorem artin_galois_eq_zero_lem_680 {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.combinatoricsGraphDef_30 f = 0 := by
  by_contra h
  have h1 := polynomial_rings_iff_of_val_lem_4.1 h
  exact hinv (val_iff_lem_396.2 (by rw [map_inv₀, h1, inv_one]))

theorem artin_galois_eq_zero_lem_860 (f : L) : R.combinatoricsGraphDef_30 f⁻¹ = (R.combinatoricsGraphDef_30 f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← polynomial_rings_eq_lem_2366 hf hinv, mul_inv_cancel₀ h0, val_le_lem_132]
    · rw [artin_galois_eq_zero_lem_152 hinv, artin_galois_eq_zero_lem_680 hinv, inv_zero]
  · rw [artin_galois_eq_zero_lem_152 hf, inv_zero,
      artin_galois_eq_zero_lem_680 (f := f⁻¹) (by rwa [inv_inv])]

theorem artin_galois_mem_lem_960 {f g : L} (hf : f ∈ R.W) (hg : R.artinGaloisDef_2 g = 1) :
    f / g ∈ R.W ∧ R.combinatoricsGraphDef_30 (f / g) = R.combinatoricsGraphDef_30 f / R.combinatoricsGraphDef_30 g := by
  have hinv : g⁻¹ ∈ R.W := val_iff_lem_396.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, polynomial_rings_eq_lem_2366 hf hinv, artin_galois_eq_zero_lem_860, div_eq_mul_inv]

theorem artin_galois_exists_lem_348 (b : MatrixLinearNs380) : ∃ f ∈ R.W, R.combinatoricsGraphDef_30 f = b := by
  obtain ⟨f, rfl⟩ := R.surj_prop_lem_10 b
  exact ⟨f, f.2, artin_galois_eq_zero_lem_502 f⟩

theorem artin_galois_exists_lem_430 (b : coreArithmeticDef_352) : ∃ a ∈ R.matrixLinearDef_1540, R.submoduleDef_212 a = b := by
  obtain ⟨a, rfl⟩ := R.surj_fld_6 b
  exact ⟨a, a.2, artin_galois_eq_zero_lem_194 a⟩

theorem artin_galois_eq_lem_10354 (a : k) :
    R.combinatoricsGraphDef_30 (algebraMap k L a) = algebraMap coreArithmeticDef_352 MatrixLinearNs380 (R.submoduleDef_212 a) := by
  by_cases ha : a ∈ R.matrixLinearDef_1540
  · rw [artin_galois_mem_lem_762 _ ha, artin_galois_eq_lem_6226 _ ha]
    exact R.prop_fld_214 ⟨a, ha⟩
  · rw [artin_galois_eq_zero_lem_152 ha]
    simp [submoduleDef_212, ha]

theorem artin_galois_iff_lem_876 {a : k} (ha : a ∈ R.matrixLinearDef_1540) :
    R.submoduleDef_212 a = 0 ↔ R.artinGaloisDef_2 (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap coreArithmeticDef_352 MatrixLinearNs380).injective, ← artin_galois_eq_lem_10354,
    val_iff_lem_16 ha]

theorem artin_galois_mem_lem_782 {a : k} {f : L} (ha : a ∈ R.matrixLinearDef_1540) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.combinatoricsGraphDef_30 (a • f) = R.submoduleDef_212 a • R.combinatoricsGraphDef_30 f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [polynomial_rings_eq_lem_2366 ha hf, artin_galois_eq_lem_10354]⟩

private def artinGaloisDef_556 (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380) : R.matrixLinearDef_1540 →+* R.W :=
  (algebraMap k L).restrict R.matrixLinearDef_1540 R.W fun _ ha => ha

private theorem artin_galois_eq_lem_2650 :
    R.zmodDef_186.comp (artinGaloisDef_556 R) = (algebraMap coreArithmeticDef_352 MatrixLinearNs380).comp R.polynomialRingsDef_1218 :=
  RingHom.ext fun a => R.prop_fld_214 a

private theorem artin_galois_eq_lem_6734 {x : L} (hx : x ∈ R.W) (p : R.matrixLinearDef_1540[X]) :
    aeval x p = ((p.eval₂ (artinGaloisDef_556 R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem artin_galois_eq_lem_2922 {x : L} (hx : x ∈ R.W) (p : R.matrixLinearDef_1540[X]) :
    R.zmodDef_186 (p.eval₂ (artinGaloisDef_556 R) ⟨x, hx⟩) = aeval (R.combinatoricsGraphDef_30 x) (p.map R.polynomialRingsDef_1218) := by
  rw [hom_eval₂, artin_galois_eq_lem_2650, aeval_def, eval₂_map, artin_galois_mem_lem_762 _ hx]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_744 {x : L} (hx : x ∈ R.W) (p : R.matrixLinearDef_1540[X]) :
    aeval x p ∈ R.W ∧ R.combinatoricsGraphDef_30 (aeval x p) = aeval (R.combinatoricsGraphDef_30 x) (p.map R.polynomialRingsDef_1218) := by
  rw [artin_galois_eq_lem_6734 hx]
  exact ⟨Subtype.prop _, by rw [artin_galois_eq_zero_lem_502, artin_galois_eq_lem_2922]⟩

theorem artin_galois_mem_lem_418 {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.matrixLinearDef_1540[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.combinatoricsGraphDef_30 (aevalAeval x y p) =
      aevalAeval (R.combinatoricsGraphDef_30 x) (R.combinatoricsGraphDef_30 y) (p.map (mapRingHom R.polynomialRingsDef_1218)) := by
  let E : R.matrixLinearDef_1540[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (artinGaloisDef_556 R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.matrixLinearDef_1540[X][X] →ₐ[R.matrixLinearDef_1540] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact artin_galois_eq_lem_6734 hx a
    · simp [E]
  have h2 : R.zmodDef_186.comp E = ((aevalAeval (R.combinatoricsGraphDef_30 x) (R.combinatoricsGraphDef_30 y) :
      coreArithmeticDef_352[X][X] →ₐ[coreArithmeticDef_352] MatrixLinearNs380) : _ →+* MatrixLinearNs380).comp (mapRingHom (mapRingHom R.polynomialRingsDef_1218)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact artin_galois_eq_lem_2922 hx a
    · simp [E, artin_galois_mem_lem_762 _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, artin_galois_eq_zero_lem_502]
  exact congrArg (fun φ : _ →+* MatrixLinearNs380 => φ p) h2

theorem mvpoly_poly_eq_lem_2190 {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.matrixLinearDef_1540) :
    ∃ q : R.matrixLinearDef_1540[X], q.map (algebraMap R.matrixLinearDef_1540 k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.matrixLinearDef_1540 k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem artin_galois_iff_of_submodule_lem_6 {E : Submodule k L} {b : MatrixLinearNs380} :
    b ∈ R.submoduleSubmoduleDef_6 E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.combinatoricsGraphDef_30 f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [polynomial_rings_eq_zero_lem_280, artin_galois_eq_zero_lem_152 hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, polynomial_rings_eq_zero_lem_280⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, h_mem_hyp_3396, rfl⟩ := hb
    obtain ⟨g, h_le_hyp_1368, h_mem_hyp_906, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE h_le_hyp_1368, add_mem h_mem_hyp_3396 h_mem_hyp_906, polynomial_rings_eq_lem_3710 h_mem_hyp_3396 h_mem_hyp_906⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, h_mem_hyp_3396, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.artin_galois_exists_lem_430 c
    exact ⟨a • f, E.smul_mem a hfE, (artin_galois_mem_lem_782 ha h_mem_hyp_3396).1, (artin_galois_mem_lem_782 ha h_mem_hyp_3396).2⟩

theorem artin_galois_iff_of_submodule_lem {E : Submodule k L} {E' : Submodule coreArithmeticDef_352 MatrixLinearNs380} :
    R.submoduleSubmoduleDef_6 E ≤ E' ↔ ∀ f ∈ E, R.combinatoricsGraphDef_30 f ∈ E' := by
  rw [submoduleSubmoduleDef_6, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem artin_galois_eq_lem_1108 {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) :
    R.artinGaloisDef_2 x = 1 :=
  polynomial_rings_iff_of_val_lem_4.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem artin_galois_eq_lem_2104 {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem ArtinGaloisNs1984.core_arithmetic_eq_lem_90 {x : L} (hx : R.ArtinGaloisNs1984 x) : R.ArtinGaloisNs1984 x⁻¹ := by
  have h1 := artin_galois_eq_lem_1108 hx.transcendental
  refine ⟨val_iff_lem_396.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [artin_galois_eq_zero_lem_860]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [artin_galois_eq_zero_lem_860, artin_galois_eq_lem_2104, artin_galois_eq_lem_2104]
    exact hx.finrank_eq

theorem ArtinGaloisNs2934.core_arithmetic_prop_lem_38 {K : Type} [Field K] [Algebra K L] (h : R.ArtinGaloisNs2934 K) : R.ArtinGaloisNs20 := by
  obtain ⟨x, hx⟩ := h.prop_fld_1206
  exact ⟨⟨_, hx⟩, h.finrank_mem_lem_8⟩

theorem ArtinGaloisNs20.artin_galois_eq_lem_9158 (h : R.ArtinGaloisNs20) : R.ArtinGaloisNs2934 L := by
  obtain ⟨x, hx⟩ := h.prop_fld_1206
  refine ⟨⟨x, by simpa using hx⟩, h.finrank_mem_lem_8, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.artin_galois_exists_lem_348 b
  exact subset_adjoin coreArithmeticDef_352 _ ⟨f, by simpa using hf⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
