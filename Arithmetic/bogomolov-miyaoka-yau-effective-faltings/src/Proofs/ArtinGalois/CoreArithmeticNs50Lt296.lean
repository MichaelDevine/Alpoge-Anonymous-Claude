import Proofs.ArtinGalois.ArtinGaloisNs1330ArtinGaloisMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
namespace ArtinGaloisNs1330
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {m : ℕ}
  {Q : Fin m → CoreArithmeticNs226 K L} {R : Subring K} {c : ComplexAnalyticNs64 K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [CoreArithmeticNs2252 K L] in
theorem val_lt_lem_296 {U : ValuationSubring L} (h : WittSubspaceWeightNs2 W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem val_iff_lem_344 {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem absDef_24 (h : CoreArithmeticStruct192) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.CoreArithmeticNs3170 W.toSubring Q) (zmodZmodDef_114 : c.z ∈ tendsto_eq_lem_112 W.toSubring c.φ)
    (lc : tendsto_eq_lem_112 W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (matrixLinearDef_184 : WittSubspaceWeightNs2 W U) (h_mem_hyp_3736 : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.coeff_tot_deg_le_of_abs_lem Q) < 1 ↔ ∃ j, core_arithmetic_eq_lem_236 W f U = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) := by
  have lw := h.val_fld_5898 K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have h_eq_hyp_106 : tendsto_eq_lem_112 W.toSubring c.φ ≤ U.toSubring := artin_galois_le_lem_1992 (fun a m => (matrixLinearDef_184 a).2 m) h_mem_hyp_3736
  have artinGaloisDef_92 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ tendsto_eq_lem_112 W.toSubring c.φ := fun a m => artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 m)
  have h_mem_hyp_1896 : c.φ ∈ tendsto_eq_lem_112 W.toSubring c.φ := artin_galois_le_lem_1586 (witt_subspace_mem_lem_370 rfl)
  have hB : c.val c.h ∈ tendsto_eq_lem_112 W.toSubring c.φ := artin_galois_mem_lem_720 artinGaloisDef_92 h_mem_hyp_1896 zmodZmodDef_114 fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.core_arithmetic_eq_lem_14220 = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have sum_ne_zero_of_abs_lem : ∀ j y, (Q j).1 y ≤ 1 → (SchemesCurvesStruct118 W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).schemes_curves_le_lem_178 l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).artin_galois_iff_lem_356 this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.core_arithmetic_eq_lem_14220 = some j := Option.ne_none_iff_exists'.1 fun e => by simp [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, e] at l
    obtain ⟨sum_ne_zero_lem_32, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have h_le_hyp_6934 : c.ring W.toSubring ≤ U.toSubring := artin_galois_mem_lem_880 (fun a m => (matrixLinearDef_184 a).2 m) h_mem_hyp_3736 (h_eq_hyp_106 zmodZmodDef_114) (val_sum_le_lem_20 U hh)
    have h_le_hyp_7556 : c.ring W.toSubring ≤ (SchemesCurvesStruct118 W (Q j)).toSubring := ideal_eventually_lem.2 ⟨fun a m => (sum_ne_zero_lem_32 a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, matrix_linear_eq_lem_13958, -, -, ha⟩ := h.mvpolyPolyDef_1234 K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (SchemesCurvesStruct118 W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (h_le_hyp_7556 m)
      obtain ⟨b, artin_galois_le_lem_2990⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (core_arithmetic_iff_lem_466 w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ coeff_exists_lem_102.1) (r _ coeff_exists_lem_102.2.2)))
        exact (Q j).schemes_curves_le_lem_178 l')
      have artin_galois_le_lem_2990 : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val artin_galois_le_lem_2990
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← artin_galois_le_lem_2990, map_mul, matrix_linear_eq_lem_13958]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (h_le_hyp_6934 b.2))).trans_lt l
      rw [val_iff_lem_72 U (h_le_hyp_6934 m), val_iff_lem_72 _ (h_le_hyp_7556 m), val_iff_lem_344 U this, val_iff_lem_344 _ (sum_ne_zero_of_abs_lem j y l'), val_lt_lem_296 matrixLinearDef_184,
        val_lt_lem_296 sum_ne_zero_lem_32]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U matrixLinearDef_184).1 _ hφ h_mem_hyp_3736, (lw _ sum_ne_zero_lem_32).1 _ hφ (h_le_hyp_7556 coeff_exists_lem_102.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨sum_ne_zero_lem_32, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ tendsto_eq_lem_112 W.toSubring c.φ, y ∈ core_arithmetic_eq_lem_236 W f U := fun y m =>
      ((lw U matrixLinearDef_184).1 _ hφ h_mem_hyp_3736 y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ core_arithmetic_eq_lem_236 W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ sum_ne_zero_lem_32).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ h_mem_hyp_1896)
    have em := on j φQ.1 (le _ ((lw U matrixLinearDef_184).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.coeff_tot_deg_le_of_abs_lem Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem, em]]
    exact (((lw _ sum_ne_zero_lem_32).2.2.2.2.2.2.2.1 U matrixLinearDef_184).1 e.symm _ (e ▸ lo _ (sub_mem h_mem_hyp_1896 (artinGaloisDef_92 _ φQ.2)))).2 (sum_ne_zero_of_abs_lem j _ φQ.1)

theorem inj (h : CoreArithmeticStruct192) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : Comp2 L W} (hV : tot_deg_sum_prod_exists_lem W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = tendsto_eq_lem_112 W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.PolynomialRingsStruct14)
    (hi : ∀ a, i (r a) = V.zmodZmodDef (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.PolynomialRingsStruct14)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.zmodZmodDef y) : Function.Injective Λ := by
  have matrix_linear_iff_lem_784 : V ∈ tot_deg_sum_prod_exists_lem W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ matrix_linear_iff_lem_784).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V matrix_linear_iff_lem_784
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have artin_galois_eq_of_matrix_lem : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.zmodZmodDef (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.zmod_le_lem_74 ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.zmod_le_lem_42 (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := artin_galois_eq_of_matrix_lem t
  rw [eq, V.coeff_iff_lem_18 (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have h_ne_zero_hyp_606 := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (val_lt_lem_296 V.above a).1 (ha ▸ ht)
  have convexMeasureDef_756 := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ h_ne_zero_hyp_606, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, convexMeasureDef_756⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [h_ne_zero_hyp_606]))
  have abelianHeightsDef_526 : r ⟨a, convexMeasureDef_756⟩ = 0 := i.injective (by rw [hi, map_zero, V.coeff_iff_lem_18 ((V.above a).2 convexMeasureDef_756), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, abelianHeightsDef_526, zero_tmul, zero_mul]

end ArtinGaloisNs1330
open ArtinGaloisNs1330 ArtinGaloisNs1868.V IsLocalRing

theorem artin_galois_eq_lem_7976 (h : CoreArithmeticStruct192) : ArtinGaloisNs1770 := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, complexAnalyticDef_134⟩ := (h.MatrixLinearNs2798 K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.CoreArithmeticNs3170 R Q d k → c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b → Δ.ring R b ≤ c.ring R := fun g m =>
    ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_iff_lem_466, Set.range_subset_iff.2 (g.artin_galois_eq_lem_7100 _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun TensorLiouvilleNs142 matrix_linear_le_lem_2338 V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact artin_galois_prop_lem_1158 h (g'.artin_galois_eq_lem_7100 b c m).2.1 ((g'.artin_galois_eq_lem_7100 b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => TensorLiouvilleNs142 (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, tot_deg_sum_prod_exists_lem W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have matrix_linear_iff_lem_784 : ∀ b, V ∈ tot_deg_sum_prod_exists_lem W (Δ.φ b) := fun b => hV' b ▸ rfl
  have h_le_hyp_10052 : ∀ b, Δ.ring R b ≤ tendsto_eq_lem_112 W.toSubring (Δ.φ b) := fun b => can b ▸ matrix_linear_eq_lem_1564 TensorLiouvilleNs142 subset_rfl
  have le' : ∀ b, tendsto_eq_lem_112 W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => artin_galois_le_lem_1992 (fun a m => (V.above a).2 m) (matrix_linear_iff_lem_784 b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (h_le_hyp_10052 b).trans (le' b)
  have polynomial_rings_eq_lem_1896 : Δ.f ∈ V.V := (matrix_linear_iff_lem_784 false).1
  have tr := fun b => (mv _).1 (matrix_linear_iff_lem_784 b)
  have ex : ∀ b, (if b = true then (V.zmodZmodDef Δ.f)⁻¹ else V.zmodZmodDef Δ.f) = V.zmodZmodDef (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.core_arithmetic_ne_zero_lem_542 (V.val_iff_lem_198.1 (artin_galois_ne_zero_lem_768 (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.φ = Δ.φ b ∧ c.CoreArithmeticNs3170 W.toSubring Q ∧ c.z ∈ tendsto_eq_lem_112 W.toSubring (Δ.φ b) ∧
      tendsto_eq_lem_112 W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.IsSmooth W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := matrix_linear_le_lem_2338 b c m
    exact ⟨(g'.artin_galois_eq_lem_7100 b c m).1, (g'.artin_galois_eq_lem_7100 b c m).2.1, can b ▸ (g'.artin_galois_eq_lem_7100 b c m).2.2.1, can b ▸ lc g' m,
      a, matrix_linear_eq_lem_1564 TensorLiouvilleNs142 subset_rfl ha, a', matrix_linear_eq_lem_1564 TensorLiouvilleNs142 subset_rfl ha', e⟩
  have h_eq_hyp_106 : ∀ b P, P.1 (V.zmodZmodDef (Δ.φ b)) ≤ 1 → tendsto_eq_lem_112 W.toSubring (Δ.φ b) ≤ (MatrixLinearNs118.ring ⟨V, P⟩).toSubring :=
    fun b P l => artin_galois_le_lem_1992 (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(matrix_linear_iff_lem_784 b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion TensorLiouvilleNs142), fun b => IsArtinGaloisLePred192 V (le b), V.zmodZmodDef Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O artin_galois_eq_lem_8148 matrix_linear_eq_lem_13958 matrix_linear_eventually_lem_124 val_mem_fld h1 => ?_⟩⟩
  · rw [val_iff_lem_110]; exact V.val_iff_lem_208 ⟨a, TensorLiouvilleNs142 a.2⟩
  · rw [val_iff_lem_110, val_iff_lem_110, e, V.zmod_le_lem_74 (le _ y'.2) (pow_mem polynomial_rings_eq_lem_1896 n), V.abs_sum_le_lem_66 polynomial_rings_eq_lem_1896]
  · rw [ex]
    refine le_antisymm (ideal_eventually_lem.2 ⟨fun a m => artin_galois_le_lem_1586 (core_arithmetic_iff_lem_466 m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [val_iff_lem_110]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (h_eq_hyp_106 b P l (h_le_hyp_10052 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := mvpoly_poly_abs_eq_lem V h hW (matrix_linear_iff_lem_784 b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (IsArtinGaloisLePred192 V (le b)))).comap
          (residue V.V)).map V.V.subtype := ideal_eventually_lem.2 ⟨fun a m => ⟨V.IsTensorLiouvilleEqPred10 ⟨a, m⟩,
            core_arithmetic_iff_lem_466 (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (witt_subspace_mem_lem_370 m)⟩, witt_subspace_mem_lem_370 ⟨⟨y, witt_subspace_mem_lem_370 m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.core_arithmetic_eq_zero_lem_1006 y' ▸ m'
  · let _ := (Subring.inclusion TensorLiouvilleNs142).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion TensorLiouvilleNs142)).toAlgebra
    obtain ⟨e, he⟩ := complexAnalyticDef_134 R W.toSubring g TensorLiouvilleNs142 (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.val_iff_lem_208 ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, val_iff_lem_110]
  · obtain ⟨h_step_hyp_38766, gc, zmodZmodDef_114, l, -⟩ := ch b c m
    rw [ex] at val_mem_fld
    rw [val_iff_lem_110] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, matrix_linear_eq_lem_13958] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.coeff_iff_lem_18 (matrix_linear_eq_lem_13958 ▸ le b a.2), ComplexAnalyticNs64.coeff_tot_deg_le_of_abs_lem] at l
        cases e : c.core_arithmetic_eq_lem_14220 with
        | none => simp [e] at l
        | some j => rw [e, h_step_hyp_38766] at l; exact l.not_ge ((matrix_linear_iff_lem_784 b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (artin_galois_ne_zero_lem_720 P))] at this
        exact this.not_gt (artin_galois_ne_zero_lem_778 P)
    obtain ⟨P, hP⟩ := coeff_exists_of_nat_deg_lem_2 O top matrix_linear_eventually_lem_124
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨matrixLinearDef_184, hU⟩ := hb' ⟨V, P⟩
    have := absDef_24 h hW g.tr (by rw [h_step_hyp_38766]; cases b <;> simp [SchemesCurvesNs262.φ]) gc (h_step_hyp_38766 ▸ zmodZmodDef_114) (h_step_hyp_38766 ▸ l) matrixLinearDef_184
      (h_step_hyp_38766 ▸ (hU _).2.1.2 ⟨(matrix_linear_iff_lem_784 b).1, val_mem_fld⟩) (artin_galois_eq_lem_8148 ▸ (val_iff_lem_72 _ (h_eq_hyp_106 b P val_mem_fld (h_le_hyp_10052 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← matrix_linear_eq_lem_13958, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := CoreArithmeticNs226.artin_galois_iff_lem_710 fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end Arithmetic2.CoreArithmeticNs50
