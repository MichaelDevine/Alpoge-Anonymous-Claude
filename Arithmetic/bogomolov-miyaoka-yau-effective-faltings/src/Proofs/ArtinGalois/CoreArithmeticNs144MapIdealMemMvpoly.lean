import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.CoreArithmeticNs144

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem ideal_mem_of_mvpoly_poly_lem_50 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem submodule_eq_lem_366 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact ideal_mem_of_mvpoly_poly_lem_50 V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact ideal_mem_of_mvpoly_poly_lem_50 V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def artinGaloisDef_578 (ρ : ℕ) : IsMultiplicativeSpectrumPoint F ρ →+ IsMultiplicativeSpectrumPoint K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem artin_galois_eq_lem_834 {ρ : ℕ} (c : F) (g : IsMultiplicativeSpectrumPoint F ρ) : artinGaloisDef_578 F K ρ (c • g) = algebraMap F K c • artinGaloisDef_578 F K ρ g :=
  Prod.ext (funext fun j => by simp [artinGaloisDef_578, Algebra.smul_def]) (by simp [artinGaloisDef_578, Algebra.smul_def])

variable (F K) in
def artinGaloisDef_214 : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem val_eq_lem_244 (c : F) (g : F × F) : artinGaloisDef_214 F K (c • g) = algebraMap F K c • artinGaloisDef_214 F K g :=
  Prod.ext (by simp [artinGaloisDef_214, Algebra.smul_def]) (by simp [artinGaloisDef_214, Algebra.smul_def])

end Map

section CombinatoricsGraphNs314

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem val_eq_lem_2 {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (IsMultiplicativeSpectrumPoint F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : WittSubspaceNs8 P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (IsMultiplicativeSpectrumPoint F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (val_iff_lem_346 V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (IsMultiplicativeSpectrumPoint F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have core_arithmetic_eq_lem_23628 : π (w, σ) ∈ (Submodule.span V (G : Set (IsMultiplicativeSpectrumPoint F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at core_arithmetic_eq_lem_23628
  have h7 : π '' (G : Set (IsMultiplicativeSpectrumPoint F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at core_arithmetic_eq_lem_23628
  have h_dvd_hyp_98 := (val_iff_lem_346 V (G.image Prod.snd) σ).1 core_arithmetic_eq_lem_23628
  rw [Finset.sup_image] at h_dvd_hyp_98
  exact le_antisymm h_dvd_hyp_98 (Finset.sup_le h1)

end CombinatoricsGraphNs314

end Arithmetic2.Parshin.ArtinGaloisNs2.CoreArithmeticNs144

namespace Arithmetic2.Parshin.ArtinGaloisNs2.CoreArithmeticNs144

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem artin_galois_eq_of_val_lem_20 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    GeneralPosition (IsSubmoduleIffPred (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have coeff_ne_zero_of_val_lem : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ coeff_ne_zero_of_val_lem]
  obtain ⟨a, -, h1, h2⟩ := val_exists_lem_154 V (algebraMap F K) s g
  rw [(val_iff_lem_466 V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem matrix_linear_prop_of_val_lem_20 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    GeneralPosition (convex_measure_eq_lem_120 K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [convex_measure_eq_lem_120, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem artin_galois_eq_lem_640 {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    artinGaloisDef_578 F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [artin_galois_eq_lem_834]
  congr 1
  exact Prod.ext (funext fun j => by simp [artinGaloisDef_578, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [artinGaloisDef_578, up])

theorem mvpoly_poly_eq_lem_1212 {ρ : ℕ} (κ : Fin ρ → Ω) (g : IsMultiplicativeSpectrumPoint F ρ) : rho κ (artinGaloisDef_578 F K ρ g) = artinGaloisDef_214 F K (rho κ g) :=
  Prod.ext (by simp [rho, artinGaloisDef_578, artinGaloisDef_214, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem artin_galois_eq_lem_7574 {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : artinGaloisDef_214 F K (s • matrixDef_2 a a' φ) = algebraMap F K s • matrixDef_2 A A' (algebraMap F K φ) :=
  Prod.ext (by simp [artinGaloisDef_214, matrixDef_2, (h φ).1, Algebra.smul_def]) (by simp [artinGaloisDef_214, matrixDef_2, (h φ).2, Algebra.smul_def])

end Gen

end Arithmetic2.Parshin.ArtinGaloisNs2.CoreArithmeticNs144

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12 CoreArithmeticNs144
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388 := by
  intro k abs_exists_lem_148 hG h_step_hyp_16000 h_le_hyp_15198 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF combinatoricsGraphDef_90 hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 hB
  have h_step_hyp_14174 : ConvexMeasureNs1540 E n d := (hF b₀).adm
  obtain ⟨⟨h_ne_zero_hyp_608, -⟩, hH⟩ := h_step_hyp_16000 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d h_step_hyp_14174
  have hcomap : ∀ (b : ArtinGaloisDefsNs6 L t) (V : ValuationSubring K), MatrixLinearNs622 b.1 V → MatrixLinearNs622 b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : ArtinGaloisDefsNs6 L t) (V : ValuationSubring K), MatrixLinearNs622 b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      GeneralPosition (cont_deriv_norm_eq_lem_4 K d) V (algebraMap F K u) ∧
      GeneralPosition (artinGaloisDef_1328 t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      GeneralPosition (-artinGaloisDef_34 t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      WittSubspaceNs8 {v | ν b v ≤ 1} (sum_eq_lem_1098 d) (((subsetLogPrice d).image (artinGaloisDef_578 F K ρ) : Finset (IsMultiplicativeSpectrumPoint K ρ)) : Set (IsMultiplicativeSpectrumPoint K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = sumDef_8 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = mvpoly_poly_ideal_mem_lem_34 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * absDef_436 t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, artin_galois_eq_lem_9628, hxV, h_coeff_eq_hyp_48, heq⟩ := (hF b).coreArithmeticDef_826 _ (hcomap b V hV)
    obtain ⟨-, hgen, deriv_coeff_nat_deg_le_lem_6, -⟩ := hG K V
    have hlast := val_eq_lem_2 h_coeff_eq_hyp_48
    rw [subsetLogPrice, Finset.sup_image] at hlast
    have coreArithmeticDef_2922 : GeneralPosition (cont_deriv_norm_eq_lem_4 K d) V (algebraMap F K u) := artin_galois_eq_of_val_lem_20 hG V d (fun i => i.s) hs0 artin_galois_eq_lem_9628
    have matrix_linear_mem_lem_962 : GeneralPosition (IsSubmoduleIffPred (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      artin_galois_eq_of_val_lem_20 hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, polynomial_rings_lt_lem_106, -⟩ := val_exists_lem_154 V (algebraMap F K) E.l fun q => q
    have convexMeasureDef_662 : GeneralPosition (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      artin_galois_eq_of_val_lem_20 hG V E.l (fun q => q) h_ne_zero_hyp_608 polynomial_rings_lt_lem_106.symm
    have h_ne_hyp_304 : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have h_le_hyp_8702 : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (h_ne_hyp_304.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt h_ne_hyp_304.2 h))))).symm
    have artinGaloisDef_1138 : GeneralPosition (convex_measure_eq_lem_120 K t) V (algebraMap F K τ) := (matrix_linear_prop_of_val_lem_20 hG V t _).2 hτ
    have h_step_hyp_57022 : absDef_436 t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← h_step_hyp_57022, ← polynomial_rings_lt_lem_106]
      exact heq
    have h_step_hyp_32274 := (val_iff_lem_466 V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at h_step_hyp_32274
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 h_le_hyp_8702
    have g1 : GeneralPosition (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • convex_measure_eq_lem_120 K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ convexMeasureDef_662).2.2.2 _ _ ((deriv_coeff_nat_deg_le_lem_6 _ _ E.k).1 artinGaloisDef_1138)).2
    have g2 : GeneralPosition (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • convex_measure_eq_lem_120 K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), h_step_hyp_32274, mul_pow, mul_pow]
      ac_rfl
    have coreArithmeticDef_2204 : GeneralPosition (((3 : ℕ) : ℚ) • artinGaloisDef_1328 t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [artinGaloisDef_1328, smul_smul]
      norm_num
      exact g2
    have contDef_50 := (deriv_coeff_nat_deg_le_lem_6 _ _ 3).2 (by norm_num) coreArithmeticDef_2204
    have artin_galois_eq_lem_10278 := ((hgen _ _ coreArithmeticDef_2922).2.2.2 _ _ contDef_50).1
    have artin_galois_eq_lem_1364 : GeneralPosition (artinGaloisDef_34 t K E d) V _ := ((hgen _ _ artin_galois_eq_lem_10278).2.2.2 _ _ matrix_linear_mem_lem_962).2
    have artin_galois_eq_lem_4184 := (hgen _ _ artin_galois_eq_lem_1364).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at artin_galois_eq_lem_4184
    refine ⟨u, x, σ, hu, hx0, hσ, coreArithmeticDef_2922, contDef_50, artin_galois_eq_lem_4184, hxV, ?_, hlast.trans rfl, artin_galois_eq_lem_9628, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := h_coeff_eq_hyp_48
    have h_step_hyp_40244 : core_arithmetic_mem_lem_4 b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, h_step_hyp_40244 ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := submodule_eq_lem_366 V (artinGaloisDef_578 F K ρ) artin_galois_eq_lem_834 hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, h_step_hyp_40244]
    simp only [artin_galois_eq_lem_640, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (subsetLogPrice d).image (artinGaloisDef_578 F K ρ), ⟨combinatoricsGraphDef_90, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (abs_exists_lem_148.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, diffOnDiffProdDef, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have matrix_linear_eq_lem_266 := (hgen _ _ diffOnDiffProdDef).2.1
    rw [neg_neg] at matrix_linear_eq_lem_266
    have core_arithmetic_eq_lem_15176 := ((hgen _ _ matrix_linear_eq_lem_266).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, core_arithmetic_eq_lem_15176, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, coreArithmeticDef_2922, contDef_50, diffOnDiffProdDef, hxV, h_coeff_eq_hyp_48, -⟩ := key b V hV
    refine ⟨_, _, _, coreArithmeticDef_2922, contDef_50, diffOnDiffProdDef, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact h_coeff_eq_hyp_48
  · refine matrix_linear_eq_lem_9138 (h_le_hyp_15198 L Ω F t hB hg ρ r E η ξ hE n d h_step_hyp_14174) fun b hb V hV => ?_
    obtain ⟨h_le_hyp_5824, h_nat_deg_ne_zero_hyp_2, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, diffOnDiffProdDef, -, -, hsg, artin_galois_eq_lem_9628, heq⟩ := key b V hV
    have h_step_hyp_56574 : absDef_436 t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have IsConvexMeasureExistsPred82 : sumDef_8 d (V.comap (algebraMap F K)) ^ 3 * absDef_436 t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_nat_deg_ne_zero_hyp_2) h_step_hyp_56574
    rw [hsg, map_mul, mul_pow, artin_galois_eq_lem_9628, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ IsConvexMeasureExistsPred82 (heq.symm.trans (one_mul _).symm)
    have h_le_hyp_11388 := (val_iff_lem_466 V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at h_le_hyp_11388
    obtain ⟨-, hgen, deriv_coeff_nat_deg_le_lem_6, -⟩ := hG K V
    have matrix_linear_eq_lem_266 := (hgen _ _ diffOnDiffProdDef).2.1
    rw [neg_neg] at matrix_linear_eq_lem_266
    have matrix_linear_eq_lem_11610 : GeneralPosition (((3 : ℕ) : ℚ) • artinGaloisDef_34 t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((deriv_coeff_nat_deg_le_lem_6 _ _ 3).1 matrix_linear_eq_lem_266)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, h_le_hyp_11388, map_one, inv_one]
    exact (deriv_coeff_nat_deg_le_lem_6 _ _ 3).2 (by norm_num) matrix_linear_eq_lem_11610
  · refine ⟨(d.image MatrixLinearBaseNs.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (abs_exists_lem_148.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, coreArithmeticDef_2922, -, -, -, -, -, artin_galois_eq_lem_9628, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have core_arithmetic_eq_lem_15176 := ((hgen _ _ coreArithmeticDef_2922).2.2.1 u').1 hu'
    obtain ⟨matrixLinearDef_936, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have diff_on_diff_exists_lem_8 := (hF b).log _ (hcomap b V hb) i hi
    have hm := ideal_mem_of_mvpoly_poly_lem_50 V (artinGaloisDef_214 F K) val_eq_lem_244 diff_on_diff_exists_lem_8
    rw [mvpoly_poly_eq_lem_1212]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [artin_galois_eq_lem_7574 hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [core_arithmetic_eq_lem_15176]
      refine (val_iff_lem_416 V (algebraMap F K) _ _).1 ?_
      rw [artin_galois_eq_lem_9628]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (val_le_lem_4 V hu0).1 hle
    have he : algebraMap F K i'.s • matrixDef_2 A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • matrixDef_2 A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact matrix_linear_mem_lem_2108 hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end Arithmetic2.Parshin.ArtinGaloisNs2
