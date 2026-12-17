import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs289

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_mem_lem_1580 {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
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

theorem submodule_eq_of_alg_hom_comap_lem {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact aux_mem_lem_1580 V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact aux_mem_lem_1580 V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def algHomDef_90 (ρ : ℕ) : aux_sym_5458 F ρ →+ aux_sym_5458 K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem alg_hom_eq_lem_36 {ρ : ℕ} (c : F) (g : aux_sym_5458 F ρ) : algHomDef_90 F K ρ (c • g) = algebraMap F K c • algHomDef_90 F K ρ g :=
  Prod.ext (funext fun j => by simp [algHomDef_90, Algebra.smul_def]) (by simp [algHomDef_90, Algebra.smul_def])

variable (F K) in
def algHomDef_33 : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem alg_hom_eq_lem_209 (c : F) (g : F × F) : algHomDef_33 F K (c • g) = algebraMap F K c • algHomDef_33 F K g :=
  Prod.ext (by simp [algHomDef_33, Algebra.smul_def]) (by simp [algHomDef_33, Algebra.smul_def])

end Map

section AuxNs2194

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem eq_of_finset_lem {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (aux_sym_5458 F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : AuxNs38 P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (aux_sym_5458 F ρ)) := Submodule.subset_span hg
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
    have h4 := (iff_of_finset_lem_49 V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (aux_sym_5458 F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have aux_sym_10106 : π (w, σ) ∈ (Submodule.span V (G : Set (aux_sym_5458 F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at aux_sym_10106
  have h7 : π '' (G : Set (aux_sym_5458 F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at aux_sym_10106
  have h_step_21241 := (iff_of_finset_lem_49 V (G.image Prod.snd) σ).1 aux_sym_10106
  rw [Finset.sup_image] at h_step_21241
  exact le_antisymm h_step_21241 (Finset.sup_le h1)

end AuxNs2194

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs289

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs289

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem alg_hom_of_finset_comap_lem (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    AuxStruct27 (aux_sym_205 (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have aux_sym_8036 : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ aux_sym_8036]
  obtain ⟨a, -, h1, h2⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) s g
  rw [(comap_iff_of_ring_hom_lem_31 V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem aux_lem_28478 (hG : auxDef_10629) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    AuxStruct27 (aux_sym_347 K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [aux_sym_347, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem alg_hom_eq_lem_30 {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    algHomDef_90 F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [alg_hom_eq_lem_36]
  congr 1
  exact Prod.ext (funext fun j => by simp [algHomDef_90, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [algHomDef_90, up])

theorem aux_lem_14912 {ρ : ℕ} (κ : Fin ρ → Ω) (g : aux_sym_5458 F ρ) : aux_sym_7793 κ (algHomDef_90 F K ρ g) = algHomDef_33 F K (aux_sym_7793 κ g) :=
  Prod.ext (by simp [aux_sym_7793, algHomDef_90, algHomDef_33, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem alg_hom_eq_lem_291 {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : algHomDef_33 F K (s • aux_decl_102 a a' φ) = algebraMap F K s • aux_decl_102 A A' (algebraMap F K φ) :=
  Prod.ext (by simp [algHomDef_33, aux_decl_102, (h φ).1, Algebra.smul_def]) (by simp [algHomDef_33, aux_decl_102, (h φ).2, Algebra.smul_def])

end Gen

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs289

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36 AuxNs289
open scoped NNReal Classical Matrix

theorem aux_sym_9109 : auxDef_9046 := by
  intro k aux_sym_3262 hG h_step_14123 h_step_55255 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF aux_sym_1012 hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.aux_lem_18890 hB
  have h_step_12497 : aux_sym_7570 E n d := (hF b₀).adm
  obtain ⟨⟨h_step_17229, -⟩, hH⟩ := h_step_14123 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d h_step_12497
  have hcomap : ∀ (b : aux_sym_3292 L t) (V : ValuationSubring K), AuxNs1608 b.1 V → AuxNs1608 b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : aux_sym_3292 L t) (V : ValuationSubring K), AuxNs1608 b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      AuxStruct27 (aux_sym_10316 K d) V (algebraMap F K u) ∧
      AuxStruct27 (aux_sym_9065 t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      AuxStruct27 (-aux_decl_230 t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      AuxNs38 {v | ν b v ≤ 1} (aux_sym_4847 d) (((aux_sym_7356 d).image (algHomDef_90 F K ρ) : Finset (aux_sym_5458 K ρ)) : Set (aux_sym_5458 K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = aux_sym_178 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = aux_sym_6786 d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * aux_sym_8248 t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, aux_sym_10045, hxV, h_step_45126, heq⟩ := (hF b).aux_sym_3124 _ (hcomap b V hV)
    obtain ⟨-, hgen, aux_sym_5406, -⟩ := hG K V
    have hlast := eq_of_finset_lem h_step_45126
    rw [aux_sym_7356, Finset.sup_image] at hlast
    have aux_sym_10916 : AuxStruct27 (aux_sym_10316 K d) V (algebraMap F K u) := alg_hom_of_finset_comap_lem hG V d (fun i => i.s) hs0 aux_sym_10045
    have aux_sym_3946 : AuxStruct27 (aux_sym_205 (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      alg_hom_of_finset_comap_lem hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, aux_sym_4153, -⟩ := comap_eq_zero_of_ring_hom_finset_lem V (algebraMap F K) E.l fun q => q
    have aux_sym_8265 : AuxStruct27 (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      alg_hom_of_finset_comap_lem hG V E.l (fun q => q) h_step_17229 aux_sym_4153.symm
    have h_step_36891 : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have h_step_31128 : τ ≠ 0 := by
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
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (h_step_36891.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt h_step_36891.2 h))))).symm
    have aux_sym_7642 : AuxStruct27 (aux_sym_347 K t) V (algebraMap F K τ) := (aux_lem_28478 hG V t _).2 hτ
    have h_step_50472 : aux_sym_8248 t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← h_step_50472, ← aux_sym_4153]
      exact heq
    have h_step_28457 := (comap_iff_of_ring_hom_lem_31 V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at h_step_28457
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 h_step_31128
    have g1 : AuxStruct27 (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • aux_sym_347 K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ aux_sym_8265).2.2.2 _ _ ((aux_sym_5406 _ _ E.k).1 aux_sym_7642)).2
    have g2 : AuxStruct27 (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • aux_sym_347 K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), h_step_28457, mul_pow, mul_pow]
      ac_rfl
    have aux_sym_8244 : AuxStruct27 (((3 : ℕ) : ℚ) • aux_sym_9065 t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [aux_sym_9065, smul_smul]
      norm_num
      exact g2
    have aux_sym_8722 := (aux_sym_5406 _ _ 3).2 (by norm_num) aux_sym_8244
    have aux_sym_10718 := ((hgen _ _ aux_sym_10916).2.2.2 _ _ aux_sym_8722).1
    have aux_sym_1654 : AuxStruct27 (aux_decl_230 t K E d) V _ := ((hgen _ _ aux_sym_10718).2.2.2 _ _ aux_sym_3946).2
    have aux_sym_4651 := (hgen _ _ aux_sym_1654).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at aux_sym_4651
    refine ⟨u, x, σ, hu, hx0, hσ, aux_sym_10916, aux_sym_8722, aux_sym_4651, hxV, ?_, hlast.trans rfl, aux_sym_10045, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := h_step_45126
    have h_step_35529 : aux_decl_65 b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, h_step_35529 ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := submodule_eq_of_alg_hom_comap_lem V (algHomDef_90 F K ρ) alg_hom_eq_lem_36 hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, h_step_35529]
    simp only [alg_hom_eq_lem_30, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (aux_sym_7356 d).image (algHomDef_90 F K ρ), ⟨aux_sym_1012, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (aux_sym_3262.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, aux_sym_10862, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have aux_sym_421 := (hgen _ _ aux_sym_10862).2.1
    rw [neg_neg] at aux_sym_421
    have aux_sym_6589 := ((hgen _ _ aux_sym_421).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, aux_sym_6589, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, aux_sym_10916, aux_sym_8722, aux_sym_10862, hxV, h_step_45126, -⟩ := key b V hV
    refine ⟨_, _, _, aux_sym_10916, aux_sym_8722, aux_sym_10862, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact h_step_45126
  · refine aux_lem_21580 (h_step_55255 L Ω F t hB hg ρ r E η ξ hE n d h_step_12497) fun b hb V hV => ?_
    obtain ⟨h_step_20926, h_step_15653, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, aux_sym_10862, -, -, hsg, aux_sym_10045, heq⟩ := key b V hV
    have h_step_50071 : aux_sym_8248 t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have aux_sym_5944 : aux_sym_178 d (V.comap (algebraMap F K)) ^ 3 * aux_sym_8248 t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_step_15653) h_step_50071
    rw [hsg, map_mul, mul_pow, aux_sym_10045, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ aux_sym_5944 (heq.symm.trans (one_mul _).symm)
    have h_step_40860 := (comap_iff_of_ring_hom_lem_31 V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at h_step_40860
    obtain ⟨-, hgen, aux_sym_5406, -⟩ := hG K V
    have aux_sym_421 := (hgen _ _ aux_sym_10862).2.1
    rw [neg_neg] at aux_sym_421
    have aux_sym_9160 : AuxStruct27 (((3 : ℕ) : ℚ) • aux_decl_230 t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((aux_sym_5406 _ _ 3).1 aux_sym_421)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, h_step_40860, map_one, inv_one]
    exact (aux_sym_5406 _ _ 3).2 (by norm_num) aux_sym_9160
  · refine ⟨(d.image AuxNs5020.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (aux_sym_3262.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, aux_sym_10916, -, -, -, -, -, aux_sym_10045, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have aux_sym_6589 := ((hgen _ _ aux_sym_10916).2.2.1 u').1 hu'
    obtain ⟨aux_sym_6713, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have aux_sym_5417 := (hF b).log _ (hcomap b V hb) i hi
    have hm := aux_mem_lem_1580 V (algHomDef_33 F K) alg_hom_eq_lem_209 aux_sym_5417
    rw [aux_lem_14912]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [alg_hom_eq_lem_291 hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [aux_sym_6589]
      refine (comap_iff_of_ring_hom_lem_28 V (algebraMap F K) _ _).1 ?_
      rw [aux_sym_10045]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (aux_lem_474 V hu0).1 hle
    have he : algebraMap F K i'.s • aux_decl_102 A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • aux_decl_102 A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact aux_lem_24988 hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end aux_sym_5167.AuxNs6225.AuxNs18
