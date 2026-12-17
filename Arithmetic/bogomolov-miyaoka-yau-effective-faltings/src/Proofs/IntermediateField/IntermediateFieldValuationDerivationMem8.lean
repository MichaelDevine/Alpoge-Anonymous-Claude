import Proofs.General.AuxDefs35

noncomputable section

namespace aux_sym_5167.AuxNs2369



namespace AuxNs1012
open aux_sym_7962 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem aux_lem_590 {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ pluriformsOn_2 F m (W : Set K)) : w • ω ∈ pluriformsOn_2 F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem aux_lem_533 (m : ℕ) (t s : K) :
    s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem aux_mem_lem_2736 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem aux_eq_lem_4140 (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem alg_hom_eq_lem_399 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  aux_eq_lem_4140 W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem alg_hom_lem_167 (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regularOff_2 j) F⸨X⸩ :=
  Submodule.span (regularOff_2 j) (Set.range fun a : Fin m → regularOff_2 j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem laurent_submodule_mem_of_alg_hom_lem (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regularOff_2 j)
      (Set.range fun a : regularOff_2 j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (laurent_submodule_mem_of_alg_hom_lem j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem laurent_eq_of_alg_hom_subalgebra_lem_2 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regularOff_2 j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (aux_sym_5406 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • aux_decl_196 F m (D F K t))
    (W : ValuationSubring K) (h_step_28865 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf aux_sym_4852 using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← aux_sym_4852 i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← aux_sym_5406 d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => h_step_28865 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, aux_sym_4852⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← aux_sym_4852, map_mul, mul_assoc]
    · rw [mul_smul]; exact aux_lem_590 W (h_step_28865 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem laurent_eq_of_alg_hom_subalgebra_lem (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regularOff_2 j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (aux_sym_5406 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • aux_decl_196 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • aux_decl_196 F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (aux_decl_196 F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • aux_decl_196 F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ pluriformsOn_2 F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, aux_sym_6589, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, aux_sym_6589, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, h_step_51792, hscv, h_step_42767⟩ := hloc c hc
    choose aux_sym_6786 h_step_7010 hsuv h_step_44517 using fun i => hloc (u i) (hu i)
    have h_step_52613 : (∏ i, aux_sym_6786 i) ∈ R := Subalgebra.prod_mem R fun i _ => h_step_7010 i
    set aux_sym_3389 := sc * ∏ i, aux_sym_6786 i with aux_sym_989
    have h_step_22801 : aux_sym_3389 ∈ R := R.mul_mem h_step_51792 h_step_52613
    have h_step_20722 : W.valuation aux_sym_3389 = 1 := by
      rw [aux_sym_989, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have h_step_56200 : aux_sym_3389 * c ∈ R := by
      rw [aux_sym_989, mul_right_comm]; exact R.mul_mem h_step_42767 h_step_52613
    have h_step_42931 : ∀ i, aux_sym_3389 * u i ∈ R := by
      intro i
      rw [aux_sym_989, ← Finset.mul_prod_erase Finset.univ aux_sym_6786 (Finset.mem_univ i)]
      have : sc * (aux_sym_6786 i * ∏ k ∈ Finset.univ.erase i, aux_sym_6786 k) * u i =
          (aux_sym_6786 i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, aux_sym_6786 k) := by ring
      rw [this]
      exact R.mul_mem (h_step_44517 i) (R.mul_mem h_step_51792 (Subalgebra.prod_mem R fun k _ => h_step_7010 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep aux_sym_3389
    choose aux_sym_1143 aux_sym_5070 using fun i => hsep (aux_sym_3389 * u i)
    have hrel : ∀ i, aux_sym_3389 ^ 2 * d i = aux_sym_3389 * aux_sym_1143 i - aux_sym_3389 * u i * e0 := by
      intro i
      have h1 : D F K (aux_sym_3389 * u i) = (aux_sym_3389 * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((aux_sym_5070 i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • aux_decl_196 F m (D F K t) := by
        simp_rw [hd]; rw [aux_sym_5406, smul_smul]
      rw [this, he]
    refine ⟨aux_sym_3389 * aux_sym_3389 ^ (2 * m), R.mul_mem h_step_22801 (R.pow_mem h_step_22801 _), by
      rw [map_mul, map_pow, h_step_20722, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (aux_sym_3389 ^ 2 * d i) * dt ∈ Submodule.span (regularOff_2 j)
        (Set.range fun a : regularOff_2 j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (aux_sym_3389 ^ 2 * d i) * dt =
          (⟨j aux_sym_3389, hRA _ h_step_22801⟩ : regularOff_2 j) • LaurentSeries.derivative F (j (aux_sym_3389 * u i)) -
          (⟨j (aux_sym_3389 * u i), hRA _ (h_step_42931 i)⟩ : regularOff_2 j) • LaurentSeries.derivative F (j aux_sym_3389) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (aux_sym_5070 i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (h_step_42931 i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ h_step_22801⟩, rfl⟩))
    have aux_sym_8200 := laurent_submodule_mem_of_alg_hom_lem j m _ hfac
    have : j (aux_sym_3389 * aux_sym_3389 ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (aux_sym_3389 * c), hRA _ h_step_56200⟩ : regularOff_2 j) • ∏ i : Fin m, j (aux_sym_3389 ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ aux_sym_8200
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨aux_sym_8407, hb1, hv1, h1⟩ := hx
    obtain ⟨aux_sym_6691, hb2, aux_sym_3543, h2⟩ := hy
    refine ⟨aux_sym_8407 * aux_sym_6691, R.mul_mem hb1 hb2, by rw [map_mul, hv1, aux_sym_3543, one_mul], ?_⟩
    have : j (aux_sym_8407 * aux_sym_6691 * e.symm (x + y)) * dt ^ m =
        (⟨j aux_sym_6691, hRA _ hb2⟩ : regularOff_2 j) • (j (aux_sym_8407 * e.symm x) * dt ^ m) +
        (⟨j aux_sym_8407, hRA _ hb1⟩ : regularOff_2 j) • (j (aux_sym_6691 * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, aux_sym_6589, h⟩ := hx
    refine ⟨b, hb, aux_sym_6589, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regularOff_2 j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem eq_zero_of_alg_hom_subalgebra_lem (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (aux_sym_3171 : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (h_step_26868 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (h_step_9392 : IsCoatom W) (aux_sym_8036 : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply aux_sym_8036
  have h_step_33053 : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (aux_sym_3171 (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, h_step_25814, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, h_step_25814⟩ ≠ 0 := fun h0 => hcon ⟨b, h_step_25814⟩ h0 hbv
    have hav := alg_hom_eq_lem_399 P' aux_sym_3171 ha
    have h_step_29513 : P'.valuation b = 1 := by
      have h := hP' ⟨b, h_step_25814⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (h_step_33053 ⟨_, hbg⟩) (aux_mem_lem_2736 P' h_step_29513)
  exact ((h_step_9392.le_iff.1 hle).resolve_left h_step_26868).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem aux_sym_382 (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ aux_sym_5167.aux_sym_7962.Field.laurentAlgHomDef_5 j f)
    (hA : ∀ y, y ∈ regularOff_2 j ↔ ∃ f, aux_sym_5167.aux_sym_7962.Field.laurentAlgHomDef_5 j f ∧ j f = y)
    (aux_sym_3171 : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, aux_sym_5167.aux_sym_7962.Field.laurentAlgHomDef_5 j y ∧ (j y).order < 0)
    (h_step_30850 : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (h_step_12597 : ∃ aux_sym_5737 : ValuationSubring K, Over F aux_sym_5737 ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ aux_sym_5737)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (aux_sym_5406 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • aux_decl_196 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • aux_decl_196 F m (D F K t))
    (hreg : ∀ s : K, s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regularOff_2 j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff_2 j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    IsPolarForm2 m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • aux_decl_196 F m (D F K t) ∈ pluriformsOn_2 F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regularOff_2 j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regularOff_2 j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regularOff_2 j := (j.comp R.val).codRestrict (regularOff_2 j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regularOff_2 j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have h_step_30040 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have h_step_33053 : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (h_step_30040 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, h_step_5338, h_step_15764⟩ := hy
  have hyR : y ∈ R := (hR y).2 h_step_5338
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := alg_hom_lem_167 (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd h_step_15764 (not_lt.2 this)
  have h_step_41164 : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := h_step_30040 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      aux_eq_lem_4140 _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have h_step_14177 : Function.Injective j := j.toRingHom.injective
  have h_step_3682 : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨h_step_36023, N, hN⟩
    let aux_sym_1305 : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have aux_sym_706 : ∀ i, χ i (ι aux_sym_1305) = 0 := fun i => by
      show κ i aux_sym_1305 = 0
      simp only [aux_sym_1305, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have h_step_45458 : (aux_sym_1305 : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [h_step_3682]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      laurent_eq_of_alg_hom_subalgebra_lem_2 j t m R hsurj hsep hch aux_sym_5406 ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι aux_sym_1305) aux_sym_706)
    rw [hι] at hg
    have h_step_30572 : j (aux_sym_1305 : K) ≠ 0 := (map_ne_zero_iff _ h_step_14177).2 h_step_45458
    have hη : η = j (g / (aux_sym_1305 : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (aux_sym_1305 : K) ^ N, hη, fun W h_step_18222 h_step_8023 => ?_⟩
    set s := g / (aux_sym_1305 : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have h_step_28865 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W h_step_8023 hneg
      by_cases h_step_40230 : W = ⊤
      · subst h_step_40230; exact aux_lem_533 m t s
      obtain ⟨hloc, h_step_9392⟩ := aux_sym_3171 W h_step_28865
      have aux_sym_2720 : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        eq_zero_of_alg_hom_subalgebra_lem R W (P i) (κ i) (hP i).1 (h_step_30040 i) (h_step_41164 i) hloc (h_step_9392 h_step_40230)
          (fun h => h_step_18222 ⟨i, h.symm⟩)
      choose aux_sym_4494 h_step_82 h_step_23640 using aux_sym_2720
      let f : R := ∏ i, aux_sym_4494 i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, aux_sym_4494 i : R) : K) = 1
        rw [h_step_3682, map_prod]
        exact Finset.prod_eq_one fun i _ => h_step_23640 i
      have h_step_24032 : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (h_step_82 i)
      obtain ⟨g', hg', h_step_6111⟩ := laurent_eq_of_alg_hom_subalgebra_lem_2 j t m R hsurj hsep hch aux_sym_5406 W h_step_28865 _ (hN (ι f) h_step_24032)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have h_step_55590 : g' = (f : K) ^ N * s :=
        h_step_14177 (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have h_step_14599 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • aux_decl_196 F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • aux_decl_196 F m (D F K t)) := by
        rw [h_step_55590, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ h_step_14599)]
      rw [hs]
      refine aux_lem_590 W (aux_mem_lem_2736 W ?_) h_step_6111
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have h_step_5205 : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => h_step_30850 W h_step_8023 hneg f h⟩
      rw [h_step_5205, hreg]
      rw [← hη]
      exact h_step_36023
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨aux_sym_5737, h_step_36232, h_step_30850⟩ := h_step_12597
    have h_step_29864 : aux_sym_5737 ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := h_step_33053 i ⟨y, hyR⟩
      rw [hi, ← h_step_30850] at this
      exact absurd h_step_15764 (not_lt.2 this)
    have h_step_43840 : (aux_sym_5737 : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (h_step_30850 f).symm
    have h_step_36023 := hs aux_sym_5737 h_step_29864 h_step_36232
    rw [h_step_43840, hreg] at h_step_36023
    refine ⟨h_step_36023, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W h_step_28865 h_step_18222 =>
      laurent_eq_of_alg_hom_subalgebra_lem j t m R hRA hsep hinj hch aux_sym_5406 hbij W (aux_sym_3171 W h_step_28865).1 s
        (hs W h_step_18222 fun c => h_step_28865 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, h_step_25814, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => h_step_41164 i hi)
      intro h
      have h_step_32617 : (⟨b, h_step_25814⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at h_step_32617
      have : b = 0 := congrArg Subtype.val h_step_32617
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, aux_sym_5952⟩ => ?_
      by_cases h_step_35628 : J = ⊥
      · exact absurd (eq_bot_iff.2 (h_step_35628 ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, aux_sym_5952, h_step_35628⟩
      let aux_sym_9454 := (v.valuation K).valuationSubring
      have h_step_4394 : (R : Set K) ⊆ aux_sym_9454 := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, aux_sym_9454.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, aux_sym_9454.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases h_step_53938 : aux_sym_9454 ∈ Set.range P
      · obtain ⟨i, hi⟩ := h_step_53938
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := h_step_30040 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, h_step_25814, hbv, hb⟩ := hlocal aux_sym_9454 h_step_4394 h_step_53938
        exact absurd (hIJ (show (⟨b, h_step_25814⟩ : R) ∈ I from hb)) (hJ2 ⟨b, h_step_25814⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, aux_sym_4852⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext aux_sym_4852
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, aux_sym_4852] at h
    exact h

end

end AuxNs1012

theorem AuxNs1012 : auxDef_6828 := by
  intro hG hPow h_step_24630 _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have h_step_28077 : auxDef_145 F K := hK.1
  obtain ⟨hfin, -, h_step_4697⟩ := hG.aux_sym_6575 F K h_step_28077
  have h_step_34298 : auxDef_12956 F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have h_step_49656 := h_step_4697 t h_step_34298
  obtain ⟨hbij, aux_sym_5406⟩ := hPow F K h_step_28077 t m h_step_34298
  obtain ⟨hdt, hch⟩ := h_step_24630 F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : aux_sym_7962.auxDef_11259 F K (Module.finrank F (aux_decl_512 F K)) :=
    ((hG.aux_sym_3531 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, h_step_30850⟩ := hG.aux_sym_2113 F K _ j hgen hz
  obtain ⟨y, h_step_5338, h_step_15764⟩ := hG.aux_sym_4383 F K _ j hgen hz
  have h_step_40733 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := AuxNs1012.alg_hom_lem_167 (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd h_step_15764 (not_lt.2 this)
  obtain ⟨hcov, h_step_12920, -⟩ := hG.aux_sym_2939 F K h_step_28077 y h_step_40733
  have h_step_37933 := hcov.1.fld_1644
  have hfr := hcov.1.fraction
  have h_step_39403 := hG.aux_sym_4512 K (aux_sym_5167.AuxNs2369.aux_sym_354 F y).toSubring h_step_37933 hfr
  have hyR : y ∈ aux_sym_5167.AuxNs2369.aux_sym_354 F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ aux_sym_5167.AuxNs2369.aux_sym_354 F y ↔ aux_sym_5167.aux_sym_7962.Field.laurentAlgHomDef_5 j f := by
    intro f
    constructor
    · intro hf Q hQF h_step_4205
      exact (h_step_12920 Q hQF).2 (h_step_5338 Q hQF h_step_4205) hf
    · intro hf
      refine h_step_39403.1 _ le_rfl f fun W hW => ?_
      have h_step_8023 : Over F W := fun c => hW ((aux_sym_5167.AuxNs2369.aux_sym_354 F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W h_step_8023 hneg
      · push Not at hneg
        exact absurd h_step_15764 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨aux_sym_5737, h_step_52987, h_step_33935⟩ := (hG.aux_sym_1918 F K).2 j
  exact AuxNs1012.aux_sym_382 j t m (aux_sym_5167.AuxNs2369.aux_sym_354 F y) hR hA
    (fun W h_step_28865 => ⟨(h_step_39403.2.2 W h_step_28865).1, fun h => ((h_step_39403.2.2 W h_step_28865).2 h).2⟩)
    ⟨y, h_step_5338, h_step_15764⟩ h_step_30850 ⟨aux_sym_5737, h_step_52987.1, h_step_33935⟩
    (fun u => (h_step_49656.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => h_step_49656.1 h)
    (fun u d h => (hch u d).1 h) hdt aux_sym_5406 hbij hreg n χ P hP η

end aux_sym_5167.AuxNs2369
