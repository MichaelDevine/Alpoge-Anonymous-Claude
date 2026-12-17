import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace34
import Proofs.Finrank.FinrankMod5
import Proofs.NumberField.NumberFieldPlaceLaurentEq4

noncomputable section
namespace aux_sym_5167.AuxNs2369.AuxNs5212
open aux_sym_7962 Module NumberField AuxNs3697.AuxNs157 AuxNs2369.aux_sym_126 AuxNs3208
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem place_finrank_le_of_number_field_lem_8 {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : MarkedHeightLe2 g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      IsMarkedDisc2 g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc2 g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (h_step_39878 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_step_42928, hsum⟩ := hh
  obtain ⟨h_step_42457, r, hr, h_step_27961⟩ := AuxNs5246.AuxNs2167 F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : IsMarkedDisc2 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := h_step_27961 a' h_step_39878
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have h_step_36304 : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ h_step_42928 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have h_step_39288 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h_step_35145 := h_step_42457 fun v => Real.log (v (a v))
  have aux_sym_8921 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have h_step_20972 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [aux_sym_8921] at h_step_39288
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem aux_lem_24608 : AuxStruct341 → laurentAlgHomDef_17 → auxDef_9860 → algHomDef_57 → auxDef_12518 → auxDef_9670 := by
  intro hK hE h_step_8232 h_step_32314 aux_sym_8326 g n hg m M N hm
  have hG := hK.toAuxStruct43
  obtain ⟨c, -, hc⟩ := aux_sym_8326 g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.aux_sym_6148 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.aux_sym_3696 F₀ P j₀ hj
  have := AuxNs3697.AuxNs84.aux_lem_20417 hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := alg_hom_eq_zero_lem_2 hG hE σ hj hI
  have aux_sym_3898 : AuxNs5246.AuxNs923 g (regularOff_2 j) := by
    rw [L.ring, ← hgen]
    exact (aux_sym_7389.aux_sym_652 hG.cells AuxNs5246.AuxNs2167 F₀ F _ 0 _ Fin.elim0 hA.2).1
  have aux_sym_10226 := finrank_of_number_field_ideal_lem AuxNs5246.AuxNs2167 L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at aux_sym_10226
  have aux_sym_2125 : numberFieldPlaceLaurentDef_8 := aux_sym_7389.aux_sym_6264 (AuxNs5246.aux_lem_18482 AuxNs3968.AuxNs204.aux_decl_89) AuxNs5246.aux_lem_29475
    aux_sym_7389.aux_sym_10521 aux_sym_7389.clear
  rw [σ.divisor]
  have h_step_36822 : auxDef_3164 F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, aux_sym_7719⟩ := hG.aux_sym_9771 F σ.C
  have he : ∀ x, (e x).1.toSubring = aux_sym_5398 x := fun x => (aux_sym_7719 x).1
  have hPx := hG.fld_2176 F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).aux_decl_415).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : regularOff_2 j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).aux_decl_415).2, fun f c hf => aux_lt_lem_578 e he _ (hχ i f c hf)⟩
  have aux_sym_7039 := aux_iff_lem_407 e he (fun i => (σ.y i).aux_decl_415) m
  intro t s a s' a' ht hs hs' hfin
  have aux_sym_799 := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := coeff_ne_zero_of_laurent_lem_5 (F := F) aux_sym_799 m
  have h_step_36891 : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := h_step_36822.2 t halg
    have := aux_sym_3898.1 _ ((regularOff_2 j).algebraMap_mem b)
    rw [AlgHom.commutes] at aux_sym_799
    omega
  have h_step_6502 := h_step_32314 F σ.C.field h_step_36822 j t m ⟨t, aux_sym_799⟩ h_step_36891 hm n χ Q hPc
  have h_step_54750 := h_step_8232 F σ.C.field h_step_36822 j t m ⟨t, aux_sym_799⟩ h_step_36891 hm
  have key : ∀ (g : σ.C.field) (b : F), AuxNs4283 σ.x.aux_decl_415 (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b aux_sym_6589
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 aux_sym_6589
    rw [(aux_lem_367 hw0 hw h1).2, hwc, h2]
  have hle := place_finrank_le_of_number_field_lem_8 (m := m) (c := c) aux_sym_10226 (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ h_step_36822 E j n χ ρ ι μ _ t aux_sym_799 aux_sym_3898 hd ((h_step_6502 _).2 ⟨_, rfl, (aux_sym_7039 _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact aux_sym_2125 F E g n m _ χ v.1 w ι μ _ hg hm aux_sym_3898 hvw hd ((h_step_6502 _).2 ⟨_, rfl, (aux_sym_7039 _).1 (hs' v).1.1⟩)
        ((h_step_54750 v.1 (s' v)).2 (hs' v).2))
    ((place_iff_lem_3 hc0 m a').2 hfin)
  rw [sum_lem_243 hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end aux_sym_5167.AuxNs2369.AuxNs5212
