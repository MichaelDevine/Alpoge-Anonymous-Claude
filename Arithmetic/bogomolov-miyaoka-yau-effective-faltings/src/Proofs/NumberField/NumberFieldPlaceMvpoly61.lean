import Proofs.General.AuxLemmas912

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldPlaceNs15
open AuxNs3968

section Map

variable {R S : Type} [CommRing R] [CommRing S]

private def aux_decl_402 (φ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun f := f.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (f := (φ : R →ₙ+* S))
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private lemma coeff_eq_of_laurent_ring_hom_lem_3 (φ : R →+* S) (f : R⸨X⸩) (n : ℤ) : (aux_decl_402 φ f).coeff n = φ (f.coeff n) := rfl

private lemma laurent_eq_of_ring_hom_lem_4 (φ : R →+* S) (r : R) : aux_decl_402 φ (HahnSeries.C r) = HahnSeries.C (φ r) :=
  HahnSeries.map_C r φ

private lemma coeff_eq_of_laurent_lem (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  have := LaurentSeries.derivative_iterate_coeff (R := R) 1 f n
  simp only [Function.iterate_one] at this
  rw [this]
  simp

private lemma laurent_alg_hom_eq_lem_2 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private lemma laurent_eq_of_ring_hom_lem_6 (φ : R →+* S) (f : R⸨X⸩) :
    aux_decl_402 φ (LaurentSeries.derivative R f) = LaurentSeries.derivative S (aux_decl_402 φ f) := by
  ext n
  simp only [coeff_eq_of_laurent_ring_hom_lem_3, coeff_eq_of_laurent_lem, map_zsmul]

private lemma aeval_eq_of_laurent_ring_hom_lem_2 {σ : Type} (φ : R →+* S) (Y : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aux_decl_402 φ (aeval Y P) = aeval (fun i => aux_decl_402 φ (Y i)) (map φ P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r : 1
  simp only [RingHom.comp_apply, laurent_alg_hom_eq_lem_2, laurent_eq_of_ring_hom_lem_4]

private lemma injective_of_ring_hom_lem_4 {K L : Type} [Field K] [Field L] (φ : K →+* L) : Function.Injective (aux_decl_402 φ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have := congrArg (fun g : L⸨X⸩ => g.coeff n) hf
  simpa [coeff_eq_of_laurent_ring_hom_lem_3] using this

private lemma eq_of_ring_hom_lem_245 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u w : Fin 3 → A) :
    crossProduct (fun i => f (u i)) (fun i => f (w i)) = fun i => f (crossProduct u w i) := by
  ext i; fin_cases i <;> simp [cross_apply]

end Map

theorem coeff_i_sup_le_of_number_field_lem {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : mvpolyCoeffSumDef_32 δ Δ)
    (gb : auxDef_11552) (inf : AuxNs4633) {E : Type} [Field E] [NumberField E] (v : InfinitePlace E)
    (G : AuxNs781 E) (hG : G.IsHomogeneous δ) (hs : mvpolyDef_82 G) (a : E) (ha0 : a ≠ 0)
    (ha : ∀ m, v (a * G.coeff m) ≤ 1) (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (n : ℕ) (H H' : AuxNs781 E) (hb : laurentDef_15 G x X' ρ') (hy1 : AuxNs2916 (2 * aux_sym_2928 δ) y)
    (aux_sym_10234 : AuxNs2916 (2 * aux_sym_2928 δ + 1) z) (hy : AuxNs381 {t | v t ≤ 1} y) (hz : AuxNs381 {t | v t ≤ 1} z)
    (hc : c ≠ 0) (h_step_31711 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hH : H.IsHomogeneous n)
    (h_step_47210 : H'.IsHomogeneous n) (aux_sym_8036 : aeval X' H' ≠ 0) (heq : y * aeval X' H' = z * aeval X' H) :
    v (aux_sym_42 Δ (C a * G)) ≤ 2 ^ (3 * δ) ^ 5 ∧
      ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * v (aux_sym_42 Δ (C a * G)) ≤
        (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 := by
  set φ : E →+* ℂ := v.embedding
  have aux_sym_6589 : ∀ t, v t = ‖φ t‖ := fun t => (InfinitePlace.norm_embedding_eq v t).symm
  set Φ := aux_decl_402 φ with hΦ
  have h_step_41237 : ∀ r, Φ (HahnSeries.C r) = HahnSeries.C (φ r) := laurent_eq_of_ring_hom_lem_4 φ
  have h_step_33955 : ∀ (f : E⸨X⸩) k, (Φ f).coeff k = φ (f.coeff k) := coeff_eq_of_laurent_ring_hom_lem_3 φ
  have h_step_3591 : ∀ (Y : Fin 3 → E⸨X⸩) (P : AuxNs781 E), Φ (aeval Y P) = aeval (fun i => Φ (Y i)) (map φ P) :=
    aeval_eq_of_laurent_ring_hom_lem_2 φ
  have h_step_26462 : ∀ f, Φ (LaurentSeries.derivative E f) = LaurentSeries.derivative ℂ (Φ f) := laurent_eq_of_ring_hom_lem_6 φ
  have h_step_18790 : Function.Injective Φ := injective_of_ring_hom_lem_4 φ
  set Gc : AuxNs781 ℂ := map φ (C a * G)
  have h_step_32086 : Gc.IsHomogeneous δ := by
    exact (hG.C_mul a).map φ
  have h_step_36023 : ∀ m, ‖Gc.coeff m‖ ≤ 1 := by
    intro m
    simp only [Gc, coeff_map, coeff_C_mul]
    rw [← aux_sym_6589]; exact ha m
  have aux_sym_1515 : aux_sym_42 Δ Gc = φ (aux_sym_42 Δ (C a * G)) := by
    unfold aux_sym_42
    simp only [Gc, coeff_map]
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  have h_step_46598 : v (aux_sym_42 Δ (C a * G)) = ‖aux_sym_42 Δ Gc‖ := by rw [aux_sym_1515, aux_sym_6589]
  refine ⟨?_, ?_⟩
  · rw [h_step_46598]; exact (gb δ Δ hδ hΔ Gc 0 h_step_32086 h_step_36023).1
  have hφa : φ a ≠ 0 := (map_ne_zero φ).2 ha0
  have aux_sym_9897 : mvpolyDef_82 Gc := by
    intro L _ ρ w h0 hpd
    have h_step_30364 : (ρ.comp φ) a ≠ 0 := by simpa using (map_ne_zero ρ).2 hφa
    apply hs L (ρ.comp φ) w
    · simp only [Gc, eval₂_map, eval₂_mul, eval₂_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left h_step_30364
    · intro i
      have := hpd i
      simp only [Gc, pderiv_map, pderiv_C_mul, eval₂_map, eval₂_mul, eval₂_C] at this
      exact (mul_eq_zero.mp this).resolve_left h_step_30364
  set h_step_37953 : Fin 3 → ℂ⸨X⸩ := fun i => Φ (X' i) with h_step_18364
  set h_step_42640 : ℂ⸨X⸩ := HahnSeries.C (φ a)⁻¹ * Φ ρ' with h_step_43467
  have h_step_31858 : ∀ i, aux_sym_5438 Gc h_step_37953 i = HahnSeries.C (φ a) * Φ (aux_sym_5438 G X' i) := by
    intro i
    have : aux_sym_5438 Gc h_step_37953 i = Φ (aeval X' (pderiv i (C a * G))) := by
      simp only [aux_sym_5438, Gc, pderiv_map, h_step_37953]; rw [h_step_3591]
    rw [this, pderiv_C_mul]
    simp only [map_mul, aeval_C, laurent_alg_hom_eq_lem_2, h_step_41237]
    rfl
  have hbc : laurentDef_15 Gc (φ ∘ x) h_step_37953 h_step_42640 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Gc, h_step_37953]
      rw [← h_step_3591, map_mul, aeval_C, h1, mul_zero, map_zero]
    · intro i
      refine ⟨?_, fun n hn => ?_⟩
      · simp [h_step_37953, h_step_33955, (h2 i).1]
      · simp [h_step_37953, h_step_33955, (h2 i).2 n hn]
    · intro n hn
      simp [h_step_42640, HahnSeries.C_mul_eq_smul, h_step_33955, h3 n hn]
    · simp only [h_step_42640, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (inv_ne_zero hφa) ((map_ne_zero φ).2 h4.ne_zero))
    · have hd : (fun i => LaurentSeries.derivative ℂ (h_step_37953 i)) =
          fun i => Φ (LaurentSeries.derivative E (X' i)) := by
        funext i; simp only [h_step_37953]; rw [h_step_26462]
      rw [hd, h_step_18364, eq_of_ring_hom_lem_245]
      funext i
      have := congrFun h5 i
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, h_step_31858, map_mul]
      have hC : HahnSeries.C (φ a)⁻¹ * HahnSeries.C (φ a) = (1 : ℂ⸨X⸩) := by
        rw [← map_mul, inv_mul_cancel₀ hφa, map_one]
      linear_combination (-(Φ ρ' * Φ (aux_sym_5438 G X' i))) * hC
  have hxc : (φ ∘ x) ≠ 0 := by
    intro h; apply hx; funext i
    have := congrFun h i
    simpa using this
  have hyc : AuxNs2916 (2 * aux_sym_2928 δ) (Φ y) :=
    ⟨by rw [h_step_33955, hy1.1, map_one], fun n hn => by rw [h_step_33955, hy1.2 n hn, map_zero]⟩
  have aux_sym_1439 : AuxNs2916 (2 * aux_sym_2928 δ + 1) (Φ z) :=
    ⟨by rw [h_step_33955, aux_sym_10234.1, map_one], fun n hn => by rw [h_step_33955, aux_sym_10234.2 n hn, map_zero]⟩
  have h_step_4077 : AuxNs381 {w : ℂ | ‖w‖ ≤ 1} (Φ y) := fun k => by
    show ‖(Φ y).coeff k‖ ≤ 1
    rw [h_step_33955, ← aux_sym_6589]; exact hy k
  have h_step_52143 : AuxNs381 {w : ℂ | ‖w‖ ≤ 1} (Φ z) := fun k => by
    show ‖(Φ z).coeff k‖ ≤ 1
    rw [h_step_33955, ← aux_sym_6589]; exact hz k
  have hcc : Φ c ≠ 0 := fun h => hc (h_step_18790 (by rw [h, map_zero]))
  have hadj : ∀ f ∈ Algebra.adjoin E ({y, z} : Set E⸨X⸩),
      Φ f ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap e =>
      rw [laurent_alg_hom_eq_lem_2, laurent_eq_of_ring_hom_lem_4, ← laurent_alg_hom_eq_lem_2]
      exact Subalgebra.algebraMap_mem _ _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  have h_step_55992 : ∀ j, Φ c * h_step_37953 j ∈ Algebra.adjoin ℂ ({Φ y, Φ z} : Set ℂ⸨X⸩) := fun j => by
    simp only [h_step_37953]; rw [← map_mul]; exact hadj _ (h_step_31711 j)
  have h_step_1087 : aeval h_step_37953 (map φ H') ≠ 0 := by
    simp only [h_step_37953]; rw [← h_step_3591]
    intro h; exact aux_sym_8036 (h_step_18790 (by rw [h, map_zero]))
  have h_step_43692 : Φ y * aeval h_step_37953 (map φ H') = Φ z * aeval h_step_37953 (map φ H) := by
    simp only [h_step_37953]; rw [← h_step_3591, ← h_step_3591, ← map_mul, ← map_mul, heq]
  have h_step_48365 : (0 : ℝ) < 2 ^ (3 * δ) ^ 7 := by positivity
  set m := Real.sqrt (‖aux_sym_42 Δ Gc‖ / 2 ^ (3 * δ) ^ 7)
  have hm : ∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w Gc = 0 → m ≤ ‖aux_sym_5438 Gc w‖ := by
    intro w hw h0
    have := (gb δ Δ hδ hΔ Gc w h_step_32086 h_step_36023).2 hw h0
    calc m ≤ Real.sqrt (‖aux_sym_5438 Gc w‖ ^ 2) :=
          Real.sqrt_le_sqrt ((div_le_iff₀ h_step_48365).2 (by rw [mul_comm]; exact this))
      _ = ‖aux_sym_5438 Gc w‖ := Real.sqrt_sq (norm_nonneg _)
  have key := inf δ (2 * aux_sym_2928 δ) n Gc (map φ H) (map φ H') (φ ∘ x) h_step_37953 h_step_42640 (Φ c) (Φ y) (Φ z) m hδ h_step_32086 aux_sym_9897 hxc
    hbc hyc aux_sym_1439 h_step_4077 h_step_52143 hcc h_step_55992 (hH.map φ) (h_step_47210.map φ) h_step_1087 h_step_43692 hm
  have hS : 0 ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i => by rw [aux_sym_6589]; exact norm_nonneg _
  have hnx : ‖φ ∘ x‖ = ⨆ i, v (x i) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
      rw [Function.comp_apply, ← aux_sym_6589]
      exact le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) i
    · refine ciSup_le fun i => ?_
      rw [aux_sym_6589]; exact norm_le_pi_norm (φ ∘ x) i
  have h_step_22640 : ‖h_step_42640.coeff 0‖ = v (ρ'.coeff 0) / v a := by
    simp only [h_step_42640, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, h_step_33955, norm_mul,
      norm_inv, aux_sym_6589]
    ring
  rw [hnx, h_step_22640] at key
  rw [h_step_46598]
  have hA : 0 ≤ (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a := by
    have h1 : 0 ≤ v (ρ'.coeff 0) := by rw [aux_sym_6589]; exact norm_nonneg _
    have h2 : 0 ≤ v a := by rw [aux_sym_6589]; exact norm_nonneg _
    exact div_nonneg (mul_nonneg (pow_nonneg hS _) h1) h2
  have h_step_2030 : (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a * m ≤ 10 ^ 4 * δ := by
    rw [mul_div_assoc]; exact key
  have hsq := pow_le_pow_left₀ (mul_nonneg hA (Real.sqrt_nonneg _)) h_step_2030 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (norm_nonneg _) h_step_48365.le)] at hsq
  calc ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * ‖aux_sym_42 Δ Gc‖
      = ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v a) ^ 2 * (‖aux_sym_42 Δ Gc‖ / (2 : ℝ) ^ (3 * δ) ^ 7) *
          (2 : ℝ) ^ (3 * δ) ^ 7 := by field_simp
    _ ≤ ((10 : ℝ) ^ 4 * δ) ^ 2 * (2 : ℝ) ^ (3 * δ) ^ 7 := by gcongr

end aux_sym_5167.aux_sym_7962.AuxNs1513.NumberFieldPlaceNs15
