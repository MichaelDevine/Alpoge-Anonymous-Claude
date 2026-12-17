import Proofs.Scheme.SchemeIntermediateFieldNumberFieldDefs4
import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs1402

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem aux_lem_12078 (h_step_44711 : AuxNs137) (h_step_41706 : auxDef_85) : auxDef_10119 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), AuxNs151 O d B θ → linIndepRingHomSumDef O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, aux_sym_8954 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, AuxNs146 O d B θ w (G w)) ∧ AuxNs146 O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ h_step_36822 O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have aux_sym_3389 : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      AuxNs146 O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := aux_decl_422 h_step_44711 h_step_41706 F K h_step_36822 O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, AuxNs1920.aux_mem_lem_1177 O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f aux_sym_3389 using aux_sym_3389
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, aux_sym_8954 d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 aux_sym_1252 =>
    h.aux_sym_302 h3 aux_sym_1252 fun i l => ((aux_sym_3389 _ (by omega)).1.aux_sym_313 (aux_sym_3389 _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (aux_sym_3389 _ (by omega)).1.aux_decl_305 (aux_sym_3389 _ (by omega)).2 ih
  obtain ⟨γ, h_step_37974, h_step_44019⟩ := h.aux_sym_140 (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := AuxNs1920.sum_of_matrix_det_lem O d B θ (aux_sym_3389 32 (by omega)).1 γ h_step_37974
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (aux_sym_3389 w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).aux_sym_940 _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ aux_sym_211 O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := aux_sym_3389 7 (by omega)
  obtain ⟨aux_sym_5404, aux_sym_9087⟩ := aux_sym_3389 17 (by omega)
  obtain ⟨y, aux_sym_2778, y2⟩ := c1.aux_sym_313 (fun j => sum_lem_4 (aux_sym_3389 32 (by omega)).2 (γ j))
    (((aux_sym_8407.aux_decl_305 i).aux_decl_357 (aux_sym_8407.aux_decl_305 i')).mul (aux_sym_5404.aux_decl_305 l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [aux_sym_6691, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, aux_sym_9087, u, aux_lem_10752, δ]
      field_simp
      ring
  refine ⟨y, aux_sym_2778, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact h_step_44019 y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue aux_sym_7787 ℝ} (aux_sym_6589 : IsNonarchimedean v) {ι : Type} [Fintype ι]
include aux_sym_6589

theorem sum_le_lem_201 (a : ι → aux_sym_7787) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (aux_sym_6589 a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem aux_le_lem_3679 [DecidableEq ι] (γ : Matrix ι ι aux_sym_7787) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine sum_le_lem_201 aux_sym_6589 _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem place_log_iff_lem (h_step_44711 : AuxNs137) (h_step_41706 : auxDef_85) (h_step_30675 : finrankSubmoduleLinIndepDef_3) (h_step_13458 : algHomFinsetSumDef_8) :
    numberFieldDerivationAlgHomDef_2 fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue aux_sym_7787 ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ aux_sym_2928 aux_sym_7787 K → (∀ a, a ∈ O ↔ l a ≤ 1) → AuxNs9.AuxNs4698 v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      AuxNs151 O d B θ → linIndepRingHomSumDef O d B θ μ → matrixDetExpDef_2 (aux_sym_2928 aux_sym_7787 K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO aux_sym_6589 q0 aux_sym_1323 hq hA hN a U ha
  have hR := h_step_30675 F K₀ h_step_36822 K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := aux_lem_12078 h_step_44711 h_step_41706 F K₀ h_step_36822 O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have h_step_43541 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (aux_sym_6589.aux_lem_507 a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (aux_sym_6589.aux_sym_85 _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((h_step_43541 b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have aux_sym_10448 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, algHomDef_30 V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → aux_sym_7787, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | aux_sym_8954 d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      AuxNs1920.submodule_alg_hom_lem] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun aux_sym_7787).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := h_step_13458 F K₀ h_step_36822 K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v h_step_43541 (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y aux_sym_2778 y2 using hw
  choose x x1 aux_sym_9368 using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' aux_sym_9616 aux_sym_647 using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z aux_sym_7014 aux_sym_619 using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.aux_decl_305 j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F aux_sym_7787 K, hV, h_step_43541]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (AuxNs1920.aux_mem_lem_1177 O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have h_step_28263 := fun α β ζ => congrArg (algebraMap K₀ K) (aux_sym_2778 α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, aux_sym_10448] at h_step_28263
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (aux_sym_2928 aux_sym_7787 K) 32)))), ← Finset.smul_sum, ← h_step_28263]
    rw [aux_decl_357, x1, aux_sym_9616, aux_sym_7014, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have aux_sym_1492 : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log aux_sym_1492]
    refine inv_mul_le_one_of_le₀ ((aux_le_lem_3679 aux_sym_6589.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine sum_le_lem_201 aux_sym_6589.1 _ (by positivity) fun α => sum_le_lem_201 aux_sym_6589.1 _ (by positivity) fun β =>
        sum_le_lem_201 aux_sym_6589.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (aux_sym_9368 i α) (v.nonneg _) (aux_sym_647 i β)) (v.nonneg _)
        (aux_sym_619 i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one aux_sym_1492.le ((aux_sym_6589.aux_lem_166 q).2 aux_sym_1323).le hm

end aux_sym_5167.AuxNs6225.AuxNs1402
