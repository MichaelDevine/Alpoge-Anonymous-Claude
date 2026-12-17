import Proofs.Scheme.SchemeIntermediateFieldNumberField31
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem3
import Proofs.NumberField.NumberFieldPlaceValuationIff4

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem aux_lem_24195 : submoduleLinIndepFinsetDef → aux_sym_223 → finrankSubmoduleLinIndepDef_3 → algHomFinsetSumDef_8 → placeAlgHomFinsetDef_2 := by
  intro h_step_39657 h_step_27958 h_step_30675 h_step_15932 F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s h_step_23611 hd hg hO h_step_50180 hA
  obtain ⟨ν, m, aux_sym_10304, hν, hm, hs, h_step_4260, h_step_17180, aux_sym_8282⟩ := h_step_39657 F K₀ h_step_36822 O d h_step_23611 hd n B θ ch s _ hA
    fun w hw => (h_step_30675 F K₀ h_step_36822 K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue aux_sym_7787 ℝ), AuxNs9.AuxNs4698 v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → aux_decl_607 v X n₀ n₁ (fun w j => algebraMap K₀ K (aux_sym_10304 w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v aux_sym_6589 _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have aux_sym_9003 : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (aux_sym_6589.aux_lem_507 _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (aux_sym_6589.aux_sym_85 _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (aux_sym_9003 b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have aux_sym_10448 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, aux_sym_2778, y2⟩ := (aux_sym_8282 n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, aux_sym_2778, map_sum, aux_sym_10448]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), aux_sym_9003 _]
    · obtain ⟨y, aux_sym_2778, y2⟩ := (aux_sym_8282 n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, aux_sym_2778, map_sum, aux_sym_10448]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), aux_sym_9003 _]
  choose aux_sym_3296 h_step_13241 using fun i => h_step_27958 F K₀ h_step_36822 O d h_step_23611 hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (aux_sym_10304 w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion aux_sym_3296).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_step_50180 _).2 ⟨_, rfl⟩⟩
    rw [(h_step_30675 F K₀ h_step_36822 K X d hadj hx hD w).1]
    have h_step_10179 : {φ | aux_sym_8954 d w φ} = (Submodule.span F (Set.range (aux_sym_10304 w)) : Set K₀) := by
      ext φ; exact (h_step_4260 w hw).2.1 φ
    rw [h_step_10179, AuxNs1920.submodule_alg_hom_lem]; rfl
  intro v aux_sym_6589
  have h_step_43541 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (aux_sym_6589 a).trans (hO a).symm
  refine ⟨fun w hw a U aux_sym_4153 aux_sym_2090 => h_step_15932 F K₀ h_step_36822 K X d hadj hx hD O n B θ h_step_23611 hA.1 w _ (aux_sym_10304 w)
    (h_step_4260 w hw) v h_step_43541 a U aux_sym_4153 aux_sym_2090, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_step_33335
  have h_step_23287 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_step_41594 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F aux_sym_7787 K, hV]; exact h_step_43541 a
  have h_step_11963 : AuxNs4698 O W := by
    intro a; rw [h_step_23287, ← IsScalarTower.algebraMap_apply]; exact h_step_41594 a
  set i := ch W with hi
  have h_step_41714 : (B i : Set K₀) ⊆ W := hA.2.1 W h_step_11963
  have P := hA.1 i
  obtain ⟨c, h_step_37944, u, hθ⟩ := P.log W h_step_41714
  have h_step_35864 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have h_step_33380 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have h_step_8321 : ∀ w, 2 ≤ w → ∀ j, aux_sym_10304 w j / θ i ^ w ∈ B i := fun w hw j =>
    AuxNs1920.aux_mem_lem_1177 O d B θ (h_step_4260 w hw) j i
  have aux_sym_5060 : ∀ w j, algebraMap K₀ K (aux_sym_10304 w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (aux_sym_10304 w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), h_step_33380,
    ⟨algebraMap K₀ K c, (h_step_23287 c).1 h_step_37944, algebraMap K₀ K u, by rw [pow_one]; exact h_step_35864⟩, ?_, ?_⟩
  · intro w hw j
    rw [aux_sym_5060]; exact (h_step_23287 _).1 (h_step_41714 (h_step_8321 w hw j))
  intro hT
  have h_step_54597 : W ∉ aux_sym_3296 i := by
    intro h_step_34015
    apply hT
    have h_step_10179 : {φ ∈ V | C.AuxNs243 F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_step_50180]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_step_23287 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_step_23287 f).1 hf, f, rfl⟩
    rw [h_step_10179]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_step_34015⟩, rfl⟩
  have aux_sym_446 := h_step_13241 i W h_step_54597 h_step_11963 h_step_41714
  have h_step_42453 : ∀ b ∈ B i, ∃ a : aux_sym_7787, algebraMap K₀ K b - algebraMap aux_sym_7787 K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, aux_sym_6094, hpb⟩ := aux_sym_446 b hb
    refine AuxNs1920.aux_lem_8155 O V (fun a => (h_step_41594 a).2 a.2) _ ((h_step_23287 b).1 (h_step_41714 hb)) p aux_sym_6094 ?_
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := h_step_42453 _ (h_step_8321 w hw j)
    exact ⟨a, by rw [aux_sym_5060]; exact ha⟩
  have h_step_16450 : algebraMap K₀ K (aux_sym_10304 2 j) =
      algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← aux_sym_5060, div_mul_cancel₀ _ (pow_ne_zero _ h_step_33380)]
  have hq : algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) ∈ V := (h_step_23287 _).1 (h_step_41714 (h_step_8321 2 le_rfl j))
  by_cases h_step_29503 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_step_17180 : aux_sym_10304 2 j / θ i ^ 2 ∈ W.nonunits := h_step_17180 j hj W h_step_11963 h_step_29503
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at h_step_17180
    have h2 := AuxNs1920.aux_mem_lem_243 V (V.pow_mem ((h_step_23287 c).1 h_step_37944) 2) h_step_17180
    refine ⟨algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_step_16450, h_step_35864]; ring
  ·
    push Not at h_step_29503
    obtain ⟨b, hb, aux_sym_9715⟩ := h_step_29503
    obtain ⟨a, ha⟩ := h_step_42453 b hb
    set u' := algebraMap K₀ K b - algebraMap aux_sym_7787 K a with hu'
    have h_step_32482 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_step_33335, AuxNs1920.comap_iff_of_ring_hom_lem_15] at aux_sym_9715
    obtain ⟨hs0, h_step_32981⟩ := AuxNs1920.aux_lem_27300 V aux_sym_9715
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_step_32482]
    have h_step_18347 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_step_18347; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact AuxNs1920.aux_mem_lem_243 V h_step_32981 ha
    have h_step_23956 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := AuxNs1920.aux_mem_lem_243 V hq hc'
    have h2 := AuxNs1920.aux_mem_lem_243 V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (aux_sym_10304 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_step_16450, h_step_23956]; ring

end aux_sym_5167.AuxNs6225.Scheme
