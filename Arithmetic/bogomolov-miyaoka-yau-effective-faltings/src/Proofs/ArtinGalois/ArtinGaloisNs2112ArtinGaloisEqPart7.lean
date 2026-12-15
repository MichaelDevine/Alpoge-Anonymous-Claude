import Proofs.PolynomialRings.ArtinGaloisNs2112PolynomialRingsEq
import Proofs.PolynomialRings.ArtinGaloisNs2112ArtinGaloisEq

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module Height
open Arithmetic2.WittSubspaceNs904.WittSubspaceNs894 Arithmetic2.WittSubspaceNs904.AbelianHeightsNs186

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : ArtinGaloisNs80 L K}

theorem ArtinGaloisNs2552.artin_galois_eq_zero_lem_670 {s : CoreArithmeticNs62 K F} {y : Fin (X.M + 1) → F} (hc : ArtinGaloisNs2552 X s.A s.φ y) {π : CoreArithmeticNs62 F N}
    (hπ : WittSubspaceNs904.CoreArithmeticNs1794 π) {a : K} (ha : a ∈ artinGaloisDef_1174 X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have core_arithmetic_eq_lem_15176 : s.val c = 0 := (polynomial_rings_eq_lem_4206 s h).trans h0
    exact ⟨polynomial_rings_iff_lem_332.2 ⟨h, core_arithmetic_eq_lem_15176 ▸ zero_mem _⟩, by rw [polynomial_rings_mem_lem_616, core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_688]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact polynomial_rings_eq_zero_lem_102 hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem ArtinGaloisNs2166.map [DecidableEq F'] {Δ : PolynomialRingsNs1372 X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : ArtinGaloisNs2166 Δ T y) :
    ArtinGaloisNs2166 Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have core_arithmetic_eq_lem_15176 : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [core_arithmetic_eq_lem_15176]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((val_iff_lem_86 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (val_iff_lem_86 ψ O x).1 hx, fun l => ?_⟩
    have := (val_iff_lem_336 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem coeff_eq_zero_of_mvpoly_poly_lem_50 [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem artin_galois_eq_lem_5290 : IsArtinGaloisEqPred36 := by
  classical
  intro smooth h_step_hyp_42394 absDef_104 L K _ _ _ _ X Δ p m E Y τ f h_step_hyp_4128 h_eq_hyp_6414 h_step_hyp_26934
  obtain ⟨r, t, CoreArithmeticNs4008, G₀, -, hT₀, hrel⟩ := polynomial_rings_eq_lem_3652 h_step_hyp_42394 L K X Δ p m E τ f (Finset.univ.image Y.x) h_eq_hyp_6414 h_step_hyp_26934
  obtain ⟨G, g, hG, h_nonempty_hyp_28, hbo⟩ := absDef_104 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_step_hyp_4128
  let IsDiffOnDiffCardEqZeroPred : Finset K := CoreArithmeticNs4008 ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun matrix_det_prod_ne_zero_lem : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2))
  obtain ⟨A₁, hA₁⟩ := h_step_hyp_42394 L K (Set.range X.x) IsDiffOnDiffCardEqZeroPred
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        PolynomialRingsTransportNs X Y G {y | ArtinGaloisNs2166 Δ T y} by
    refine ⟨G, g, hG, h_nonempty_hyp_28, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, ArtinGaloisNs2166.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T h_eq_hyp_1298 hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_50860 : ∀ a ∈ IsDiffOnDiffCardEqZeroPred, a ∈ artinGaloisDef_1174 X F := fun a ha => artin_galois_mem_lem_800
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.adjoin_x]; trivial))
  choose artinGaloisDef_74 htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := artin_galois_exists_lem_998 h_eq_hyp_1298
  obtain ⟨h, IsMatrixLinearExistsPred476, infPlaceFinPlaceDiscrDef, hA⟩ := WittSubspaceNs904.mvpoly_poly_eq_lem_2628 F (Fin r') t' (T ∪ Finset.univ.image artinGaloisDef_74)
    (fun a _ => artin_galois_prop_lem_2 ht' a)
  choose ArtinGaloisNs842 h_mem_hyp_258 using hrel
  let B : ℕ → ℝ := fun d => max IsMatrixLinearExistsPred476 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (ArtinGaloisNs842 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := WittSubspaceNs904.abelian_heights_eq_lem_994 WittSubspaceNs904.polynomial_rings_eq_lem_6122 WittSubspaceNs904.abelian_heights_eq_lem_624
    F ι r' t' C h_eq_hyp_1298 ht'
  have h_step_hyp_57130 : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, h_step_hyp_57130 i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨h_le_hyp_2732, y, hy, hmaps⟩
  obtain ⟨R, φ, prop_fld_860⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : CoreArithmeticNs62 K F := ⟨R, φ⟩
  have h_step_hyp_59086 : ArtinGaloisNs2552 X s.A s.φ y := prop_fld_860
  obtain ⟨h_ne_zero_hyp_604, h_step_hyp_53192, h_step_hyp_6890⟩ := hbo F R φ y Q.rep hy.1 prop_fld_860 hmaps h_le_hyp_2732
  have h_mem_hyp_1740 : ∀ a ∈ G₀, (a : K) ∈ artinGaloisDef_1174 X F := fun a ha => h_step_hyp_50860 _ (by simp [IsDiffOnDiffCardEqZeroPred, ha])
  have h_eq_hyp_4636 : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => h_step_hyp_53192 a ha (h_mem_hyp_1740 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = artinGaloisDef_74 i := fun i => htF i ▸ (h_step_hyp_59086.val_iff_lem_102 (artinGaloisDef_74 i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => artinGaloisDef_74 i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ h_step_hyp_51366 h_step_hyp_13188 i
    have hL := discr_abs_le_lem_22 N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ IsMatrixLinearExistsPred476 * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : IsMatrixLinearExistsPred476 * (d + H) ≤ max IsMatrixLinearExistsPred476 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right IsMatrixLinearExistsPred476 0)
      calc X ≤ max IsMatrixLinearExistsPred476 0 * (d + H) := hX.trans h1
        _ ≤ max IsMatrixLinearExistsPred476 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image artinGaloisDef_74, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha h_step_hyp_1744 =>
      hB _ (hA N π h_step_hyp_51366 hinv a (Set.mem_insert_of_mem _ ha) h_step_hyp_1744)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_mem_hyp_502 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_step_hyp_13188 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_mem_hyp_258 d N (comp π s) (T.image π.val) rfl
        (fun a ha => h_step_hyp_59086.artin_galois_eq_zero_lem_670 hπ (h_step_hyp_50860 a (by simp [IsDiffOnDiffCardEqZeroPred, ha])))
        (fun a ha => polynomial_rings_iff_lem_332.2 ⟨h_eq_hyp_4636 a ha, h_step_hyp_13188 (Sum.inl ⟨a, ha⟩)⟩)
        (polynomial_rings_mem_lem_474 (k := F) hπ fun c => (h_step_hyp_59086.val_iff_lem_102 c).2)
        (fun w hw => artin_galois_eq_lem_10066 L K X Δ F N s π y T w h_step_hyp_59086 hy hπ
          (fun j l => h_step_hyp_50860 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨h_mem_hyp_502 c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [polynomial_rings_mem_lem_616, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (artinGaloisDef_74 i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (artinGaloisDef_74 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_mem_hyp_502 c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (artinGaloisDef_74 i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (artinGaloisDef_74 i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ ArtinGaloisNs842 d * (1 + ℓ + ∑ i, logHeight₁ (π.val (artinGaloisDef_74 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (ArtinGaloisNs842 d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (artinGaloisDef_74 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (ArtinGaloisNs842 d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (ArtinGaloisNs842 d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_step_hyp_13188 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (h_step_hyp_13188 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π h_step_hyp_51366 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := h_step_hyp_6890 i (h_mem_hyp_1740 _ (h_step_hyp_57130 i))
      rw [Pi.smul_apply, smul_eq_mul, polynomial_rings_eq_lem_4206 s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq h_ne_zero_hyp_604.isUnit]

end Arithmetic2.ArtinGaloisNs2112
