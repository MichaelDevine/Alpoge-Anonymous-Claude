import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation57
import Proofs.NumberField.NumberFieldValuationMvpoly11

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956 NumberField Module Height
open aux_sym_5167.AuxNs5216.AuxNs5170 aux_sym_5167.AuxNs5216.AuxNs2168

namespace aux_sym_5167.AuxNs4562

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : AuxNs400 L K}

theorem AuxNs5605.aux_eq_zero_lem_1515 {s : AuxStruct13 K F} {y : Fin (X.M + 1) → F} (hc : AuxNs5605 X s.A s.φ y) {π : AuxStruct13 F N}
    (hπ : AuxNs5216.AuxNs3083 π) {a : K} (ha : a ∈ aux_decl_842 X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have aux_sym_6589 : s.val c = 0 := (aux_sym_6400 s h).trans h0
    exact ⟨aux_iff_lem_1306.2 ⟨h, aux_sym_6589 ▸ zero_mem _⟩, by rw [aux_eq_lem_15704, aux_sym_6589, aux_eq_zero_lem_891]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact aux_eq_zero_lem_371 hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem AuxNs4708.map [DecidableEq F'] {Δ : AuxNs4000 X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : AuxNs4708 Δ T y) :
    AuxNs4708 Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have aux_sym_6589 : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [aux_sym_6589]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((comap_iff_of_ring_hom_lem_4 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (comap_iff_of_ring_hom_lem_4 ψ O x).1 hx, fun l => ?_⟩
    have := (comap_iff_of_ring_hom_lem_24 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem aux_lem_23551 [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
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

theorem aux_lem_17011 : auxDef_522 := by
  classical
  intro smooth h_step_37416 aux_sym_1936 L K _ _ _ _ X Δ p m E Y τ f h_step_3637 h_step_36968 h_step_23817
  obtain ⟨r, t, aux_sym_11009, G₀, -, hT₀, hrel⟩ := aux_lem_16324 h_step_37416 L K X Δ p m E τ f (Finset.univ.image Y.x) h_step_36968 h_step_23817
  obtain ⟨G, g, hG, h_step_42222, hbo⟩ := aux_sym_1936 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X h_step_3637
  let aux_sym_8464 : Finset K := aux_sym_11009 ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun aux_sym_6436 : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn aux_sym_6436.1 aux_sym_6436.2))
  obtain ⟨A₁, hA₁⟩ := h_step_37416 L K (Set.range X.x) aux_sym_8464
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        AuxNs3113 X Y G {y | AuxNs4708 Δ T y} by
    refine ⟨G, g, hG, h_step_42222, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := aux_lem_23551 hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, AuxNs4708.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T h_step_7463 hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_45035 : ∀ a ∈ aux_sym_8464, a ∈ aux_decl_842 X F := fun a ha => mem_of_intermediate_field_lem_13
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.intermediate_field_fld_3]; trivial))
  choose aux_sym_410 htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := exists_of_intermediate_field_lem_7 h_step_7463
  obtain ⟨h, aux_sym_8497, aux_sym_8602, hA⟩ := AuxNs5216.aux_lem_33372 F (Fin r') t' (T ∪ Finset.univ.image aux_sym_410)
    (fun a _ => aux_lem_146 ht' a)
  choose aux_sym_2857 h_step_2826 using hrel
  let B : ℕ → ℝ := fun d => max aux_sym_8497 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (aux_sym_2857 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := AuxNs5216.aux_lem_9927 AuxNs5216.aux_lem_27356 AuxNs5216.aux_lem_6548
    F ι r' t' C h_step_7463 ht'
  have h_step_50571 : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, h_step_50571 i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨h_step_10104, y, hy, hmaps⟩
  obtain ⟨R, φ, aux_sym_4296⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : AuxStruct13 K F := ⟨R, φ⟩
  have h_step_52288 : AuxNs5605 X s.A s.φ y := aux_sym_4296
  obtain ⟨h_step_17208, h_step_47091, h_step_6022⟩ := hbo F R φ y Q.rep hy.1 aux_sym_4296 hmaps h_step_10104
  have h_step_21713 : ∀ a ∈ G₀, (a : K) ∈ aux_decl_842 X F := fun a ha => h_step_45035 _ (by simp [aux_sym_8464, ha])
  have h_step_26902 : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => h_step_47091 a ha (h_step_21713 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = aux_sym_410 i := fun i => htF i ▸ (h_step_52288.alg_hom_eq_lem_71 (aux_sym_410 i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => aux_sym_410 i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ h_step_45483 h_step_11632 i
    have hL := log_le_lem_384 N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_step_11632 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ aux_sym_8497 * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : aux_sym_8497 * (d + H) ≤ max aux_sym_8497 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right aux_sym_8497 0)
      calc X ≤ max aux_sym_8497 0 * (d + H) := hX.trans h1
        _ ≤ max aux_sym_8497 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image aux_sym_410, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha h_step_1510 =>
      hB _ (hA N π h_step_45483 hinv a (Set.mem_insert_of_mem _ ha) h_step_1510)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_step_6020 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_step_11632 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_step_2826 d N (comp π s) (T.image π.val) rfl
        (fun a ha => h_step_52288.aux_eq_zero_lem_1515 hπ (h_step_45035 a (by simp [aux_sym_8464, ha])))
        (fun a ha => aux_iff_lem_1306.2 ⟨h_step_26902 a ha, h_step_11632 (Sum.inl ⟨a, ha⟩)⟩)
        (mem_of_alg_hom_lem_43 (k := F) hπ fun c => (h_step_52288.alg_hom_eq_lem_71 c).2)
        (fun w hw => aux_lem_31839 L K X Δ F N s π y T w h_step_52288 hy hπ
          (fun j l => h_step_45035 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨h_step_6020 c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [aux_eq_lem_15704, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (aux_sym_410 i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (aux_sym_410 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (h_step_11632 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_step_6020 c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (aux_sym_410 i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (aux_sym_410 i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ aux_sym_2857 d * (1 + ℓ + ∑ i, logHeight₁ (π.val (aux_sym_410 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (aux_sym_2857 d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (aux_sym_410 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (aux_sym_2857 d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (aux_sym_2857 d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_step_11632 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (h_step_11632 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π h_step_45483 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := h_step_6022 i (h_step_21713 _ (h_step_50571 i))
      rw [Pi.smul_apply, smul_eq_mul, aux_sym_6400 s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq h_step_17208.isUnit]

end aux_sym_5167.AuxNs4562
