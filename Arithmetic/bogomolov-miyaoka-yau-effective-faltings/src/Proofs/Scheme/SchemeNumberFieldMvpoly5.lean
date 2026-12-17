import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



open CategoryTheory AlgebraicGeometry Module

theorem aux_lem_22902 {E L : Type} [Field E] [Field L] [Algebra E L] {b b' : Set L}
    {m : ℕ} {s : L} {z : L × L × E} (h : AuxNs1035 b m s z) (hb : b ⊆ b') : AuxNs1035 b' m s z :=
  ⟨hb h.1, hb h.2.1, hb h.2.2⟩

theorem of_number_field_lem_20 {E L : Type} [Field E] [NumberField E] [Field L] [Algebra E L]
    {τ : L} {M M' : ℕ} {H H' : ℝ} {z : L × L × E} (h : auxDef_2399 τ M H z) (hM : M ≤ M')
    (hH : H ≤ H') : auxDef_2399 τ M' H' z :=
  ⟨h.1, h.2.1, h.2.2.1.trans hM, h.2.2.2.1, h.2.2.2.2.trans hH⟩

theorem aux_eq_lem_15064 {Φ : AuxStruct314} {E : Type} [Field E] (φ : Φ.aux_sym_2892 E)
    (w : φ.C.X) : Φ.π (φ.i w) = aux_sym_234 φ.t := by
  rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem le_of_number_field_mvpoly_lem_11 {E : Type} [Field E] [NumberField E]
    (G : MvPolynomial (Fin 2) E) : 0 ≤ numberFieldMvpolyCoeffDef G :=
  Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _

theorem aux_lem_2226 : auxDef_6142 := by
  classical
  intro _ hU hV aux_sym_4104 hR h_step_9001 aux_sym_9614 hA h_step_49295 h_step_17875 h_step_29835 h_step_50880 h_step_21316 Φ ν ν' s r k n hgen hfm hpres
  have h_step_45800 : auxDef_7880 Φ.c := fun y => (aux_sym_9614 Φ y).2.1
  have hpc : ∀ y : Φ.X, ∃ (O : Φ.X.Opens) (j : Fin ν'), y ∈ O ∧ r j ≠ 0 ∧
      ∀ z ∈ O, ∀ (m : ℕ) η i, AuxNs5534 z (η / Φ.c z ^ m) →
        s i ^ m / (r j ^ m * η ^ k) ∈ aux_sym_5398 z :=
    h_step_29835 Φ.X ν ν' Φ.c s r k h_step_45800 hpres
  choose O j h_step_33697 hrj hO using hpc
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace Φ.π
  obtain ⟨m, hm, ν₁, W, V, η, h_step_40230, h_step_34015⟩ := h_step_17875 Φ.X Φ.T Φ.π Φ.c O h_step_45800 hgen h_step_33697
  choose h_step_11963 hWV h_step_24819 h_step_46154 h_step_24706 using h_step_34015
  choose y hy using h_step_11963
  obtain ⟨aux_sym_8061, P, h_step_41164⟩ := hA Φ
  have hS' : ∀ (i : Fin ν₁) (l : Fin aux_sym_8061), IsAffineOpen (P l).U ∧
      (insert (η i / (P l).e ^ m) (P l).aux_sym_10183).Finite ∧
      ∀ f ∈ insert (η i / (P l).e ^ m) (P l).aux_sym_10183,
        auxDef_11757 ((P l).U ⊓ Φ.π ⁻¹ᵁ V i) f := by
    intro i l
    refine ⟨(P l).affine, Set.Finite.insert _ ?_, ?_⟩
    · exact Set.Finite.image _ (((Set.finite_range _).union (Set.finite_range _)).union
        ((P l).finite.image2 _ Set.finite_univ))
    · rintro f hf w ⟨h_step_34755, hwV⟩
      rcases hf with rfl | ⟨a, -, rfl⟩
      · have h1 := h_step_46154 i w hwV
        have hu := (P l).unit w h_step_34755
        have hc := (aux_sym_9614 Φ w).1
        have he : (P l).e ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
        have : η i / (P l).e ^ m = η i / Φ.c w ^ m * ((P l).e / Φ.c w)⁻¹ ^ m := by
          rw [inv_div, div_pow, div_mul_div_comm, mul_comm (Φ.c w ^ m) ((P l).e ^ m),
            mul_div_mul_right _ _ (pow_ne_zero _ hc)]
        rw [this]
        exact Subring.mul_mem _ h1 (Subring.pow_mem _ hu.2.2 m)
      · exact ((hU Φ.X).2.2 (P l).U (P l).mem a w h_step_34755).1
  obtain ⟨N₀, hN₀⟩ := aux_sym_4104 Φ (Fin ν₁) (Fin aux_sym_8061) W V (fun l => (P l).U)
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i l => insert (η i / (P l).e ^ m) (P l).aux_sym_10183) h_step_40230 h_step_41164
    (fun i => ⟨hWV i, h_step_24819 i, Set.finite_range _, by
      rintro f ⟨i', rfl⟩ w hw
      exact hO (y i) w (hy i hw) m (η i) i' (h_step_24706 i w hw)⟩) hS'
  have hpat := fun l => h_step_21316 Φ (P l) n m N₀ hfm
  choose M' c' N' hpat using hpat
  refine ⟨m, hm, ∑ l, M' l, ∑ l, c' l, N₀ * ∏ l, N' l, ?_⟩
  intro E _ _ φ x z G a b h_step_46747 ha hb
  obtain ⟨τ, κ, l₀, hτ, hl₀, aux_sym_4336, h_step_6366⟩ := h_step_49295 Φ E φ x
  obtain ⟨l₁, hl₁, aux_sym_8526⟩ := h_step_50880 Φ.X ν ν' Φ.c s r k h_step_45800 hpres E (x.1 ≫ φ.i) a b m ha hb
  have aux_sym_5944 := fun l => hpat l E φ τ κ z G aux_sym_4336 h_step_46747
  choose aux_sym_5249 h_step_37199 h_step_46172 h_step_13583 using aux_sym_5944
  have aux_sym_2202 : ∀ w : φ.C.X, Φ.π (φ.i w) = aux_sym_234 φ.t := aux_eq_lem_15064 φ
  have hq : aux_sym_234 φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hp : aux_sym_234 (x.1 ≫ φ.i) = φ.i (x.1 (IsLocalRing.closedPoint E)) := Scheme.Hom.comp_apply _ _ _
  have h_step_1174 : ∀ i, aux_sym_234 (x.1 ≫ φ.i) ∈ W i → aux_sym_234 φ.t ∈ V i := by
    intro i hi
    have h1 : Φ.π (aux_sym_234 (x.1 ≫ φ.i)) ∈ V i := hWV i hi
    rwa [hp, aux_sym_2202] at h1
  obtain ⟨⟨h_step_55455, h_step_33, h_step_51056⟩, -, -⟩ := hV Φ.X E (x.1 ≫ φ.i)
  obtain ⟨⟨aux_sym_656, h_step_12147, -⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have aux_sym_1515 : ∀ i, aux_sym_234 (x.1 ≫ φ.i) ∈ W i → ∃ (η' : φ.C.field) (α : E),
      algHomDef_4 φ.q (η i / Φ.c (aux_sym_234 φ.q) ^ m) η' ∧
      algHomDef_4 (x.1 ≫ φ.i) (η i / Φ.c (aux_sym_234 (x.1 ≫ φ.i)) ^ m) α ∧ α ≠ 0 := by
    intro i hi
    have hu := h_step_24706 i _ hi
    have hreg : η i / Φ.c (aux_sym_234 φ.q) ^ m ∈ aux_sym_5398 (aux_sym_234 φ.q) := by
      rw [hq]
      exact h_step_46154 i _ (by rw [aux_sym_2202]; exact h_step_1174 i hi)
    exact ⟨aux_sym_656 ⟨_, hreg⟩, h_step_55455 ⟨_, hu.2.1⟩, (h_step_12147 _ _).2 ⟨hreg, rfl⟩, (h_step_33 _ _).2 ⟨hu.2.1, rfl⟩,
      (h_step_51056 _).2 hu⟩
  choose η' α aux_sym_600 hα hα0 using aux_sym_1515
  refine ⟨τ, l₁ * l₀ ^ (m * k), Set.range fun i : {i // aux_sym_234 (x.1 ≫ φ.i) ∈ W i} =>
      (η' i.1 i.2 * κ ^ m, α i.1 i.2 * l₀ ^ m), Finset.univ.biUnion aux_sym_5249, hτ,
      mul_ne_zero hl₁ (pow_ne_zero _ hl₀), Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact h_step_6366 ∅ m (η i) (η' i hi) (α i hi)
      (fun w _ => h_step_46154 i _ (by rw [aux_sym_2202]; exact h_step_1174 i hi)) (aux_sym_600 i hi) (hα i hi) (hα0 i hi)
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ => h_step_37199 l)
  · intro w hw
    obtain ⟨l, -, hwl⟩ := Finset.mem_biUnion.1 hw
    have h0 : 0 ≤ numberFieldMvpolyCoeffDef G + (finrank ℚ E : ℝ) := by
      have := le_of_number_field_mvpoly_lem_11 G
      positivity
    refine of_number_field_lem_20 (h_step_46172 l w hwl)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
      (mul_le_mul_of_nonneg_right ?_ h0)
    exact Nat.cast_le.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  · intro β hβ
    obtain ⟨i, ⟨hi, h_step_43592⟩, h2⟩ := hN₀ E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' hmaps => ?_⟩
    · obtain ⟨G', h_step_34074, h_step_30098⟩ := h_step_43592 _ ⟨i', rfl⟩
      refine ⟨G', hβ.mono N₀ _ h_step_34074, ?_⟩
      have h_step_25833 : η i ≠ 0 := fun h => (h_step_24706 i _ hi).1 (by rw [h, zero_div])
      have hr0 := hrj (y i)
      have key := aux_sym_8526 (η i) (s i' ^ m / (r (j (y i)) ^ m * η i ^ k)) (α i hi) G' i' (j (y i))
        (by field_simp) h_step_30098 (hα i hi)
      rw [mul_pow, ← pow_mul]
      linear_combination l₀ ^ (m * k) * key
    · have hcomm : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
        simp only [Category.assoc, φ.isPullback.w]
        rw [← Category.assoc (schemeDef_143 _), (h_step_9001 E φ.C).1, ← Category.assoc x.1, x.2,
          Category.id_comp]
      obtain ⟨l, aux_sym_7917⟩ := h2 φ.C.field (algebraMap E φ.C.field) φ.q β' hβ' hmaps hcomm
      obtain ⟨w, h_step_22276, h_step_34073⟩ := h_step_13583 l β' (η i) (η' i hi) hβ' aux_sym_7917 (aux_sym_600 i hi)
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem N' (Finset.mem_univ l)
      refine ⟨w, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h_step_22276⟩,
        aux_lem_22902 h_step_34073 ?_⟩
      rw [hd, ← mul_assoc]
      exact hβ'.mono _ _

end aux_sym_5167.AuxNs2369.AuxNs409
