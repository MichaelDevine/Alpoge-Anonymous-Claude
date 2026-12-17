module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq30

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

section Values
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

theorem aux_sym_6400 {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem _)]; exact map_zero z.φ

theorem aux_lem_530 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [aux_sym_6400 z (add_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_add]; rfl

theorem aux_lem_585 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy, ← map_mul]; rfl

theorem aux_eq_lem_4 (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [aux_sym_6400 z (natCast_mem _ k), hk, map_natCast]

theorem aux_lem_319 : z.val 1 = 1 := by simpa using aux_eq_lem_4 z 1

theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_290 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      aux_lem_530 z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem aux_lem_14696 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_319 z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      aux_lem_585 z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem aux_lem_531 {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using aux_lem_14696 z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem aux_eq_lem_6566 [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [aux_eq_lem_4, aux_sym_290] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := aux_lem_585 z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, aux_lem_319, aux_eq_lem_4] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem le_of_number_field_place_lem_9 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨aux_sym_10320, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨aux_sym_10320, fun s => ?_⟩
  rw [hf s]
  refine AuxNs2516.sum_le_of_place_finset_lem_3 w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : AuxNs1802) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem mem_of_intermediate_field_derivation_lem (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : aux_sym_2394 S θ lam y j b l ε ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508 := by
  simp only [aux_sym_77, aux_sym_2772, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem mem_of_intermediate_field_derivation_lem_8 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    intermediateFieldDef_41 S θ lam y hθ j b i l ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508 := by
  simp only [aux_sym_77, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem mem_of_intermediate_field_derivation_lem_3 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (j : Fin N) : ((n j : gen (aux_sym_104 θ lam y)))⁻¹ ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508 := by
  simp only [aux_sym_77, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem mem_of_intermediate_field_derivation_lem_6 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (β : Fin d → gen (aux_sym_104 θ lam y)) (hβ : ∀ i, β i ∈ aux_sym_2772 S θ lam y)
    (h0 : auxDef_8630 S θ lam y aux_sym_1508 β ≠ 0) : β ∈ frames S θ lam y aux_sym_1508 ∧
      auxDef_8630 S θ lam y aux_sym_1508 β ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508 := by
  have hF : β ∈ frames S θ lam y aux_sym_1508 := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [aux_sym_77, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem aux_lem_22758 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    {F : Type} [Field F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F) (hA : ∀ t ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508, t ∈ z.A)
    (hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) :
    z.val (aux_sym_2394 S θ lam y j b l ε) =
      z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b) + ((ε : ℕ) : F) := by
  have h_step_32148 := hA _ (mem_of_intermediate_field_derivation_lem S θ lam y hθ n aux_sym_1508 j b l ε)
  have aux_sym_7039 := aux_mem_lem_570 S θ lam y z hx j l
  have hpb := aux_mem_lem_570 S θ lam y z hx j b
  have hyb : aux_sym_296 S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, aux_sym_290])
  have hq : aux_sym_2394 S θ lam y j b l ε - ((ε : ℕ) : gen (aux_sym_104 θ lam y)) ∈ z.A := sub_mem h_step_32148 (natCast_mem _ _)
  have hK : (aux_sym_2394 S θ lam y j b l ε - ((ε : ℕ) : gen (aux_sym_104 θ lam y))) * aux_sym_296 S θ lam y j b =
      aux_sym_296 S θ lam y j l := by
    simp [aux_sym_2394, div_mul_cancel₀ _ hyb]
  have h1 := aux_lem_585 z hq hpb
  rw [hK] at h1
  have h2 : z.val (aux_sym_2394 S θ lam y j b l ε) =
      z.val (aux_sym_2394 S θ lam y j b l ε - ((ε : ℕ) : gen (aux_sym_104 θ lam y))) + ((ε : ℕ) : F) := by
    rw [← aux_eq_lem_4 z (K := gen (aux_sym_104 θ lam y)) (ε : ℕ), ← aux_lem_530 z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem sum_prod_eq_of_intermediate_field_lem_2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aux_sym_1508 : Basis (Fin d) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F)
    (hA : ∀ t ∈ aux_sym_77 S θ lam y hθ n aux_sym_1508, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (aux_sym_296 S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (aux_sym_2394 S θ lam y j b l (ε l)) ≠ 0) :
    z.val (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show aux_sym_296 S θ lam y j b = 0 from Subtype.ext h0, aux_sym_290])
  have h_step_1064 : ∀ l ∉ S.ω.Λ b, aux_sym_2394 S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, aux_sym_290])
  rw [sum_prod_eq_of_intermediate_field_lem S θ lam y hθ n o w hy j₀ aux_sym_1508 J j b hyb ε hε0 h_step_1064]
  have hc : ∀ i l, intermediateFieldDef_41 S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (mem_of_intermediate_field_derivation_lem_8 S θ lam y hθ n aux_sym_1508 j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else aux_sym_2394 S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (mem_of_intermediate_field_derivation_lem S θ lam y hθ n aux_sym_1508 j b l (ε l))
  have h_step_13826 : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else aux_sym_2394 S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact aux_lem_319 z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      auxDef_8630 S θ lam y aux_sym_1508 (fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : auxDef_8630 S θ lam y aux_sym_1508 (fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (mem_of_intermediate_field_derivation_lem_6 S θ lam y hθ n aux_sym_1508 _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (mem_of_intermediate_field_derivation_lem_3 S θ lam y hθ n aux_sym_1508 j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, intermediateFieldDef_41 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have h_step_12338 : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, intermediateFieldDef_41 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)))) *
      auxDef_8630 S θ lam y aux_sym_1508 (fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [aux_lem_585 z (pow_mem hinv _) (sum_mem fun τ _ => h_step_12338 τ), aux_lem_531 z hinv,
    aux_eq_lem_6566 z _ (hy j).1 hinv, sum_lem_4 z _ _ fun τ _ => h_step_12338 τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [aux_lem_585 z (hp τ) (hlj τ), aux_lem_14696 z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [aux_lem_585 z (hc _ _) (hg _), h_step_13826]]
  ring

end AuxNs3019.AuxNs3294.AuxNs6077
