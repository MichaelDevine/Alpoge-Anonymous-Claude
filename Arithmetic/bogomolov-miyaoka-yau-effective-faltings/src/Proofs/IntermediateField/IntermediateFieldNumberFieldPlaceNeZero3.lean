module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq28
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe16
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe35
public import Proofs.NumberField.NumberFieldPlaceMvpolyNeZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open NumberField Height Module MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

open Classical in
theorem aux_ne_zero_lem_260 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (S : AuxNs1802) (g : ℕ) (θ : S.k)
    (hS : S.AuxNs3915 g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C) (aux_sym_6910 : ∀ i, aux_sym_6190 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => aux_sym_104 θ lam y t)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => aux_sym_104 θ lam y t) (aux_sym_104 θ lam y i))
    (aux_sym_1508 : Basis (Fin T₀.card) (gen (aux_sym_104 θ lam y)) (Derivation ℚ (gen (aux_sym_104 θ lam y)) (gen (aux_sym_104 θ lam y))))
    (h_step_35907 : aux_sym_8946.auxDef_5423 (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508) (auxDef_812 T₀)) (j₀ : Fin N) {e : ℕ}
    (J : Fin e → Fin T₀.card → Fin p) :
    ∃ (B : Finset (Fin T₀.card → gen (aux_sym_104 θ lam y))) (𝒢 : Finset (gen (aux_sym_104 θ lam y))),
      B.card ≤ G^[20] m ∧
      (∀ β ∈ B, (∀ i, AuxNs6360 2 (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x (β i)) ∧
        (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671 β ≠ 0) ∧
      Field.AuxNs1384 (G^[20] m) ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x ∘ auxDef_812 T₀) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : AuxStruct13 (gen (aux_sym_104 θ lam y)) F), (∀ t ∈ 𝒢, t ∈ z.A) →
        (∀ b, (aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).x b ∈ z.A) →
        (∃ s, z.val (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s)) ≠ 0) → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, numberFieldPlaceFinsetDef_3 S.ω.Λ v fun l => z.val (aux_sym_296 S θ lam y j l)) →
        ∃ (a : InfinitePlace F → B) (b : FinitePlace F → B),
          logHeight (fun s => z.val (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s))) ≤
            aux_sym_5267 (fun β : B => z.val ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671 (β : Fin T₀.card → gen (aux_sym_104 θ lam y))))
              (fun β i => z.val ((β : Fin T₀.card → gen (aux_sym_104 θ lam y)) i)) a b +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) + G^[20] (m + finrank ℚ F) := by
  obtain ⟨_, hD, -⟩ := id hS
  have hr : S.r + 1 ≤ g := hD.2.2.2.1
  have h_step_39204 : S.ω.g ≤ g := hD.2.2.2.2.2.1
  obtain ⟨h_step_17621, h_step_22959, h_step_34634⟩ := card_le_of_intermediate_field_derivation_lem hL hG S g θ hS hθ C N p n o y lam aux_sym_6910
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m hgm hcard T₀ hind aux_sym_2965 aux_sym_1508 h_step_35907
  refine ⟨frames S θ lam y aux_sym_1508, aux_sym_77 S θ lam y hθ n aux_sym_1508, h_step_17621,
    fun β hβ => ⟨h_step_22959 β hβ, (Finset.mem_filter.1 hβ).2⟩, h_step_34634, ?_⟩
  intro F _ _ z h_step_19002 hxA ⟨s₀, hs₀⟩ T hT
  have hx : ∀ b, aux_sym_313 (aux_sym_104 θ lam y) b ∈ z.A := hxA
  have hy' : ∀ j, 0 < n j ∧ S.ω.auxDef_5983 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.aux_sym_42 b (o j) (fun l => y (j, l)) D = n j • w D i :=
    fun j => ⟨(hy j).1, (hy j).2.2.1, (hy j).2.2.2⟩
  have h_step_11789 : intermediateFieldAlgHomDef_3 S θ lam y hθ ∈ z.A := h_step_19002 _ (by simp [aux_sym_77])
  have h_step_49849 : z.val (aux_sym_296 S θ lam y j₀ (o j₀)) = 1 := by
    rw [show aux_sym_296 S θ lam y j₀ (o j₀) = 1 from Subtype.ext (hy j₀).2.2.1.2.1, aux_lem_319]
  set aux_sym_6865 : Fin e → F := fun s => z.val (aux_sym_14 S θ lam y hθ n o j₀ aux_sym_1508 (J s))
  set PB : (F → ℝ) → ℝ := fun f => prodDef_31 f g (intermediateFieldOptionDef_2 S θ lam y hθ z)
  have h_step_55255 : ∀ f, 0 ≤ PB f := fun f => Finset.prod_nonneg fun q _ =>
    pow_nonneg ((zero_le_one).trans (le_max_left _ _)) _
  have h_step_55390 : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2) i,
      aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)) ∈ aux_sym_2772 S θ lam y := fun j b τ ε i =>
    Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩
  have hframe : ∀ (j : Fin N) (b : Fin (S.r + 1)) (τ : Fin T₀.card → Fin (S.r + 1)) (ε : Fin (S.r + 1) → Fin 2),
      z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ≠ 0 →
      (fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aux_sym_1508 := fun j b τ ε h =>
    (mem_of_intermediate_field_derivation_lem_6 S θ lam y hθ n aux_sym_1508 _ (h_step_55390 j b τ ε)
      fun h0 => h (by rw [h0, aux_sym_290])).1
  have h_step_40657 : ∀ (f : F → ℝ) (K L : ℝ), f (aux_sym_6865 s₀) ≤ K * L → 0 < f (aux_sym_6865 s₀) → L ≠ 0 := by
    intro f K L h1 h2 h3
    rw [h3, mul_zero] at h1
    linarith
  set h_step_5374 : Fin (S.r + 1) → Fin (S.r + 1) → Fin 2 := fun b l =>
    if l ∉ S.ω.Λ b ∧ z.val (aux_sym_296 S θ lam y j₀ l) = 0 then 1 else 0 with h_step_32829
  have h_step_42206 : ∀ b, ∀ l ∈ S.ω.Λ b, h_step_5374 b l = 0 := fun b l hl => by simp [h_step_32829, hl]
  have h_step_34052 : ∀ b, z.val (aux_sym_296 S θ lam y j₀ b) ≠ 0 → ∀ l,
      z.val (aux_sym_2394 S θ lam y j₀ b l (h_step_5374 b l)) ≠ 0 := by
    intro b hb l
    rw [aux_lem_22758 S θ lam y hθ n aux_sym_1508 z h_step_19002 hx j₀ b l _ hb]
    by_cases hl : l ∈ S.ω.Λ b
    · rw [h_step_42206 b l hl]
      simpa using div_ne_zero (ne_zero_of_intermediate_field_number_field_lem S θ lam y g hS hθ o (fun j => (hy j).2.2.1) z h_step_11789
        hx j₀ b hb l hl) hb
    · by_cases h0 : z.val (aux_sym_296 S θ lam y j₀ l) = 0
      · simp [h_step_32829, hl, h0]
      · simpa [h_step_32829, hl, h0] using div_ne_zero h0 hb
  have h_step_19155 : ∀ b, z.val (aux_sym_296 S θ lam y j₀ b) ≠ 0 → ∀ l ∉ S.ω.Λ b,
      z.val (aux_sym_2394 S θ lam y j₀ b l (h_step_5374 b l)) ≠ 0 := fun b hb l _ => h_step_34052 b hb l
  have hmax : ∀ f : F → ℝ, f 1 = 1 → f 0 = 0 →
      ∃ b, z.val (aux_sym_296 S θ lam y j₀ b) ≠ 0 ∧
        ∀ l, f (z.val (aux_sym_296 S θ lam y j₀ l)) ≤ f (z.val (aux_sym_296 S θ lam y j₀ b)) := by
    intro f h1 h_step_44196
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ
      (fun b => f (z.val (aux_sym_296 S θ lam y j₀ b))) Finset.univ_nonempty
    refine ⟨b, fun h0 => ?_, fun l => hbmax l (Finset.mem_univ _)⟩
    have := hbmax (o j₀) (Finset.mem_univ _)
    rw [h_step_49849, h1, h0, h_step_44196] at this
    linarith
  set A : ℕ := ((S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g) ^ T₀.card with h_step_53407
  have hinf : ∀ v : InfinitePlace F, ∃ β ∈ frames S θ lam y aux_sym_1508, ∀ s,
      v (aux_sym_6865 s) ≤ ((A : ℝ) * PB (fun x => v x) ^ T₀.card) * v (z.val (auxDef_8630 S θ lam y aux_sym_1508 β)) := by
    intro v
    obtain ⟨b, hb, hbmax⟩ := hmax (fun x => v x) (map_one v) (map_zero v)
    have hvb : 0 < v (z.val (aux_sym_296 S θ lam y j₀ b)) := (InfinitePlace.pos_iff (w := v)).2 hb
    have aux_sym_8683 : ∀ l, v (z.val (aux_sym_296 S θ lam y j₀ l) / z.val (aux_sym_296 S θ lam y j₀ b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l
    have hcc := fun i l => le_of_intermediate_field_number_field_lem_3 S θ lam y g hS hθ n aux_sym_1508 z h_step_19002 hx j₀ b hb v aux_sym_8683 i l
    have hg2 : ∀ l, v (if l ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j₀ b l (h_step_5374 b l))) ≤ 2 := by
      intro l
      split_ifs
      · rw [map_one]; norm_num
      · rw [aux_lem_22758 S θ lam y hθ n aux_sym_1508 z h_step_19002 hx j₀ b l _ hb]
        refine (AbsoluteValue.add_le v.1 _ _).trans ?_
        show v _ + v _ ≤ 2
        rw [InfinitePlace.map_natCast]
        have : ((h_step_5374 b l : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (h_step_5374 b l).isLt
        linarith [aux_sym_8683 l]
    have hB0 : 0 ≤ (S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2 := by
      have := h_step_55255 (fun x => v x); positivity
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), v ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i))))) ≤
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n j₀ : ℝ))⁻¹ ^ T₀.card ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy j₀).1))
      have aux_sym_8200 : ∏ i, v (z.val (intermediateFieldDef_41 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i))))) ≤
          ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        exact mul_le_mul (hcc _ _) (hg2 _) (apply_nonneg _ _) (by have := h_step_55255 (fun x => v x); positivity)
      calc ((n j₀ : ℝ))⁻¹ ^ T₀.card * _ ≤ 1 * _ :=
            mul_le_mul hn1 aux_sym_8200 (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    have hloc : ∀ s, aux_sym_6865 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i))))) *
        z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i))) := fun s => by
      have h0 := sum_prod_eq_of_intermediate_field_lem_2 S θ lam y hθ n o w hy' j₀ aux_sym_1508 (J s) z
      have h1 := h0 h_step_19002 j₀ b hb
      have h2 := h1 (h_step_5374 b) (h_step_42206 b)
      have h := h2 (h_step_19155 b hb)
      convert h using 4
    obtain ⟨τ, hτ⟩ := AuxNs2516.card_le_of_place_sum_lem (S := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) v aux_sym_6865
      (fun s τ => (n j₀ : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j₀ b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i)))))
      (fun τ => z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j₀ b (τ i) (h_step_5374 b (τ i))))
      (((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card) ha hloc
    have hK : (Fintype.card (Fin T₀.card → Fin (S.r + 1)) : ℝ) *
        ((S.ω.g : ℝ) * 2 ^ g * PB (fun x => v x) * 2) ^ T₀.card ≤ (A : ℝ) * PB (fun x => v x) ^ T₀.card := by
      have := h_step_55255 (fun x => v x)
      simp only [h_step_53407, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ ((S.r : ℝ) + 1) * 2)
        (by positivity : (0 : ℝ) ≤ 2 ^ g)) this]
    refine ⟨_, hframe j₀ b τ (h_step_5374 b) fun h0 => ?_, fun s => (hτ s).trans
      (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀) (not_lt.2 h1)
  have aux_sym_1276 : ∀ (ν : FinitePlace F) (k : ℕ), ν (k : F) ≤ 1 := fun ν k =>
    AuxNs2516.aux_sym_5174 ν
      (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  set aux_sym_7932 : FinitePlace F → ℝ := fun ν => ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
  have h_step_50328 : ∀ (ν : FinitePlace F) j, 1 ≤ (ν (n j : F))⁻¹ := fun ν j => by
    have hpos : 0 < ν (n j : F) := (FinitePlace.pos_iff (w := ν)).2 (Nat.cast_ne_zero.2 (hy j).1.ne')
    exact (one_le_inv₀ hpos).2 (aux_sym_1276 ν _)
  have hnle : ∀ (ν : FinitePlace F) j, (ν (n j : F))⁻¹ ≤ ∏ j', (ν (n j' : F))⁻¹ := by
    intro ν j
    calc (ν (n j : F))⁻¹ = ∏ j', if j' = j then (ν (n j' : F))⁻¹ else 1 := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun j' _ => by split_ifs <;> positivity) fun j' _ => by
          split_ifs with h
          · exact le_rfl
          · exact h_step_50328 ν j'
  have h_step_37283 : ∀ ν, 0 ≤ aux_sym_7932 ν := fun ν => pow_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ =>
    inv_nonneg.2 (apply_nonneg _ _)) (h_step_55255 _)) _
  have hgen : ∀ (ν : FinitePlace F) (j : Fin N) (b : Fin (S.r + 1)), z.val (aux_sym_296 S θ lam y j b) ≠ 0 →
      (∀ l, ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) ≤ 1) →
      ∀ ε : Fin (S.r + 1) → Fin 2, (∀ l ∈ S.ω.Λ b, ε l = 0) →
      (∀ l, z.val (aux_sym_2394 S θ lam y j b l (ε l)) ≠ 0) →
      ∃ τ : Fin T₀.card → Fin (S.r + 1), (fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) ∈ frames S θ lam y aux_sym_1508 ∧
        ∀ s, ν (aux_sym_6865 s) ≤ aux_sym_7932 ν *
          ν (z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)))) := by
    intro ν j b hb aux_sym_8683 ε hε0 h_step_21398
    have hloc : ∀ s, aux_sym_6865 s = ∑ τ : Fin T₀.card → Fin (S.r + 1), ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))) := fun s => by
      have h0 := sum_prod_eq_of_intermediate_field_lem_2 S θ lam y hθ n o w hy' j₀ aux_sym_1508 (J s) z
      have h := h0 h_step_19002 j b hb ε hε0 (fun l _ => h_step_21398 l)
      convert h using 4
    have aux_sym_2961 : ∀ l, ν (if l ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b l (ε l))) ≤ 1 := by
      intro l
      split_ifs
      · rw [map_one]
      · rw [aux_lem_22758 S θ lam y hθ n aux_sym_1508 z h_step_19002 hx j b l _ hb]
        exact (FinitePlace.add_le ν _ _).trans (max_le (aux_sym_8683 l) (aux_sym_1276 ν _))
    have ha : ∀ (s : Fin e) (τ : Fin T₀.card → Fin (S.r + 1)), ν ((n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))))) ≤ aux_sym_7932 ν := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, map_prod]
      show _ ≤ ((∏ j, (ν (n j : F))⁻¹) * PB (fun x => ν x)) ^ T₀.card
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_left₀ (inv_nonneg.2 (apply_nonneg _ _)) (hnle ν j) _) ?_
        (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
        (pow_nonneg (Finset.prod_nonneg fun j _ => inv_nonneg.2 (apply_nonneg _ _)) _)
      rw [← Fin.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
      rw [map_mul]
      calc _ ≤ PB (fun x => ν x) * 1 :=
            mul_le_mul (le_of_intermediate_field_number_field_lem S θ lam y g hS hθ n aux_sym_1508 z h_step_19002 hx j b hb ν aux_sym_8683 _ _) (aux_sym_2961 _)
              (apply_nonneg _ _) (h_step_55255 _)
        _ = _ := mul_one _
    obtain ⟨τ, hτ⟩ := le_of_number_field_place_lem_9 (ι := Fin e)
      (Θ := Fin T₀.card → Fin (S.r + 1)) ν aux_sym_6865
      (fun s τ => (n j : F)⁻¹ ^ T₀.card *
        ∏ i, z.val (intermediateFieldDef_41 S θ lam y hθ j b (J s i) (τ i)) *
          (if τ i ∈ S.ω.Λ b then 1 else z.val (aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)))))
      (fun τ => z.val (auxDef_8630 S θ lam y aux_sym_1508 fun i => aux_sym_2394 S θ lam y j b (τ i) (ε (τ i))))
      (aux_sym_7932 ν) (h_step_37283 ν) ha hloc
    refine ⟨τ, hframe j b τ ε fun h0 => ?_, hτ⟩
    have h1 := hτ s₀
    rw [h0, map_zero, mul_zero] at h1
    exact absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀) (not_lt.2 h1)
  have hfin : ∀ ν : FinitePlace F, ∃ β ∈ frames S θ lam y aux_sym_1508,
      (∀ s, ν (aux_sym_6865 s) ≤ aux_sym_7932 ν * ν (z.val (auxDef_8630 S θ lam y aux_sym_1508 β))) ∧ (∀ i, z.val (β i) ≠ 0) ∧
        (ν ∉ T → ∀ i, ν (z.val (β i)) = 1) := by
    intro ν
    by_cases h_step_14029 : ν ∈ T
    · obtain ⟨b, hb, hbmax⟩ := hmax (fun x => ν x) (map_one ν) (map_zero ν)
      have h_step_37846 : 0 < ν (z.val (aux_sym_296 S θ lam y j₀ b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have aux_sym_8683 : ∀ l, ν (z.val (aux_sym_296 S θ lam y j₀ l) / z.val (aux_sym_296 S θ lam y j₀ b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_step_37846]; exact hbmax l
      obtain ⟨τ, h_step_43447, hτ⟩ := hgen ν j₀ b hb aux_sym_8683 (h_step_5374 b) (h_step_42206 b) (h_step_34052 b hb)
      exact ⟨_, h_step_43447, hτ, fun i => h_step_34052 b hb _, fun h => absurd h_step_14029 h⟩
    · obtain ⟨j, b, hΛ, hb, h_step_47892⟩ := hT ν h_step_14029
      have h_step_37846 : 0 < ν (z.val (aux_sym_296 S θ lam y j b)) := (FinitePlace.pos_iff (w := ν)).2 hb
      have aux_sym_8683 : ∀ l, ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one h_step_37846]; exact h_step_47892 l
      set ε : Fin (S.r + 1) → Fin 2 := fun l =>
        if ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) = 1 then 0 else 1
      have hunit : ∀ l, ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b) + ((ε l : ℕ) : F)) = 1 := by
        intro l
        by_cases h : ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt := lt_of_le_of_ne (aux_sym_8683 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) 1
          have h2 := FinitePlace.add_le ν (z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b) + 1)
            (-(z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)))
          rw [map_one] at h1
          rw [show z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b) + 1 +
            -(z.val (aux_sym_296 S θ lam y j l) / z.val (aux_sym_296 S θ lam y j b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have h_step_21398 : ∀ l, z.val (aux_sym_2394 S θ lam y j b l (ε l)) ≠ 0 := fun l h0 => by
        have h1 := hunit l
        rw [← aux_lem_22758 S θ lam y hθ n aux_sym_1508 z h_step_19002 hx j b l _ hb, h0, map_zero] at h1
        exact zero_ne_one h1
      obtain ⟨τ, h_step_43447, hτ⟩ := hgen ν j b hb aux_sym_8683 ε (fun l hl => by rw [hΛ] at hl; simp at hl) h_step_21398
      refine ⟨_, h_step_43447, hτ, fun i => h_step_21398 _, fun _ i => ?_⟩
      show ν (z.val (aux_sym_2394 S θ lam y j b (τ i) (ε (τ i)))) = 1
      rw [aux_lem_22758 S θ lam y hθ n aux_sym_1508 z h_step_19002 hx j b _ _ hb]
      exact hunit _
  choose h_step_7396 h_step_29591 h_step_52409 using hinf
  choose h_step_6420 h_step_27026 h_step_33515 aux_sym_8036 hunit using hfin
  refine ⟨fun v => ⟨h_step_7396 v, h_step_29591 v⟩, fun ν => ⟨h_step_6420 ν, h_step_27026 ν⟩, ?_⟩
  have h_step_24792 := hcard
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h_step_24792
  have aux_sym_3668 : 2 ≤ m := by omega
  have hκ : Fintype.card (Option (Fin p × Fin S.ω.g)) ≤ m := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have hd : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by rw [Fintype.card_option, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega)
  have hN : N ≤ m := (Nat.le_mul_of_pos_right N (by omega : 0 < S.r + 1)).trans (by omega)
  have hA : 1 ≤ A ∧ A ≤ (2 ^ (m + 2) * m ^ 2) ^ m := by
    have hbase : (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ 2 ^ (m + 2) * m ^ 2 := by
      have h1 : S.r + 1 ≤ m := hr.trans hgm
      have h2 : S.ω.g + 1 ≤ 2 * m := by omega
      have h3 : 2 ^ g ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgm
      calc (S.r + 1) * 2 * (S.ω.g + 1) * 2 ^ g ≤ m * 2 * (2 * m) * 2 ^ m := by gcongr
        _ = 2 ^ (m + 2) * m ^ 2 := by ring
    have hm0 : 0 < m := by omega
    exact ⟨Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by positivity)),
      (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) hd)⟩
  have h_step_7183 : ∀ ia, aux_sym_1582 S θ lam y ia ∈ z.A := fun ia => h_step_19002 _ (by simp [aux_sym_77])
  obtain ⟨h_step_21309, h_step_50708, h_step_25493, hbound⟩ := log_sum_le_lem_75 hL hG (intermediateFieldOptionDef_2 S θ lam y hθ z) g m T₀.card N A n
    (mvpoly_aeval_ne_zero_of_intermediate_field_lem_5 S θ lam y g hS hθ aux_sym_6910 z h_step_11789 h_step_7183) aux_sym_3668 hκ hgm hd hN
    (fun j => ⟨(hy j).1, (hy j).2.1.trans hgm⟩) hA
  have h_step_32314 := AuxNs5524.place_ideal_le_of_number_field_lem_7 aux_sym_6865 s₀ hs₀
    (fun β : frames S θ lam y aux_sym_1508 =>
      z.val ((aux_decl_605 (aux_sym_104 θ lam y) aux_sym_1508).aux_sym_10671 (β : Fin T₀.card → gen (aux_sym_104 θ lam y))))
    (fun β i => z.val ((β : Fin T₀.card → gen (aux_sym_104 θ lam y)) i))
    (fun v => ⟨h_step_7396 v, h_step_29591 v⟩) (fun ν => ⟨h_step_6420 ν, h_step_27026 ν⟩)
    (fun v h0 => absurd ((InfinitePlace.pos_iff (w := v)).2 hs₀)
      (not_lt.2 (by have h1 := h_step_52409 v s₀; rw [show z.val (auxDef_8630 S θ lam y aux_sym_1508 (h_step_7396 v)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν h0 => absurd ((FinitePlace.pos_iff (w := ν)).2 hs₀)
      (not_lt.2 (by have h1 := h_step_33515 ν s₀; rw [show z.val (auxDef_8630 S θ lam y aux_sym_1508 (h_step_6420 ν)) = 0 from h0,
        map_zero, mul_zero] at h1; exact h1)))
    (fun ν t => aux_sym_8036 ν t)
    (fun v => (A : ℝ) * PB (fun x => v x) ^ T₀.card) h_step_21309 h_step_52409 aux_sym_7932 h_step_50708 h_step_25493 h_step_33515
  have hbound' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((A : ℝ) * PB (fun x => v x) ^ T₀.card) +
      ∑ᶠ ν : FinitePlace F, Real.log (aux_sym_7932 ν) ≤ G^[20] (m + finrank ℚ F) := hbound
  have step : ∀ {a b c d u t : ℝ}, b + c ≤ t → d ≤ u → a + b + c + d ≤ a + u + t := by
    intros; linarith
  refine le_trans h_step_32314 (step hbound' ?_)
  rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_le_sum fun ν _ => ?_
    split_ifs
    · exact le_rfl
    · exact Real.log_natCast_nonneg _
  · intro ν hν
    by_contra h_step_14029
    exact hν (if_neg (by push_neg; exact hunit ν h_step_14029))

end AuxNs3019.AuxNs3294.AuxNs6077
