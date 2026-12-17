module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly68

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892
  IntermediateFieldNumberFieldNs33

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_3525 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_986 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _

end AuxNs1028

private theorem aux_lt_lem_200 {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem aux_lt_lem_1121 (hG : aux_sym_8606 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem aux_le_lem_7261 (hG : aux_sym_8606 G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lt_lem_1121 hG _).le

private theorem aux_le_lem_4981 (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := aux_le_lem_7261 hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem aux_le_lem_8709 (hG : aux_sym_8606 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (aux_lt_lem_1121 hG _))

private theorem aux_lem_24564 (hG : aux_sym_8606 G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (aux_le_lem_4981 hG hij hb)

private theorem aux_le_lem_1652 (hG : aux_sym_8606 G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem aux_lem_20675 (hG : aux_sym_8606 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := aux_lem_24564 hG hx (le_max_left i j) le_rfl
  have hy' := aux_lem_24564 hG hy (le_max_right i j) le_rfl
  have h := aux_le_lem_1652 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem aux_lem_5778 (hG : aux_sym_8606 G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := aux_lem_24564 hG hx (le_max_left i j) le_rfl
  have hy' := aux_lem_24564 hG hy (le_max_right i j) le_rfl
  have h := aux_le_lem_1652 hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem aux_le_lem_5286 (hG : aux_sym_8606 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem aux_lem_21971 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private theorem aux_lem_20031 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : AuxNs143 F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : AuxNs302 𝓑 P y g H) (hg : g ≤ g') :
    AuxNs302 𝓑 P y g' H where
  aux_sym_5632 := h.aux_sym_5632
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  aux_sym_1636 := fun l => (h.aux_sym_1636 l).trans hg
  basis := fun l => ⟨aux_lem_21971 (h.basis l).1 hg le_rfl, aux_lem_21971 (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem aux_lem_27346 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : AuxNs6360 g w x) (hg : g ≤ g') : AuxNs6360 g' w x := by
  obtain ⟨a, b, ha, hb, aux_sym_989, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, aux_sym_989, he⟩

private theorem of_number_field_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : AuxNs143 F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : aux_decl_252 F K}
    (hT : AuxNs5212 𝓑 y t₀ y₀ a H₁ O) (h_step_43670 : ht (aux_sym_42 O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (h_step_24774 : 0 ≤ H₁) :
    AuxNs5089 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, aux_sym_6395, -, hmem, hy, h_step_52443, hτ, -, -⟩ := hT
  refine ⟨hD, aux_sym_6395, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have h_step_5880 := aux_le_lem_3525 (aux_sym_42 O 𝓑.t)
  have h_step_15993 := aux_le_lem_3525 (aux_sym_42 O y)
  have aux_sym_8729 : ht (aux_sym_42 O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (aux_sym_42 O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have aux_sym_5471 : ht (aux_sym_42 O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (aux_sym_42 O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have aux_sym_5185 : 1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have aux_sym_514 : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(h_step_52443 l).1]
  · nlinarith [(h_step_52443 l).2]

end Arith

private theorem aux_le_lem_4555 {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ h_step_6337 c₆ k₂ K₂ gb h_step_17870 β : ℕ}
    (hG : aux_sym_8606 G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * aux_decl_521 b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (h_step_2107 : h_step_6337 = 2 * a * (1 + a))
    (h_step_48336 : c₆ = γ * a + h_step_6337 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (h_step_26086 : h_step_17870 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ h_step_6337 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * h_step_17870 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + h_step_6337 * (1 + a + K₂) + h_step_6337 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ h_step_2107 h_step_48336 hk₂ hK₂ hgb h_step_26086 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * aux_decl_521 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_step_6337 := 2 * a * (1 + a) with h_step_2107
  set c₆ := γ * a + h_step_6337 * a with h_step_48336
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_step_17870 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_step_26086
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have aux_sym_1288 : b ≤ G^[1] g := le_rfl
  have h_step_37373 : aux_decl_521 b ≤ G^[13] g := by
    have h2 := aux_lem_5778 hG (aux_le_lem_8709 hG 12 g) (aux_lem_5778 hG (aux_lem_5778 hG aux_sym_1288 aux_sym_1288) aux_sym_1288)
    calc aux_decl_521 b = 12 * (b * b * b) := by simp only [aux_decl_521]; ring
      _ ≤ _ := aux_lem_24564 hG h2 (by norm_num) le_rfl
  have h_step_41694 : g₂ ≤ G^[17] g := by
    have h2 := aux_lem_20675 hG (aux_lem_20675 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 g) aux_sym_1288)
      (aux_lem_5778 hG (aux_le_lem_8709 hG 2 g) (aux_lem_5778 hG h_step_37373 h_step_37373))) (aux_le_lem_8709 hG 3 g)
    calc g₂ = 2 * b + 2 * (aux_decl_521 b * aux_decl_521 b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := aux_lem_24564 hG h2 (by norm_num) le_rfl
  have AuxStruct291 : a ≤ G^[18] g := aux_le_lem_5286 hG h_step_41694
  have h_step_7089 : γ ≤ G^[18] g := aux_lem_24564 hG (aux_le_lem_5286 hG aux_sym_1288) (by norm_num) le_rfl
  have h_step_49707 : C₂ ≤ G^[24] g := by
    have h12 := aux_lem_20675 hG (aux_le_lem_8709 hG 1 g) aux_sym_1288
    have hb2 := aux_lem_20675 hG aux_sym_1288 (aux_le_lem_8709 hG 2 g)
    have h3 := aux_lem_20675 hG h12 (aux_lem_5778 hG AuxStruct291 hb2)
    exact aux_lem_24564 hG (aux_lem_5778 hG AuxStruct291 (aux_lem_20675 hG h3 (aux_lem_5778 hG AuxStruct291 h3))) (by norm_num) le_rfl
  have h_step_42783 : h_step_6337 ≤ G^[20] g :=
    aux_lem_24564 hG (aux_lem_5778 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 g) AuxStruct291) (aux_lem_20675 hG (aux_le_lem_8709 hG 1 g) AuxStruct291))
      (by norm_num) le_rfl
  have h_step_52519 : c₆ ≤ G^[22] g :=
    aux_lem_24564 hG (aux_lem_20675 hG (aux_lem_5778 hG h_step_7089 AuxStruct291) (aux_lem_5778 hG h_step_42783 AuxStruct291)) (by norm_num) le_rfl
  have aux_sym_5162 : h_step_6337 * (1 + a) * b ≤ G^[22] g :=
    aux_lem_24564 hG (aux_lem_5778 hG (aux_lem_5778 hG h_step_42783 (aux_lem_20675 hG (aux_le_lem_8709 hG 1 g) AuxStruct291)) aux_sym_1288) (by norm_num) le_rfl
  have aux_sym_6640 : k + 1 ≤ G^[2] (g + k) :=
    aux_lem_24564 hG (aux_lem_20675 hG ((aux_le_lem_7261 hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (aux_le_lem_8709 hG 1 (g + k))) (by norm_num) le_rfl
  have h_step_34607 : k₂ ≤ G^[30] (g + k) := by
    have h := aux_lem_5778 hG (aux_lem_5778 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 (g + k)) aux_sym_6640)
      (aux_lem_24564 hG h_step_52519 le_rfl (by omega))) (aux_lem_24564 hG h_step_49707 le_rfl (by omega))
    exact aux_lem_24564 hG h (by norm_num) le_rfl
  have h_step_12815 : K₂ ≤ G^[32] (g + k) :=
    aux_lem_24564 hG (aux_le_lem_5286 hG (aux_lem_20675 hG (aux_lem_24564 hG h_step_41694 le_rfl (by omega)) h_step_34607)) (by norm_num) le_rfl
  have h_step_9837 : gb ≤ G^[33] (g + k) := aux_lem_24564 hG (aux_lem_20675 hG (aux_lem_24564 hG h_step_41694 le_rfl (by omega)) h_step_12815)
    (by norm_num) le_rfl
  have h_step_11498 : h_step_17870 ≤ G^[40] (g + k) := by
    have h_step_31594 := aux_lem_24564 hG h_step_49707 le_rfl (by omega : g ≤ g + k)
    have h_step_51300 := aux_lem_24564 hG h_step_41694 le_rfl (by omega : g ≤ g + k)
    have h := aux_lem_5778 hG (aux_le_lem_5286 hG h_step_9837) (aux_lem_20675 hG (aux_lem_20675 hG
      (aux_lem_20675 hG (aux_le_lem_8709 hG 1 (g + k)) h_step_12815)
      (aux_lem_5778 hG h_step_12815 h_step_31594)) (aux_lem_5778 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 (g + k)) h_step_51300) h_step_31594))
    exact aux_lem_24564 hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (aux_lem_24564 hG h_step_52519 (by norm_num) le_rfl).trans (hL' g)
  have h_step_5179 : h_step_6337 * (1 + a) * b ≤ G' g := (aux_lem_24564 hG aux_sym_5162 (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * h_step_17870 ≤ g' := by
    have h := aux_lem_5778 hG (aux_lem_5778 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 (g + k)) aux_sym_6640)
      (aux_lem_24564 hG h_step_52519 le_rfl (by omega))) h_step_11498
    exact ((aux_lem_24564 hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have aux_sym_8971 : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := aux_lem_20675 hG (aux_le_lem_8709 hG 1 (g + k)) (aux_lem_5778 hG (aux_lem_24564 hG h_step_7089 le_rfl (by omega))
      (aux_lem_20675 hG (aux_le_lem_8709 hG 1 (g + k)) h_step_12815))
    exact (aux_lem_24564 hG h (by norm_num) le_rfl).trans (hL' _)
  have h_step_3132 : 1 + h_step_6337 * (1 + a + K₂) + h_step_6337 * (1 + a) * b ≤ G' (g + k) := by
    have hc := aux_lem_24564 hG h_step_42783 le_rfl (by omega : g ≤ g + k)
    have ha' := aux_lem_24564 hG AuxStruct291 le_rfl (by omega : g ≤ g + k)
    have h := aux_lem_20675 hG (aux_lem_20675 hG (aux_le_lem_8709 hG 1 (g + k)) (aux_lem_5778 hG hc
      (aux_lem_20675 hG (aux_lem_20675 hG (aux_le_lem_8709 hG 1 (g + k)) ha') h_step_12815))) (aux_lem_24564 hG aux_sym_5162 le_rfl (by omega))
    exact (aux_lem_24564 hG h (by norm_num) le_rfl).trans (hL' _)
  have aux_sym_705 : G gb ≤ g' := ((aux_lem_24564 hG (aux_le_lem_5286 hG h_step_9837) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have aux_sym_8648 : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have h_step_51300 := aux_lem_24564 hG h_step_41694 le_rfl hx
    have ha' := aux_lem_24564 hG AuxStruct291 le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := aux_lem_5778 hG (aux_lem_20675 hG
        (aux_lem_5778 hG (aux_le_lem_8709 hG 8 _) (aux_lem_5778 hG (aux_lem_5778 hG h_step_51300 h_step_51300) h_step_51300))
        (aux_le_lem_8709 hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := aux_lem_24564 hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := aux_lem_5778 hG (aux_lem_20675 hG h_step_51300 (aux_le_lem_8709 hG 2 _)) (aux_lem_20675 hG h_step_51300 (aux_le_lem_8709 hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := aux_lem_24564 hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := aux_lem_20675 hG (aux_lem_20675 hG (aux_lem_20675 hG hβ' ha') (aux_lem_5778 hG (aux_lem_5778 hG (aux_le_lem_8709 hG 2 _) h_step_51300)
      (aux_le_lem_5286 hG hsq))) (aux_le_lem_5286 hG (aux_lem_20675 hG (aux_lem_24564 hG h_step_9837 le_rfl (by omega)) hN))
    exact (aux_lem_24564 hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, h_step_5179, A2, aux_sym_8971, h_step_3132, aux_sym_705, aux_sym_8648⟩

private theorem aux_le_lem_3630
    {a γ Gg h_step_17870 c₆ h_step_6337 K₂ k₂ C₂ b g₂ h_step_50487 k g' H hgt H₁ H₂ S aux_sym_991 h_step_6740 E h_step_954 h_step_26154 hP' τ w
    tt aux_sym_6666 : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (h_step_10178 : 0 ≤ h_step_50487) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (h_step_35445 : 0 ≤ h_step_6740) (hS0 : 0 ≤ S)
    (h_step_25072 : k₂ = 2 * (k + 1) * c₆ * C₂) (h_step_15306 : h_step_17870 = h_step_50487 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (h_step_46579 : h_step_6337 = 2 * a * (1 + a)) (h_step_22099 : γ * a ≤ c₆) (h_step_34367 : h_step_6337 * a ≤ c₆)
    (A1 : c₆ ≤ h_step_954) (h_step_5179 : h_step_6337 * (1 + a) * b ≤ h_step_954) (A2 : 2 * (k + 1) * c₆ * h_step_17870 ≤ g')
    (aux_sym_8971 : 1 + γ * (1 + K₂) ≤ h_step_26154) (h_step_3132 : 1 + h_step_6337 * (1 + a + K₂) + h_step_6337 * (1 + a) * b ≤ h_step_26154)
    (hE : H / (k + 1) + h_step_954 * h_step_6740 + h_step_26154 ≤ E) (h_step_47746 : H₁ = b * (1 + hgt)) (h_step_19662 : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (h_step_55369 : aux_sym_991 = h_step_50487 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + h_step_6740)
    (h_step_21102 : hP' ≤ Gg * (1 + (a * (aux_sym_991 + H₂ / (k₂ + 1)) + K₂))) (h_step_2665 : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + aux_sym_991 + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (h_step_36891 : tt ≤ a * (1 + H₁ + τ + w)) (h_step_17688 : aux_sym_6666 ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + aux_sym_6666 ≤ h_step_954 * hgt + E := by
  have h_step_8519 : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have h_step_32741 : 0 ≤ H₂ := by rw [h_step_19662]; positivity
  have h_step_24774 : 0 ≤ H₁ := by rw [h_step_47746]; positivity
  have h_step_31882 : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans h_step_22099
  have h_step_42258 : 0 < k + 1 := by linarith
  have hX : h_step_50487 * (1 + K₂ * (1 + H₂) + S) ≤ h_step_17870 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [h_step_19662]; linarith
    have aux_sym_7858 : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [h_step_19662] at hS; linarith
    rw [h_step_15306, mul_assoc]
    exact mul_le_mul_of_nonneg_left aux_sym_7858 h_step_10178
  have h_step_4618 : aux_sym_991 ≤ h_step_17870 * u / (g' + 1) + h_step_6740 := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [h_step_55369]; linarith
  have h_step_2491 : 0 ≤ aux_sym_991 := by rw [h_step_55369]; positivity
  have h_step_3248 : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have h_step_21466 : 0 ≤ k₂ := by rw [h_step_25072]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [h_step_19662]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), h_step_25072]
    linarith
  have hgg : c₆ * (h_step_17870 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (h_step_17870 * u / (g' + 1)) = c₆ * h_step_17870 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h_step_27189 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one h_step_42258]; linarith
    linarith
  have h_step_6520 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have h_step_30850 : 0 ≤ aux_sym_991 + H₂ / (k₂ + 1) := by
    have h_step_21466 : 0 ≤ k₂ := by rw [h_step_25072]; positivity
    positivity
  have h_step_27956 : c₆ * (aux_sym_991 + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + h_step_954 * h_step_6740 := by
    have e1 : c₆ * aux_sym_991 ≤ c₆ * (h_step_17870 * u / (g' + 1)) + c₆ * h_step_6740 := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_step_4618 h_step_31882
    have e2 : c₆ * h_step_6740 ≤ h_step_954 * h_step_6740 := mul_le_mul_of_nonneg_right A1 h_step_35445
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (aux_sym_991 + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) h_step_30850
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (aux_sym_991 + H₂ / (k₂ + 1)) + K₂)) :=
      h_step_21102.trans (mul_le_mul_of_nonneg_right h_step_2665 hB0)
    have aux_sym_7858 : γ * a * (aux_sym_991 + H₂ / (k₂ + 1)) ≤ c₆ * (aux_sym_991 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right h_step_22099 h_step_30850
    have aux_sym_755 : γ * (1 + (a * (aux_sym_991 + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (aux_sym_991 + H₂ / (k₂ + 1)) := by ring
    linarith
  · have h_step_50539 : 0 ≤ h_step_6337 := by rw [h_step_46579]; positivity
    have e1 : tt + aux_sym_6666 ≤ h_step_6337 * (1 + H₁ + τ) := by
      have aux_sym_7858 : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have aux_sym_6595 : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = h_step_6337 * (1 + H₁ + τ) := by rw [h_step_46579]; ring
      linarith
    have aux_sym_755 : h_step_6337 * (1 + H₁ + τ) ≤ h_step_6337 * (1 + H₁ + (a * (1 + H₁ + aux_sym_991 + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) h_step_50539
    have aux_sym_8197 : h_step_6337 * a * (aux_sym_991 + H₂ / (k₂ + 1)) ≤ c₆ * (aux_sym_991 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      h_step_34367 h_step_30850
    have aux_sym_1340 : h_step_6337 * (1 + a) * b * hgt ≤ h_step_954 * hgt := mul_le_mul_of_nonneg_right h_step_5179 hp0
    have aux_sym_10327 : h_step_6337 * (1 + H₁ + (a * (1 + H₁ + aux_sym_991 + H₂ / (k₂ + 1)) + K₂)) =
        h_step_6337 * (1 + a + K₂) + h_step_6337 * (1 + a) * b + h_step_6337 * (1 + a) * b * hgt +
          h_step_6337 * a * (aux_sym_991 + H₂ / (k₂ + 1)) := by rw [h_step_47746]; ring
    linarith

theorem aux_lem_19790 : auxDef_9952 := by
  intro h_step_22745 h_step_49295 h_step_36498 G G' hL h_step_10557 h_step_10988 h_step_46470 h_step_52900 hNM N Q err h_step_43326 F K _ _ _ _ P t y g k g' H E T
    hC hgen hM aux_sym_8921 h_step_31056 h_step_32104 hg' hQ hcard hE
  classical
  have hG : aux_sym_8606 G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := h_step_10988 F K P t y g (aux_decl_136 P) hC hM aux_sym_8921 le_rfl
  have hP0 : 0 ≤ aux_decl_136 P := aux_le_lem_986 P
  have h_step_8519 : 0 ≤ H := hP0.trans h_step_31056
  obtain ⟨-, -, h_step_17642, -, -⟩ := h_step_49295 F K 𝓑
  set b := G g with hb
  set r := b + 2 * aux_decl_521 b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * aux_decl_521 b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set h_step_6337 := 2 * a * (1 + a) with h_step_2107
  set c₆ := γ * a + h_step_6337 * a with h_step_48336
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set h_step_17870 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with h_step_26086
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have h_step_6172 : aux_sym_2928 F K ≤ b := h_step_17642.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (aux_lt_lem_1121 hG g)
  have aux_sym_4153 : 1 ≤ a := (Nat.zero_le g₂).trans_lt (aux_lt_lem_1121 hG g₂)
  have h_step_18351 : b ≤ g₂ := by omega
  obtain ⟨A1, h_step_5179, A2, aux_sym_8971, h_step_3132, aux_sym_705, aux_sym_8648⟩ := aux_le_lem_4555 (N := N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ h_step_2107
    h_step_48336 hk₂ hK₂ hgb h_step_26086 hβ
  have hS₂ : AuxNs302 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + aux_decl_136 P)) := aux_lem_20031 hS₁ h_step_18351
  obtain ⟨aux_sym_9380, h_step_54407, h_step_6903⟩ := le_of_poly_lem_7 h_step_22745 h_step_10557 hC hS₂ (aux_lem_21971 ht₀ h_step_18351 le_rfl)
    (aux_lem_21971 hy₀ h_step_18351 le_rfl) hM.transcendental aux_sym_4153
  have h_step_36141 : aux_sym_9380.encard ≤ ((β : ℕ) : ℕ∞) := h_step_54407
  set H₁ : ℝ := (b : ℝ) * (1 + aux_decl_136 P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have h_step_24774 : 0 ≤ H₁ := by positivity
  have h_step_15030 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have h_step_54681 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ aux_sym_4153
  have h_step_32741 : 0 ≤ H₂ := by positivity
  have h_step_12076 : H₁ ≤ H₂ := h_step_15030.trans (by rw [hH₂]; gcongr)
  have h_step_22911 : ∀ O ∈ T \ aux_sym_9380, AuxNs5089 𝓑 y₁ H₂ O := fun O hO => by
    have h := of_number_field_lem_2 (h_step_6903 O hO.2) (h_step_32104 O hO.1) (by exact_mod_cast aux_sym_4153) (by positivity) h_step_8519
      h_step_15030 h_step_24774
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have h_step_11619 : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [aux_sym_8648, Nat.zero_le (G (gb + N g'))]
  have h_step_26011 : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [aux_sym_8648, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have aux_sym_9572 : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ aux_sym_9380).encard :=
    aux_lt_lem_200 h_step_36141 hcard h_step_11619
  obtain ⟨q, h_step_38262, h_step_34090⟩ := mem_of_poly_card_lem h_step_22745 h_step_49295 h_step_10557 hS₂ (T \ aux_sym_9380)
    (fun O hO => (h_step_6903 O hO.2).2.2.2.1) (fun O hO => (h_step_6903 O hO.2).2.2.1) aux_sym_9572
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.AuxNs73 by omega)
  obtain ⟨aux_sym_4191⟩ := h_step_36498 F K hC 𝓑.D (𝓑.AuxNs73 ⊕ Option (𝓑.AuxNs73 ⊕ Fin r))
  let j : 𝓑.AuxNs73 ↪ Option (𝓑.AuxNs73 ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.AuxNs73 ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have h_step_36895 : Fintype.card (Option (𝓑.AuxNs73 ⊕ Fin r)) = Fintype.card 𝓑.AuxNs73 + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have h_step_44729 : Fintype.card (Option (𝓑.AuxNs73 ⊕ Fin r)) ≤ g₂ := by
    rw [h_step_36895]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, h_step_14826, B, h_step_25206, hΦ, h𝒰, hSc, h_step_53136, h_step_13106, h_step_3793, hB, hfin⟩ :=
    h_step_52900 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.AuxNs73 ⊕ Fin r)) aux_sym_4191 j none a₀ a₁ hS₂ h_step_12076
      (fun c => h_step_22911 _ (h_step_38262 c)) h_step_34090 h_step_44729 ho ha01
  have h_step_49059 : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ aux_sym_9380).encard :=
    aux_lt_lem_200 h_step_36141 hcard h_step_26011
  have aux_sym_10464 : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ aux_sym_9380) \ B).encard :=
    aux_lt_lem_200 (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) h_step_49059 le_rfl
  have h_step_5694 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (aux_lt_lem_1121 hG _)
  have h_step_34397 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast h_step_5694
    nlinarith
  obtain ⟨x, z, hx, h_step_54047, h_step_25586, h_step_41736⟩ :=
    h_step_46470 N Q err h_step_43326 F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.AuxNs73 (Option (𝓑.AuxNs73 ⊕ Fin r)) (Fin n) aux_sym_4191 q Φ 𝒰 S ((T \ aux_sym_9380) \ B) hS₂.model 𝓑.fld_969
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (h_step_12076.trans h_step_34397)) (fun c => (h_step_22911 _ (h_step_38262 c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => aux_lem_21971 (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, aux_lem_27346 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) aux_sym_705 hQ aux_sym_10464
  set h_step_6740 := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with h_step_35445
  have h_step_26106 : 0 ≤ h_step_6740 := le_max_left _ _
  have h_step_5776 : 0 ≤ ∑ i, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (aux_le_lem_3525 _) (aux_le_lem_3525 _)
  set aux_sym_991 : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁))) /
    (g' + 1) + h_step_6740 with h_step_47734
  have h_step_2491 : 0 ≤ aux_sym_991 := by positivity
  obtain ⟨h_step_9130, aux_sym_6395, h_step_12727, h_step_12352⟩ := hfin x z aux_sym_991 h_step_2491
    (fun i => ⟨(hx i).1.2, h_step_22911 _ (hx i).1.1, (hx i).2.1⟩) h_step_54047 h_step_25586
    (h_step_41736 Ξ h_step_53136 fun i w hw => h_step_3793 i w (Or.inl hw))
    (h_step_41736 h_step_14826 h_step_13106 fun i w hw => h_step_3793 i w (Or.inr hw))
  have h_step_56129 : aux_sym_2928 F K + 2 * aux_decl_521 (aux_sym_2928 F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.AuxNs73 ⊕ Fin r)) := by
    have h1 : aux_decl_521 (aux_sym_2928 F K) ≤ aux_decl_521 b := by
      simp only [aux_decl_521]; gcongr
    have h2 : aux_decl_521 (aux_sym_2928 F K) ^ 2 ≤ aux_decl_521 b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [h_step_36895]; omega
  obtain ⟨P', t', y', h_step_43319, h_step_13311, h_step_12913⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.AuxNs73 ⊕ Fin r)) aux_sym_4191 j none a₀ a₁
    x z hC hS₂.smooth ho h_step_56129 (fun i => h_step_22911 _ (hx i).1.1) h_step_54047 aux_sym_6395 h_step_12727 h_step_12352
  have hsx : ∑ i, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (aux_sym_42 (x i) 𝓑.t) + ht (aux_sym_42 (x i) y₁))
        ≤ ∑ _i : Option (𝓑.AuxNs73 ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := h_step_22911 _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.AuxNs73 ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_44729) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, h_step_29478, h_step_54601⟩ := h_step_6903 (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := aux_le_lem_3630 (a := a) (γ := γ) (Gg := G (aux_sym_2928 F K)) (h_step_17870 := h_step_17870) (c₆ := c₆)
    (h_step_6337 := h_step_6337)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (h_step_50487 := G gb) (k := k) (g' := g')
    (h_step_954 := G' g) (h_step_26154 := G' (g + k)) (by exact_mod_cast aux_sym_4153) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 h_step_31056 h_step_26106 h_step_5776
    (by rw [hk₂]; push_cast; ring) (by rw [h_step_26086]; push_cast; ring) (by rw [h_step_2107]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show h_step_6337 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast h_step_5179) (by exact_mod_cast A2) (by exact_mod_cast aux_sym_8971)
    (by exact_mod_cast h_step_3132) hE rfl rfl hsx rfl h_step_12913 (by exact_mod_cast hG.1 h_step_6172) (h_step_9130 none) hy1
    h_step_29478 h_step_54601
  exact ⟨⟨P', t', y', h_step_43319, h_step_13311, e1⟩, x none, (hx none).1.1.1, e2⟩

end AuxNs3019.AuxNs6255
