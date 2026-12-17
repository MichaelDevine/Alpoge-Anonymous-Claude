module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open MvPolynomial Module
open Fintype (card)

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, hz⟩

private lemma aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (aux_sym_5016 hG) hij b).trans (hG.1.iterate j hb)

private lemma aux_le_lem_6850 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : (b + 1) * (b + 2) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc (b + 1) * (b + 2) ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private lemma aux_le_lem_58 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {a b d M : ℕ} (ha : a ≤ b * M) (hb : b ≤ M)
    (hd : d ≤ M) : a + b + b + d + 2 ≤ G M := by
  have := aux_le_lem_6850 hG M
  have : b * M ≤ M * M := Nat.mul_le_mul_right _ hb
  nlinarith

private lemma eq_of_derivation_lem_97 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    aux_sym_7846 d u = AuxNs5957.aux_sym_10671 d u :=
  (Matrix.det_transpose _).symm

private lemma aux_lem_9076 {K ι ι' : Type} [Field K] [CharZero K] {x : ι → K}
    {t : ι' → K} (h : IsTranscendenceBasis ℚ (Sum.elim x t)) : IsTranscendenceBasis (gen x) t := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hswap : Sum.elim x t ∘ Sum.swap = Sum.elim t x := by ext (_ | _) <;> rfl
  have hind : AlgebraicIndependent ℚ (Sum.elim t x) :=
    hswap ▸ h.1.comp _ Sum.swap_leftInverse.injective
  refine (AlgebraicIndependent.sumElim_iff.mp hind).2.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  have := h.isAlgebraic
  rw [show Algebra.adjoin ℚ (Set.range (Sum.elim x t)) =
    (Algebra.adjoin (Algebra.adjoin ℚ (Set.range x)) (Set.range t)).restrictScalars ℚ by
      rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin]] at this
  exact this

private lemma intermediate_field_lem_62 {K ι : Type} [Field K] [CharZero K] [Finite ι]
    (L : IntermediateField ℚ K) (v : ι → K) (aux_sym_6589 : gen v = ⊤) :
    (⊤ : IntermediateField L K).FG := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : x ∈ gen v := aux_sym_6589 ▸ IntermediateField.mem_top
  have hle : gen v ≤
      (IntermediateField.adjoin L (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ =>
      IntermediateField.subset_adjoin L _ (by simp [← hi])
  exact hle hx

private lemma submodule_mem_of_derivation_lem_2 (ext : AuxNs5957.intermediateFieldDerivationDef_13) (X : AuxStruct16)
    (E : Derivation ℚ X.K X.K) (hE : AuxNs5957.auxDef_2958 X.κ E) :
    E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

section Point
variable {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F)

private lemma aux_sym_6400 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ :=
  dite_eq_left hx

private lemma aux_lem_585 {x x' : K} (hx : x ∈ z.A) (hx' : x' ∈ z.A) :
    z.val (x * x') = z.val x * z.val x' := by
  rw [aux_sym_6400 z hx, aux_sym_6400 z hx', aux_sym_6400 z (z.A.mul_mem hx hx'), ← map_mul]
  rfl

private lemma aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem]
  exact map_one z.φ

private lemma aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem]
  exact map_zero z.φ

private lemma aux_eq_lem_206 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ * z.val x = 1 := by
  rw [← aux_lem_585 z hx' hx, inv_mul_cancel₀ h0, aux_lem_319]

private lemma aux_ne_zero_lem_167 {β : Type} [Finite β] (v : AbsoluteValue F ℝ) (M : β → K)
    (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0) :
    ∃ b₀, M b₀ ≠ 0 ∧ z.val (M b₀) ≠ 0 ∧ ∀ b, v (z.val (M b / M b₀)) ≤ 1 := by
  classical
  have := Fintype.ofFinite β
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b => M b ≠ 0)
    (fun b => v (z.val (M b))) ⟨b₁, by simpa using h₁⟩
  have h₀ : M b₀ ≠ 0 := (Finset.mem_filter.mp hb₀).2
  have hinv := aux_eq_lem_206 z (hM b₀).1 (hM b₀).2 h₀
  have aux_sym_6589 : z.val (M b₀) ≠ 0 := right_ne_zero_of_mul_eq_one hinv
  refine ⟨b₀, h₀, aux_sym_6589, fun b => ?_⟩
  by_cases hb : M b = 0
  · simp [hb, aux_sym_290]
  rw [div_eq_mul_inv, aux_lem_585 z (hM b).1 (hM b₀).2, map_mul]
  have hle : v (z.val (M b)) ≤ v (z.val (M b₀)) := hmax b (by simpa using hb)
  have aux_sym_3753 : v (z.val (M b₀)⁻¹) * v (z.val (M b₀)) = 1 := by rw [← map_mul, hinv, map_one]
  nlinarith [v.nonneg (z.val (M b₀)⁻¹)]

end Point

private lemma finset_le_lem_18 {G : ℕ → ℕ} (hR : finsetDef_420 G) (E : AuxNs1828) (g : ℕ)
    {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (ρ : E.K) (P : Prop)
    (hc : E.AuxStruct302 g c) (hy : E.AuxStruct302 g y) (hρ : aux_sym_9536 g E.y ρ)
    (h : P → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ) :
    ∃ S : Finset E.K, AuxNs1384 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F]
      (z : AuxStruct13 E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
      (∀ i, w (z.val (y i)) ≤ 1) → P →
        w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ) := by
  by_cases hP : P
  · obtain ⟨S, hS, hSc, hb⟩ := hR E g γ ι c y ρ hc hy hρ (h hP)
    exact ⟨S, hS, hSc, fun F _ z hS hy hρ w μ hμ hw hy' _ => hb F z hS hy hρ w μ hμ hw hy'⟩
  · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun _ _ _ _ _ _ _ _ _ _ _ hp => absurd hp hP⟩

private lemma aux_lem_1573 {K F β : Type} [Field K] [Field F] [Finite β] (z : AuxStruct13 K F)
    (v : AbsoluteValue F ℝ) (N r : ℝ) (f : K) (M : β → K) (hM : ∀ b, M b ∈ z.A ∧ (M b)⁻¹ ∈ z.A)
    (hf : f ∈ z.A) {b₁ : β} (h₁ : M b₁ ≠ 0)
    (aux_sym_5102 : ∀ b₀, M b₀ ≠ 0 → (∀ b, v (z.val (M b / M b₀)) ≤ 1) →
      v (z.val (f / M b₀)) ≤ N * r ∧ (IsNonarchimedean v → v (z.val (f / M b₀)) ≤ r)) :
    ∃ b₀, z.val (M b₀) ≠ 0 ∧ v (z.val f) ≤ N * r * v (z.val (M b₀)) ∧
      (IsNonarchimedean v → v (z.val f) ≤ r * v (z.val (M b₀))) := by
  obtain ⟨b₀, h0, aux_sym_10642, hle⟩ := aux_ne_zero_lem_167 z v M hM h₁
  obtain ⟨hb, hb'⟩ := aux_sym_5102 b₀ h0 hle
  have hq : f / M b₀ ∈ z.A := by rw [div_eq_mul_inv]; exact z.A.mul_mem hf (hM b₀).2
  have aux_sym_1515 : v (z.val f) = v (z.val (f / M b₀)) * v (z.val (M b₀)) := by
    rw [← map_mul, ← aux_lem_585 z hq (hM b₀).1, div_mul_cancel₀ _ h0]
  refine ⟨b₀, aux_sym_10642, ?_, fun hna => ?_⟩
  · rw [aux_sym_1515]; exact mul_le_mul_of_nonneg_right hb (v.nonneg _)
  · rw [aux_sym_1515]; exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

private lemma aux_lem_29049 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) (h_step_10585 : derivationDef_91 G)
    {g : ℕ} {X : AuxStruct16} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (hX : AuxNs302 g X y c w) {m : ℕ} (j : Fin m → γ)
    (hbasis : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) {x₀ : X.K} (hx₀ : aux_sym_9536 g y x₀)
    (d : Derivation ℚ X.K X.K) (hc : ∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1)
    (h_step_23456 : ∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) {x : X.K} (hx : aux_sym_9536 g y x) :
    aux_sym_9536 (G^[4] (2 * g)) y (d x / x) := by
  classical
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have hg : ∀ i, g ≤ G^[i] (2 * g) := fun i =>
    (by omega : g ≤ 2 * g).trans (aux_le_lem_5421 hG (Nat.zero_le i) le_rfl)
  have aux_sym_3145 : ∀ v : X.K, v = 0 ∨ v = 1 → aux_sym_9536 (G (2 * g)) y v := by
    have h₀ : aux_sym_9536 (2 * g) y x₀ := aux_sym_10705 (hg 0) hx₀
    have hq := (hS.1 E (2 * g) _ _ h₀ h₀).2.2.2.2.2
    rintro v (rfl | rfl)
    · simpa using hq 0 (by simp)
    · simpa using hq 1 (by simpa using Nat.one_le_two_pow)
  have h_step_14177 : Function.Injective j := fun a b h =>
    Sum.inl_injective (hbasis.1.injective (by simp [h]))
  have hm : m ≤ card γ := by simpa using Fintype.card_le_of_injective j h_step_14177
  have hsub : gen (c ∘ j) ≤ X.κ := hX.base ▸
    IntermediateField.adjoin.mono ℚ _ _ (Set.range_comp_subset_range j c)
  let X' : AuxStruct16 :=
    { K := X.K, κ := gen (c ∘ j), fld_2344 := ⟨Finset.univ.image (c ∘ j), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := intermediate_field_lem_62 _ _ hX.top, s := X.s, T := X.T,
      basis := aux_lem_9076 hbasis, D := X.D,
      vertical := fun i x hx => X.vertical i x (hsub hx), dual := X.dual }
  have h_step_13823 := hX.card_le
  have aux_sym_10764 : ∀ {x : X.K}, aux_sym_9536 g y x → aux_sym_9536 (G (2 * g)) y x := fun h =>
    aux_sym_10705 (hg 1) h
  have hX' : AuxNs302 (G (2 * g)) X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hX.indep, base := rfl
      top := by
        rw [eq_top_iff, ← hX.top]
        exact IntermediateField.adjoin.mono ℚ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have : 2 * g ≤ G^[1] (2 * g) := aux_sym_5016 hG _
        simp only [Fintype.card_sum, Fintype.card_fin]
        change card τ + m + (card γ + card μ) + X.s ≤ G^[1] (2 * g)
        omega
      size := ⟨fun b => aux_sym_10764 (hX.size.1 (j b)), fun l => by
        cases l with
        | inl b => exact aux_sym_10764 (hX.size.1 b)
        | inr b => exact aux_sym_10764 (hX.size.2.1 b), fun i => aux_sym_10764 (hX.size.2.2 i)⟩ }
  have hd : aux_sym_9536 (G^[2] (2 * g)) y (d x) :=
    h_step_10585 (G (2 * g)) X' τ (Fin m) (γ ⊕ μ) y (c ∘ j) (Sum.elim c w) d hX'
      (fun b => aux_sym_3145 _ (hc b)) (fun i => aux_sym_3145 _ (h_step_23456 i)) x (aux_sym_10764 hx)
  have hi : aux_sym_9536 (G^[3] (2 * g)) y x⁻¹ :=
    (hS.1 E (G^[2] (2 * g)) x x (aux_sym_10705 (hg 2) hx) (aux_sym_10705 (hg 2) hx)).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hS.1 E (G^[3] (2 * g)) _ _ (aux_sym_10705 (aux_le_lem_5421 hG (by norm_num) le_rfl)
    hd) hi).2.1

theorem aux_lem_5314 : auxDef_341 := by
  classical
  intro h_step_11711 h_step_8138 h_step_49277 h_step_14043 G G' hL hS h_step_10585 hR g X τ γ μ _ _ _ y c w hX K₀ _ _ h_step_45138 ι n aux_sym_1508
    T₀ hT B _ u hcard hu aux_sym_5952
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · exact ⟨1, ∅, ∅, ⟨by simp, by simp⟩, by simp, subset_rfl, fun F _ z _ =>
      ⟨by rw [aux_lem_319]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := h_step_11711 X γ c hX.base K₀ h_step_45138 ι n aux_sym_1508 T₀ hT
  have hG := hL.1
  set aux_sym_5807 : ℕ → ℕ := fun i => G^[i] (2 * g)
  have aux_sym_9642 : ∀ i, G (aux_sym_5807 i) = aux_sym_5807 (i + 1) := fun i =>
    (Function.iterate_succ_apply' G i _).symm
  have aux_sym_6693 : ∀ {i i'}, i ≤ i' → aux_sym_5807 i ≤ aux_sym_5807 i' := fun h => aux_le_lem_5421 hG h le_rfl
  have two_le : 2 * g ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc 2 * g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_621 : aux_sym_5807 0 = 2 * g := rfl
  have pow_le : (g + 2) ^ (g + 2) ≤ aux_sym_5807 1 :=
    (hG.2 g).trans ((hG.1 (by omega : g ≤ 2 * g)).trans_eq (Function.iterate_one G ▸ rfl))
  have aux_sym_10111 : ∀ i ≤ 98, aux_sym_5807 i ≤ G' g := fun i hi =>
    calc aux_sym_5807 i = G^[i] (2 * g) := rfl
      _ ≤ G^[i] (G g) := hG.1.iterate i two_le
      _ = G^[i + 1] g := (Function.iterate_succ_apply G i g).symm
      _ ≤ G^[99] g := aux_le_lem_5421 hG (by omega) le_rfl
      _ ≤ G' g := hL.2 g
  have h_step_13823 := hX.card_le
  have hs : X.s ≤ g := by omega
  have hng : n ≤ g := by omega
  have hgl : ∀ i, g ≤ aux_sym_5807 i := fun i => (show g ≤ aux_sym_5807 0 by omega).trans (aux_sym_6693 (Nat.zero_le i))
  let E : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have aux_sym_10764 : ∀ {i i' : ℕ} {x : X.K}, i ≤ i' → aux_sym_9536 (aux_sym_5807 i) y x → aux_sym_9536 (aux_sym_5807 i') y x :=
    fun h => aux_sym_10705 (aux_sym_6693 h)
  have hg : ∀ i {x : X.K}, aux_sym_9536 g y x → aux_sym_9536 (aux_sym_5807 i) y x := fun i =>
    aux_sym_10705 (hgl i)
  have hmul : ∀ i {x x' : X.K}, aux_sym_9536 (aux_sym_5807 i) y x → aux_sym_9536 (aux_sym_5807 i) y x' →
      aux_sym_9536 (aux_sym_5807 (i + 1)) y (x * x') := fun i {x x'} hx hx' => by
    rw [← aux_sym_9642]; exact (hS.1 E (aux_sym_5807 i) x x' hx hx').2.1
  have hinv : ∀ i {x : X.K}, aux_sym_9536 (aux_sym_5807 i) y x → aux_sym_9536 (aux_sym_5807 (i + 1)) y x⁻¹ :=
    fun i {x} hx => by rw [← aux_sym_9642]; exact (hS.1 E (aux_sym_5807 i) x x hx hx).2.2.2.1
  have aux_sym_6395 : ∀ i {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι X.K), card ι ≤ aux_sym_5807 i →
      (∀ a b, aux_sym_9536 (aux_sym_5807 i) y (M a b)) → aux_sym_9536 (aux_sym_5807 (i + 1)) y M.det :=
    fun i ι _ _ M hc hM => by rw [← aux_sym_9642]; exact (hS.2.1 E (aux_sym_5807 i) ι).2 M hc hM
  have hdx : ∀ d : Derivation ℚ X.K X.K, (∀ b, d (c (j b)) = 0 ∨ d (c (j b)) = 1) →
      (∀ i, d (X.T i) = 0 ∨ d (X.T i) = 1) → ∀ x, aux_sym_9536 g y x →
        aux_sym_9536 (aux_sym_5807 4) y (d x / x) := fun d hc h_step_23456 x hx =>
    aux_lem_29049 hG hS h_step_10585 hX j hbasis (aux_sym_5952 a₀).2 d hc h_step_23456 hx
  have aux_sym_3246 : ∀ l : Fin k ⊕ Fin X.s,
      (∀ b, Sum.elim δ X.D l (c (j b)) = 0 ∨ Sum.elim δ X.D l (c (j b)) = 1) ∧
      ∀ i, Sum.elim δ X.D l (X.T i) = 0 ∨ Sum.elim δ X.D l (X.T i) = 1 := by
    rintro (a | i)
    · exact ⟨(hδ a).2.2, fun i => .inl ((hδ a).2.1 i)⟩
    · refine ⟨fun b => .inl (X.vertical i _ ?_), fun i' => ?_⟩
      · exact hX.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨j b, rfl⟩
      · simp only [Sum.elim_inr, X.dual]
        split_ifs <;> simp
  let ξ : B → Fin k ⊕ Fin X.s → X.K := fun a => ι ∘ u a ∘ e
  let full : B → X.K := fun a => AuxNs5957.aux_sym_10671 (Sum.elim δ X.D) (ξ a)
  let β := Fin X.s → Fin k ⊕ Fin X.s
  let aux_sym_4720 : B → β → X.K := fun a b => AuxNs5957.aux_sym_10671 X.D (ξ a ∘ b)
  have aux_sym_11025 : card (Fin k ⊕ Fin X.s) = n := by simpa using Fintype.card_congr e
  have h_step_27684 : ∀ a, aux_sym_9536 (aux_sym_5807 5) y (full a) := fun a =>
    aux_sym_6395 4 _ (by rw [aux_sym_11025]; exact hng.trans (hgl 4))
      fun i l => hdx _ (aux_sym_3246 l).1 (aux_sym_3246 l).2 _ (hu a (e i))
  have h_step_52828 : ∀ a b, aux_sym_9536 (aux_sym_5807 5) y (aux_sym_4720 a b) := fun a b =>
    aux_sym_6395 4 _ (by simpa using hs.trans (hgl 4))
      fun i l => hdx _ (aux_sym_3246 (.inr l)).1 (aux_sym_3246 (.inr l)).2 _ (hu a (e (b i)))
  have h_step_25535 : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ≠ 0 := fun a => (map_ne_zero ι).mpr (aux_sym_5952 a).1
  have h_step_48801 : ∀ a, full a = ψ * ι (aux_sym_7846 aux_sym_1508 (u a)) := fun a => by
    rw [eq_of_derivation_lem_97]; exact hcon (u a)
  have hψs : aux_sym_9536 (aux_sym_5807 6) y ψ := by
    have : ψ = full a₀ * (ι (aux_sym_7846 aux_sym_1508 (u a₀)))⁻¹ := by
      rw [h_step_48801, mul_inv_cancel_right₀ (h_step_25535 a₀)]
    rw [this]
    exact hmul 5 (h_step_27684 a₀) (hinv 4 (hg 4 (aux_sym_5952 a₀).2))
  have h_step_20690 : aux_sym_9536 (aux_sym_5807 7) y ψ⁻¹ := hinv 6 hψs
  have hquot : ∀ {x x' : X.K}, aux_sym_9536 (aux_sym_5807 5) y x → aux_sym_9536 (aux_sym_5807 5) y x' →
      aux_sym_9536 (aux_sym_5807 7) y (x / x') := fun hx hx' => by
    rw [div_eq_mul_inv]; exact hmul 6 (aux_sym_10764 (by norm_num) hx) (hinv 5 hx')
  have hβ : card β = n ^ X.s := by simp only [β, Fintype.card_fun, aux_sym_11025, Fintype.card_fin]
  have hP : card (B × β) ≤ (g + 2) ^ (g + 2) := by
    rw [Fintype.card_prod, hβ]
    calc card B * n ^ X.s ≤ (g + 2) * (g + 2) ^ X.s :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (g + 2) ^ (X.s + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_7542 : card (B × β) ≤ aux_sym_5807 7 := hP.trans (pow_le.trans (aux_sym_6693 (by norm_num)))
  have h_step_12767 : card β ≤ aux_sym_5807 7 := (Fintype.card_le_of_surjective Prod.snd
    fun b => ⟨(a₀, b), rfl⟩).trans h_step_7542
  have hcF : E.AuxStruct302 (aux_sym_5807 7) c := ⟨(by omega : card τ ≤ g).trans (hgl 7),
    (by omega : card γ ≤ g).trans (hgl 7), fun l => hg 7 (hX.size.1 l)⟩
  choose Sf h_step_24276 h_step_8165 h_step_43592 using fun p : B × β =>
    finset_le_lem_18 hR E (aux_sym_5807 7) c (fun b => aux_sym_4720 p.1 b / aux_sym_4720 p.1 p.2) (full p.1 / aux_sym_4720 p.1 p.2)
      (aux_sym_4720 p.1 p.2 ≠ 0) hcF ⟨(by omega : card τ ≤ g).trans (hgl 7), h_step_12767,
        fun b => hquot (h_step_52828 p.1 b) (h_step_52828 p.1 p.2)⟩ (hquot (h_step_27684 p.1) (h_step_52828 p.1 p.2))
      fun h => hX.base ▸ h_step_8138 X.K X.κ X.fg k X.s δ X.D (fun a => (hδ a).1)
        (submodule_mem_of_derivation_lem_2 h_step_14043 X) (ξ p.1) p.2 h
  let h_step_44978 : Finset X.K := Finset.univ.biUnion Sf
  let i₁ : Finset X.K := Finset.univ.image fun p : B × β => aux_sym_4720 p.1 p.2
  let i₂ : Finset X.K := Finset.univ.image fun p : B × β => (aux_sym_4720 p.1 p.2)⁻¹
  let i₃ : Finset X.K := Finset.univ.image fun a => ι (aux_sym_7846 aux_sym_1508 (u a))
  let 𝒢 : Finset X.K := h_step_44978 ∪ i₁ ∪ i₂ ∪ i₃ ∪ {ψ, ψ⁻¹}
  have h_step_34093 : ∀ x, x ∈ h_step_44978 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ 𝒢 := by
    intro x hx
    simp only [𝒢, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨ψ, h_step_44978, 𝒢, ⟨?_, ?_⟩, ?_, fun x hx => h_step_34093 x (.inl hx), ?_⟩
  · have h_step_47099 : h_step_44978.card ≤ card (B × β) * aux_sym_5807 8 := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p, (Sf p).card ≤ ∑ _p : B × β, aux_sym_5807 8 :=
            Finset.sum_le_sum fun p _ => (aux_sym_9642 7) ▸ (h_step_24276 p).1
        _ = card (B × β) * aux_sym_5807 8 := by simp
    have e₁ : 𝒢.card ≤ (h_step_44978 ∪ i₁ ∪ i₂ ∪ i₃).card + ({ψ, ψ⁻¹} : Finset X.K).card :=
      Finset.card_union_le _ _
    have e₂ := Finset.card_union_le (h_step_44978 ∪ i₁ ∪ i₂) i₃
    have e₃ := Finset.card_union_le (h_step_44978 ∪ i₁) i₂
    have e₄ := Finset.card_union_le h_step_44978 i₁
    have f₁ : i₁.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₂ : i₂.card ≤ card (B × β) := Finset.card_image_le.trans (by simp)
    have f₃ : i₃.card ≤ card B := Finset.card_image_le.trans (by simp)
    have f₄ : ({ψ, ψ⁻¹} : Finset X.K).card ≤ 2 := Finset.card_le_two
    have := aux_le_lem_58 hG h_step_47099 (h_step_7542.trans (aux_sym_6693 (by norm_num)))
      ((by omega : card B ≤ g).trans (hgl 8))
    rw [aux_sym_9642] at this
    exact (by omega : 𝒢.card ≤ aux_sym_5807 (8 + 1)).trans (aux_sym_10111 9 (by norm_num))
  · intro x hx
    have h_step_21241 : ∀ {x : X.K}, aux_sym_9536 (aux_sym_5807 8) y x → aux_sym_9536 (G' g) y x :=
      aux_sym_10705 (aux_sym_10111 8 (by norm_num))
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h_step_21241 (aux_sym_10764 (by norm_num) hψs)
      · rw [Finset.mem_singleton.mp hx]; exact h_step_21241 (aux_sym_10764 (by norm_num) h_step_20690)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_step_21241 (hg 8 (aux_sym_5952 a).2)
    rcases Finset.mem_union.mp hx with hx | hx
    rotate_left
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_step_21241 (aux_sym_10764 (by norm_num) (hinv 5 (h_step_52828 p.1 p.2)))
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
      exact h_step_21241 (by rw [← aux_sym_9642]; exact (h_step_24276 p).2 x hp)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact h_step_21241 (aux_sym_10764 (by norm_num) (h_step_52828 p.1 p.2))
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hX.base ▸ h_step_8165 p x hp
  intro F _ z h𝒢
  have hA : ∀ {x}, x ∈ h_step_44978 ∨ x ∈ i₁ ∨ x ∈ i₂ ∨ x ∈ i₃ ∨ x = ψ ∨ x = ψ⁻¹ → x ∈ z.A :=
    fun h => h𝒢 _ (h_step_34093 _ h)
  have h_step_51863 : ψ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h_step_43079 : ψ⁻¹ ∈ z.A := hA (.inr (.inr (.inr (.inr (.inr rfl)))))
  have h_step_52638 : ∀ a b, aux_sym_4720 a b ∈ z.A ∧ (aux_sym_4720 a b)⁻¹ ∈ z.A := fun a b =>
    ⟨hA (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))),
      hA (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b))))))⟩
  have h_step_32148 : ∀ a, ι (aux_sym_7846 aux_sym_1508 (u a)) ∈ z.A := fun a =>
    hA (.inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  refine ⟨right_ne_zero_of_mul_eq_one (aux_eq_lem_206 z h_step_51863 h_step_43079 hψ), fun v r hr h_step_34500 a => ?_⟩
  have aux_sym_8036 : full a ≠ 0 := by rw [h_step_48801]; exact mul_ne_zero hψ (h_step_25535 a)
  obtain ⟨b₁, hb₁⟩ := h_step_49277 X.K k X.s δ X.D (ξ a) aux_sym_8036
  have hfA : full a ∈ z.A := by rw [h_step_48801]; exact z.A.mul_mem h_step_51863 (h_step_32148 a)
  obtain ⟨b₀, aux_sym_10642, hb, hb'⟩ := aux_lem_1573 z v (G (aux_sym_5807 7)) r (full a) (aux_sym_4720 a) (h_step_52638 a) hfA hb₁
    fun b₀ h0 hle => h_step_43592 (a, b₀) F z
      (fun x hx => hA (.inl (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)))
      (fun b => by rw [div_eq_mul_inv]; exact z.A.mul_mem (h_step_52638 a b).1 (h_step_52638 a b₀).2)
      (by rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (h_step_52638 a b₀).2) v r hr
      (fun x hx => h_step_34500 x (Finset.mem_biUnion.mpr ⟨(a, b₀), Finset.mem_univ _, hx⟩)) hle h0
  have aux_sym_1515 : z.val ψ * z.val (ι (aux_sym_7846 aux_sym_1508 (u a))) = z.val (full a) := by
    rw [← aux_lem_585 z h_step_51863 (h_step_32148 a), h_step_48801]
  have hlj : aux_sym_7846 X.D (ι ∘ u a ∘ (e ∘ b₀)) = aux_sym_4720 a b₀ := eq_of_derivation_lem_97 _ _
  have aux_sym_1374 : (G (aux_sym_5807 7) : ℝ) ≤ G' g := by
    exact_mod_cast (aux_sym_9642 7).trans_le (aux_sym_10111 8 (by norm_num))
  refine ⟨e ∘ b₀, by rw [hlj]; exact aux_sym_10642, ?_, fun hna => ?_⟩
  · rw [hlj, aux_sym_1515]
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right aux_sym_1374 (by linarith))
      (v.nonneg _))
  · rw [hlj, aux_sym_1515]
    exact hb' hna

end aux_sym_5167.V.aux_sym_7037.Field
