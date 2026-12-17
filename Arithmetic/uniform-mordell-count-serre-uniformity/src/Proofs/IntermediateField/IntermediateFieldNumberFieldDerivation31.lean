module
public import Proofs.NumberField.NumberFieldDerivationAlgHom
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq17
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix130

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
open NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs289 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934
  aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs6283
open Fintype (card)

namespace AuxNs3659

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, AuxNs3435.aux_sym_6714 h hb, he⟩

theorem aux_lem_32273 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : AuxStruct13 K F} (h : e ≤ e')
    (hz : auxDef_12161 e' y z) : auxDef_12161 e y z :=
  fun f hf => hz f (aux_sym_10705 h hf)

theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 1 y 0 :=
  ⟨X none, X_ne_zero _, AuxNs3435.mvpoly_lem_226 _, by simp⟩

theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) : aux_sym_9536 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    AuxNs3435.aux_lem_33424 (AuxNs3435.mvpoly_lem_226 _) (AuxNs3435.mvpoly_lem_66 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem iff_of_ring_hom_lem_31 {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : aux_sym_9536 g (ι ∘ y) (ι x) ↔ aux_sym_9536 g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have h_step_55675 : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [h_step_55675, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem aux_sym_6781 {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : aux_sym_9536 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_step_8519, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have aux_sym_5060 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_step_8519 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using aux_sym_5060))

theorem alg_hom_eq_lem_180 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have aux_sym_5060 : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [aux_sym_5060] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := aux_sym_12 z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← aux_sym_12, ← aux_sym_12]

theorem ne_zero_of_derivation_lem_22 {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (h_step_35907 : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : AuxStruct13 K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : aux_sym_7846 D t ≠ 0 ∧ z.val (aux_sym_7846 D t) ≠ 0 := by
  have aux_sym_5952 : aux_sym_7846 D t = ∏ i, (t i)⁻¹ := by
    unfold aux_sym_7846
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [h_step_35907]
      · simp [h_step_35907, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [aux_sym_5952]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have aux_sym_6589 := aux_lem_585 z hP hQ
  rw [h1, ← aux_sym_5952, h0, zero_mul, aux_sym_12 z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at aux_sym_6589
  exact one_ne_zero aux_sym_6589

end AuxNs3659

open AuxNs3659

theorem aux_lem_31169 : AuxNs3659 := by
  classical
  intro h_step_30675 h_step_51366 h_step_18954 hBA hPR _ aux_sym_7773 aux_sym_9408 G G' h_step_51950 hL hC hAB h_step_43910
  have hG : aux_sym_8606 G := h_step_51950.1
  have aux_sym_5952 : AuxNs3001 G^[4] := h_step_18954 G hG hL
  have h_step_21497 : AuxNs4010 G^[12] G := hBA aux_sym_9408 G hG hL hC aux_sym_5952
  have hPl : derivationDef_135 G^[12] G := hPR G hG hL hC h_step_43910 (h_step_51366 aux_sym_7773 G (h_step_30675 G hAB)) aux_sym_5952
  have hL' := hL
  unfold AuxNs32.AuxNs263 at hL'
  obtain ⟨h_step_32240, -, -, -, -, -, -, h_step_38058, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_step_47354 : g ≤ G g := hG.aux_sym_582 1 g
  let E : AuxNs1828 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have h_step_5505 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have aux_sym_10797 : E.AuxStruct302 g c := by
    refine ⟨h_step_5505, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (iff_of_ring_hom_lem_31 _ hinj).2 (hX.size.1 j)
    · exact (iff_of_ring_hom_lem_31 _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, aux_sym_9536 g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact aux_sym_10705 (by omega) (aux_lem_19447 _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact aux_sym_10705 h2 (aux_lem_12297 _)
      · exact aux_sym_10705 (by omega) (aux_lem_19447 _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, aux_sym_9536 g E.y (τ₀ i) := fun i => (iff_of_ring_hom_lem_31 _ hinj).2 (hX.size.2.2 i)
  have h_step_13602 : ∀ a, τ₀ a ∈ gen c ∧ aux_sym_9536 (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, aux_sym_10705 h_step_47354 (hT a)⟩
  have h_step_41977 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have h_step_30153 : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, h_step_35042⟩ := hC E₀ (G g) (h_step_5505.trans h_step_47354)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have h_step_16668 : ∀ f, f ∈ Φ ↔ aux_sym_9536 (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := alg_hom_eq_lem_180 w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := h_step_51950.le (hG.aux_le_lem_55 le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => h_step_51950.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((h_step_16668 f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | aux_sym_9536 (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := h_step_35042
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact aux_sym_10705 (hG' (i := 1) (by norm_num)) ((h_step_16668 f).1 hf).1
  intro F _ _ z hz x hx
  have h_step_50675 : auxDef_12161 (G^[12] g) E.y z := aux_lem_32273 (hG' (by norm_num)) hz
  have h_step_10291 : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (aux_sym_6781 E.indep hx)
  have hv₀ : z.val (aux_sym_7846 𝒯.D τ₀) ≠ 0 :=
    (ne_zero_of_derivation_lem_22 𝒯.D τ₀ h_step_30153 h_step_41977 z fun i => ⟨hz _ (aux_sym_10705 (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (aux_sym_10705 (hG' (i := 1) (by norm_num)) (h_step_32240 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have h_step_12597 : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ aux_decl_754 v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, h_step_41477, h_step_4463, h_step_6270⟩ := h_step_21497 E g X.s _ c 𝒯.D τ₀ aux_sym_10797 hs hD h_step_13602 F z v h_step_50675 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b aux_sym_10797 hs hD hτ h_step_41477 F z v h_step_50675 h_step_4463 (h_step_6270 b) x h_step_10291 hx
    have h_step_37503 := aux_injective_lem_140 𝒯.D τ h_step_41477
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (h_step_16668 _).2 ⟨(iff_of_ring_hom_lem_31 _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact aux_ne_zero_lem_170 𝒯.D τ h_step_41477 b (by rw [← h1, h0, map_zero])
    have h_step_50643 : ∀ a, E.AuxStruct302 (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨h_step_5505.trans h_step_47354, h_step_5505.trans h_step_47354, fun i => aux_sym_10705 h_step_47354 (hD a i)⟩
    have h_step_12338 : ∀ a b, derivationDef_7 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', aux_sym_9536 (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact aux_sym_10705 h_step_47354 hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, aux_sym_9536 (G g) E.y (𝒯.D a (E.y i)) := fun a i => aux_sym_10705 h_step_47354 (hD a i)
        have h1 := (aux_sym_5952 E (G g) X.s 𝒯.D (Function.update τ b x) (h_step_5505.trans h_step_47354) (hs.trans h_step_47354) hD' hu).1
        have h2 := (aux_sym_5952 E (G g) X.s 𝒯.D τ (h_step_5505.trans h_step_47354) (hs.trans h_step_47354) hD' fun a => (hτ a).2).2
        have h3 := (h_step_32240 E _ _ _ h1 h2).2.1
        refine hz _ (aux_sym_10705 ?_ (by rw [derivationDef_7, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : aux_sym_9536 (G (G g)) E.y (𝒯.D a (τ b)) := h_step_38058 E (G g) (𝒯.D a) (τ b) (h_step_50643 a) (hτ b).2
        have h2 : aux_sym_9536 (G (G g)) E.y (τ b)⁻¹ := (h_step_32240 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (h_step_32240 E _ _ _ h1 h2).2.1
        refine hz _ (aux_sym_10705 ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have h_step_31503 : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply h_step_37503
      rw [← h_step_31503 b, ← h_step_31503 b', h]
    let aux_sym_3044 : Fin X.s → F := fun b => z.val (derivationDef_7 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then aux_sym_3044 b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [sum_eq_lem_691 𝒯.D τ x h_step_41477 a, sum_eq_lem_578 z (fun b => aux_sym_7846 𝒯.D (Function.update τ b x) / aux_sym_7846 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (h_step_12338 a b).1) (fun b => (h_step_12338 a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, aux_sym_3044, h_step_31503 b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then aux_sym_3044 b' else 0) = aux_sym_3044 b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, h_step_31503 b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := h_step_12597 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, aux_sym_1930, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have h_step_48820 : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast aux_sym_1930
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.aux_le_lem_9459 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have aux_sym_8119 : aux_decl_754 v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold aux_decl_754
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [h_step_48820] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (aux_sym_8119.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := h_step_12597 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, aux_sym_1930, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have aux_sym_8119 : aux_decl_754 v.1 (G^[12] g) = 1 := by simp [aux_decl_754, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial aux_sym_1930 hnle
      have h_step_41110 : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right h_step_41110 (v.1.nonneg _)
          _ ≤ 1 := aux_sym_8119 ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs1800
