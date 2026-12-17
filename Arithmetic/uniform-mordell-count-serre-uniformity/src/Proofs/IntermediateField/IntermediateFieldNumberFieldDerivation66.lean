module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly104
import Proofs.MvPolynomial.MvpolyPolyMatrix104

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 Finset

namespace AuxNs4159
variable {F : Type} [Field F]
lemma aux_sym_3816 (h_step_27164 : auxDef_9374) {G G' : ℕ → ℕ} (h_step_51950 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let aux_sym_9989 := G g''
    2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      auxDef_9090^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' aux_sym_9989
  obtain ⟨hlt, -, -, hmono, aux_sym_5024, h_step_256, -⟩ := h_step_27164 G h_step_51950.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (aux_sym_5024 _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (aux_sym_5024 _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (aux_sym_5024 _ b _ _ hx hy).2.2.1
  have aux_sym_4175 : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (aux_sym_5024 _ b _ _ hx hx).2.2.2.1
  have h_step_19427 : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (aux_sym_5024 _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (aux_sym_5024 _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (h_step_51950.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have h_step_41736 : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (h_step_256 b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have aux_sym_6640 : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (aux_sym_4175 hc0) aux_sym_6640)
  have h_step_30216 : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have h_step_19176 : D₀ ≤ G^[4] b := app' h_step_30216
  have h_step_12977 : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) h_step_19176
  have h_step_41229 : D₁ ≤ G^[6] b := app' h_step_12977
  have h_step_52984 : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (h_step_41736 n hn) (by norm_num)
  have h_step_25071 : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (h_step_52984 4 (by norm_num)) h_step_41229
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (h_step_52984 2 (by norm_num)) (by norm_num))
  have aux_sym_9303 : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (h_step_52984 1 (by norm_num)) (by norm_num))
  have h_step_34942 : (4 * D₁).factorial ≤ G^[8] b := h_step_19427 hL
  have h_step_47848 : D₁.factorial ≤ G^[7] b := h_step_19427 h_step_41229
  have h_step_4853 : D₁.factorial ^ 2 ≤ G^[8] b := pow' h_step_47848 (up (h_step_52984 2 (by norm_num)) (by norm_num))
  have h_step_21879 : G (g + D₁) ≤ G^[8] b := app' (add' h_step_25071 h_step_41229)
  have h_step_1096 : D₁ ^ 2 ≤ G^[7] b := pow' h_step_41229 (h_step_52984 2 (by norm_num))
  have h_step_33334 : D₁ ^ 2 + 1 ≤ G^[8] b := add' h_step_1096 (up (h_step_52984 1 (by norm_num)) (by norm_num))
  have h_step_1199 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up h_step_4853 (by norm_num)) (add' (up h_step_21879 (by norm_num)) (mul' h_step_33334 (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' h_step_25071 (h_step_52984 1 (by norm_num))) (add' h_step_41229 (h_step_52984 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (h_step_41736 2 (by norm_num)) hg3
  have h_step_55590 : g'' ≤ G^[14] b :=
    add' (add' (add' (up h_step_4853 (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up h_step_1199 (by norm_num))
  have h_step_8977 : aux_sym_9989 ≤ G^[15] b := app' h_step_55590
  have hN : 2 ^ aux_sym_9989 * (4 * D₁).factorial ^ aux_sym_9989 ≤ G^[17] b := mul' (up (aux_sym_4175 h_step_8977) le_rfl) (pow' (up h_step_34942 (by norm_num)) h_step_8977)
  have h_step_2695 : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (h_step_41736 3 (by norm_num)) hg3) (up (h_step_41736 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up h_step_2695 (by norm_num)) h2g) (up (h_step_41736 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_step_33334 (up hg (by norm_num))
    have h_step_34359 : g ^ 2 ≤ G^[4] b := pow' hg3 (h_step_41736 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up h_step_34359 (by norm_num)))
      (up (h_step_41736 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → auxDef_9090 x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold auxDef_9090
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (h_step_41736 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (h_step_41736 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (h_step_41736 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up h_step_2695 (by norm_num)) (h_step_41736 1 (by norm_num))
    have r1 : auxDef_9090 (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : auxDef_9090 (auxDef_9090 (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have aux_sym_1252 : auxDef_9090 (auxDef_9090 (auxDef_9090 (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have aux_sym_8663 : auxDef_9090 (auxDef_9090 (auxDef_9090 (auxDef_9090 (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) aux_sym_1252
    have hR : auxDef_9090^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact aux_sym_8663
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up h_step_2695 (by norm_num)) (up hL (by norm_num))) (up (h_step_41736 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have h_step_40826 : 4 * D₁ + 1 ≤ G^[16] b := up aux_sym_9303 (by norm_num)
    have hP1 : auxDef_9090^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR h_step_40826
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up h_step_21879 (by norm_num)) (up h2g (by norm_num))) (up (h_step_41736 1 (by norm_num)) (by norm_num))
  · have h_step_234 : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) h_step_1096
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' h_step_33334 (up hg (by norm_num))
    have aux_sym_7472 : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (h_step_41736 1 (by norm_num)) (by norm_num)) h_step_234) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (h_step_41736 1 (by norm_num)))
    exact add' (add' (mul' (up h_step_4853 (by norm_num)) aux_sym_7472) (up hgg (by norm_num)))
      (up (h_step_41736 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (h_step_51950.2 g)

lemma aux_ne_zero_lem_1181 {k K ι : Type} [Field k] [Field K] [Algebra k K] (h_step_21301 : derivationMatrixDetDef_22) (𝓑 : AuxNs143 k K)
    [DecidableEq ι] (P : AuxNs216 𝓑.D ι) {i l : ι} (aux_sym_5033 : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have aux_sym_6395 := h_step_21301 k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at aux_sym_6395
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at aux_sym_6395
  rw [map_one, map_one, one_mul, mul_one] at aux_sym_6395
  intro h
  apply aux_sym_6395
  linear_combination -h

lemma matrix_det_ne_zero_lem_8 {k K M : Type} [Field k] [Field K] [Algebra k K] (h_step_21301 : derivationMatrixDetDef_22) (h_step_49295 : kaehlerSubmoduleLinIndepDef_2)
    [CharZero k] (𝓑 : AuxNs143 k K) [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := h_step_21301 k K 𝓑.D (𝓑.AuxNs73 ⊕ M) 𝓑.AuxNs73 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (h_step_49295 k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma card_le_of_number_field_lem_4 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}
    (aux_sym_4373 : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ Empty)) (aux_sym_5690 : AuxStruct13 aux_sym_4373.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.AuxNs73 ≤ g) :
    (mvpolyFinsetCardDef_12 aux_sym_4373 aux_sym_5690 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold mvpolyFinsetCardDef_12
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma card_le_of_mvpoly_lem_18 {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have aux_sym_8921 : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← aux_sym_8921]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma mvpoly_card_of_alg_hom_lem (h_step_39179 : AuxNs3435) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (aux_sym_9083 : MvPolynomial A F) {d : ℕ} (hH : aux_sym_9083.IsHomogeneous d)
    (W : τ → L) (aux_sym_6112 : A → τ) (aux_sym_5407 : (A →₀ ℕ) → τ) (hs : ∀ a, W (aux_sym_6112 a) = x (s a))
    (hc : ∀ β ∈ aux_sym_9083.support, W (aux_sym_5407 β) = x (algebraMap F K (aux_sym_9083.coeff β))) (p : ℕ) :
    AuxNs6360 (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s aux_sym_9083) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (aux_sym_5407 β) * ∏ a ∈ β.support, MvPolynomial.X (aux_sym_6112 a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ aux_sym_9083.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → aux_sym_388 g Q → aux_sym_388 g' Q :=
    fun hg hQ => (h_step_39179 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, aux_sym_388 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (h_step_39179 τ τ 0 0 0 0).2.2.1
  have h_step_12338 : ∀ β ∈ aux_sym_9083.support, aux_sym_388 (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have h_step_38061 : ∀ a, β a ≤ d := by
      intro a
      have aux_sym_8921 : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← aux_sym_8921]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have aux_sym_5406 : ∀ a ∈ β.support, aux_sym_388 d (MvPolynomial.X (aux_sym_6112 a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (h_step_39179 τ τ 1 0 (MvPolynomial.X (aux_sym_6112 a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using h_step_38061 a) this
    have aux_sym_8200 := ((h_step_39179 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (aux_sym_6112 a) ^ β a) aux_sym_5406).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (h_step_39179 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (aux_sym_5407 β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard aux_sym_8200)
  have hP0 : aux_sym_388 g₀ P0 := by
    have h := ((h_step_39179 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 aux_sym_9083.support term
      h_step_12338).1
    exact hmono (by have := card_le_of_mvpoly_lem_18 hH; omega) h
  refine ⟨P0 ^ p, 1, (h_step_39179 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (h_step_39179 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma aeval_eq_lem_55 (hV : AuxNs1781) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : aux_decl_252 F K)
    {A : Type} (v : A → K) (aux_sym_6589 : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      aux_sym_42 O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => aux_sym_42 O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, aux_sym_6589 a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (aux_sym_6589 a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma aux_lem_531 {L : Type} [Field L] (z : AuxStruct13 L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [AuxStruct13.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma mvpoly_aeval_eq_lem_21 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    aux_sym_6637 (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold aux_sym_6637
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma mvpoly_coeff_eq_lem_56 {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (aux_sym_6637 (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [mvpoly_aeval_eq_lem_21 v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma mvpoly_aeval_of_number_field_lem (hV : AuxNs1781) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}
    {q : 𝓑.AuxNs73 → aux_decl_252 F K} {M : Type} [DecidableEq M] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)} {z : AuxStruct13 P.L F}
    {x : M → aux_decl_252 F K} (hz : DerivationAlgHomStruct2 P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (aux_sym_9083 : MvPolynomial 𝓑.AuxNs73 F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s aux_sym_9083) ^ p) =
      MvPolynomial.aeval (fun a => z.val (aux_sym_317 P (.inr i) a)) aux_sym_9083 ^ p := by
  obtain ⟨hmem, aux_sym_1515⟩ := aeval_eq_lem_55 hV (x i) 𝓑.s hs aux_sym_9083
  have h1 := hz.mem (.inr i) _ hmem
  have aux_sym_6589 : ∀ a, z.val (aux_sym_317 P (.inr i) a) = aux_sym_42 (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [aux_lem_531 z h1.1, h1.2]
  simp only [Sum.elim_inr] at aux_sym_1515 ⊢
  rw [aux_sym_1515]
  simp_rw [aux_sym_6589]

lemma mvpoly_aeval_le_of_number_field_lem (hV : AuxNs1781) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : AuxNs143 F K} {q : 𝓑.AuxNs73 → aux_decl_252 F K} {M : Type} [DecidableEq M] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)}
    {z : AuxStruct13 P.L F} {x : M → aux_decl_252 F K} (hz : DerivationAlgHomStruct2 P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {aux_sym_9083 : MvPolynomial 𝓑.AuxNs73 F} {d : ℕ} (hH : aux_sym_9083.IsHomogeneous d) (hc : ∀ β, w (aux_sym_9083.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (aux_sym_6589 : ∀ a, w (z.val (aux_sym_317 P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s aux_sym_9083) ^ p)) ≤ μ ^ (d * p) := by
  rw [mvpoly_aeval_of_number_field_lem hV hz i hs aux_sym_9083 p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (mvpoly_aeval_le_of_coeff_lem_2 w hna hH hc hμ aux_sym_6589) p

lemma mvpoly_aeval_le_of_coeff_lem [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : AuxStruct2 F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {aux_sym_9083 : MvPolynomial A F} {d p : ℕ} (hH : aux_sym_9083.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (h_step_43605 : ∀ β : Unit →₀ ℕ, (aux_sym_6637 (fun _ : Unit => v) (aux_sym_9083 ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v aux_sym_9083 ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (aux_sym_9083 ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (h_step_43605 (Finsupp.single () (d * p)))
  rw [mvpoly_coeff_eq_lem_56 v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma aux_le_lem_684 [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma aux_sym_5522 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma poly_aeval_of_number_field_lem {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    aux_sym_96 F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [aux_sym_5522] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [aux_sym_5522] using hH
  · simp

lemma of_number_field_lem_43 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : aux_sym_96 F t y g H f) (j : ℕ) : aux_sym_96 F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, h_step_14542.trans (Nat.le_add_right _ _),
    fun i n => ?_, h_step_4549, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact h_step_17840 i _
    · simpa [aux_sym_5522] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma mvpoly_aeval_lem_49 {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : aux_sym_388 g Q) : AuxNs6360 g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma det_eq_of_matrix_lem_29 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : AuxStruct13 L F) (aux_sym_9930 : Matrix ι ι L)
    (h : ∀ b c, aux_sym_9930 b c ∈ z.A) : aux_sym_9930.det ∈ z.A ∧ z.val aux_sym_9930.det = (aux_sym_9930.map z.val).det := by
  set aux_sym_10239 : Matrix ι ι z.A := fun b c => ⟨aux_sym_9930 b c, h b c⟩ with h_step_12873
  have h1 : aux_sym_9930 = aux_sym_10239.map z.A.subtype := by ext b c; rfl
  have h2 : aux_sym_9930.map z.val = aux_sym_10239.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, AuxStruct13.val, h b c, ↓reduceDIte, h_step_12873]
    rfl
  have aux_sym_6395 : aux_sym_9930.det = z.A.subtype aux_sym_10239.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [aux_sym_6395]; exact (aux_sym_10239.det).2, ?_⟩
  rw [h2, ← (show z.φ aux_sym_10239.det = (aux_sym_10239.map z.φ).det from RingHom.map_det z.φ aux_sym_10239), aux_sym_6395]
  have hm : z.A.subtype aux_sym_10239.det ∈ z.A := (aux_sym_10239.det).2
  simp only [AuxStruct13.val, hm, ↓reduceDIte]
  rfl

lemma aux_lem_432 {L : Type} [Field L] (z : AuxStruct13 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [AuxStruct13.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma log_le_lem_111 [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have aux_sym_8248 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma aux_le_lem_4975 [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := log_le_lem_111 (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma aux_eq_lem_10952 [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma alg_hom_of_number_field_lem_6 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : aux_sym_96 F t y 1 Hc (t - algebraMap F K c) := by
  have h_step_3871 : 0 ≤ Hc := (aux_le_lem_684 c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine poly_aeval_of_number_field_lem t y h_step_3871 _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using h_step_3871
  · simpa [aux_eq_lem_10952] using hc
  · simpa [aux_sym_5522] using h_step_3871

lemma aux_lem_23897 {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : aux_sym_96 F t y 0 Hc (algebraMap F K c) := by
  have h_step_3871 : 0 ≤ Hc := (aux_le_lem_684 c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine poly_aeval_of_number_field_lem t y h_step_3871 _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [aux_sym_5522] using h_step_3871

lemma aux_le_lem_3398 {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma aux_le_lem_9935 {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma log_le_lem_705 {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (aux_sym_4104 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have aux_sym_5417 : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have h_step_53201 : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have h_step_22131 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast aux_sym_4104
  have h_step_12408 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h_step_41509 : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left h_step_53201 h_step_12408) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_step_22131 (by linarith)

lemma aux_lem_27346 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : AuxNs6360 g W u)
    (hg : g ≤ g') : AuxNs6360 g' W u := by
  obtain ⟨a, b, ha, hb, aux_sym_989, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, aux_sym_989, he⟩

lemma eq_of_number_field_lem_70 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K}
    {q : 𝓑.AuxNs73 → aux_decl_252 F K} {M : Type} [DecidableEq M] {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)} {z : AuxStruct13 P.L F}
    {x : M → aux_decl_252 F K} (hz : DerivationAlgHomStruct2 P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (aux_sym_8036 : aux_sym_42 (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = aux_sym_42 (x i) (𝓑.D f) / aux_sym_42 (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.fld_2950, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact aux_sym_8036)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [AuxStruct13.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have aux_sym_3753 : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply aux_sym_8036; rw [← h1.2, h0]; simp only [AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [AuxStruct13.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [AuxStruct13.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right aux_sym_3753, h1.2]

lemma aux_mem_lem_1250 {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : AuxNs216 D ι) (i : ι) (f : K) : P.x i f ∈ P.aux_sym_60 {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end AuxNs4159
end AuxNs3019.AuxNs6255
