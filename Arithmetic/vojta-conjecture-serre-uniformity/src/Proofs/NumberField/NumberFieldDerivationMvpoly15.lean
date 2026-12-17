import Proofs.NumberField.NumberFieldPlaceMvpoly13
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section
namespace aux_sym_5167.AuxNs395.AuxNs1112
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_5167.V.AuxNs6103
open Fintype (card)

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

private lemma aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma mvpoly_lem_307 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : aux_sym_388 g P) : aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma aux_sym_3880 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : AuxNs6360 e w x) : AuxNs6360 e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, aux_sym_6714 h hp, aux_sym_6714 h hq, h0, he⟩

private lemma aux_sym_5401 {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : AuxNs6360 e w x) (h0 : x ≠ 0) : AuxNs6360 e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, aux_sym_2439, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero aux_sym_2439 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma aeval_of_mvpoly_lem_67 {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : aux_sym_388 e c) (h0 : aeval w c ≠ 0) :
    AuxNs6360 e w (aeval w c)⁻¹ :=
  ⟨1, c, aux_sym_413 e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma aux_sym_9498 (P : Pair) (b : Fin (P.M + 1)) : AuxNs6360 1 P.x (P.x b) :=
  ⟨X b, 1, mvpoly_lem_226 b, aux_sym_413 1, by simp, by simp⟩

private lemma aux_sym_6400 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private lemma aux_lem_319 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 1 = 1 := by
  rw [aux_sym_6400 z (one_mem z.A)]
  exact map_one z.φ

private lemma aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  rw [aux_sym_6400 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [aux_sym_6400 z (mul_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_lem_432 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [aux_sym_6400 z (sub_mem hx hy), aux_sym_6400 z hx, aux_sym_6400 z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := aux_lem_585 z hy hi
  rw [mul_inv_cancel₀ h0, aux_lem_319] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma sum_lem_4 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : AuxStruct13 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [aux_sym_6400 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (aux_sym_6400 z (hf i)).symm

private lemma aux_sym_10227 {ι K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_20475 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_20475 P : K) = aeval w P := comp_aeval_apply h_step_20475 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_20475 P) = aeval (fun l ↦ z.φ (h_step_20475 l)) P :=
    comp_aeval_apply h_step_20475 z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_step_20475 P).2, ?_⟩
  rw [← h1, aux_sym_6400 z (aeval h_step_20475 P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (aux_sym_6400 z (hw l)).symm))

private lemma det_eq_of_matrix_lem_29 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : AuxStruct13 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set aux_sym_10643 : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (aux_sym_10643.det : K) = M.det :=
    (RingHom.map_det z.A.subtype aux_sym_10643).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, aux_sym_6400 z aux_sym_10643.det.2]
  refine (RingHom.map_det z.φ aux_sym_10643).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (aux_sym_6400 z (hM i j)).symm)

private lemma aux_lem_253 {P : Pair} {e : ℕ} {F : Type} [Field F] {z : AuxStruct13 P.K F}
    (hz : auxDef_12676 e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : AuxNs6360 e P.x y⁻¹) : z.val y ≠ 0 :=
  (aux_sym_63 z hy (hz _ hi) h0).1

private lemma aeval_eq_of_derivation_lem_3 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma mvpoly_aeval_eq_of_derivation_lem_15 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, aeval_eq_of_derivation_lem_3, aeval_eq_of_derivation_lem_3] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma aux_le_lem_4823 {P : Pair} {F : Type} [Field F] [NumberField F] (z : AuxStruct13 P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, aux_lem_319]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma aux_le_lem_6712 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, h_step_256⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold aux_sym_6031
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have aux_sym_8526 : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (h_step_256 b)⟩
  exact Function.monotone_iterate_of_id_le aux_sym_8526 (show 1 ≤ 9 by norm_num) b

end aux_sym_5167.AuxNs395.AuxNs1112

namespace aux_sym_5167.AuxNs395
open aux_sym_4157 NumberField Height MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946
open aux_sym_5167.V.AuxNs6103
open aux_sym_5167.AuxNs395.AuxNs1112
open Fintype (card)

theorem aux_lem_25462 : auxDef_3430 := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu aux_sym_5952 F _ _ z hz
  obtain ⟨hR, h_step_31614⟩ := hC g P T hP
  obtain ⟨aux_sym_2511, h_step_4656⟩ := h_step_31614 hD
  have h_step_2695 := aux_le_lem_6712 hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [h_step_2695.1, h_step_2695.2]
  have h_step_47354 : g ≤ G' g := by nlinarith
  have h_step_33630 : 1 ≤ G' g := by nlinarith
  have h_step_35702 : G g ≤ G' g := h_step_2695.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_step_45035 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → AuxNs6360 e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (aux_sym_3880 he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ h_step_45035 h_step_33630 (aux_sym_9498 P b)
  have hxg : ∀ l, AuxNs6360 g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, aux_sym_413 g, aux_sym_413 g, by simp, by simp⟩
    · exact aux_sym_3880 h0 (aux_sym_9498 P l)
  have h_step_12422 : ∀ s l, P.aux_sym_1508 s (P.x l) ∈ z.A := fun s l ↦ h_step_45035 h_step_35702 (aux_sym_2511 (P.x l) s (hxg l))
  have h_step_33724 : ∀ β i, u β i ∈ z.A := fun β i ↦ h_step_45035 h_step_47354 (hu β i)
  have h_step_3476 : ∀ s β i, P.aux_sym_1508 s (u β i) ∈ z.A := fun s β i ↦ h_step_45035 h_step_35702 (aux_sym_2511 _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ aux_sym_5952 β (by
    rw [Pair.aux_sym_10671]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have h_step_9321 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ h_step_45035 h_step_47354 (aux_sym_5401 (hu β i) (hu0 β i))
  have h_step_19878 : ∀ β, z.val (P.aux_sym_10671 (u β)) ≠ 0 := fun β ↦
    aux_lem_253 hz (h_step_45035 h_step_35702 (h_step_4656 (u β) (hu β))) (aux_sym_5952 β)
      (aux_sym_3880 h_step_35702 (aux_sym_5401 (h_step_4656 (u β) (hu β)) (aux_sym_5952 β)))
  have h_step_13420 : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (aux_sym_10227 z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have h_step_20285 : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have h_step_14322 : ∀ s l, P.aux_sym_1508 s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact h_step_12422 _ _
    | inr b => exact h_step_12422 _ _
  have h_step_24606 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (aux_sym_10227 z Y h_step_20285 F).2.symm
  have h_step_13063 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (aux_sym_10227 z Y h_step_20285 F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have h_step_19700 : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb h_step_12408 h_step_29834 using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have h_step_22640 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, h_step_19700]
    exact h_step_12408 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have aux_sym_398 : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have aux_sym_8036 : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← aux_sym_398]; exact h_step_29834 b
    rw [aux_sym_398]
    refine aux_lem_253 hz (h_step_13420 _) aux_sym_8036 (aux_sym_3880 h2g (aeval_of_mvpoly_lem_67 P.x ?_ aux_sym_8036))
    exact aux_sym_10023 _ (mvpoly_lem_307 none (hRb b))
  choose num den hnum hden h_step_31994 hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have aux_sym_5173 : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have h_step_9267 : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have h_step_46986 : ∀ b, aux_sym_388 (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine aux_sym_6714 ?_ (aux_sym_10023 _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, aux_sym_388 (2 * (g + 1) ^ 4) (p k) ∧ aux_sym_388 (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨aux_sym_6714 hgg (aux_sym_10023 _ (hnum k.1 k.2)),
      aux_sym_6714 hgg (aux_sym_10023 _ (hden k.1 k.2))⟩
  have aux_sym_2439 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    aux_lem_253 hz (h_step_13420 _) (h_step_31994 k.1 k.2)
      (aux_sym_3880 h_step_47354 (aeval_of_mvpoly_lem_67 P.x (hden k.1 k.2) (h_step_31994 k.1 k.2)))
  have htan : AuxNs332 ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.aux_sym_1508 s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [h_step_24606, h_step_22640, aux_sym_290]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), h_step_24606, aeval_rename, h_step_19700]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun aux_sym_6589 ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ aux_sym_6589)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.aux_sym_1508 s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [aux_lem_319]
      · simp [h, Ne.symm h, aux_sym_290]
    · have hch := aeval_eq_of_derivation_lem_3 (P.aux_sym_1508 s) Y (ρ i)
      rw [h_step_22640, map_zero] at hch
      rw [← aux_sym_290 z, hch, sum_lem_4 z _ fun l ↦ mul_mem (h_step_13063 _) (h_step_14322 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [aux_lem_585 z (h_step_13063 _) (h_step_14322 s l), h_step_24606]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [h_step_24606, h_step_24606, h_step_9267, aux_sym_5173]
    refine ⟨aux_sym_2439 k, ?_⟩
    rw [← aux_lem_585 z (h_step_13420 _) (h_step_33724 _ _), hnd]
  have h_step_43157 : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.aux_sym_1508 s (u k.1 k.2)) =
      ∑ l, z.val (P.aux_sym_1508 s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := mvpoly_aeval_eq_of_derivation_lem_15 (P.aux_sym_1508 s) Y (p k) (q k) (u k.1 k.2)
      (by rw [h_step_9267, aux_sym_5173]; exact hnd k.1 k.2)
    simp only [h_step_24606]
    rw [← aux_lem_585 z (h_step_13063 _) (h_step_3476 _ _ _), key,
      sum_lem_4 z _ fun l ↦ mul_mem (h_step_14322 s l) (sub_mem (h_step_13063 _) (mul_mem (h_step_13063 _) (h_step_33724 _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [aux_lem_585 z (h_step_14322 s l) (sub_mem (h_step_13063 _) (mul_mem (h_step_13063 _) (h_step_33724 _ _))),
      aux_lem_432 z (h_step_13063 _) (mul_mem (h_step_13063 _) (h_step_33724 _ _)), aux_lem_585 z (h_step_13063 _) (h_step_33724 _ _)]
  have h_step_16100 : ∀ β, matrixDetDef_2 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.aux_sym_1508 s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.aux_sym_10671 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.aux_sym_1508 s (u β t)) / z.val (u β t)).det = _
    rw [Pair.aux_sym_10671, det_eq_of_matrix_lem_29 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, aux_lem_585 z (h_step_3476 s β t) (h_step_9321 β t),
        (aux_sym_63 z (h_step_33724 β t) (h_step_9321 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_step_3476 j β i) (h_step_9321 β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard h_step_46986 hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.aux_sym_1508 s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.aux_sym_1508 s (u k.1 k.2))) htan hquot h_step_43157 with hex | aux_sym_7472
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := aux_sym_7472 (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [h_step_16100]; exact h_step_19878 _)
      (fun w ↦ by rw [h_step_16100]; exact h_step_19878 _)
    have aux_sym_6822 : aux_sym_5267 (matrixDetDef_2 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.aux_sym_1508 s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        aux_sym_5267 (fun β ↦ z.val (P.aux_sym_10671 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [aux_sym_5267, h_step_16100]
    rw [← aux_sym_6822]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with h_step_41540
    have h_step_8519 : 0 ≤ H := logHeight_nonneg _
    have h_step_25392 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact aux_le_lem_4823 z _
      | inr b => exact aux_le_lem_4823 z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ h_step_25392 l
        _ = _ := by simp [Fintype.card_sum]
    have aux_sym_1276 : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have h_step_38824 : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast aux_sym_1276
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left h_step_38824 h_step_8519]

end aux_sym_5167.AuxNs395
