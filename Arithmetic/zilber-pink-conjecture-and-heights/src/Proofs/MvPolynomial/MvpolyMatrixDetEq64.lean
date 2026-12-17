import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix95

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961
open Matrix MvPolynomial
open AuxNs6498 (AuxNs38)

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] {s : AuxNs38} {n N : ℕ}

theorem eq_of_ring_hom_lem_266 (P : aux_sym_6279 A s.N n) (φ : A →+* B) (ψ : B →+* B') (x : aux_sym_3583 s.N B) :
    (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := by
  ext i j; simp [aux_sym_6279.ad, aux_decl_296, Matrix.sum_apply, map_sum]

theorem eq_of_ring_hom_lem_60 (L : MatrixSumStruct N) (ψ : B →+* B') (x : aux_sym_3583 N B) : (ad L B x).map ψ = ad L B' (ψ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem eq_of_ring_hom_lem_445 (ψ : B →+* B') : (aux_sym_5325 s B).map ψ = aux_sym_5325 s B' := by
  ext i j; by_cases h : i = j <;> simp [aux_sym_5325, diagonal_apply, h]

theorem eq_of_ring_hom_lem_242 (g : aux_sym_5046 N B) (x : aux_sym_3583 N B) (ψ : B →+* B') : ψ ∘ (g *ᵥ x) = g.map ψ *ᵥ (ψ ∘ x) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem sum_eq_lem_532 (L : MatrixSumStruct N) (g : aux_sym_5046 N B) (x : aux_sym_3583 N B) :
    ad L B (g *ᵥ x) = ∑ i, x i • ad L B (fun a => g a i) := by
  simp only [ad, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem of_ring_hom_lem_91 {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g : aux_sym_5046 s.N B} (h : aux_sym_5294 P φ g) (ψ : B →+* B') :
    aux_sym_5294 P (ψ.comp φ) (g.map ψ) := by
  obtain ⟨hu, hl, hd⟩ := h
  refine ⟨hu.map (RingHom.mapMatrix ψ), ?_, ?_⟩
  · have key : ∀ i, g.map ψ * (P.c i).map (ψ.comp φ) = ad s.L B' (fun a => g.map ψ a i) * g.map ψ := by
      intro i
      have e := congrArg (fun M => M.map ψ) (hl (Pi.single i 1))
      simp only [Matrix.map_mul, eq_of_ring_hom_lem_60] at e
      have h1 : P.ad φ (Pi.single i 1) = (P.c i).map φ := by
        simp [aux_sym_6279.ad, aux_decl_296, Pi.single_apply]
      have h2 : (ψ ∘ (g *ᵥ Pi.single i 1)) = fun a => g.map ψ a i := by
        funext a; simp [mulVec_single]
      rw [h1, h2, Matrix.map_map] at e
      exact e
    intro x
    calc g.map ψ * P.ad (ψ.comp φ) x = ∑ i, x i • (g.map ψ * (P.c i).map (ψ.comp φ)) := by
          simp [aux_sym_6279.ad, aux_decl_296, Matrix.mul_sum, Matrix.mul_smul]
      _ = ∑ i, x i • (ad s.L B' (fun a => g.map ψ a i) * g.map ψ) := by simp only [key]
      _ = ad s.L B' (g.map ψ *ᵥ x) * g.map ψ := by
          rw [sum_eq_lem_532, Finset.sum_mul]; simp [Matrix.smul_mul]
  · have e := congrArg (fun M => M.map ψ) hd
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_266, eq_of_ring_hom_lem_445] at e
    simpa [Function.comp_def] using e

theorem mvpoly_eq_of_ring_hom_lem_10 (g : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) (ψ : B →+* B') :
    MvPolynomial.map ψ (aux_sym_6682 (Int.castRingHom B) g Q) = aux_sym_6682 (Int.castRingHom B') (g.map ψ) Q := by
  unfold aux_sym_6682
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp [mulVec, dotProduct, map_sum]

theorem of_mvpoly_ring_hom_lem_17 {P : aux_sym_6279 A s.N n} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {φ : A →+* B} {g : aux_sym_5046 s.N B}
    (h : AuxNs199 P 𝒬 φ g) (ψ : B →+* B') : AuxNs199 P 𝒬 (ψ.comp φ) (g.map ψ) := by
  refine ⟨of_ring_hom_lem_91 h.1 ψ, fun Q hQ => ?_⟩
  rw [← mvpoly_eq_of_ring_hom_lem_10, h.2 Q hQ, MvPolynomial.map_map]

theorem eval_eq_of_mvpoly_lem_33 (a b : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom B) (a * b) Q = eval₂Hom C (b.map C *ᵥ X) (aux_sym_6682 (Int.castRingHom B) a Q) := by
  unfold aux_sym_6682
  rw [MvPolynomial.eval₂_comp_left (eval₂Hom C (b.map C *ᵥ X))]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply, map_sum, map_mul,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem mvpoly_eq_lem_66 (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom B) (1 : aux_sym_5046 N B) Q = MvPolynomial.map (Int.castRingHom B) Q := by
  unfold aux_sym_6682
  rw [Matrix.map_one _ (map_zero C) (map_one C), one_mulVec]
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, MvPolynomial.map_C, RingHom.coe_comp, Function.comp_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvpoly_eval_eq_lem_27 (g : aux_sym_5046 N B) (Q : MvPolynomial (Fin N) ℤ) :
    aux_sym_6682 (Int.castRingHom B) g Q = eval₂Hom C (g.map C *ᵥ X) (MvPolynomial.map (Int.castRingHom B) Q) := by
  unfold aux_sym_6682
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

theorem eq_of_ring_hom_lem_95 {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g g' : aux_sym_5046 s.N B} (hg : aux_sym_5294 P φ g) (hg' : aux_sym_5294 P φ g') :
    IsUnit (g * g'⁻¹) ∧ (∀ y, g * g'⁻¹ * ad s.L B y = ad s.L B ((g * g'⁻¹) *ᵥ y) * (g * g'⁻¹)) ∧
      g * g'⁻¹ * aux_sym_5325 s B = aux_sym_5325 s B * (g * g'⁻¹) := by
  have hd' : IsUnit g'.det := (isUnit_iff_isUnit_det _).mp hg'.1
  have e1 : g'⁻¹ * g' = 1 := nonsing_inv_mul _ hd'
  have e2 : g' * g'⁻¹ = 1 := mul_nonsing_inv _ hd'
  refine ⟨hg.1.mul (isUnit_nonsing_inv_iff.2 hg'.1), fun y => ?_, ?_⟩
  · set v := g'⁻¹ *ᵥ y with aux_sym_6589
    have hy : y = g' *ᵥ v := by rw [aux_sym_6589, mulVec_mulVec, e2, one_mulVec]
    have k' : ad s.L B y = g' * P.ad φ v * g'⁻¹ := by
      rw [hg'.2.1 v, ← hy, Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [k', ← mulVec_mulVec, ← aux_sym_6589]
    calc g * g'⁻¹ * (g' * P.ad φ v * g'⁻¹) = (g * P.ad φ v) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = ad s.L B (g *ᵥ v) * (g * g'⁻¹) := by rw [hg.2.1 v, Matrix.mul_assoc]
  · have k' : aux_sym_5325 s B = g' * P.ad φ (φ ∘ P.h) * g'⁻¹ := by
      rw [hg'.2.2, Matrix.mul_assoc, e2, Matrix.mul_one]
    calc g * g'⁻¹ * aux_sym_5325 s B = g * g'⁻¹ * (g' * P.ad φ (φ ∘ P.h) * g'⁻¹) := by rw [← k']
      _ = (g * P.ad φ (φ ∘ P.h)) * g'⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g'⁻¹ g', e1, Matrix.one_mul]
      _ = aux_sym_5325 s B * (g * g'⁻¹) := by rw [hg.2.2, Matrix.mul_assoc]

theorem of_ring_hom_lem_169 {P : aux_sym_6279 A s.N n} {φ : A →+* B} {g h : aux_sym_5046 s.N B} (hg : aux_sym_5294 P φ g)
    (hh : IsUnit h ∧ (∀ y, h * ad s.L B y = ad s.L B (h *ᵥ y) * h) ∧ h * aux_sym_5325 s B = aux_sym_5325 s B * h) :
    aux_sym_5294 P φ (h * g) := by
  refine ⟨hh.1.mul hg.1, fun x => ?_, ?_⟩
  · rw [Matrix.mul_assoc, hg.2.1 x, ← Matrix.mul_assoc, hh.2.1, mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hg.2.2, ← Matrix.mul_assoc, hh.2.2, Matrix.mul_assoc]

theorem aux_eq_lem_2545 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a b : Fin 3) (h : ((a : ℕ) : k) = ((b : ℕ) : k)) :
    (a : ℕ) = b := by
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have h12 : (1 : k) ≠ 2 := fun e => h1 (by linear_combination -e)
  fin_cases a <;> fin_cases b <;> simp at h ⊢
  all_goals first
    | exact h1 h.symm
    | exact h1 h
    | exact h2 h.symm
    | exact h2 h
    | exact h12 h
    | exact h12 h.symm

theorem aux_iff_lem_1762 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (u : aux_sym_5046 s.N k) :
    u * aux_sym_5325 s k = aux_sym_5325 s k * u ↔ ∀ i j, u i j ≠ 0 → (s.w i : ℕ) = (s.w j : ℕ) := by
  constructor
  · intro hc i j hij
    have e := congrFun (congrFun hc i) j
    simp only [aux_sym_5325, mul_diagonal, diagonal_mul] at e
    have : ((s.w i : ℕ) : k) = ((s.w j : ℕ) : k) := by
      have e' : u i j * (((s.w j : ℕ) : k) - ((s.w i : ℕ) : k)) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with h | h
      · exact absurd h hij
      · linear_combination -h
    exact aux_eq_lem_2545 h2 _ _ this
  · intro hc
    ext i j
    simp only [aux_sym_5325, mul_diagonal, diagonal_mul]
    by_cases hij : u i j = 0
    · simp [hij]
    · rw [hc i j hij]; ring

end

theorem aux_lem_28134 : auxDef_5063 := by
  intro h_step_25356 h_step_43713 h_step_18127 s l H μ 𝒬 A _ _ _ _ P sh ok hC
  obtain ⟨N₁, R, _, ι, g₀, hN₁, aux_sym_4595, h_step_23499, hk⟩ := h_step_43713 s l H μ 𝒬 A P sh ok hC
  obtain ⟨hL, h_step_33362, hw⟩ := sh.aux_sym_8325
  obtain ⟨⟨aux_sym_2016, hI⟩, -, -⟩ := sh.inv
  obtain ⟨aux_sym_9065, -, h_step_48459⟩ := h_step_25356 s.N l H h_step_33362
  refine ⟨N₁ * 2 * aux_sym_2016.factorial * aux_sym_9065.factorial, by positivity, ?_⟩
  intro p e hp h_step_13302 he k _ _ _ x hx
  have aux_sym_8036 : ∀ m : ℕ, m ∣ N₁ * 2 * aux_sym_2016.factorial * aux_sym_9065.factorial → (m : k) ≠ 0 := by
    intro m hm h0
    rw [CharP.cast_eq_zero_iff k p] at h0
    exact h_step_13302 (h0.trans hm)
  have h_step_10757 : (N₁ : k) ≠ 0 := aux_sym_8036 _ ⟨2 * aux_sym_2016.factorial * aux_sym_9065.factorial, by ring⟩
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast aux_sym_8036 2 ⟨N₁ * aux_sym_2016.factorial * aux_sym_9065.factorial, by ring⟩
  have h_step_51065 : (aux_sym_2016.factorial : k) ≠ 0 := aux_sym_8036 _ ⟨N₁ * 2 * aux_sym_9065.factorial, by ring⟩
  have aux_sym_10160 : (aux_sym_9065.factorial : k) ≠ 0 := aux_sym_8036 _ ⟨N₁ * 2 * aux_sym_2016.factorial, by ring⟩
  have h_step_47969 : aux_sym_5566.AuxNs149 aux_sym_2016 (⊤ : Subring k) := ⟨(aux_sym_2016.factorial : k)⁻¹, trivial, inv_mul_cancel₀ h_step_51065⟩
  have h_step_17617 : aux_sym_5566.AuxNs149 aux_sym_9065 (⊤ : Subring k) := ⟨(aux_sym_9065.factorial : k)⁻¹, trivial, inv_mul_cancel₀ aux_sym_10160⟩
  obtain ⟨hex, huniq⟩ := hk k x h_step_10757
  obtain ⟨g, hg⟩ := hex inferInstance
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar k p := ExpChar.prime hp
  set aux_sym_2504 : k →+* k := iterateFrobenius k p e with h_step_25739
  have h_step_34781 : ∀ a, aux_sym_2504 a = a ^ p ^ e := fun a => by simp [aux_sym_2504, iterateFrobenius_def]
  have h_step_36299 : aux_sym_2504.comp x = x := RingHom.ext fun a => by rw [RingHom.comp_apply, h_step_34781, hx]
  have aux_sym_3576 : AuxNs199 P 𝒬 x (g.map aux_sym_2504) := by
    have := of_mvpoly_ring_hom_lem_17 hg aux_sym_2504
    rwa [h_step_36299] at this
  obtain ⟨h_step_25903, h_step_33724, huG⟩ := eq_of_ring_hom_lem_95 hg.1 aux_sym_3576.1
  have h_step_23571 : IsUnit (g.map aux_sym_2504).det := (isUnit_iff_isUnit_det _).mp aux_sym_3576.1.1
  have h_step_31892 : ∀ Q ∈ 𝒬, aux_sym_6682 (Int.castRingHom k) (g * (g.map aux_sym_2504)⁻¹) Q = MvPolynomial.map (Int.castRingHom k) Q := by
    intro Q hQ
    rw [eval_eq_of_mvpoly_lem_33, hg.2 Q hQ, ← aux_sym_3576.2 Q hQ, ← eval_eq_of_mvpoly_lem_33, mul_nonsing_inv _ h_step_23571, mvpoly_eq_lem_66]
  have h_step_33445 := hI k h_step_47969 (g * (g.map aux_sym_2504)⁻¹)
  have h_step_29567 : g * (g.map aux_sym_2504)⁻¹ ∈ aux_sym_5566.G H (aux_sym_5566.aux_sym_1389 ⊤ μ) ⊤ := by
    rw [h_step_33445.2 μ]
    refine ⟨h_step_33445.1.2 ⟨⟨h_step_25903, by rw [← hL]; exact h_step_33724⟩, h_step_31892⟩, fun i j hij => ?_⟩
    have e1 := (aux_iff_lem_1762 h2 _).1 huG i j hij
    have hi := hw i
    have hj := hw j
    rw [e1] at hi
    linarith
  have hmax : IsLocalRing.maximalIdeal k = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  haveI : IsAdicComplete (IsLocalRing.maximalIdeal k) k := by rw [hmax]; infer_instance
  haveI : IsAlgClosed (IsLocalRing.ResidueField k) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective (IsLocalRing.residue k) ⟨(IsLocalRing.residue k).injective, Ideal.Quotient.mk_surjective⟩)
  have hq : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
  obtain ⟨t, h_step_11641, ht⟩ := h_step_48459 (aux_sym_5566.aux_sym_1389 ⊤ μ) k aux_sym_2504 (p ^ e) 1 hq h_step_17617 (fun a => by simp [h_step_34781])
    ⟨isUnit_one, fun y => by simp⟩ (fun i j hij => by
      rw [Matrix.one_apply] at hij
      split_ifs at hij with hij'
      · subst hij'; exact Iff.rfl
      · exact absurd rfl hij) _ h_step_29567
  have h_step_55217 := hI k h_step_47969 t
  obtain ⟨h_step_25335, h_step_50472⟩ := (h_step_55217.2 μ).1 h_step_11641
  obtain ⟨⟨htU, htA⟩, h_step_19783⟩ := h_step_55217.1.1 h_step_25335
  have h_step_38440 : t * aux_sym_5325 s k = aux_sym_5325 s k * t := (aux_iff_lem_1762 h2 t).2 fun i j hij => by
    have e1 := h_step_50472 i j hij
    have hi := hw i
    have hj := hw j
    have e2 : ((s.w i : ℕ) : ℤ) = ((s.w j : ℕ) : ℤ) := by rw [hi, hj, e1]
    exact_mod_cast e2
  have hg' : AuxNs199 P 𝒬 x (t * g) := by
    refine ⟨of_ring_hom_lem_169 hg.1 ⟨htU, by rw [hL]; exact htA, h_step_38440⟩, fun Q hQ => ?_⟩
    rw [eval_eq_of_mvpoly_lem_33, h_step_19783 Q hQ, ← mvpoly_eval_eq_lem_27, hg.2 Q hQ]
  have hfix : (t * g).map aux_sym_2504 = t * g := by
    rw [Matrix.map_mul]
    have e1 : t.map aux_sym_2504 = t * (g * (g.map aux_sym_2504)⁻¹) := by simpa using ht.symm
    rw [e1, Matrix.mul_assoc t, Matrix.mul_assoc g, nonsing_inv_mul _ h_step_23571, Matrix.mul_one]
  obtain ⟨y, ⟨hy1, hy2⟩, h_step_241⟩ := huniq (t * g) hg'
  have aux_sym_8175 : aux_sym_2504.comp y = y := h_step_241 _ ⟨by rw [RingHom.comp_assoc, hy1, h_step_36299], by
    rw [RingHom.coe_comp, ← Matrix.map_map, hy2, hfix]⟩
  have aux_sym_4921 : ∀ r, y r ^ p ^ e = y r := fun r => by
    have e1 := congrArg (fun f : R →+* k => f r) aux_sym_8175
    simpa [h_step_34781] using e1
  obtain ⟨R', _, ψ, y', het, hy', h_step_16426⟩ := h_step_18127 A R k ι y p e hp he aux_sym_4595 aux_sym_4921
  exact ⟨R', inferInstance, ψ.comp ι, g₀.map ψ, y', het, of_mvpoly_ring_hom_lem_17 h_step_23499 ψ,
    by rw [← RingHom.comp_assoc, hy', hy1], h_step_16426⟩

end aux_sym_6671.aux_sym_7961
