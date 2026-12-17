import Proofs.NumberField.NumberFieldPlaceMvpoly5
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq20

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435
open aux_sym_4157 (ht)
open Fintype (card)

namespace AuxNs2382

theorem eq_of_mvpoly_poly_lem_26 {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (mvpolyPolyEvalDef_14 c x Θ f) = mvpolyPolyEvalDef_14 (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [aux_sym_636]) fun i => ?_
  cases i <;> simp [aux_sym_636]

section Point
variable {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F)

theorem aux_eq_lem_11756 (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact aux_sym_290 z)
  have e := aux_lem_585 z hy hi
  rw [mul_inv_cancel₀ hy0, aux_lem_319] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem aux_lem_517 (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, aux_sym_6589⟩ := aux_eq_lem_11756 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, aux_lem_585 z hx hi, aux_sym_6589]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem alg_hom_eq_lem_4 [CharZero K] [CharZero F] (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have h_step_37899 : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [aux_eq_lem_4]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := aux_lem_517 z hz hn hd h_step_37899
  rw [e, h2, aux_eq_lem_60, aux_eq_lem_4, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem eq_of_mvpoly_poly_lem_22 {K F γ ι : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c x Θ f ∈ z.A ∧ z.val (mvpolyPolyEvalDef_14 c x Θ f) = mvpolyPolyEvalDef_14 (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((mvpolyPolyEvalDef_14 (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      mvpolyPolyEvalDef_14 c x Θ f := eq_of_mvpoly_poly_lem_26 z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, aux_sym_12, eq_of_mvpoly_poly_lem_26]
  congr 1
  · funext k; exact (aux_sym_12 z ⟨c k, hc k⟩).symm
  · funext i; exact (aux_sym_12 z ⟨x i, hx i⟩).symm
  · exact (aux_sym_12 z ⟨Θ, hΘ⟩).symm

def optionDef_11 {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem option_of_mvpoly_poly_lem {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : mvpolyPolyEvalDef_14 c t Θ f =
      aux_sym_636 c (fun o : Option (Fin s) => o.elim Θ t) (rename optionDef_11 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have aux_sym_6589 : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ optionDef_11 = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs2273.aeval_eq_of_mvpoly_lem_241, aeval_rename, aux_sym_6589,
    aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs2273.aeval_of_mvpoly_poly_lem_2]

theorem aux_eq_lem_6134 (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem aux_le_lem_6383 {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [aux_eq_lem_6134]
  have aux_sym_10106 : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (aux_le_lem_3984 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ aux_sym_10106
    _ = size L ^ 8 := by ring

theorem aux_lem_12673 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.AuxNs1374 a X L k) (ha : a ≤ L')
    (hL : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) : 𝒢.AuxNs1374 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (aux_lem_30828 (by have := h.2.2.1; omega) le_rfl (aux_sym_7553 hL) hs)⟩

theorem alg_hom_ne_zero_of_mvpoly_poly_lem {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (h_step_18731 : derivationMvpolyLogDef) (h_step_33053 : mvpolyAlgHomLogDef)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.AuxNs1374 a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (aux_sym_4395 : 𝒢.aux_sym_8954 X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : AuxNs4315 N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have h_step_4123 : a ≤ L := hr.2.1
  have aux_sym_5417 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((h_step_18731 F 𝒢 a X L).2.1 hX).2
  have hP := h_step_33053 F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename optionDef_11 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_7553 (by omega)) aux_sym_5417))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.aux_sym_8761 hX1 le_rfl (by omega) aux_sym_4395
      · exact 𝒢.aux_sym_8761 hX1 le_rfl (by omega) (hT (j i)))
    (aux_sym_6714 hN (aux_sym_10023
      (aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs2273.of_mvpoly_poly_lem_120 hf) _))
  rw [← option_of_mvpoly_poly_lem] at hP
  have h_step_14730 : 𝒢.AuxNs1374 a X (L + 3 + aux_sym_4185 a 2) 0 := by
    refine aux_lem_12673 𝒢 hr (by omega) ?_
    have h3 : aux_sym_4185 a 3 = 1000 * (a + 1) * aux_sym_4185 a 2 := aux_eq_lem_7540 a 2
    have h1 := aux_lt_lem_312 a 2
    have h2 : aux_sym_4185 a 2 ≤ (a + 1) * aux_sym_4185 a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [aux_eq_lem_4160, h3, mul_assoc]
    generalize (a + 1) * aux_sym_4185 a 2 = Q at h2 ⊢
    omega
  exact ((h_step_18731 F 𝒢 a X (L + 3 + aux_sym_4185 a 2)).2.2.2.2.1 _ h_step_14730 hP).1 h0

theorem eq_of_derivation_lem_643 (h_step_48966 : aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs4123) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.AuxNs315 c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.aux_sym_271 c t ϑ l) / 𝒮.aux_sym_271 c t ϑ l = 𝒮.auxDef_7086 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : mvpolyPolyEvalDef_14 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [AuxNs1544.aux_sym_271, h0])
  have hA : mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [AuxNs1544.aux_sym_271, h0])
  have hxl := hx l
  have key : 𝒮.aux_sym_271 c t ϑ l * mvpolyPolyEvalDef_14 c t ϑ 𝒮.B = mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) := by
    simp [AuxNs1544.aux_sym_271, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [AuxNs1544.auxDef_7086, ← h_step_48966 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem aux_eq_lem_10658 {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : aux_sym_5167.V.AuxStruct13 K F) (hz : aux_sym_5167.V.AuxNs1934.AuxNs245 z) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (aux_sym_4395 : ϑ ∈ z.A) (hK : 𝒮.AuxNs315 c t ϑ)
    (hF : 𝒮.AuxNs315 (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.auxDef_7086 c t ϑ w l) = 𝒮.auxDef_7086 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have aux_sym_6589 := eq_of_mvpoly_poly_lem_22 z c t ϑ hc ht aux_sym_4395
  rw [aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.sum_eq_lem_343 𝒮 hK,
    aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.sum_eq_lem_343 𝒮 hF]
  have hN := sum_lem_4 z Finset.univ
    (fun k => w k * mvpolyPolyEvalDef_14 c t ϑ (aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_sym_1845 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (aux_sym_6589 _).1
  have hm := z.A.mul_mem (aux_sym_6589 (𝒮.A l)).1 (aux_sym_6589 𝒮.B).1
  have h_step_48837 : aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_decl_84 𝒮 c t ϑ l ∈ z.A ∧
      z.val (aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_decl_84 𝒮 c t ϑ l) =
        aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_decl_84 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_decl_84
    refine ⟨z.A.mul_mem hm (aux_sym_6589 _).1, ?_⟩
    rw [aux_lem_585 z hm (aux_sym_6589 _).1, aux_lem_585 z (aux_sym_6589 _).1 (aux_sym_6589 _).1, (aux_sym_6589 _).2, (aux_sym_6589 _).2, (aux_sym_6589 _).2]
  have hD0 : z.val (aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_decl_84 𝒮 c t ϑ l) ≠ 0 := by
    rw [h_step_48837.2]
    exact aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566.aux_ne_zero_lem_6 𝒮 hF l
  rw [(aux_lem_517 z hz hN.1 h_step_48837.1 hD0).2, hN.2, h_step_48837.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [aux_lem_585 z (hw k) (aux_sym_6589 _).1, (aux_sym_6589 _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem alg_hom_mem_of_mvpoly_poly_lem (aux_sym_4395 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      mvpolyPolyEvalDef_14 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => alg_hom_eq_lem_4 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := eq_of_mvpoly_poly_lem_22 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) aux_sym_4395 f
  have h_step_8070 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [h_step_8070] at h

theorem alg_hom_eq_of_log_lem (h_step_18731 : derivationMvpolyLogDef) (h_step_33053 : mvpolyAlgHomLogDef) (hr : 𝒢.AuxNs1374 a X L 3) (hu : 𝒢.AuxNs220 a X L ξ)
    (hS : 𝒮.AuxNs32 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (aux_sym_4395 : 𝒢.aux_sym_8954 X L ϑ)
    (hgen : algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.AuxNs315 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.aux_sym_271 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, h_step_40667⟩ := hgen
  have aux_sym_6589 := alg_hom_mem_of_mvpoly_poly_lem 𝒢 j c ϑ aux_sym_4395.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (aux_sym_7553 (by omega))
  have hg := aux_le_lem_3984 L
  have h_step_27687 : ∀ l, 𝒮.aux_sym_271 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [AuxNs1544.aux_sym_271, h0])
    have h_step_28211 := alg_hom_ne_zero_of_mvpoly_poly_lem 𝒢 h_step_18731 h_step_33053 j c ϑ hr hγ hc aux_sym_4395 _ hS.2.2.1
      (aux_le_lem_6383 (by nlinarith)) hB
    rw [← h_step_40667]
    simp only [AuxNs1544.aux_sym_271]
    rw [(aux_lem_517 𝒢.z 𝒢.isLocal (aux_sym_6589 (𝒮.A l)).1 (aux_sym_6589 𝒮.B).1 h_step_28211).2, (aux_sym_6589 (𝒮.A l)).2, (aux_sym_6589 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext h_step_27687⟩
  · rw [← (aux_sym_6589 𝒮.W).2, hreg.1, aux_sym_290]
  · rw [← (aux_sym_6589 _).2]
    exact alg_hom_ne_zero_of_mvpoly_poly_lem 𝒢 h_step_18731 h_step_33053 j c ϑ hr hγ hc aux_sym_4395 _
      (aux_sym_5167.AuxNs105.AuxNs6835.aux_sym_2892.AuxNs2273.poly_of_mvpoly_lem hS.2.1) (aux_le_lem_6383 (by nlinarith))
      hreg.2.1
  · rw [h_step_27687]
    exact (hu.2 l).2

end Values

section AuxNs3913
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem alg_hom_eq_lem_398 (h_step_48966 : aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs4123) (hgen : algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, h_step_40667⟩ := hgen
  have h := eq_of_derivation_lem_643 h_step_48966 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have aux_sym_8036 : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', aux_sym_8036]
  rw [hw, h_step_40667] at h
  exact h.symm

theorem alg_hom_of_log_lem (h_step_48966 : aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs4123) (h_step_18731 : derivationMvpolyLogDef) (h_step_33053 : mvpolyAlgHomLogDef)
    (hr : 𝒢.AuxNs1374 a X L 3) (hu : 𝒢.AuxNs220 a X L ξ) (hS : 𝒮.AuxNs32 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (aux_sym_4395 : 𝒢.aux_sym_8954 X L ϑ) (hgen : algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.auxDef_7086 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.aux_sym_6674 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => alg_hom_eq_lem_4 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h_step_8070 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have h_step_51848 := (alg_hom_eq_of_log_lem 𝒢 j ξ 𝒮 c ϑ h_step_18731 h_step_33053 hr hu hS hc aux_sym_4395 hgen).1
  have h_step_3140 : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, aux_sym_290 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [aux_lem_319 𝒢.z]
      · simp [Pi.single_apply, h, aux_sym_290 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (h_step_3140 k).2
  have h_step_31574 := (h_step_18731 F 𝒢 a X L).2.1 hX
  have hD := (h_step_18731 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.aux_lem_20275 (by norm_num) hr) (hu.2 l).1
    fun i' => h_step_31574.1.2 (j i) i'
  rw [← hwv, ← h_step_8070, ← aux_eq_lem_10658 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) aux_sym_4395.1 hgen.2.2.1 (by rw [h_step_8070]; exact h_step_51848) (Sum.elim 0 (Pi.single i 1))
    (fun k => (h_step_3140 k).1) l, alg_hom_eq_lem_398 𝒢 j ξ 𝒮 c ϑ h_step_48966 hgen,
    (aux_lem_517 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end AuxNs3913

open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs3566 in
theorem alg_hom_log_le_lem_2 (hR : derivationMvpolyLogDef) (hP : mvpolyAlgHomLogDef) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.AuxNs1374 a X L 3 → 𝒢.AuxNs220 a X L ξ → 𝒮.AuxNs32 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.aux_sym_8954 X L ϑ → algHomDef_269 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.aux_decl_392 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.aux_decl_392 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc aux_sym_4395 hgen z hz h_step_26873
  have h_step_51848 := (alg_hom_eq_of_log_lem 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc aux_sym_4395 hgen).1
  set aux_sym_5078 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with h_step_36346
  have aux_sym_5060 : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ aux_sym_5078 =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [h_step_36346, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, aux_sym_5952⟩ := (aux_iff_lem_1177 𝒮 hgen.2.2.1 _).1 h_step_26873
  have hK : mvpolyPolyEvalDef_14 (algebraMap ℚ 𝒢.K ∘ aux_sym_5078) (𝒢.T ∘ j) ϑ (aux_sym_10784 𝒮 J) ≠ 0 := by
    rw [aux_sym_5060 𝒢.K]
    exact (det_eq_lem_12 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne aux_sym_5952
  have hg := aux_le_lem_3984 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := aux_le_lem_131 L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have h_step_28051 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have h_step_12139 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact aux_le_lem_6383 (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    aux_le_lem_6383 (by nlinarith)
  have h_step_37826 : ∀ k, ht (aux_sym_5078 k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have aux_sym_6589 := alg_hom_ne_zero_of_mvpoly_poly_lem 𝒢 hR hP j aux_sym_5078 ϑ hr h_step_12139 h_step_37826 aux_sym_4395 _
    (card_of_mvpoly_lem 𝒮 hS J) hN hK
  rw [(alg_hom_mem_of_mvpoly_poly_lem 𝒢 j aux_sym_5078 ϑ aux_sym_4395.1 _).2, aux_sym_5060 F] at aux_sym_6589
  exact (aux_iff_lem_1177 𝒮 h_step_51848 _).2 ⟨J, (det_eq_lem_12 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne aux_sym_6589⟩


end AuxNs2382

theorem aux_lem_15345 : AuxNs2382 := by
  intro h_step_48966 h_step_18731 _ h_step_33053 F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc aux_sym_4395 hgen c' t
  obtain ⟨hreg, h_step_40667⟩ := AuxNs2382.alg_hom_eq_of_log_lem 𝒢 j ξ 𝒮 c ϑ h_step_18731 h_step_33053 hr hu hS hc aux_sym_4395 hgen
  exact ⟨hreg, h_step_40667, fun i l => AuxNs2382.alg_hom_of_log_lem 𝒢 j ξ 𝒮 c ϑ h_step_48966 h_step_18731 h_step_33053 hr hu hS hc aux_sym_4395 hgen i l,
    AuxNs2382.alg_hom_log_le_lem_2 h_step_18731 h_step_33053 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc aux_sym_4395 hgen⟩

end aux_sym_5167.V.AuxNs1303
