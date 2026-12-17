import Proofs.NumberField.NumberFieldPlaceMvpoly140
import Proofs.NumberField.NumberFieldMvpolyPoly126
import Proofs.WittVector.WittNumberFieldPlace22

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open Fintype (card)

private theorem aux_le_lem_2123 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem aux_le_lem_8443 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem aux_lem_33159 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := aux_le_lem_2123 hS.1 y
  have aux_sym_8526 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (aux_le_lem_2123 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (aux_le_lem_8443 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le aux_sym_8526 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem aux_le_lem_9241 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := aux_lem_33159 hS y
  nlinarith

private theorem aux_lem_23 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have aux_sym_9068 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have aux_sym_7858 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [aux_sym_7858]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have aux_sym_755 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [aux_sym_755, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem aux_le_lem_2231 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (aux_lem_23 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (aux_lem_33159 hS y)))

private theorem aux_eq_zero_lem_1488 (F : Type) [Field F] [NumberField F] : aux_sym_4393 (0 : 𝓞 F) = 0 := by
  simp [aux_sym_4393, aux_sym_5167.aux_sym_17]

theorem aux_lem_938 : auxDef_6718 := by
  intro h_step_53332 a G G' hS h_step_31614 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_step_54288
  set b := y + k with h_step_42297
  set c := 4 * k with h_step_12036
  have hc : 0 < c := by omega
  have aux_sym_8713 : k ≤ b := by omega
  have h_step_54400 : k ≤ c * b := aux_sym_8713.trans (Nat.le_mul_of_pos_left b hc)
  have h_step_15471 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := aux_le_lem_2231 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with h_step_15839
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M aux_sym_8119 hz hr hg hM h_step_19980
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, h_step_25479⟩ := h_step_53332 F
  have aux_sym_9303 : 1 ≤ numberFieldFinrankLogDef_10 (G y) F := (h_step_25479 (G y)).1
  have hmono : numberFieldFinrankLogDef_10 (G y) F ≤ numberFieldFinrankLogDef_10 (G' y) F := (h_step_25479 (G y)).2.2 _ (aux_le_lem_9241 hS y)
  have h_step_25441 := scale _ aux_sym_8119
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have aux_sym_6640 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_step_12036]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_step_16957 : J ≤ c * J := by nlinarith
  have h_step_2843 : (k : ℝ) ≤ b := by exact_mod_cast aux_sym_8713
  have h_step_11496 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_step_16030 : ((c * b + 2 : ℕ) : ℝ) ^ G y * numberFieldFinrankLogDef_10 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [h_step_15839]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_step_31614 F ι κ n s y (c * b) (c * J) le_rfl h_step_15471 hn (by exact_mod_cast h_step_16030)
  obtain ⟨p, hp, σ, h_step_41104, hkp, h_step_30039⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_step_54400, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ aux_sym_2211 ((r i).coeff a) := aux_sym_5167.aux_sym_349.aux_le_lem_8466 _
      have h2 : (Q : ℝ) * aux_sym_2211 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_step_16957)
    (fun j hj => by
      obtain ⟨hg1, h_step_29846, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_step_54400, fun h0 => ?_, div_nonneg h_step_29846 hcpos.le, ?_⟩
      · rw [h0, aux_eq_zero_lem_1488, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (aux_sym_4393 (z (u j)) / (c * J)) =
            (g j * (aux_sym_4393 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [h_step_11496]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_step_2843 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_step_11496]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_step_16957 h_step_35628.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_step_41104, lt_of_le_of_lt h_step_54400 hkp, fun P hP =>
    h_step_30039 P (aux_sym_5167.aux_sym_10678.Core.le_of_prime_lem_60 p _ n h_step_54400 hcpos _ _ γ _ s hP)⟩

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
  aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388)
open Fintype (card)

namespace AuxNs3315

theorem aux_le_lem_7960 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem aux_le_lem_2214 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := aux_le_lem_7960 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem aux_le_lem_5049 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end AuxNs3315

open AuxNs3315 aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs1132 in
theorem aux_lem_6527 : AuxNs3315 := by
  intro hL a G G' aux_sym_5024 aux_sym_4487 bound aux_sym_7389 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := aux_sym_5024.1
  have hmono := hG.1
  have aux_sym_8921 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_step_13311 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_12634⟩ := aux_sym_4487 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', h_step_19626, hk'⟩ := h_step_12634 k κ A
  set aux_sym_7356 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ aux_sym_7356 := by omega
  obtain ⟨ρ, hρ, h_step_7688⟩ := aux_sym_7389 γ α β σ den num e u n (max k k') A A κ E aux_sym_7356 Q r hσ hn hsize
    (aux_sym_6714 hden (by omega)) (fun l => aux_sym_6714 (hnum l) (by omega)) hr
  have h1 := aux_le_lem_2214 hG g
  have h2 := aux_le_lem_2214 hG (G g)
  have h3 := aux_le_lem_2214 hG (G (G g))
  have h4 := aux_le_lem_2214 hG (G (G (G g)))
  have h5 := aux_le_lem_2214 hG (G (G (G (G g))))
  have aux_sym_10106 := aux_le_lem_2214 hG (G (G (G (G (G g)))))
  have h7 := aux_le_lem_2214 hG (G (G (G (G (G (G g))))))
  have h_step_21241 := aux_le_lem_2214 hG (G (G (G (G (G (G (G g)))))))
  have h_step_256 := aux_le_lem_2214 hG (G (G (G (G (G (G (G (G g))))))))
  have aux_sym_4050 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have aux_sym_5044 : A ≤ G (G (G g)) := (aux_le_lem_5049 (by omega) aux_sym_4050).trans (aux_le_lem_7960 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have h_step_9849 : E + k' ≤ G (G (G (G (G g)))) := h_step_19626.trans (hmono hsum)
  have h_step_14182 : aux_sym_7356 ≤ G (G (G (G (G (G g))))) := by omega
  have aux_sym_7004 : G aux_sym_7356 ≤ G' g := by
    refine (hmono h_step_14182).trans (le_trans ?_ (aux_sym_5024.2 g))
    have aux_sym_1340 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [aux_sym_1340]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G aux_sym_7356 := by positivity
  have h_step_22640 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) aux_sym_7004) h_step_22640.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm aux_sym_9871
  have aux_sym_5952 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.aux_sym_7170)) h_step_22640.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (aux_sym_349.aux_le_lem_8466 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_step_7688 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (aux_sym_10058.aux_sym_5681.AuxNs3439.AuxNs917.of_number_field_mvpoly_lem_19 hL hP (le_max_left _ _) aux_sym_7004 aux_sym_5952.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp h_step_41104 h_step_33510
    exact of_witt_mvpoly_lem_23 (hk' p (aux_sym_1256.aux_sym_7932 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (aux_sym_8921 _ _)
          (fun l => h_step_13311 l _ _) h_step_33510 hτ
      (aux_sym_9871 p s (lt_of_le_of_lt (le_max_left _ _) hp) h_step_41104)) (le_max_right _ _)

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs409 AuxNs1135 aux_sym_311 auxDef_230 AuxNs5676)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3555 (auxDef_3738 aux_sym_6714 aux_lem_11972 le_of_mvpoly_poly_lem_5)
open Fintype (card)

private theorem aux_le_lem_9930 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem aux_le_lem_6877 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem aux_le_lem_3101 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem aux_le_lem_3270 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_step_39170 : 1 ≤ P ^ E * ρ') (h_step_9098 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_step_36498 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have h_step_44540 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (aux_le_lem_3101 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have aux_sym_4786 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ aux_sym_4786, mul_min_of_nonneg _ _ aux_sym_4786, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right h_step_44540 h_step_53667.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_step_39170 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right h_step_44540 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_step_36498 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_step_9098 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem aux_lem_30363 : auxDef_1293 := by
  intro levels conclusion scale denominator a G G' hS aux_sym_8214 merge aux_sym_2690 input h_step_47351 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_step_3186 h_step_39163 h_step_39156 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have aux_sym_6035 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := aux_le_lem_9930 (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_step_5863, h_step_28798, h_step_37129, hpres⟩ :=
    aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (aux_lem_11972 hcover (by omega))
  obtain ⟨h_step_857, h_step_13974⟩ : ∃ h_step_857 : ℕ, h_step_857 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = auxDef_3738 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, h_step_41074, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_step_857 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨aux_sym_3479, h_step_56129⟩ : ∃ aux_sym_3479 : ℕ, aux_sym_3479 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_step_21305 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ h_step_41074)
  rw [← h_step_13974, ← hk', ← h_step_56129] at h_step_21305
  have h_step_18826 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h_step_21241 := aux_le_lem_6877 (g + a)
  obtain ⟨ρ', h_step_47755, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_311 (σ ⊕ ν) φ) (auxDef_230 ζ φ) (Option σ)
    den num aux_sym_311.aux_sym_167 (.inr (.inr 0)) n k' e aux_sym_3479 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (aux_sym_6714 h_step_5863 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have h_step_22850 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact aux_le_lem_3270 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_step_47755 hδ h_step_21305
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G aux_sym_3479 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_step_51935 : (0 : ℝ) < card γ + 3 := by positivity
  have h_step_35682 : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_step_22640 : 0 < ρ := by rw [hρ]; positivity
  have h_step_36804 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have h_step_24859 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_step_51935).mp h1
    linarith
  have h_step_733 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ h_step_35682).mp h1
    linarith
  have h_step_47369 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_step_23905 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 aux_sym_6035.le]
  refine ⟨ρ, h_step_22850, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_step_857) (G aux_sym_3479) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_step_39156 ?_ hN h_step_2738 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) h_step_47369 (by omega) h_step_23905 h_step_22640 h_step_36804 h_step_24859 h_step_733⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_step_857 den cof num hn hW hpres (by omega)
      (aux_lem_11972 hcover (by omega)) (aux_sym_6714 h_step_5863 (by omega))
      (aux_sym_6714 h_step_28798 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ aux_sym_5952 hc ht' aux_sym_4395
    have hcov := aux_lem_11972 hcover (show g ≤ g + a by omega)
    have h_step_35628 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left h_step_35628 (by linarith)
    have h_step_23322 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this h_step_35628
    rw [hH]
    exact ⟨fun f i => le_of_mvpoly_poly_lem_5 quot (hcov.2.2.1 f i) hcov.1 hcard aux_sym_5952 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_step_23322) (aux_sym_4395.trans h_step_23322),
      fun f => le_of_mvpoly_poly_lem_5 quot (hcov.2.2.2 f) hcov.1 hcard aux_sym_5952 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_step_23322) (aux_sym_4395.trans h_step_23322)⟩

end aux_sym_5167.AuxNs108

end
