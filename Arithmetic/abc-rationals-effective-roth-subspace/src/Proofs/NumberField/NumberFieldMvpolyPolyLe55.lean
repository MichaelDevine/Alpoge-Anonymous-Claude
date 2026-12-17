import Proofs.MvPolynomial.MvpolyPrimeNnreal4
import Proofs.MvPolynomial.MvpolyCardEvalLe
import Proofs.NumberField.NumberFieldMvpolyPoly64
import Proofs.General.NnrealCardList2
import Proofs.General.LogSqrtDefs2
import Proofs.NumberField.NumberFieldPolyLog7
import Proofs.General.AuxLeLemmas137
import Proofs.General.AuxLeLemmas146
import Proofs.MvPolynomial.MvpolyPolyLogNeZero2
import Proofs.NumberField.NumberFieldMvpolyLogLe6
import Proofs.NumberField.NumberFieldMvpolyPolyDefs5

noncomputable section
namespace aux_sym_4781.AuxNs1710
open aux_sym_5167 aux_sym_5167.AuxNs1710
open _root_.NumberField Polynomial D E
open AuxNs403 (numberFieldMvpolyFinrankDef_48)

section
variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_6339 (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

variable (F) in
theorem log_le_lem_509 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem aux_le_lem_8438 (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) : 1 ≤ AuxNs6255.numberFieldDef_65 G α β lam := by
  have h₁ : 0 ≤ coeffSumDef G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have h₂ : 0 ≤ mvpolyCoeffSumDef lam := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  unfold AuxNs6255.numberFieldDef_65
  linarith [aux_sym_6339 α, aux_sym_6339 β, log_le_lem_509 F]
end

theorem aux_le_lem_2467 {X Y H L S T h : ℝ} {e e' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h_step_50514 : 0 ≤ Y) (hY : Y ≤ X ^ e)
    (he : e + 2 * k + 2 ≤ e') (hS : S ≤ X ^ k * (1 + H)) (hT : T ≤ Y * (1 + S + L))
    (hh : h ≤ X ^ k * (1 + H + T)) :
    h ≤ X ^ e' * (1 + H + L) := by
  have hX1 : 1 ≤ X := by linarith
  have hk : 1 ≤ X ^ k := one_le_pow₀ hX1
  have hE : 1 ≤ X ^ e := one_le_pow₀ hX1
  have hA : 0 ≤ 1 + H + L := by linarith
  have h₁ : 1 + S + L ≤ 2 * (X ^ k * (1 + H + L)) := by nlinarith
  have h₂ : T ≤ X ^ e * (2 * (X ^ k * (1 + H + L))) :=
    hT.trans ((mul_le_mul_of_nonneg_left h₁ h_step_50514).trans
        (mul_le_mul_of_nonneg_right hY (by positivity)))
  have h₃ : 1 + H ≤ X ^ e * (X ^ k * (1 + H + L)) :=
    le_trans (by linarith) ((le_mul_of_one_le_left hA hk).trans
        (le_mul_of_one_le_left (by positivity) hE))
  have h₄ : 1 + H + T ≤ X ^ 2 * (X ^ e * (X ^ k * (1 + H + L))) := by
    have h4 : (3 : ℝ) ≤ X ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ X ^ e * (X ^ k * (1 + H + L)) by positivity)
    linarith
  calc h ≤ X ^ k * (X ^ 2 * (X ^ e * (X ^ k * (1 + H + L)))) :=
        hh.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    _ = X ^ (e + 2 * k + 2) * (1 + H + L) := by ring
    _ ≤ X ^ e' * (1 + H + L) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 he) hA

open AuxNs6095 in
theorem of_card_lem_34 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ)
    (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k)
    (hs : s ≤ k) : E.mvpolyPrimeLogDef_3 ι κ φ n s k (max (auxDef_3990 n (auxDef_5895 a s n k))
        (auxDef_5098 a s n k))
      (auxDef_5098 a s n k) :=
  AuxNs6241.of_card_lem_78 aux_sym_9444.aux_lem_18834 ι κ φ hι hκ hφ ha hak
      hn hnk hs
    (le_max_left _ _) (le_max_right _ _) fun T aux_sym_5190 h_step_30236 h_step_35489 wf hτ hc hE sp => by
      have h := of_card_lem_37 T aux_sym_5190 _ _ wf hτ hc hE sp
      rw [h_step_30236, h_step_35489] at h
      exact h

def auxDef_14148 (a N d : ℕ) : ℕ :=
  AuxNs6095.auxDef_3990 2 (auxDef_5895 (10 * d) 1 2
      (AuxNs1107.auxDef_12524 (auxDef_3316 a N d)))
def auxDef_8181 (a N d : ℕ) : ℕ := auxDef_5098 (10 * d) 1 2
    (AuxNs1107.auxDef_12524 (auxDef_3316 a N d))

theorem aux_sym_2185 (a N d : ℕ) (hd : 1 ≤ d) : wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1
    (AuxNs6255.auxDef_3609 a N d)
    (max (max (auxDef_14148 a N d) (auxDef_8181 a N d))
        ((10 ^ 4 * auxDef_3316 a N d ^ 8 * (auxDef_8181 a N d + 1)) ^ 2))
    ((auxDef_8181 a N d + 1 + 1) * auxDef_3316 a N d) := by
  have h5 := aux_le_lem_3487 a N d
  have h_step_21370 := aux_le_lem_4412 a N d
  have h_step_54400 : AuxNs6255.auxDef_3609 a N d ≤ auxDef_3316 a N d :=
      le_trans (Nat.le_self_pow (by norm_num) _)
      (AuxNs4956.aux_lem_21518.1 _)
  have h_step_42659 : auxDef_3316 a N d ≤ auxDef_3316 a N d ^ 8 := Nat.le_self_pow (by norm_num) _
  have h_step_6777 : 1000 * auxDef_3316 a N d ≤ AuxNs1107.auxDef_12524 (auxDef_3316 a N d) := by
    unfold AuxNs1107.auxDef_12524; omega
  have hι : Fintype.card (AuxNs1107.auxDef_6520 (Fin 5 × Fin d) Unit 1) = 5 * d + 5 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hκ : Fintype.card (AuxNs1107.auxDef_12439 (Fin 2 × Fin d) Unit 1) = 2 * d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  have hQ := of_card_lem_34 (AuxNs1107.auxDef_6520 (Fin 5 × Fin d) Unit 1)
      (AuxNs1107.auxDef_12439 (Fin 2 × Fin d) Unit 1) Unit 2 1 (10 * d)
    (AuxNs1107.auxDef_12524 (auxDef_3316 a N d)) (by omega) (by omega)
        (by rw [Fintype.card_unit]; omega) (by omega) (by omega)
    (by norm_num) (by omega) (by omega)
  have hC := AuxNs1107.of_card_lem_18 (Fin 5 × Fin d) (Fin 2 × Fin d) Unit 2 1
      (auxDef_3316 a N d) _ _
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega) hQ
  exact AuxNs4956.aux_lem_21518.2 d (Fin 5) (Fin 2) 2 1
      (AuxNs6255.auxDef_3609 a N d) _ _ (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega) hC

theorem aux_lem_22260 {a N d J₀ Q : ℕ} (hO :
    wittNumberFieldMvpolyDef_16 d (Fin 5) (Fin 2) 2 1 (AuxNs6255.auxDef_3609 a N d) J₀ Q) :
    numberFieldMvpolyFinrankDef_48 a N d (auxDef_2903 a N d * (Q + 1) : ℕ) J₀ := by
  intro F _ _ hd G α β lam hD s t hst
  have hX := zero_le_one.trans (aux_le_lem_8438 G α β lam)
  change aux_sym_4157.ht t ≤ ((auxDef_2903 a N d * (Q + 1) : ℕ) : ℝ) * AuxNs6255.numberFieldDef_65 G α β lam +
      (J₀ : ℝ)
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  have aux_sym_5952 : (0 : ℝ) ≤ ((auxDef_2903 a N d * (Q + 1) : ℕ) : ℝ) * AuxNs6255.numberFieldDef_65 G α β lam :=
    mul_nonneg (Nat.cast_nonneg _) hX
  have h_step_35628 : (J₀ : ℝ) ≤ aux_sym_4157.ht t := by linarith
  have hc : ((auxDef_2903 a N d * (Q + 1) : ℕ) : ℝ) * AuxNs6255.numberFieldDef_65 G α β lam < aux_sym_4157.ht t := by
    linarith [Nat.cast_nonneg (α := ℝ) J₀]
  obtain ⟨J, aux_sym_5294, m0, z, h_step_44867, M, h_step_16957, h_step_23533, h_step_31128, hz, hρ, hnx, hγ, aux_sym_7333, hMk, hp⟩ :=
    aux_lem_8791 a N d J₀ Q F hd G α β lam hD s t hst hc h_step_35628
  obtain ⟨p, hpp, σ, h_step_41104, hkp, -, aux_sym_6589⟩ := hO F hd J z (AuxNs6255.mvpolyDef_220 aux_sym_5294 m0) (fun _ => 0)
      (fun _ => AuxNs6255.auxDef_9966 a N + 1)
    (fun l => h_step_44867 * AuxNs6255.auxDef_4596 a l) (fun _ => d * AuxNs6255.auxDef_9966 a N * h_step_44867) M h_step_16957
        h_step_23533 hz hρ
    (fun j _ => ⟨le_trans (aux_le_lem_7265 a N) (aux_le_lem_1202 a N d), hnx,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_step_31128, hγ⟩)
    aux_sym_7333 hMk
  have hk : AuxNs6255.auxDef_6314 a N < p := lt_of_le_of_lt (aux_le_lem_1202 a N d) hkp
  obtain ⟨AuxStruct77, h_step_43943, aux_sym_8036⟩ := AuxNs6255.aux_lem_29345 a N d
      (AuxNs6255.auxDef_3609 a N d) p σ aux_sym_5294 m0 z h_step_44867 h_step_31128 (aux_le_lem_725 a N d) fun i => by
    obtain ⟨α', β', h_step_53604, h_step_41516, h_step_41128, aux_sym_3145, hxz, hx, hm, aux_sym_398⟩ := hp p (σ i) h_step_41104 hkp
    exact AuxNs6255.aux_lem_1169 a N p hk (aux_sym_5294.map (MvPolynomial.map (σ i))) (σ i m0)
        (fun l => σ i (z l)) α' β' h_step_53604 h_step_41516 h_step_41128 aux_sym_3145 hxz
      hx hm aux_sym_398
  exact aux_sym_8036 (aux_sym_6589 AuxStruct77 h_step_43943)

theorem aux_lem_5083 {X d k : ℕ} (hd : 1 ≤ d) (hX : 30 * d ≤ X) (hk : AuxNs1162 X 288 (2 * k + 2)) :
    AuxNs1162 X (3100000000000000 * d) (AuxNs6095.auxDef_3990 2 (auxDef_5895 (10 * d) 1 2 k)) ∧
      AuxNs1162 X (154000000 * d) (auxDef_5098 (10 * d) 1 2 k) := by
  have h_step_38790 : 30 ≤ X := by omega
  have h2 : 2 ≤ X := by omega
  have hR : AuxNs1162 X (527040 * d) (aux_sym_6479.auxDef_11267
      (10 * d) 1 2 k) :=
      (hk.pow _).mono h2 (by omega)
  have hE : AuxNs1162 X 4608 (AuxNs6095.auxDef_9770 1 k) := (hk.pow _).mono h2 (by omega)
  have hD := aux_lem_23200 hd hX hE
  have ho : E.AuxNs6720.auxDef_154 2 * 530 = 1198860 := by
    unfold E.AuxNs6720.auxDef_154 auxDef_12177
    norm_num
  unfold auxDef_5098 auxDef_5895 auxDef_7099 auxDef_5953 AuxNs6095.auxDef_3990
  rw [show (2 * 1 + 3) * (10 * d) = 50 * d by omega, ho]
  generalize aux_sym_6479.auxDef_11267 (10 * d) 1 2 k = R at hR ⊢
  generalize AuxNs6095.logDef_136 (50 * d) 2 (AuxNs6095.auxDef_9770 1 k) = D at hD ⊢
  have hm := (AuxNs1162.const (a := 100) h_step_38790 2 (by norm_num)).mul (((hR.aux_decl_289 h2).mul (hD.pow 2)).pow 3)
  exact ⟨(((hm.pow 200).mul ((AuxNs1162.const (a := 3) h_step_38790 1 (by norm_num)).pow _)).pow _).mono h2
      (by omega),
    (((hm.pow 12).aux_decl_289 h2).mul hR).mono h2 (by omega)⟩

theorem aux_decl_587 : AuxNs166 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  obtain ⟨hK, -, hk⟩ := aux_decl_644 a N d ha hN aux_sym_1538
  have hc := aux_lem_10612 a N d ha hN aux_sym_1538
  have hX : 30 * d ≤ 15 * a * N * d := Nat.mul_le_mul_right d (by nlinarith)
  have cast : (15 * a * N * d : ℝ) = ((15 * a * N * d : ℕ) : ℝ) := by push_cast; ring
  obtain ⟨aux_sym_5952, hQ⟩ : AuxNs1162 _ _ (auxDef_14148 a N d) ∧ AuxNs1162 _ _ (auxDef_8181 a N d) :=
      aux_lem_5083 aux_sym_1538 hX ⟨hk⟩
  have h := aux_lem_22260 (aux_sym_2185 a N d aux_sym_1538) F hd G α β lam hD s t hst
  rw [cast, ← Nat.cast_pow, ← Nat.cast_pow]
  generalize 15 * a * N * d = X at hK hc hX aux_sym_5952 hQ ⊢
  generalize auxDef_14148 a N d = J at aux_sym_5952 h
  generalize auxDef_8181 a N d = Q at hQ h
  generalize auxDef_3316 a N d = K at hK h
  have h2 : 2 ≤ X := by omega
  have hK' : AuxNs1162 X 36 K := ⟨hK⟩
  have hS := (((AuxNs1162.const (a := 10 ^ 4) (by omega : 30 ≤ X) 3 (by norm_num)).mul (hK'.pow 8)).mul
      (hQ.aux_decl_289 h2)).pow 2
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
    (zero_le_one.trans (aux_le_lem_8438 G α β lam))) (Nat.cast_le.2 ?_))
  · exact (((AuxNs1162.mk hc).mul ((((hQ.aux_decl_289 h2).aux_decl_289 h2).mul hK').aux_decl_289 h2)).mono h2 (by omega)).le
  · exact max_le (max_le (aux_sym_5952.mono h2 (by omega)).le (hQ.mono h2 (by omega)).le)
        (hS.mono h2 (by omega)).le

theorem transfer {X Y B H L S T h : ℝ} {e e' f f' k : ℕ} (hX : 2 ≤ X) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (h_step_50514 : 0 ≤ Y)
    (hY : Y ≤ X ^ e) (hB : B ≤ X ^ f) (he : e + 2 * k + 2 ≤ e') (hf : f + k ≤ f')
    (hS : S ≤ X ^ k * (1 + H))
    (hT : T ≤ Y * (1 + S + L) + B) (hh : h ≤ X ^ k * (1 + H + T)) : h ≤
        X ^ e' * (1 + H + L) + X ^ f' := by
  have h₁ := aux_le_lem_2467 (T := T - B) (h := h - X ^ k * B) hX hH hL h_step_50514 hY he hS (by linarith)
      (by linarith)
  have h₂ : X ^ k * B ≤ X ^ f' :=
    calc X ^ k * B ≤ X ^ k * X ^ f := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = X ^ (f + k) := by ring
      _ ≤ X ^ f' := pow_le_pow_right₀ (by linarith) hf
  linarith

theorem aux_lem_20620 : AuxNs3378 := by
  rintro N m d ⟨hN, a, ha, hm⟩ F _ _ hd f hf aux_sym_8921 s t hst
  obtain ⟨G, α, β, lam, hD, hS, aux_sym_2202⟩ := aux_lem_6240 N m a F hN ha hm f hf aux_sym_8921
  have hT := aux_decl_587 a N d F hd G α β lam hD s t (aux_sym_2202 s t hst)
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have haN : a * N ≤ m + 1 := by rcases hm with h | h <;> omega
  have hbase : (15 * a * N * d : ℝ) ≤ 15 * (m + 1) * d := by
    have : 15 * a * N * d ≤ 15 * (m + 1) * d := Nat.mul_le_mul_right d (by rw [mul_assoc]; omega)
    exact_mod_cast this
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_53201 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : 0 ≤ auxDef_24 f := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have hc : ((m + 2 : ℕ) : ℝ) ≤ (15 * (m + 1) * d : ℝ) ^ 1 := by push_cast; nlinarith
  have hX : (2 : ℝ) ≤ 15 * (m + 1) * d := by nlinarith
  have he : 16 * 10 ^ 7 * d + 2 * 1 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 1 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  refine transfer hX hH (log_le_lem_509 F) (by positivity)
      (pow_le_pow_left₀ (by positivity) hbase e)
    (pow_le_pow_left₀ (by positivity) hbase g) he hf'
    (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith))) (hT.trans_eq (by ring)) ?_
  exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith [aux_sym_6339 t])
      (one_le_pow₀ (by linarith)))

theorem aux_lem_7320 : numberFieldMvpolyFinrankDef_114 := by
  intro N d hN F _ _ hd G hG P hP0 i j hi
  obtain ⟨G', α, β, lam, hD, hS, aux_sym_2202⟩ := aux_lem_28138 N F hN G hG
  have hT := aux_decl_587 1 N d F hd G' α β lam hD
  simp only [Nat.cast_one, mul_one] at hT
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hH : 0 ≤ mvpolyCoeffSumDef G := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
  have hL := log_le_lem_509 F
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_54204 : (15 : ℝ) * N ≤ 15 * N * d := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast aux_sym_1538)
  have he : 16 * 10 ^ 7 * d + 2 * 6 + 2 ≤ 2 * 10 ^ 8 * d := by omega
  have hf' : 31 * 10 ^ 14 * d + 6 ≤ 4 * 10 ^ 15 * d := by omega
  generalize 16 * 10 ^ 7 * d = e at hT he
  generalize 2 * 10 ^ 8 * d = e' at he ⊢
  generalize 31 * 10 ^ 14 * d = g at hT hf'
  generalize 4 * 10 ^ 15 * d = g' at hf' ⊢
  generalize (15 : ℝ) * N * d = X at hT h_step_54204 ⊢
  have hX : (2 : ℝ) ≤ X := by linarith
  have hc : ((100 * (N + 1) ^ 6 : ℕ) : ℝ) ≤ X ^ 6 := by
    have h2 : ((N : ℝ) + 1) ^ 6 ≤ (X / 10) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    have h_step_40211 : 0 ≤ X ^ 6 := by positivity
    rw [div_pow] at h2
    push_cast
    linarith
  rcases aux_sym_2202 P (fun h => hi (by simp [h])) hP0 i j hi with h | ⟨s, t, hst, h⟩
  · exact (h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith)
        (by linarith)
      (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  · exact transfer hX hH hL (by positivity) le_rfl le_rfl he hf'
      (hS.trans (mul_le_mul_of_nonneg_right hc (by linarith)))
      ((hT s t hst).trans_eq (by ring)) (h.trans
          (mul_le_mul_of_nonneg_right hc (by linarith [aux_sym_6339 t])))

end aux_sym_4781.AuxNs1710
