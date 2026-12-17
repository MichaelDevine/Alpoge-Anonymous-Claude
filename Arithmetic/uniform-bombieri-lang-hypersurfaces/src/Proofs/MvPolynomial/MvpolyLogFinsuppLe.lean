import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.AuxNs5647

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

lemma aux_le_lem_2049 (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 77 ≤ 2 ^ δ := by
  have hL : 10 ≤ Nat.log 2 δ := Nat.le_log_of_pow_le (by norm_num) (by simpa using hδ)
  have hlt : δ < 2 ^ (Nat.log 2 δ).succ := Nat.lt_pow_succ_log_self (by norm_num) δ
  have hle : 2 ^ Nat.log 2 δ ≤ δ := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, 10 ≤ L → 77 * (L + 1) ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  calc δ ^ 77 ≤ (2 ^ (Nat.log 2 δ).succ) ^ 77 := Nat.pow_le_pow_left hlt.le 77
    _ = 2 ^ (77 * (Nat.log 2 δ + 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (2 ^ Nat.log 2 δ) := Nat.pow_le_pow_right (by norm_num) (key _ hL)
    _ ≤ 2 ^ δ := Nat.pow_le_pow_right (by norm_num) hle

lemma aux_le_lem_5321 (δ : ℕ) (hδ : 1024 ≤ δ) : 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 ^ δ := by
  have h1 : δ ^ 14 + 2 ≤ 2 * δ ^ 14 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  have h2 : δ ^ 62 + 2 ≤ 2 * δ ^ 62 := by
    have : 2 ≤ δ ^ 62 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ); omega
  calc 2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2)) ≤ 2 * ((2 * δ ^ 14) * (2 * δ ^ 62)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = 8 * δ ^ 76 := by ring
    _ ≤ δ * δ ^ 76 := Nat.mul_le_mul_right _ (by omega)
    _ = δ ^ 77 := by ring
    _ ≤ 2 ^ δ := aux_le_lem_2049 δ hδ

lemma aux_le_lem_2914 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ ≤ 2 ^ (δ ^ 2) := by
  calc 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ = (2 * ((δ ^ 14 + 2) * (δ ^ 62 + 2))) ^ δ := by
        rw [mul_pow, mul_pow, mul_assoc]
    _ ≤ (2 ^ δ) ^ δ := Nat.pow_le_pow_left (aux_le_lem_5321 δ hδ) δ
    _ = 2 ^ (δ ^ 2) := by rw [← pow_mul, sq]

lemma aux_le_lem_6243 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) ≤ 2 ^ (δ ^ 2) := by
  refine le_trans ?_ (aux_le_lem_2914 δ hδ)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← mul_pow]
  exact Nat.le_self_pow (by omega) _

def AuxStruct28 {F : Type} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → aux_sym_703) : Prop :=
  z ≤ 10 ∧ (∀ i, (lam i).IsHomogeneous 1 ∧ (mu i).IsHomogeneous 1) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i) ∧
    (∀ i, aeval ξ (lam i) = x i) ∧
    ∀ j : Fin 10, z ≤ j.val → AuxNs5705 j (m j) ∧ (m j).totalDegree ≤ δ ∧ aeval ξ (m j) = 0 ∧
      aeval ξ (pderiv j (m j)) ≠ 0

def AuxNs5404 (z A aux_sym_1872 : ℕ) (lam mu m : Fin 10 → aux_sym_703) : Prop :=
  (∀ i, aux_sym_1060 (lam i) ≤ A ∧ aux_sym_1060 (mu i) ≤ A) ∧ ∀ j : Fin 10, z ≤ j.val → aux_sym_1060 (m j) ≤ aux_sym_1872

lemma aux_lem_25847 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → aux_sym_703} (h : auxDef_13735 x z δ ξ lam mu m) : AuxStruct28 x z δ ξ lam mu m := by
  obtain ⟨hz, ⟨hl, hm, hi1, aux_sym_3241⟩, hx, hT, aux_sym_6589⟩ := h
  exact ⟨hz, fun i => ⟨(hl i).1, (hm i).1⟩, hi1, aux_sym_3241, hx, fun j hj =>
    ⟨(hT j hj).1, (hT j hj).2.1, (aux_sym_6589 j hj).1, (aux_sym_6589 j hj).2⟩⟩

lemma aux_lem_26897 {F : Type} [Field F] {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → aux_sym_703} (h : AuxStruct28 x z δ ξ lam mu m) (hn : AuxNs5404 z (2 ^ (δ ^ 2)) (2 ^ (δ ^ 2)) lam mu m) :
    auxDef_13735 x z δ ξ lam mu m := by
  obtain ⟨hz, hh, hi1, aux_sym_3241, hx, hj⟩ := h
  exact ⟨hz, ⟨fun i => ⟨(hh i).1, (hn.1 i).1⟩, fun i => ⟨(hh i).2, (hn.1 i).2⟩, hi1, aux_sym_3241⟩, hx,
    fun j h_step_14654 => ⟨(hj j h_step_14654).1, (hj j h_step_14654).2.1, hn.2 j h_step_14654⟩,
    fun j h_step_14654 => ⟨(hj j h_step_14654).2.2.1, (hj j h_step_14654).2.2.2⟩⟩

lemma aux_eq_lem_10871 (h1b : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (auxDef_696 j c) (aux_sym_4519 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aux_eq_lem_16180 (h1b : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b)
    (i : Fin 10) : bind₁ (aux_sym_4519 j c) (auxDef_696 j c i) = X i := by
  have := (h1b 10 j c b hb (X i)).2.2.2.2.1
  rwa [bind₁_X_right] at this

lemma aeval_eq_lem_57 {F : Type} [Field F] (h1b : mvpolyDef_115) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : aux_sym_703) :
    aeval (aevalDef_35 j c ξ) (bind₁ (aux_sym_4519 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have e : (fun i => aeval (aevalDef_35 j c ξ) (aux_sym_4519 j c i)) = ξ := by
    funext i
    have e1 : aeval (aevalDef_35 j c ξ) (aux_sym_4519 j c i) = aeval ξ (bind₁ (auxDef_696 j c) (aux_sym_4519 j c i)) := by
      rw [aeval_bind₁]; rfl
    rw [e1, aux_eq_lem_10871 h1b j c b hb i, aeval_X]
  rw [e]

lemma aux_lem_18632 (f : Fin 10 → aux_sym_703) (hf : ∀ i, (f i).IsHomogeneous 1) (P : aux_sym_703) (hP : P.IsHomogeneous 1) :
    (bind₁ f P).IsHomogeneous 1 := by
  have := hP.aeval (g := f) hf
  simpa using this

lemma aux_lem_25483 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (aux_sym_4519 j c i).IsHomogeneous 1 := by
  unfold aux_sym_4519
  split_ifs
  · exact (isHomogeneous_X ℤ i).add (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma aux_lem_30730 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (auxDef_696 j c i).IsHomogeneous 1 := by
  unfold auxDef_696
  split_ifs
  · exact (isHomogeneous_X ℤ i).sub (by
      simpa using (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j))
  · exact isHomogeneous_X ℤ i

lemma aux_lem_8364 {F : Type} [Field F] (h1b : mvpolyDef_115) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → aux_sym_703} (h : AuxStruct28 x z δ ξ lam mu m) (aux_sym_3336 : Fin 10) (hj0 : aux_sym_3336.val < z)
    (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    AuxStruct28 x z δ (aevalDef_35 aux_sym_3336 c ξ) (auxDef_9619 aux_sym_3336 c lam) (auxDef_7708 aux_sym_3336 c mu) (auxDef_9619 aux_sym_3336 c m) := by
  obtain ⟨hz, hh, hi1, aux_sym_3241, hx, hj⟩ := h
  refine ⟨hz, fun i => ⟨aux_lem_18632 _ (aux_lem_25483 aux_sym_3336 c) _ (hh i).1,
    aux_lem_18632 _ (fun k => (hh k).2) _ (aux_lem_30730 aux_sym_3336 c i)⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [auxDef_7708]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (auxDef_9619 aux_sym_3336 c lam) (mu k)) = aux_sym_4519 aux_sym_3336 c := by
      funext k
      show bind₁ (fun i' => bind₁ (aux_sym_4519 aux_sym_3336 c) (lam i')) (mu k) = _
      rw [← bind₁_bind₁, hi1 k, bind₁_X_right]
    rw [e, aux_eq_lem_16180 h1b aux_sym_3336 c b hb i]
  · intro i
    simp only [auxDef_9619]
    rw [bind₁_bind₁]
    have e : (fun k => bind₁ (auxDef_7708 aux_sym_3336 c mu) (aux_sym_4519 aux_sym_3336 c k)) = mu := by
      funext k
      show bind₁ (fun i' => bind₁ mu (auxDef_696 aux_sym_3336 c i')) (aux_sym_4519 aux_sym_3336 c k) = mu k
      rw [← bind₁_bind₁, aux_eq_lem_10871 h1b aux_sym_3336 c b hb k, bind₁_X_right]
    rw [e, aux_sym_3241 i]
  · intro i
    simp only [auxDef_9619]
    rw [aeval_eq_lem_57 h1b aux_sym_3336 c b hb, hx i]
  · intro j h_step_14654
    obtain ⟨hL, hd, h0, hp⟩ := hj j h_step_14654
    have hlt : aux_sym_3336 < j := by rw [Fin.lt_def]; omega
    have E := h1b 10 aux_sym_3336 c b hb (m j)
    refine ⟨⟨(E.2.2.2.2.2.2 j hlt).1 hL.1, ?_⟩, ?_, ?_, ?_⟩
    · simp only [auxDef_9619]; rw [E.1]; exact hL.2
    · simp only [auxDef_9619]; rw [E.1]; exact hd
    · simp only [auxDef_9619]; rw [aeval_eq_lem_57 h1b aux_sym_3336 c b hb, h0]
    · simp only [auxDef_9619]; rw [(E.2.2.2.2.2.2 j hlt).2, aeval_eq_lem_57 h1b aux_sym_3336 c b hb]; exact hp

lemma aux_eq_lem_8580 (i : Fin 10) : aux_sym_1060 (X i : aux_sym_703) = 1 := by
  have := aux_sym_8266.G.AuxNs4928.aux_eq_lem_10134 (σ := Fin 10) (Finsupp.single i 1) 1
  simpa [X] using this

lemma aux_lem_30324 {F : Type} [Field F] (h1b : mvpolyDef_115) {x : Fin 10 → F} {z δ : ℕ} {ξ : Fin 10 → F}
    {lam mu m : Fin 10 → aux_sym_703} (h : AuxStruct28 x z δ ξ lam mu m) (A aux_sym_1872 : ℕ) (hA : 1 ≤ A)
    (hn : AuxNs5404 z A aux_sym_1872 lam mu m) (aux_sym_3336 : Fin 10) (c : Fin 10 → ℕ) (b : ℕ) (hb : ∀ i, c i ≤ b) :
    AuxNs5404 z (A * (b + 1)) (aux_sym_1872 * (b + 1) ^ δ) (auxDef_9619 aux_sym_3336 c lam) (auxDef_7708 aux_sym_3336 c mu) (auxDef_9619 aux_sym_3336 c m) := by
  obtain ⟨hz, hh, hi1, aux_sym_3241, hx, hj⟩ := h
  refine ⟨fun i => ⟨?_, ?_⟩, fun j h_step_14654 => ?_⟩
  · simp only [auxDef_9619]
    have E := (h1b 10 aux_sym_3336 c b hb (lam i)).2.2.1
    refine E.trans ?_
    apply Nat.mul_le_mul (hn.1 i).1
    calc (b + 1) ^ (lam i).totalDegree ≤ (b + 1) ^ 1 :=
          Nat.pow_le_pow_right (by omega) (hh i).1.totalDegree_le
      _ = b + 1 := pow_one _
  · simp only [auxDef_7708]
    have E := (aux_sym_8266.G.aux_lem_28126 (Fin 10) (Fin 10) (auxDef_696 aux_sym_3336 c i) mu).1 A hA
      (fun k => (hn.1 k).2)
    refine E.trans ?_
    have hs : aux_sym_1060 (auxDef_696 aux_sym_3336 c i) ≤ b + 1 := by
      have E2 := (h1b 10 aux_sym_3336 c b hb (X i)).2.2.2.1
      rw [bind₁_X_right, aux_eq_lem_8580, totalDegree_X, one_mul, pow_one] at E2
      exact E2
    have aux_sym_8921 : A ^ (auxDef_696 aux_sym_3336 c i).totalDegree ≤ A := by
      calc A ^ (auxDef_696 aux_sym_3336 c i).totalDegree ≤ A ^ 1 :=
            Nat.pow_le_pow_right hA (aux_lem_30730 aux_sym_3336 c i).totalDegree_le
        _ = A := pow_one _
    calc aux_sym_1060 (auxDef_696 aux_sym_3336 c i) * A ^ (auxDef_696 aux_sym_3336 c i).totalDegree ≤ (b + 1) * A :=
          Nat.mul_le_mul hs aux_sym_8921
      _ = A * (b + 1) := mul_comm _ _
  · simp only [auxDef_9619]
    have E := (h1b 10 aux_sym_3336 c b hb (m j)).2.2.1
    refine E.trans ?_
    exact Nat.mul_le_mul (hn.2 j h_step_14654) (Nat.pow_le_pow_right (by omega) (hj j h_step_14654).2.1)

lemma aux_lem_17029 {z A aux_sym_1872 A' h_step_36095 : ℕ} {lam mu m : Fin 10 → aux_sym_703} (h : AuxNs5404 z A aux_sym_1872 lam mu m)
    (hA : A ≤ A') (hB : aux_sym_1872 ≤ h_step_36095) : AuxNs5404 z A' h_step_36095 lam mu m :=
  ⟨fun i => ⟨(h.1 i).1.trans hA, (h.1 i).2.trans hA⟩, fun j hj => (h.2 j hj).trans hB⟩

end aux_sym_8266.X.AuxNs5647

namespace aux_sym_8266.X

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

theorem aux_lem_17395 (h1b : mvpolyDef_115) : aux_sym_6671 := by
  intro F _ _ x z δ ξ lam mu m hδ hS hlm hm aux_sym_7167 aux_sym_4350 c1 c2 hj1 hj2 hc1 aux_sym_514
  have hpre := AuxNs5647.aux_lem_25847 hS
  have aux_sym_1930 : AuxNs5647.AuxNs5404 z (2 ^ δ) (2 ^ δ) lam mu m := ⟨hlm, hm⟩
  have hA : 1 ≤ 2 ^ δ := Nat.one_le_two_pow
  have h_step_13963 := AuxNs5647.aux_lem_8364 h1b hpre aux_sym_7167 hj1 c1 _ hc1
  have hn1 := AuxNs5647.aux_lem_30324 h1b hpre _ _ hA aux_sym_1930 aux_sym_7167 c1 _ hc1
  have hA1 : 1 ≤ 2 ^ δ * (δ ^ 14 + 1 + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_40945 := AuxNs5647.aux_lem_8364 h1b h_step_13963 aux_sym_4350 hj2 c2 _ aux_sym_514
  have hn2 := AuxNs5647.aux_lem_30324 h1b h_step_13963 _ _ hA1 hn1 aux_sym_4350 c2 _ aux_sym_514
  have aux_sym_2756 := AuxNs5647.aux_le_lem_2914 δ hδ
  have aux_sym_3452 := AuxNs5647.aux_le_lem_6243 δ hδ
  have hb1 : 1 ≤ (δ ^ 62 + 2) ^ δ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb2 : 1 ≤ δ ^ 62 + 2 := by omega
  refine ⟨AuxNs5647.aux_lem_26897 h_step_13963 (AuxNs5647.aux_lem_17029 hn1 ?_ ?_),
    AuxNs5647.aux_lem_26897 h_step_40945 (AuxNs5647.aux_lem_17029 hn2 ?_ ?_)⟩
  · refine le_trans ?_ aux_sym_3452
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) = 2 ^ δ * (δ ^ 14 + 2) * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) * (δ ^ 62 + 2) := Nat.mul_le_mul_left _ hb2
  · refine le_trans ?_ aux_sym_2756
    calc 2 ^ δ * (δ ^ 14 + 1 + 1) ^ δ = 2 ^ δ * (δ ^ 14 + 2) ^ δ * 1 := by ring
      _ ≤ 2 ^ δ * (δ ^ 14 + 2) ^ δ * (δ ^ 62 + 2) ^ δ := Nat.mul_le_mul_left _ hb1
  · refine le_trans (le_of_eq ?_) aux_sym_3452; ring
  · refine le_trans (le_of_eq ?_) aux_sym_2756; ring

end aux_sym_8266.X
