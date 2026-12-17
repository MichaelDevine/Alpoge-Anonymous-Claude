module
public import Proofs.MvPolynomial.MvpolyPrimeLog6
public import Proofs.WittVector.WittMvpolyIdeal9

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def mvpolyPrimeAevalDef_18 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    aux_sym_3628 p (auxDef_9981 R) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n) :=
  fun j => aeval (aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_196 F R j)

def algHomPrimeDef_12 (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 R => n) :=
  rename fun v => (⟨(auxDef_2752 R v.1.1, v.1.2), v.2⟩ : aux_sym_384 (fun _ : auxDef_7383 R => n))

def auxDef_5544 (R : ℕ) : auxDef_7383 R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def mvpolyPrimeDef_30 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ aux_sym_2598 F x y → (l : ℤ) ^ k ∣ aux_sym_2598 F 1 0

def primeCoprimeDef : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    aux_sym_4107 a₀ y m * aux_sym_3369 a₀ y m = y.natAbs ∧ aux_sym_3369 a₀ y m ∣ a₀.natAbs ∧ prodDef_27 a₀ y m ∣ m.natAbs ∧
      m.natAbs / prodDef_27 a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (prodDef_27 a₀ y m) (aux_sym_4107 a₀ y m)

def auxDef_1131 : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    aux_decl_552 r v ≤ r ^ 2 ∧ aux_decl_945 r v * aux_decl_552 r v ≤ v ∧
      (v : ℝ) - ((aux_decl_945 r v * (aux_decl_552 r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def coprimeDef_3 : Prop :=
  auxDef_1131 → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, prodDef_25 r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (prodDef_25 r e a₀ y m) (prodDef_25 r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (prodDef_25 r e a₀ y m) (aux_sym_4107 a₀ y m)

def logFinsetSumDef : Prop :=
  auxDef_1131 → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (prodDef_27 a₀ y m) - logSumDef_13 (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (prodDef_25 r e a₀ y m)

def auxDef_14188 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M aux_sym_6587 G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ aux_sym_6587 →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * aux_sym_6587 + ((t₀ : ℝ) - 2) * G

def idealPrimeCoeffDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) i) ^ e * aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : aux_sym_384 dep) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) ^
        ((e - j) * p ^ j)}

def mvpolyPrimeDef_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
    (E lam s M : ℝ) (τ : auxDef_7383 R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E →
    E ≤ k → A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
        submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        submoduleDef_52 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_5544 R) ((t : ℝ) - 1),
      algHomPrimeDef_12 p n R A - P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F) *
        submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k

def mvpolySubmodulePrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n), 1 ≤ n → K ≤ k →
    B ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 ((k - K : ℕ) : ℝ) →
    aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (auxDef_7383 R) ℤ)) ^ K * B ∈
      (Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (auxDef_7383 R) ℤ)) ^ K} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F)) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k

def mvpolySubmodulePrimeDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 E ⊓
      submoduleDef_52 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_5544 R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p)
          {aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (auxDef_7383 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_18 p n R F)) * submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k

def mvpolyPrimeDef_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_7383 (r ^ 2 + 1) => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (mvpolyDef_198 r F x y))
      (aux_sym_2528 p (fun _ : auxDef_7383 (r ^ 2 + 1) => n) (aux_sym_1256.aux_sym_7932 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def auxDef_10281 : Prop :=
  mvpolyPrimeLogDef_10 → wittMvpolyPrimeDef_43 → wittPrimeCoeffDef_28 → wittPrimeDef_8 → mvpolyPrimeSumDef → mvpolyDef_325 → idealPrimeCoeffDef → mvpolyPrimeDef_22 → mvpolySubmodulePrimeDef_3 →
    mvpolySubmodulePrimeDef_2 → mvpolyPrimeDef_18 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → auxDef_13968 n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → wittPrimeCoeffDef_17 n d e ν → mvpolyPrimeLogDef_2 n d k r K h e t₀

def sqrtDef_26 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → auxDef_6605 2 d κ → Real.sqrt (2 * d) ≤ κ

def auxDef_3605 : Prop :=
  auxDef_9477 → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6605 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      auxDef_7718 n d (auxDef_1964 n d t) (auxDef_4531 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      auxDef_13968 n d (auxDef_1964 n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def sqrtDef_13 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      auxDef_7718 2 d (auxDef_1964 2 d t) (auxDef_4531 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      mvpolyPrimeLogDef_2 2 d (auxDef_1964 2 d t) (auxDef_4531 2 d t) K h e t₀

def sqrtDef_12 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → auxDef_6390 2 d κ → Real.sqrt (2 * d) ≤ κ

def auxDef_4452 : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6390 n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      auxDef_7718 n d (auxDef_1964 n d t) (auxDef_4531 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      auxDef_13968 n d (auxDef_1964 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def auxDef_6262 : Prop := mvpolyPrimeDef_30 → primeCoprimeDef → auxDef_1131 → coprimeDef_3 → logFinsetSumDef → auxDef_14188 → mvpolyDef_110

theorem aux_lem_26171 (hC : auxDef_9477) (hP : auxDef_3605) (hP2 : sqrtDef_13) (hK : sqrtDef_26)
    (h5 : auxDef_1440) (hA : auxDef_10281) (h1 : mvpolyPrimeLogDef_10) (h2 : wittMvpolyPrimeDef_43) (h4 : wittPrimeCoeffDef_28) (aux_sym_10106 : wittPrimeDef_8)
    (h7 : mvpolyPrimeSumDef) (h_step_21241 : mvpolyDef_325) (hW : idealPrimeCoeffDef) (h_step_256 : mvpolyPrimeDef_22) (hY : mvpolySubmodulePrimeDef_3) (hE : mvpolySubmodulePrimeDef_2)
    (h_step_42554 : mvpolyPrimeDef_18) : auxDef_5291 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_step_52766 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ auxDef_4531 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 hW h_step_256 hY hE h_step_42554 n d _ _ K h e t₀ ν hd ht hr hA' h_step_52766
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem aux_lem_5749 (hP : auxDef_4452) (hP2 : sqrtDef_13) (hK : sqrtDef_12) (h5 : auxDef_12411)
    (hA : auxDef_10281) (h1 : mvpolyPrimeLogDef_10) (h2 : wittMvpolyPrimeDef_43) (h4 : wittPrimeCoeffDef_28) (aux_sym_10106 : wittPrimeDef_8) (h7 : mvpolyPrimeSumDef)
    (h_step_21241 : mvpolyDef_325) (hW : idealPrimeCoeffDef) (h_step_256 : mvpolyPrimeDef_22) (hY : mvpolySubmodulePrimeDef_3) (hE : mvpolySubmodulePrimeDef_2) (h_step_42554 : mvpolyPrimeDef_18) :
    auxDef_11936 sqrtDef_29 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_step_52766 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ auxDef_4531 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 hW h_step_256 hY hE h_step_42554 n d _ _ K h e t₀ ν hd ht hr hA' h_step_52766
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem aux_lem_30922 (hL : auxDef_6262) (h1 : mvpolyPrimeDef_30) (h2 : primeCoprimeDef) (h3 : auxDef_1131) (h4 : coprimeDef_3) (h5 : logFinsetSumDef)
    (aux_sym_10106 : auxDef_14188) : mvpolyDef_110 := hL h1 h2 h3 h4 h5 aux_sym_10106

end aux_sym_5167.AuxNs191
