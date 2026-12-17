module
public import Proofs.MvPolynomial.MvpolyPrimeLog5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev auxDef_9200 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittAlgHomPrimeDef_5 (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) :=
  WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) α * aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 0 +
    WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) β * aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1

def wittMvpolyPrimeDef_30 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) :=
  aeval (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) F

def wittIdealPrimeDef {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (AuxStruct4 K dep)) (t : ℝ) : Ideal (AuxStruct4 K dep) :=
  Ideal.span ((submoduleDef_52 p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (AuxStruct4 K dep))

def algHomPrimeDef_2 (p : ℕ) [Fact p.Prime] (n : ℕ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : aux_sym_384 (fun _ : Fin 3 => n))

def mvpolyPrimeAevalDef_10 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    aux_sym_3628 p Unit (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n) :=
  fun j => aeval (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_72 F j)

def mvpolyPrimeLogDef_10 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ aux_sym_17 D ≤ (2 * d) ^ 3 * (1 + Real.log (aux_sym_9593 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ aux_sym_2598 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F)

def wittMvpolyPrimeDef_43 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ aux_sym_2598 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F) →
    ∃ α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p), (∀ j < n, (wittMvpolyPrimeDef_30 p n F).coeff j = (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

def wittPrimeCoeffDef_17 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n), Q ≠ 0 ∧ Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e ∧
      ∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) ν

def auxDef_1440 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 → wittPrimeCoeffDef_17 n d e ν

def auxDef_12411 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) → wittPrimeCoeffDef_17 n d e ν

def wittPrimeCoeffDef_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E →
    (∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) t) →
    aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)) t

def wittPrimeDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (aux_sym_1256.aux_sym_7932 p)) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
    (ν c : ℝ) (I : aux_sym_87 (auxDef_9200 n)), Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν → aux_sym_377 p 1 I ≤ c →
    D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) (ν - c)

def mvpolyPrimeSumDef : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], aux_decl_936 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ aux_decl_936 S N₁ ∧
        aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

def mvpolyDef_325 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def mvpolyPrimeDef_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E →
    E ≤ k → A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
        submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      algHomPrimeDef_2 p n A - P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyPrimeAevalDef_10 p n F) * submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 E

def mvpolyPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_833 F x y))
      (aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def auxDef_9477 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → finsetSumDef_6 n (c * s) ≤ c * finsetSumDef_6 n s

def auxDef_13968 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ aux_decl_936 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def auxDef_6914 : Prop :=
  auxDef_9477 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6605 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, auxDef_1075 n d (auxDef_8466 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧ auxDef_13968 n d (auxDef_8466 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def auxDef_5350 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6390 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), auxDef_1075 n d (auxDef_8466 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      auxDef_13968 n d (auxDef_8466 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def auxDef_2538 : Prop :=
  mvpolyPrimeLogDef_10 → wittMvpolyPrimeDef_43 → wittPrimeCoeffDef_28 → wittPrimeDef_8 → mvpolyPrimeSumDef → mvpolyDef_325 → mvpolyPrimeDef_23 → mvpolyPrimeDef_6 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → auxDef_13968 n d k K h e t₀ ν → wittPrimeCoeffDef_17 n d e ν →
      mvpolyPrimeLogDef_9 n d k K h e t₀ κ

theorem aux_lem_30432 (hC : auxDef_9477) (hP : auxDef_6914) (h5 : auxDef_1440) (hA : auxDef_2538) (h1 : mvpolyPrimeLogDef_10)
    (h2 : wittMvpolyPrimeDef_43) (h4 : wittPrimeCoeffDef_28) (aux_sym_10106 : wittPrimeDef_8) (h7 : mvpolyPrimeSumDef) (h_step_21241 : mvpolyDef_325) (h_step_256 : mvpolyPrimeDef_23)
    (h_step_42554 : mvpolyPrimeDef_6) : auxDef_8395 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem aux_lem_8973 (hP : auxDef_5350) (h5 : auxDef_12411) (hA : auxDef_2538) (h1 : mvpolyPrimeLogDef_10) (h2 : wittMvpolyPrimeDef_43)
    (h4 : wittPrimeCoeffDef_28) (aux_sym_10106 : wittPrimeDef_8) (h7 : mvpolyPrimeSumDef) (h_step_21241 : mvpolyDef_325) (h_step_256 : mvpolyPrimeDef_23) (h_step_42554 : mvpolyPrimeDef_6) :
    auxDef_9995 auxDef_6390 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end aux_sym_5167.AuxNs191
