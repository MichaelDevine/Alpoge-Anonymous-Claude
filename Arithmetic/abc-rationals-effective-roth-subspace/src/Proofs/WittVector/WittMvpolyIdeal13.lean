import Proofs.MvPolynomial.MvpolyPrimeLog8
import Proofs.General.AuxLemmas1332

section

noncomputable section
namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

abbrev auxDef_9200 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittAlgHomPrimeDef_5 (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) :=
  WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) α * aux_sym_3790 p (auxDef_9200 n)
      (aux_sym_1256.aux_sym_7932 p) 0 +
    WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))) β * aux_sym_3790 p (auxDef_9200 n)
        (aux_sym_1256.aux_sym_7932 p) 1

def wittMvpolyPrimeDef_30 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) :=
  aeval (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p)) F

def wittIdealPrimeDef {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (AuxStruct4 K dep)) (t : ℝ) : Ideal (AuxStruct4 K dep) :=
  Ideal.span
      ((submoduleDef_52 p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (AuxStruct4 K dep))

def algHomPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
    (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : aux_sym_384 (fun _ : Fin 3 => n))

def mvpolyDef_215 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    aux_sym_3628 p Unit (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin 3 => n) :=
  fun j => aeval (aux_sym_3790 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p)) (mvpolyDef_72 F j)

def mvpolyPrimeLogDef_6 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → AuxNs477 d F → aux_sym_2598 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ aux_sym_5167.aux_sym_17 D ≤ (2 * d) ^ 3 * (1 + Real.log (aux_sym_9593 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ aux_sym_2598 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F)

def wittMvpolyPrimeDef_27 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ aux_sym_2598 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) F) →
    ∃ α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p),
        (∀ j < n, (wittMvpolyPrimeDef_30 p n F).coeff j = (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def wittPrimeCoeffDef_2 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n), Q ≠ 0 ∧ Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 e ∧
      ∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) ν

def auxDef_11492 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        wittPrimeCoeffDef_2 n d e ν

def auxDef_13786 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        wittPrimeCoeffDef_2 n d e ν

def wittPrimeCoeffDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ submoduleDef_85 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) 1 E →
    (∀ i, Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n (α i) (β i)) t) →
    aux_sym_2528 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (∏ i, wittAlgHomPrimeDef_5 p n (α i) (β i)) t

def wittPrimeDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (aux_sym_1256.aux_sym_7932 p))
      (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
    (ν c : ℝ) (I : aux_sym_87 (auxDef_9200 n)), Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) ν →
        aux_sym_377 p 1 I ≤ c →
    D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittAlgHomPrimeDef_5 p n α β) (ν - c)

def mvpolyPrimeDef : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → auxDef_13050 (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : AuxStruct4 K (auxDef_9200 n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ submoduleDef_85 p (auxDef_9200 n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ auxDef_13050 (2 * (n - 1)) N₁ ∧ aux_sym_2528 p (auxDef_9200 n) K h ∈ aux_sym_7393 p (4 * n - 1) Q

def mvpolyDef_229 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def mvpolyPrimeDef_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ submoduleDef_85 p (auxDef_9200 n)
        (aux_sym_1256.aux_sym_7932 p) 1 E →
    E ≤ k → A ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
        submoduleDef_45 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      algHomPrimeDef p n A - P ∈ aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n k (mvpolyDef_215 p n F) * submoduleDef_45 p
          (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) 1 E

def mvpolyPrimeDef_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin 3 => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_833 F x y))
      (aux_sym_2528 p (fun _ : Fin 3 => n) (aux_sym_1256.aux_sym_7932 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def auxDef_3493 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → finsetSumDef_6 n (c * s) ≤ c
      * finsetSumDef_6 n s

def auxDef_1117 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    auxDef_13050 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def auxDef_4324 : Prop :=
  auxDef_3493 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6605 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, auxDef_1075 n d (auxDef_325 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        auxDef_1117 n d (auxDef_325 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * finsetSumDef_6 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def auxDef_13683 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, auxDef_6390 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), auxDef_1075 n d (auxDef_325 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      auxDef_1117 n d (auxDef_325 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def auxDef_3077 : Prop :=
  mvpolyPrimeLogDef_6 → wittMvpolyPrimeDef_27 → wittPrimeCoeffDef_11 → wittPrimeDef_2 →
      mvpolyPrimeDef → mvpolyDef_229 → mvpolyPrimeDef_25 → mvpolyPrimeDef_16 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → auxDef_1117 n d k K h e t₀ ν →
        wittPrimeCoeffDef_2 n d e ν →
      mvpolyPrimeLogDef_9 n d k K h e t₀ κ

theorem aux_lem_13461 (hC : auxDef_3493) (hP : auxDef_4324) (h5 :
    auxDef_11492)
    (hA : auxDef_3077) (h1 : mvpolyPrimeLogDef_6)
    (h2 : wittMvpolyPrimeDef_27) (h4 : wittPrimeCoeffDef_11) (aux_sym_10106 : wittPrimeDef_2)
        (h7 : mvpolyPrimeDef) (h_step_21241 : mvpolyDef_229) (h_step_256 : mvpolyPrimeDef_25)
    (h_step_42554 : mvpolyPrimeDef_16) : auxDef_11508 auxDef_325 auxDef_6605 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem aux_lem_24745 (hP : auxDef_13683) (h5 :
    auxDef_13786)
    (hA : auxDef_3077) (h1 : mvpolyPrimeLogDef_6) (h2 : wittMvpolyPrimeDef_27)
    (h4 : wittPrimeCoeffDef_11) (aux_sym_10106 : wittPrimeDef_2) (h7 : mvpolyPrimeDef)
        (h_step_21241 : mvpolyDef_229) (h_step_256 : mvpolyPrimeDef_25) (h_step_42554 : mvpolyPrimeDef_16) :
    auxDef_11508 auxDef_325 auxDef_6390 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end aux_sym_4781.AuxNs6450
