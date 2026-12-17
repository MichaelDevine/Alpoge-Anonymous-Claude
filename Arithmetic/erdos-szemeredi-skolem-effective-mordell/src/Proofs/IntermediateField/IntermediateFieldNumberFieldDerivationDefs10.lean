module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly61
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs3405
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section AuxNs4317
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure AuxNs1338 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  aux_sym_4523 : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  aux_sym_4877 : Q ≠ 0
  aux_sym_3761 : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  fld_2535 : ∀ l l' a, AuxNs3620 n (c * A) (T l l' a)
  fld_1670 : AuxNs3620 n (c * A) Q
  fld_760 : ∀ i a, AuxNs3620 n (c * A) (e i a)

def AuxNs1338.v {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def aux_sym_4046 (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem AuxNs3620.aux_decl_750 {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : AuxNs3620 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : AuxNs3620 d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem AuxNs3620.aux_sym_9826 {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : AuxNs3620 (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : AuxNs3620 (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    AuxNs3620 ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (of_poly_lem_102 hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_step_51655 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem AuxNs3620.sum_mem_of_poly_finset_lem_3 {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, AuxNs3620 d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    AuxNs3620 d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (card_sum_mem_of_poly_lem_4 s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_step_51655 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem AuxNs3620.aux_decl_1009 {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : AuxNs3620 (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    AuxNs3620 (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (of_poly_lem_277 hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_step_51655 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem AuxNs3620.of_poly_lem_213 {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : AuxNs3620 d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : AuxNs3620 d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    AuxNs3620 d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (of_poly_lem_29 hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_step_51655 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem AuxNs3620.aux_decl_531 {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : AuxNs3620 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (aux_sym_8524 : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : AuxNs3620 d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel aux_sym_8524] at h2
  exact_mod_cast h2

theorem AuxNs3620.of_poly_lem_133 {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : AuxNs3620 d h p) : AuxNs3620 d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using of_poly_lem_169 hp

theorem AuxNs6824.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : AuxNs6824 F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    AuxNs6824 F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def AuxNs1338.aux_sym_10280 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem AuxNs1338.aeval_sum_eq_of_option_lem {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.aux_sym_10280 i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.aux_sym_3761 i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.aux_sym_10280 i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [AuxNs1338.aux_sym_10280, map_sum, map_mul, Finset.sum_mul]

def AuxNs1338.aux_sym_302 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.aux_sym_10280 i a₁ a

theorem AuxNs1338.aux_lem_115 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.aux_sym_302 P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.aux_sym_10280 i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.aeval_sum_eq_of_option_lem, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [AuxNs1338.aux_sym_302, map_sum, map_mul, Finset.sum_mul]

def AuxNs1338.aux_sym_2639 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.aux_sym_302 (𝓒.aux_sym_302 (𝓒.aux_sym_10280 i.1 l) i.2.1) i.2.2

theorem AuxNs1338.aeval_sum_of_option_lem {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * auxDef_12205 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.aux_sym_2639 i l a) * 𝓒.b a := by
  rw [AuxNs1338.aux_sym_2639, ← 𝓒.aux_lem_115, ← 𝓒.aux_lem_115, ← 𝓒.aeval_sum_eq_of_option_lem]
  simp only [auxDef_12205, map_mul]; ring

def AuxNs1338.polySumDef_21 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem AuxNs1338.aeval_sum_eq_of_poly_lem {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.polySumDef_21 P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.aux_sym_4523, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.aux_sym_3761 (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.polySumDef_21 P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [AuxNs1338.polySumDef_21, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def AuxNs1338.polySumDef_19 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem AuxNs1338.aeval_sum_of_poly_lem {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.polySumDef_19 P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [AuxNs1338.polySumDef_19, map_sum, map_mul, Finset.sum_mul]

def AuxNs1338.polyDef_188 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.polySumDef_19 P (𝓒.polySumDef_21 P') a - 𝓒.polySumDef_19 P' (𝓒.polySumDef_21 P) a

theorem AuxNs1338.aeval_sum_of_poly_lem_5 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.polyDef_188 P P' a) * 𝓒.b a := by
  have e1 := 𝓒.aeval_sum_of_poly_lem P (𝓒.polySumDef_21 P')
  have e2 := 𝓒.aeval_sum_of_poly_lem P' (𝓒.polySumDef_21 P)
  rw [← hσ, ← 𝓒.aeval_sum_eq_of_poly_lem σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.aeval_sum_eq_of_poly_lem σ P hσ] at e2
  simp only [AuxNs1338.polyDef_188, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem AuxNs3620.of_poly_lem_159 {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : AuxNs3620 n (c * A) p) : AuxNs3620 (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem AuxNs1338.of_option_lem_18 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    AuxNs3620 (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.aux_sym_10280 i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := AuxNs3620.sum_mem_of_poly_finset_lem_3 (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => AuxNs3620.aux_sym_9826 hA (by omega) hβ ((𝓒.fld_760 i a').of_poly_lem_159 hA (by omega))
      ((𝓒.fld_2535 l a' a).of_poly_lem_159 hA (by omega)))
  exact h.aux_decl_750 hA (by omega) (by norm_num) (by norm_num) hβ

theorem AuxNs1338.of_poly_option_lem {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, AuxNs3620 (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    AuxNs3620 ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.aux_sym_302 P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact AuxNs3620.sum_mem_of_poly_finset_lem_3 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => AuxNs3620.aux_sym_9826 hA (by omega) hβ (hP a₁)
      ((𝓒.of_option_lem_18 hA i a₁ a).aux_decl_750 hA le_rfl le_rfl hk hβ))

theorem AuxNs1338.of_poly_lem_45 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, AuxNs3620 n (c * A) (P a)) (a : Fin M) :
    AuxNs3620 (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.polySumDef_21 P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).of_poly_lem_159 hA hc
  have aux_sym_4884 := 𝓒.fld_1670.of_poly_lem_159 hA hc
  have aux_sym_6486 := aux_sym_4884.aux_decl_750 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have aux_sym_3199 := (hP1 a).aux_decl_750 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have aux_sym_2935 := ((hP1 a).aux_decl_1009 hA hn hβ).aux_decl_750 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have aux_sym_10281 := (aux_sym_4884.aux_decl_1009 hA hn hβ).aux_decl_750 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (AuxNs3620.aux_sym_9826 hA hn hβ aux_sym_6486 aux_sym_2935).aux_decl_750 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have aux_sym_1112 := (AuxNs3620.aux_sym_9826 hA hn hβ aux_sym_10281 aux_sym_3199).aux_decl_750 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := AuxNs3620.of_poly_lem_133 𝓒.ε_eq (AuxNs3620.of_poly_lem_213 hA hβ m1 aux_sym_1112)
  have A2 := (AuxNs3620.sum_mem_of_poly_finset_lem_3 (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => AuxNs3620.aux_sym_9826 hA hn hβ (hP1 l)
      ((𝓒.fld_760 (some l) a).of_poly_lem_159 hA hc))).aux_decl_750 hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := AuxNs3620.of_poly_lem_213 hA hβ A1 (of_poly_lem_169 A2)
  simp only [AuxNs1338.polySumDef_21]
  rw [← sub_neg_eq_add]
  exact h.aux_decl_750 hA le_rfl (by norm_num) le_rfl hβ

theorem AuxNs1338.of_poly_lem_272 {M n c : ℕ} {A : ℝ} (𝓒 : AuxNs1338 F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, AuxNs3620 n (c * A) (P a))
    (hP' : ∀ a, AuxNs3620 n (c * A) (P' a)) (a : Fin M) :
    AuxNs3620 (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.polyDef_188 P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, AuxNs3620 n (c * A) (R a)) →
      (∀ a, AuxNs3620 n (c * A) (R' a)) →
      AuxNs3620 (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.polySumDef_19 R (𝓒.polySumDef_21 R') a) := by
    intro R R' hR hR'
    have h := AuxNs3620.sum_mem_of_poly_finset_lem_3 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => AuxNs3620.sum_mem_of_poly_finset_lem_3 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => AuxNs3620.aux_sym_9826 hA hn hβ
          ((AuxNs3620.aux_sym_9826 hA hn hβ
            (((hR l).of_poly_lem_159 hA hc).aux_decl_750 hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.of_poly_lem_45 hA hR' l')).aux_decl_750 hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.fld_2535 l l' a).of_poly_lem_159 hA hc).aux_decl_750 hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.aux_decl_750 hA (by omega) (by norm_num) (by norm_num) hβ
  exact (AuxNs3620.of_poly_lem_213 hA hβ (hmul hP hP') (hmul hP' hP)).aux_decl_750 hA le_rfl (by norm_num)
    le_rfl hβ

theorem aux_le_lem_3531 {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem aux_le_lem_6457 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_step_49435 : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_step_16774 : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left h_step_49435 17)
  have aux_sym_5944 : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) h_step_16774
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem aux_le_lem_4086 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_step_49435 : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_step_8262 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left h_step_49435 15)
  have aux_sym_5944 : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) h_step_8262
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem AuxNs1338.of_poly_aeval_lem_8 (hS : numberFieldMatrixDef_3) {M n c : ℕ} {A : ℝ}
    (𝓒 : AuxNs1338 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (h_step_18179 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (h_step_18179 a) * 𝓒.b a)
    (aux_sym_2965 : ∀ a, AuxNs3620 n (c * A) (h_step_18179 a)) (hex : ∃ n' h', AuxNs6824 F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    AuxNs6824 F 𝓒.x 𝓒.b (aux_sym_4046 M n c)
      ((((aux_sym_4046 M n c + 2) ^ (aux_sym_4046 M n c + 2) : ℕ) : ℝ) *
        (1 + aux_sym_4046 M n c * A)) 𝓒.v σ := by
  have h_step_49435 : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := aux_lem_8945 hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.aux_sym_4877 𝓒.aux_sym_10280 h_step_18179 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.fld_1670.of_poly_lem_159 hA hc).aux_decl_531 hA (by omega) (by norm_num) (by norm_num) h_step_49435)
    (fun i l a => (𝓒.of_option_lem_18 hA i l a).aux_decl_531 hA le_rfl (by norm_num) (by norm_num) h_step_49435)
    (fun a => ((aux_sym_2965 a).of_poly_lem_159 hA hc).aux_decl_531 hA (by omega) (by norm_num) (by norm_num) h_step_49435)
    𝓒.aeval_sum_eq_of_option_lem hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, aux_sym_10106⟩ := aux_le_lem_6457 (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    h_step_49435
  refine hgl.mono hd (aux_le_lem_3531 hA ?_ aux_sym_10106)
  simpa only [Fintype.card_option, Fintype.card_fin, aux_sym_4046] using hs

theorem AuxNs1338.of_poly_aeval_lem_14 (hS : numberFieldMatrixDef_3) {M n c : ℕ} {A : ℝ}
    (𝓒 : AuxNs1338 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (h_step_18179 h_step_55297 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (h_step_18179 a) * 𝓒.b a)
    (h_step_38811 : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (h_step_55297 a) * 𝓒.b a)
    (aux_sym_2965 : ∀ a, AuxNs3620 n (c * A) (h_step_18179 a)) (hsz' : ∀ a, AuxNs3620 n (c * A) (h_step_55297 a))
    (hex : ∃ n' h', AuxNs6824 F 𝓒.x 𝓒.b n' h' (auxDef_12205 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    AuxNs6824 F 𝓒.x 𝓒.b (aux_sym_4046 M n c)
      ((((aux_sym_4046 M n c + 2) ^ (aux_sym_4046 M n c + 2) : ℕ) : ℝ) *
        (1 + aux_sym_4046 M n c * A)) (auxDef_12205 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have h_step_49435 : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have aux_sym_1323 := 𝓒.fld_1670.of_poly_lem_159 hA hc
  have aux_sym_1492 := (AuxNs3620.aux_sym_9826 hA hn hβ aux_sym_1323 aux_sym_1323).aux_decl_750 hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have aux_sym_4257 := AuxNs3620.aux_sym_9826 hA hn hβ aux_sym_1492
    (aux_sym_1323.aux_decl_750 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have aux_sym_3652 : ∀ i l a, AuxNs3620 (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.aux_sym_2639 i l a) := by
    intro i l a
    have s2 := 𝓒.of_poly_option_lem hA (le_refl 3) (fun a => 𝓒.of_option_lem_18 hA i.1 l a) i.2.1
    have aux_sym_7098 := 𝓒.of_poly_option_lem hA (by norm_num) s2 i.2.2 a
    exact aux_sym_7098.aux_decl_531 hA (by omega) (by norm_num) (by norm_num) h_step_49435
  have hgl := aux_lem_8945 hS 𝓒.x 𝓒.b 𝓒.indep hM (auxDef_12205 𝓒.v) (none, none, none)
    (by simp [auxDef_12205, AuxNs1338.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.aux_sym_4877 𝓒.aux_sym_4877) 𝓒.aux_sym_4877) 𝓒.aux_sym_2639 (𝓒.polyDef_188 h_step_18179 h_step_55297) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (aux_sym_4257.aux_decl_531 hA (by omega) (by norm_num) (by norm_num) h_step_49435) aux_sym_3652
    (fun a => (𝓒.of_poly_lem_272 hA aux_sym_2965 hsz' a).aux_decl_531 hA (by omega) (by norm_num)
      (by norm_num) h_step_49435)
    𝓒.aeval_sum_of_option_lem (𝓒.aeval_sum_of_poly_lem_5 σ σ' h_step_18179 h_step_55297 hfσ h_step_38811) ⟨C', hfC⟩
  obtain ⟨hd, hs, h_step_8262⟩ := aux_le_lem_4086 (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) h_step_49435
  refine hgl.mono hd (aux_le_lem_3531 hA ?_ h_step_8262)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, aux_sym_4046] using hs

end AuxNs4317

end AuxNs3019.AuxNs6255.AuxNs3405
