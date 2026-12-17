import Proofs.General.AuxLemmas744
import Proofs.General.AuxMonoLemmas3

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 AuxNs3968.AuxNs93.AuxNs3288

section Sequence
variable {A : Type} [CommRing A]

private def laurentCoeffSumDef (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) : A :=
  if j < 4 * g + 2 ∨ g = 0 then v j else
    laurentCoeffSumDef g F v (2 * g) * laurentCoeffSumDef g F v (j - 2 * g) -
      ∑ l : Fin j, (F (2 * g) * F (j - 2 * g)).coeff (-((l : ℕ) : ℤ)) * laurentCoeffSumDef g F v l
termination_by j
decreasing_by all_goals omega

private def laurentRingHomDef {B : Type} [CommRing B] (ρ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem coeff_eq_of_laurent_ring_hom_lem_8 {B : Type} [CommRing B] (ρ : A →+* B) (y z : A⸨X⸩) (n : ℤ) :
    (y.map ρ * z.map ρ).coeff n = ρ ((y * z).coeff n) := by
  change (laurentRingHomDef ρ y * laurentRingHomDef ρ z).coeff n = _
  rw [← map_mul]
  exact HahnSeries.map_coeff _ _ _

private theorem coeff_eq_zero_of_laurent_lem_21 {y z : A⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun aux_sym_9412 hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge aux_sym_9412.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem eq_of_laurent_lem_12 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (h : j < 4 * g + 2 ∨ g = 0) :
    laurentCoeffSumDef g F v j = v j := by
  rw [laurentCoeffSumDef.eq_1 g F v j]
  simp only [h, ↓reduceIte]

private theorem eq_of_laurent_lem_21 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hj : j < 4 * g + 2) :
    laurentCoeffSumDef g F v j = v j :=
  eq_of_laurent_lem_12 F v (Or.inl hj)

private theorem finset_coeff_eq_of_laurent_lem_6 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hg : 0 < g) (hj : 4 * g + 2 ≤ j) :
    laurentCoeffSumDef g F v j = laurentCoeffSumDef g F v (2 * g) * laurentCoeffSumDef g F v (j - 2 * g) -
      ∑ l ∈ Finset.range j, (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * laurentCoeffSumDef g F v l := by
  have h : ¬(j < 4 * g + 2 ∨ g = 0) := by omega
  rw [laurentCoeffSumDef.eq_1 g F v j]
  simp only [h, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun l => (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * laurentCoeffSumDef g F v l) j]

private theorem eq_of_laurent_ring_hom_lem_24 {B : Type} [CommRing B] (ρ : A →+* B) (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) :
    ρ (laurentCoeffSumDef g F v j) = laurentCoeffSumDef g (fun i => (F i).map ρ) (ρ ∘ v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 4 * g + 2 ∨ g = 0
    · rw [eq_of_laurent_lem_12 _ _ h, eq_of_laurent_lem_12 _ _ h]
      rfl
    · have hg : 0 < g := by omega
      have hj : 4 * g + 2 ≤ j := by omega
      rw [finset_coeff_eq_of_laurent_lem_6 _ _        hg hj, finset_coeff_eq_of_laurent_lem_6 _ _ hg hj, map_sub, map_mul, map_sum,
        ih _ (by omega), ih _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, ih _ (Finset.mem_range.mp hl), coeff_eq_of_laurent_ring_hom_lem_8]

private theorem finset_coeff_mem_lem {g : ℕ} (C : AuxStruct209 A g) (hE : C.AuxNs124) {a b : ℕ} (ha : a ≤ 4 * g + 1)
    (hb : b ≤ 4 * g + 1) (p : ℕ → A) : AuxNs3697.aux_sym_42 p (C.f a * C.f b) =
      ∑ l ∈ Finset.range (8 * g + 3), (C.f a * C.f b).coeff (-(l : ℤ)) * p l := by
  have aux_sym_8976 : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [AuxStruct209.c] using this
  have aux_sym_8200 := coeff_eq_zero_of_laurent_lem_21 (aux_sym_8976 a) (aux_sym_8976 b)
  unfold AuxNs3697.aux_sym_42
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f a * C.f b).coeff (-(l : ℤ)) * p l = 0
  rw [aux_sym_8200 _ (by omega), zero_mul]

private theorem aux_iff_lem_1977 (h_step_8352 : AuxNs403) {g : ℕ} (hg : 0 < g) (C : AuxStruct209 A g) (hC : C.AuxNs91)
    (v : Fin (4 * g + 2) → A) :
    (∃ p, AuxNs3697.aux_decl_954 C p ∧ ∀ j, p j.1 = v j) ↔
      (laurentCoeffSumDef g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) 0 = 1 ∧
        (∀ j ∈ C.aux_sym_7455, laurentCoeffSumDef g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) j = 0) ∧
        ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
          laurentCoeffSumDef g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) a *
            laurentCoeffSumDef g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) b =
          AuxNs3697.aux_sym_42 (laurentCoeffSumDef g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0)) (C.f a * C.f b)) := by
  set w : ℕ → A := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hw
  set q := laurentCoeffSumDef g C.f w with hq
  constructor
  · rintro ⟨p, hp, h_step_40064⟩
    obtain ⟨h0, aux_sym_3898, hrec, hmul⟩ := ((h_step_8352 A g C p hg hC).1).mp hp
    have hpq : ∀ j, p j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < 4 * g + 2
        · rw [hq, eq_of_laurent_lem_21 _ _ hj, hw]
          simp only [hj, ↓reduceDIte]
          exact h_step_40064 ⟨j, hj⟩
        · rw [hrec j (by omega), hq, finset_coeff_eq_of_laurent_lem_6 _ _ hg (by omega), ← hq, ih _ (by omega), ih _ (by omega)]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by rw [ih _ (Finset.mem_range.mp hl)]
    have hpq' : p = q := funext hpq
    subst hpq'
    exact ⟨h0, aux_sym_3898, fun a ha b hb => hmul a ha b hb⟩
  · rintro ⟨h0, aux_sym_3898, hmul⟩
    refine ⟨q, ((h_step_8352 A g C q hg hC).1).mpr ⟨h0, aux_sym_3898, fun j hj => ?_, hmul⟩, fun j => ?_⟩
    · rw [hq, finset_coeff_eq_of_laurent_lem_6 _ _ hg (by omega)]
    · rw [hq, eq_of_laurent_lem_21 _ _ j.2, hw]
      simp [j.2]


private theorem finset_sum_le_lem_65 (ν : RingSeminorm A) (f : ℕ → A) (K : ℕ) :
    ν (∑ l ∈ Finset.range K, f l) ≤ ∑ l ∈ Finset.range K, ν (f l) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem finset_sum_le_lem_36 (ν : RingSeminorm A) {x y : A} (c p : ℕ → A) {K s T : ℕ} (h_step_53037 : s ≤ T)
    (hx : ν x ≤ 2 ^ T) (hy : ν y ≤ 2 ^ T) (hc : ∀ l < K, ν (c l) ≤ 2 ^ s) (hp : ∀ l < K, ν (p l) ≤ 2 ^ T) :
    ν (x * y - ∑ l ∈ Finset.range K, c l * p l) ≤ 2 ^ (2 * T + K) := by
  have h_step_44630 : (2 : ℝ) ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  have h1 : ν (x * y) ≤ 2 ^ (2 * T) :=
    (map_mul_le_mul ν x y).trans (h_step_44630 ▸ mul_le_mul hx hy (apply_nonneg _ _) (by positivity))
  have h2 : ∑ l ∈ Finset.range K, ν (c l * p l) ≤ ∑ _l ∈ Finset.range K, (2 : ℝ) ^ (2 * T) := by
    refine Finset.sum_le_sum fun l hl => (map_mul_le_mul ν _ _).trans ?_
    have hl' := Finset.mem_range.1 hl
    calc ν (c l) * ν (p l) ≤ 2 ^ s * 2 ^ T := mul_le_mul (hc l hl') (hp l hl') (apply_nonneg _ _) (by positivity)
      _ = 2 ^ (s + T) := by rw [pow_add]
      _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hK
  calc ν (x * y - ∑ l ∈ Finset.range K, c l * p l)
      ≤ ν (x * y) + ν (∑ l ∈ Finset.range K, c l * p l) := map_sub_le_add ν _ _
    _ ≤ 2 ^ (2 * T) + K * 2 ^ (2 * T) := add_le_add h1 ((finset_sum_le_lem_65 ν _ K).trans h2)
    _ = (K + 1) * 2 ^ (2 * T) := by ring
    _ ≤ 2 ^ K * 2 ^ (2 * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 2 ^ (2 * T + K) := by rw [← pow_add, add_comm]

private theorem le_of_laurent_coeff_lem {g s : ℕ} (hg : 0 < g) (ν : RingSeminorm A) (F : ℕ → A⸨X⸩) (v : ℕ → A)
    (aux_sym_6589 : ∀ j < 4 * g + 2, ν (v j) ≤ 2)
    (hc : ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ s) :
    ∀ n ≤ 8 * g + 2, ∀ j ≤ n, ν (laurentCoeffSumDef g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
  have hbase : ∀ n j, j < 4 * g + 2 → ν (laurentCoeffSumDef g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
    intro n j hj
    rw [eq_of_laurent_lem_21 F v hj]
    refine (aux_sym_6589 j hj).trans ?_
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s + 2) * 4 ^ n) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  intro n
  induction n with
  | zero =>
    intro _ j hj
    exact hbase 0 j (by omega)
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hmono : (s + 2) * 4 ^ n ≤ (s + 2) * 4 ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge n j with hjn | hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      rcases Nat.lt_or_ge (n + 1) (4 * g + 2) with hlt | hle
      · exact hbase _ _ hlt
      rw [finset_coeff_eq_of_laurent_lem_6 F v hg hle]
      have hA : s ≤ (s + 2) * 4 ^ n := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      refine (finset_sum_le_lem_36 ν           _ _ hA (ih' _ (by omega)) (ih' _ (by omega))
        (fun l _ => hc (n + 1) hn l) (fun l hl => ih' l (by omega))).trans
        (pow_le_pow_right₀ (by norm_num) ?_)
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith
    · exact (ih' j hjn).trans (pow_le_pow_right₀ (by norm_num) hmono)

end Sequence

private theorem aux_lem_33159 {g : ℕ} (hg : 0 < g) :
    2 * ((ex (ex (ex^[20 * (9 * g + 3)] g)) + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ ex (aux_sym_11029 g) + 1 := by
  have hsq := aux_le_lem_8140 g
  have h1 := aux_le_lem_2192 (ex^[20 * (9 * g + 3)] g)
  have h2 := aux_le_lem_2192 (ex (ex^[20 * (9 * g + 3)] g))
  unfold aux_sym_11029
  generalize ex^[20 * (9 * g + 3)] g = s0 at hsq h1 h2 ⊢
  generalize ex (ex s0) = x at h2 ⊢
  have hx : 16 * g + 8 ≤ x := by nlinarith
  have h4 : 4 ^ (8 * g + 2) ≤ 2 ^ x := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hA : 2 * ((x + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ (x + 2) * 2 ^ (x + 2) := by
    have e : 2 ^ (x + 2) = 2 ^ x * 4 := by rw [pow_add]; norm_num
    rw [e]
    have h5 : (x + 2) * 4 ^ (8 * g + 2) ≤ (x + 2) * 2 ^ x := Nat.mul_le_mul_left _ h4
    have aux_sym_10106 : x + 2 ≤ (x + 2) * 2 ^ x := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hB : (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) ^ (8 * x + 2) :=
    calc (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) * (8 * x + 2) ^ (x + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (8 * x + 2) ^ (x + 3) := by ring
      _ ≤ (8 * x + 2) ^ (8 * x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold ex
  omega

private theorem aux_le_lem_100 {g : ℕ} (hg : 0 < g) : 1 + (4 * g + 2) + (4 * g + 2) * (4 * g + 2) ≤ aux_decl_751 g := by
  have h := aux_le_lem_410 hg
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * aux_sym_11029 g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

private theorem aeval_of_mvpoly_lem_11 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : σ → S)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem aux_lem_25627 : auxDef_7785 := by
  intro hE h_step_8352 g N S co hg hS hinj aux_sym_8282
  classical
  obtain ⟨R, _, t, C, ht, h_step_35719, hCS, hsurj, h_step_26241, aux_sym_7917⟩ := hE.aux_sym_5632 g N S co hg hS aux_sym_8282
  set γ : Option (Fin N ⊕ Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    fun o => o.elim (MvPolynomial.C t) (Sum.elim (fun p => MvPolynomial.C (C.aux_sym_313 co p)) X) with hγ
  have h_step_43175 : Function.Surjective (aeval γ : MvPolynomial _ ℤ → MvPolynomial (Fin (4 * g + 2)) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨Q, hQ⟩ := hsurj r
      refine ⟨rename (Option.map Sum.inl) Q, ?_⟩
      have hc : γ ∘ Option.map Sum.inl = (MvPolynomial.C ∘ fun o : Option (Fin N) => o.elim t (C.aux_sym_313 co)) := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, ← hQ, aeval_of_mvpoly_lem_11 MvPolynomial.C, hc]
      rfl
    | add P Q hP hQ =>
      obtain ⟨a, rfl⟩ := hP
      obtain ⟨b, rfl⟩ := hQ
      exact ⟨a + b, map_add _ _ _⟩
    | mul_X P j hP =>
      obtain ⟨a, rfl⟩ := hP
      exact ⟨a * X (some (Sum.inr j)), by simp [γ]⟩
  obtain ⟨ν, h_step_31800, h_step_30737, hlift⟩ := hE.norm.1 _ _ γ h_step_43175
  have hF := aux_sym_7917 _ MvPolynomial.C ν h_step_31800 (h_step_30737 none) (fun p => h_step_30737 (some (Sum.inl p)))
  set F : ℕ → (MvPolynomial (Fin (4 * g + 2)) R)⸨X⸩ := fun j => (C.map MvPolynomial.C).f j with h_step_29193
  obtain ⟨-, hy, -, -, -⟩ := hE.aux_sym_2926 _ ν h_step_31800
  set s0 := ex^[20 * (9 * g + 3)] g with hs0
  have aux_sym_706 : ∀ j ≤ 8 * g + 2, aux_sym_5701 ν s0 (F j) := fun j hj =>
    (hy _ _ (hF j)).1 _ (aux_mono_lem_151 g (by omega))
  have hpc : ∀ i ≤ 8 * g + 2, ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F i * F j).coeff (-(l : ℤ))) ≤ 2 ^ ex (ex s0) :=
    fun i hi j hj l => (hy _ _ ((hy _ _ ((hy _ _ (aux_sym_706 i hi)).2.2.2.2.1 _ (aux_sym_706 j hj))).1 _
      (aux_le_lem_2192 s0))).2.2.2.2.2 _ (by omega)
  set v₀ : ℕ → MvPolynomial (Fin (4 * g + 2)) R := fun j => if h : j < 4 * g + 2 then X ⟨j, h⟩ else 0 with hv₀
  set p := laurentCoeffSumDef g F v₀ with hp
  have aux_sym_6589 : ∀ j < 4 * g + 2, ν (v₀ j) ≤ 2 := fun j hj => by
    rw [show v₀ j = γ (some (Sum.inr ⟨j, hj⟩)) by simp [v₀, hj, γ]]
    exact h_step_30737 _
  set T := (ex (ex s0) + 2) * 4 ^ (8 * g + 2) with hT
  have hpT : ∀ j ≤ 8 * g + 2, ν (p j) ≤ 2 ^ T :=
    le_of_laurent_coeff_lem hg ν F v₀ aux_sym_6589 (fun j hj l => hpc _ (by omega) _ (by omega) l) _ le_rfl
  have h_step_53037 : ex (ex s0) ≤ T := by
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have aux_sym_4200 := aux_lem_33159 hg
  rw [← hs0] at aux_sym_4200
  set σ := ex (aux_sym_11029 g) + 1 with hσ
  have h_step_1895 : (2 : ℝ) ^ (2 * T + (8 * g + 3)) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) aux_sym_4200
  have h_step_56018 : (2 : ℝ) ^ T + 2 ^ T ≤ 2 ^ σ := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set eqn : Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    Sum.elim (fun _ => p 0 - 1) (Sum.elim (fun j => if (j : ℕ) ∈ S then p j else 0)
      fun aux_sym_1303 => p aux_sym_1303.1 * p aux_sym_1303.2 - ∑ l ∈ Finset.range (8 * g + 3), (F aux_sym_1303.1 * F aux_sym_1303.2).coeff (-(l : ℤ)) * p l) with h_step_32307
  have hbound : ∀ e, ν (eqn e) ≤ 2 ^ σ := by
    rintro (_ | j | ⟨a, b⟩)
    · refine (map_sub_le_add ν _ _).trans ?_
      have h1 : ν 1 ≤ 2 ^ T := h_step_31800.trans (one_le_pow₀ (by norm_num))
      exact (add_le_add (hpT 0 (by omega)) h1).trans h_step_56018
    · simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact (hpT _ (by omega)).trans ((le_add_of_nonneg_right (by positivity)).trans h_step_56018)
      · rw [map_zero]; positivity
    · simp only [eqn, Sum.elim_inr]
      exact (finset_sum_le_lem_36 ν _ _ h_step_53037 (hpT _ (by omega)) (hpT _ (by omega))
        (fun l hl => hpc _ (by omega) _ (by omega) l) (fun l hl => hpT _ (by omega))).trans h_step_1895
  have hQ : ∀ e, ∃ Q, aux_sym_388 (σ + 1) Q ∧ aeval γ Q = eqn e := fun e => hlift _ σ (hbound e)
  choose Q hQ using hQ
  have hP : ∀ e, ∃ P : MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ, aux_sym_388 (aux_decl_751 g) P ∧
      ∀ (L : Type) [CommRing L] (x : Fin N ⊕ Fin (4 * g + 2) → L) (t' : L), (small g : L) * t' = 1 →
        aeval x P = (small g : L) ^ (σ + 1) * aeval (fun o => o.elim t' x) (Q e) := by
    intro e
    obtain ⟨P, hP1, hP2⟩ := hE.norm.2 _ (small g) _ (Q e) (hQ e).1
    refine ⟨P, ⟨hP1.1.trans ?_, hP1.2.trans (Nat.pow_le_pow_right two_pos ?_)⟩, fun L _ x t' ht' => hP2 L x t' ht'⟩
    all_goals exact aux_le_lem_7955 hg
  choose P hPb hPe using hP
  have hcard : Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2))) ≤ aux_decl_751 g := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := aux_le_lem_100 hg
    omega
  set eq := Fintype.equivFin (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
  refine ⟨fun k => if h : k.1 < Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
    then P (eq.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hPb _
    · exact ⟨by simp, by simp⟩
  intro L _ _ D v hD
  obtain ⟨h_step_8360, hDE, hDN, h_step_48966⟩ := hD
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨ρ, rfl⟩ := h_step_26241 L D hs h_step_8360 hDN h_step_48966
  set ρ' : MvPolynomial (Fin (4 * g + 2)) R →+* L := MvPolynomial.eval₂Hom ρ v with h_step_39170
  have h_step_34418 : ρ t = (small g : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa using congrArg ρ ht
  have h_step_24859 : ρ' ∘ γ = fun o => o.elim (small g : L)⁻¹ (Sum.elim ((C.map ρ).aux_sym_313 co) v) := by
    funext o
    rcases o with _ | p | j
    · simp [γ, ρ', h_step_34418]
    · simp [γ, ρ', AuxStruct209.aux_sym_313, AuxStruct209.c, AuxStruct209.map, HahnSeries.map_coeff]
    · simp [γ, ρ']
  have h_step_2030 : ∀ e, aeval (Sum.elim ((C.map ρ).aux_sym_313 co) v) (P e) = 0 ↔ ρ' (eqn e) = 0 := by
    intro e
    rw [hPe e L _ _ (mul_inv_cancel₀ hs), ← h_step_24859, ← aeval_of_mvpoly_lem_11]
    erw [(hQ e).2]
    rw [mul_eq_zero]
    simp [hs]
  set aux_sym_5601 : ℕ → L := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with h_step_14786
  have aux_sym_2575 : (fun i => (F i).map ρ') = (C.map ρ).f := by
    funext i
    ext n
    simp [F, ρ', AuxStruct209.map, HahnSeries.map_coeff]
  have h_step_25268 : ρ' ∘ v₀ = aux_sym_5601 := by
    funext j
    by_cases h : j < 4 * g + 2 <;> simp [v₀, aux_sym_5601, h, ρ']
  have hpL : ∀ j, ρ' (p j) = laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 j := fun j => by
    rw [hp, eq_of_laurent_ring_hom_lem_24, aux_sym_2575, h_step_25268]
  have aux_sym_10160 : ∀ a b (n : ℤ), ρ' ((F a * F b).coeff n) = ((C.map ρ).f a * (C.map ρ).f b).coeff n := by
    intro a b n
    rw [← coeff_eq_of_laurent_ring_hom_lem_8, ← congrFun aux_sym_2575 a, ← congrFun aux_sym_2575 b]
  have aux_sym_3246 : (∀ e, ρ' (eqn e) = 0) ↔ (laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 0 = 1 ∧
      (∀ j ∈ (C.map ρ).aux_sym_7455, laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 j = 0) ∧ ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
        laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 a * laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 b =
          AuxNs3697.aux_sym_42 (laurentCoeffSumDef g (C.map ρ).f aux_sym_5601) ((C.map ρ).f a * (C.map ρ).f b)) := by
    have e1 : ρ' (eqn (Sum.inl ())) = laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 0 - 1 := by simp [eqn, hpL]
    have e2 : ∀ j : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inl j))) =
        if (j : ℕ) ∈ S then laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 j else 0 := fun j => by
      simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp [hpL]
    have aux_sym_7858 : ∀ a b : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inr (a, b)))) =
        laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 a * laurentCoeffSumDef g (C.map ρ).f aux_sym_5601 b -
          AuxNs3697.aux_sym_42 (laurentCoeffSumDef g (C.map ρ).f aux_sym_5601) ((C.map ρ).f a * (C.map ρ).f b) := fun a b => by
      rw [finset_coeff_mem_lem _ hDE (by omega) (by omega)]
      simp [eqn, hpL, aux_sym_10160, map_sum]
    have aux_sym_3898 : (C.map ρ).aux_sym_7455 = S := h_step_48966
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (e1 ▸ h _), fun j hj => ?_, fun a ha b hb => ?_⟩
      · have hj' : j < 4 * g + 2 := by have := (hS.2 j (aux_sym_3898 ▸ hj)).2; omega
        have h_step_47315 : j ∈ S := aux_sym_3898 ▸ hj
        have := e2 ⟨j, hj'⟩
        rw [h] at this
        simp only [h_step_47315, ↓reduceIte] at this
        exact this.symm
      · have := aux_sym_7858 ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [h] at this
        exact sub_eq_zero.mp this.symm
    · rintro ⟨h0, hgp, hab⟩ (_ | j | ⟨a, b⟩)
      · rw [e1, h0, sub_self]
      · rw [e2]
        split_ifs with hj
        · exact hgp _ (aux_sym_3898 ▸ hj)
        · rfl
      · rw [aux_sym_7858, hab _ (by omega) _ (by omega), sub_self]
  rw [← aux_iff_lem_1977 h_step_8352 hg _ h_step_8360 v] at aux_sym_3246
  rw [← aux_sym_3246]
  constructor
  · intro hk e
    have hi := (eq e).2
    have := hk ⟨_, hi.trans_le hcard⟩
    simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact (h_step_2030 e).1 this
  · intro hk k
    dsimp only
    split_ifs with h
    · exact (h_step_2030 _).2 (hk _)
    · simp

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
