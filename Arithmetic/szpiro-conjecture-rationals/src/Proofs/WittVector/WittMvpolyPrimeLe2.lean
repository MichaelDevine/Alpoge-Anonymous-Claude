module
public import Proofs.WittVector.WittMvpolyMatrix12
public import Proofs.NumberField.NumberFieldMvpolyMatrix6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_349

namespace WittMvpolyNs11

theorem aux_le_lem_8424 {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : aux_sym_17 x ≤ aux_sym_17 a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem aux_le_lem_9308 {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : aux_sym_17 a ≤ B) (h₂ : aux_sym_17 b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (aux_le_lem_8631 b).trans h₂
  have key : ∀ x : ℤ, aux_sym_17 x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (aux_le_lem_8631 b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((aux_le_lem_8424 ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((aux_le_lem_8424 hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem aux_le_lem_3017 (x : ℤ) (a : ℕ) : aux_sym_17 (x ^ a) ≤ a * aux_sym_17 x := by
  induction a with
  | zero => simp [aux_sym_17]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_3195 (x ^ a) x]

theorem log_eq_lem_33 {x : ℤ} (h : 0 < x) : aux_sym_17 x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [aux_sym_17, abs_of_pos (by linarith), max_eq_right this]

theorem eval_eq_lem_100 {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem aux_lem_11782 {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : AuxNs2788 f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem card_of_finset_lem_4 (T : Finset φ) : AuxNs2788 (aux_sym_176 σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((mvpoly_lem_207 _).mul (card_prod_mem_of_mvpoly_lem_4 _ fun f _ => mvpoly_lem_207 _)).mul (card_prod_mem_of_mvpoly_lem_4 _ fun f _ => mvpoly_lem_207 _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem of_mvpoly_card_lem_6 (hS : mvpolyDef_301) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (aux_sym_5952 : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : AuxNs296 k (3 * Q) J (hom k D))
    (hb : ∀ f w, AuxNs296 k (3 * Q) J (hom k (b f w))) :
    AuxNs296 k' Q J (mvpolyDef_332 k D bi) ∧ ∀ l, AuxNs296 k' Q J (auxDef_11515 k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (aux_sym_311 σ ν φ) ℤ} {e e' : ℕ},
      AuxNs296 k (3 * Q) J F → AuxNs2788 g e → AuxNs2788 g' e' → k + e ≤ k' → k + e' ≤ k' →
      AuxNs296 k' Q J (rename .inl F * g) ∧ AuxNs296 k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he aux_sym_7719
    obtain ⟨x, rfl, hx⟩ := aux_lem_11782 hg
    obtain ⟨y, rfl, hy⟩ := aux_lem_11782 hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective aux_sym_5952 hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (aux_sym_311 σ ν φ) ℤ} {e : ℕ},
      AuxNs296 k (3 * Q) J F → AuxNs2788 g e → k + e ≤ k' → AuxNs296 k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have h_step_10182 : ∀ f, AuxNs2788 (aux_sym_5 bi σ f) 1 := fun f => mvpoly_lem_207 _
  refine ⟨one hD ((h_step_10182 none).mul (card_of_finset_lem_4 _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((mvpoly_lem_207 _).mul (h_step_10182 none)).mul (card_of_finset_lem_4 _)) (by omega)
  · rw [auxDef_11515]
    split_ifs
    · exact one hD ((card_of_finset_lem_4 _).mul (((mvpoly_lem_207 _).mul (h_step_10182 _)).mul ((mvpoly_lem_207 _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((card_of_finset_lem_4 _).mul (h_step_10182 none)) ((card_of_finset_lem_4 _).mul ((h_step_10182 none).mul
        (((mvpoly_lem_207 _).mul (mvpoly_lem_207 _)).mul ((mvpoly_lem_207 _).pow a)))) (by omega) (by omega)).2

theorem of_witt_mvpoly_lem_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : AuxNs536 K n (α ⊕ β)} (h : AuxStruct25 p K n den num e u k P) (hk : k ≤ k') :
    AuxStruct25 p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : AuxNs536 K n ι}, A ∈ submoduleDef_45 p _ K 1 k → A ∈ submoduleDef_45 p _ K 1 k' := fun hA =>
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, aux_sym_10106⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, aux_sym_10106⟩

theorem aux_le_lem_6029 (n k k' h_step_11504 h_step_19782 h_step_10532 aux_sym_2139 : ℕ) :
    (h_step_11504 + h_step_19782) * k + (n * k + 1) * (h_step_10532 * ((h_step_11504 + h_step_19782) * k * k + 2)) + 1 ≤ auxDef_7235 n k k' h_step_11504 h_step_19782 h_step_10532 aux_sym_2139 ∧
    k' + 2 * k + 2 * aux_sym_2139 + n * k + 5 ≤ auxDef_7235 n k k' h_step_11504 h_step_19782 h_step_10532 aux_sym_2139 := by
  rw [auxDef_7235]
  generalize h_step_11504 + h_step_19782 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (h_step_10532 * (c * k * k + 2)) ≤ (a + 2) * ((h_step_10532 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((h_step_10532 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos h_step_10532)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (h_step_10532 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((h_step_10532 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end WittMvpolyNs11
open WittMvpolyNs11

theorem aux_lem_30299 : cardOptionDef_2 := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' h_step_7435 κ m h_step_30794 h_step_43046 _ hk hI hM h_step_24474 J t D b bi cls M aux_sym_5952 ht h_step_31792 aux_sym_6682 hD aux_sym_6026
    hint hinf h_step_9445 M0 aux_sym_9774 hpr
  obtain ⟨n1, aux_sym_6544⟩ := aux_le_lem_6029 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans h_step_24474)
  replace aux_sym_6544 := aux_sym_6544.trans h_step_24474
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 aux_sym_5952
  have aux_sym_7167 : k * (Fintype.card (σ ⊕ ν) + 1) ≤ h_step_7435 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_6832 : ∀ x : ℕ, x ≤ h_step_30794 + h_step_7435 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_step_43046 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans aux_sym_5952
  have aux_sym_6704 : 1 ≤ J := by exact_mod_cast aux_sym_6832 1 (by omega)
  have aux_sym_2033 := aux_sym_6832 _ (show 3 * h_step_43046 ≤ _ by omega)
  have aux_sym_8014 := aux_sym_6832 _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have aux_sym_9461 : 0 < J := by linarith
  have aux_sym_5270 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * h_step_43046 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at h_step_31792 aux_sym_6682 hinf
  have aux_sym_4884 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have aux_sym_4420 : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, AuxNs296 k Q J F → Q' ≤ Q → AuxNs296 k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [aux_sym_17] using aux_sym_9461.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (aux_le_lem_8631 _)).trans (hF.2 c)
  obtain ⟨N, x, aux_sym_3759, hx, aux_sym_9989, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, h_step_4332, h_step_48279⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at aux_sym_9989 lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 aux_sym_2033 aux_sym_8014
  rw [hcd] at n1 aux_sym_8014
  have h_step_1023 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 aux_sym_3759.ne'
  have h_step_10024 : ∀ o, aux_sym_17 (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [h_step_4332 ▸ aux_sym_9989, h_step_48279 l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, AuxNs296 k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ aux_sym_17 (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [eval_eq_lem_100, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [h_step_4332, h_step_48279, hx], h_step_4332]
    · have h1 := aux_sym_4420 (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 aux_sym_9461.le (by positivity) (fun a => by simpa using h1.2 a) h_step_10024
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have aux_sym_1531 : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val h_step_31792).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ h_step_1023) hD this.symm
  have aux_sym_4111 : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val h_step_31792).1, (val (aux_sym_6682 f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ h_step_1023)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [aux_sym_4111]; exact aux_le_lem_9308 aux_sym_1531 (val (aux_sym_6682 f w)).2 (val h_step_31792).2) (by positivity)
  have aux_sym_5944 : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 aux_sym_1531
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, aux_sym_4111]
    field_simp
  have aux_sym_7898 : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero h_step_1023 (aux_sym_6026 f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, aux_sym_1175, aux_sym_5421⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (aux_sym_7898 none)
    (fun f => ⟨mul_ne_zero (aux_sym_7898 _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have aux_sym_7269 := mul_le_mul_of_nonneg_right n1 aux_sym_9461.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have aux_sym_838 : 0 ≤ n * k * (s * J) := by positivity
  have aux_sym_3829 : ∀ f, aux_sym_17 (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (aux_le_lem_3017 _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, aux_sym_17 (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ h_step_7435 * J := fun f => by
    linarith [aux_le_lem_3195 (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), aux_sym_3829 none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = aux_sym_17 (d none) / J + 1 / Q := ⟨_, rfl⟩
  have aux_sym_8307 : t₀ * J = aux_sym_17 (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := aux_le_lem_8631 (d none); rw [ht₀]; positivity
  have h_step_42608 : J / Q ≤ J := div_le_self aux_sym_9461.le aux_sym_4884
  have h_step_46848 : 0 ≤ J / Q := by positivity
  have aux_sym_4982 : t₀ ≤ h_step_7435 := le_of_mul_le_mul_right (by linarith [ld none]) aux_sym_9461
  have h_step_37549 : ∀ w, aux_sym_17 (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : aux_sym_17 (y none w) ≤ aux_sym_17 (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [aux_sym_17, aux_sym_17, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, aux_sym_17 v ≤ h_step_7435 * J → aux_sym_17 v ≤ h_step_7435 * J ∧ (0 : ℝ) ≤ h_step_7435 ∧ (h_step_7435 : ℝ) ≤ h_step_7435 :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, h_step_14060⟩ : ∃ z : aux_sym_311 σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun aux_sym_7014
  have em : ∀ T, eval z (aux_sym_176 σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [aux_sym_176, map_mul, map_prod, eval_X, z0, aux_sym_619, aux_sym_2634, h_step_4332]
  have en : ∀ f, eval z (aux_sym_5 bi σ f) = x (.inr (bi f)) := fun f => by rw [aux_sym_5, eval_X, z0, h_step_48279]
  have aux_sym_1682 : eval z (mvpolyDef_332 k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [mvpolyDef_332, map_mul, map_mul, eval_rename, aux_sym_7014, en, em]
  obtain ⟨h_step_26025, h_step_16693⟩ := of_mvpoly_card_lem_6 hS (a := n * k) (k' := h_step_7435) bi aux_sym_2033 (by omega) (aux_sym_4420 h_step_31792 (by omega))
    fun f w => aux_sym_4420 (aux_sym_6682 f w) (by omega)
  obtain ⟨H, H0, aux_sym_4628, aux_sym_4240, aux_sym_9913⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (mvpolyDef_332 k D bi) (auxDef_11515 k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => h_step_7435) (Sum.elim (fun f => f.elim t₀ fun _ => h_step_7435) fun _ => h_step_7435))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => h_step_7435) fun _ => h_step_7435)) (t₀ * (n * k : ℕ)) M (aux_sym_6832 _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [h_step_10024 o])
      · exact ⟨show aux_sym_17 (z (.inr (.inl none))) ≤ t₀ * J by rw [aux_sym_619]; linarith, t0, aux_sym_4982⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [aux_sym_619]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact aux_sym_2634 f ▸ h1.trans (la f)
        · rw [aux_sym_6603]
          linarith [lx (.inr (bi none))]
        · exact h_step_14060 f ▸ h3.trans (la f)
      · exact ⟨h_step_37549 w, t0, aux_sym_4982⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), aux_sym_3829 (some f)]))
    h_step_26025 h_step_16693
    (by
      rw [Sum.elim_comp_inl, aux_sym_1682]
      exact mul_ne_zero aux_sym_1531 (mul_ne_zero (aux_sym_7898 _) (mul_ne_zero (mul_ne_zero aux_sym_3759.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, aux_sym_1682]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [auxDef_11515, map_mul, map_mul, map_mul, eval_rename, aux_sym_7014, en, em, eval_X, aux_sym_619]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * aux_sym_5944 f w
      · rw [auxDef_11515, map_mul, map_mul, eval_rename, aux_sym_7014, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, aux_sym_6603, aux_sym_619]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, h_step_14060,
            aux_sym_6603, aux_sym_619]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from aux_sym_2634 f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from aux_sym_2634 f ▸ aux_sym_2634 f' ▸ aux_sym_1175 h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have aux_sym_8177 : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => aux_sym_6026 _) (div_ne_zero (pow_ne_zero _ dq) (aux_sym_6026 _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := aux_sym_6026 none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * aux_sym_17 (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos aux_sym_8177 _).ne' (Rat.cast_ne_zero.2 (aux_sym_6026 _)), Real.log_pow, log_eq_lem_33 (d0 none), Nat.cast_mul]
      simp only [h2] at aux_sym_5421
      rw [h1, h3] at aux_sym_5421
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) h_step_43046]
      have h5 : 1 / (h_step_7435 : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ h_step_7435 by omega))
      have aux_sym_10106 := mul_le_mul_of_nonneg_right (add_le_add h4 h5) aux_sym_9461.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have h_step_21241 : (t₀ * (n * k : ℕ) + 1 / h_step_7435) * J = n * k * aux_sym_17 (d none) + ((n : ℝ) * k / Q + 1 / h_step_7435) * J := by
        rw [add_mul, mul_right_comm, aux_sym_8307]
        push_cast
        ring
      simp only [Sum.elim_inl, aux_sym_2634]
      rw [← Finset.sum_div, le_div_iff₀ aux_sym_9461, h_step_21241]
      linarith)
    M0 (aux_sym_9774.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) aux_sym_9461.le))
    (fun p _ hp h_step_41104 => by
      obtain ⟨Q₀, R, q0, aux_sym_1323, aux_sym_1492⟩ := hpr p (by omega) h_step_41104
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R h_step_31792.1 (fun f w => (aux_sym_6682 f w).1) q0 aux_sym_1323 aux_sym_1492
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, of_witt_mvpoly_lem_3 h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J aux_sym_9461.le H0 aux_sym_4628 aux_sym_4240 ?_ (fun l => ?_) aux_sym_9913
  · show z (.inl none) ≠ 0
    rw [z0, h_step_4332]
    exact aux_sym_3759.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, h_step_4332, h_step_48279, hx]

end aux_sym_5167.aux_sym_10678.AuxNs2143
