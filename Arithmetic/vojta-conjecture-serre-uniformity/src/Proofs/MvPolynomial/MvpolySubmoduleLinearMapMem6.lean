import Proofs.WittVector.WittMvpolySubmodule8
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe2
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514 aux_sym_10514.AuxNs4199
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 aux_decl_585 auxDef_6641 aux_sym_2376 auxDef_260 algHomDef_25 AuxNs5244 mvpolyPrimeDef_26 aux_sym_7535 auxDef_6463 auxDef_12315 of_prime_lem_147)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem aux_mem_lem_1096 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : AuxStruct4 K dep} (h₁ : P ∈ submoduleDef_45 p dep K ω₁ a) (h₂ : P ∈ submoduleDef_45 p dep K ω₂ b) :
    P ∈ submoduleDef_45 p dep K ω (x * a + y * b) := aux_sym_6919.2 fun m hm => by
  have e : ∀ m : aux_sym_87 dep, aux_sym_377 p (fun l => x * ω₁ l + y * ω₂ l) m = x * aux_sym_377 p ω₁ m + y * aux_sym_377 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [aux_sym_377]
    | add a b ha hb => rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
    | single v c => simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (aux_lem_31732 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (aux_sym_6919.1 h₂ m hm) hy

private theorem aux_mem_lem_2257 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω x := by
  refine aux_le_lem_3160 hx ?_
  simpa using aux_mem_lem_1507 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem aux_le_lem_2051 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    aux_sym_7535 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ auxDef_6463 n k := by
  have h1 : ⌈(aux_sym_6686 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [aux_sym_6686]
    push_cast
    ring)
  have aux_sym_9569 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := aux_sym_9569 4 (by norm_num)
  have h3 := aux_sym_9569 3 (by norm_num)
  have h4 := aux_sym_9569 1 (by norm_num)
  have e : auxDef_6463 n k = 12 * ((n + 1) * k ^ 5) := by rw [auxDef_6463, aux_sym_6686]; ring
  have aux_sym_7858 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [aux_sym_7535, e, aux_sym_7858]
  omega

theorem aux_lem_12549 : auxDef_3183 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn aux_sym_10046 _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_step_32796, h_step_24289, aux_sym_7388⟩ := hN ι n s k τ γ g hn aux_sym_10046 hτ hγ
  have law := hH ι Unit n s k hn τ p (aux_sym_1256.aux_sym_7932 p)
  have phi := hΦ ι Unit n s k hn τ p (aux_sym_1256.aux_sym_7932 p)
  have rel := hR ι κ n s k hn aux_sym_10046 τ u p ρ E hτ hρ
  have aux_sym_734 := hP ι κ n s k hn aux_sym_10046 τ u g p ρ E hτ
  have aux_sym_5783 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have h_step_37805 : 4 * (auxDef_6463 n k : ℝ) + 2 * k ≤ aux_sym_1369 k := by exact_mod_cast aux_sym_7388
  have aux_sym_5270 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have aux_sym_5432 : (0 : ℝ) ≤ auxDef_6463 n k := Nat.cast_nonneg _
  generalize algHomDef_25 (s := s) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k τ = Φ at phi rel aux_sym_734 ⊢
  have mul : ∀ {a b : ℕ} {F G : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι Unit s => n}, F ∈ submoduleDef_45 p _ _ (aux_sym_2376 n k τ) a →
      G ∈ submoduleDef_45 p _ _ (aux_sym_2376 n k τ) b → auxDef_260 p _ n k hn τ (a + b) (F * G) = auxDef_260 p _ n k hn τ a F * auxDef_260 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [auxDef_260, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_1121 ι Unit s => n}, F ∈ submoduleDef_45 p _ _ 1 d →
      auxDef_260 p _ n k hn τ a F ∈ submoduleDef_45 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 k,
      Φ A ∈ submoduleDef_45 p _ _ (aux_sym_2376 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ submoduleDef_45 p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (aux_mem_lem_1096 (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_step_32796 l).2) hA hA)
    refine ⟨aux_le_lem_3160 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P h_step_43576
  obtain ⟨d1, d2, d3⟩ := h_step_24289 i hi
  have h_step_21240 : (n : ℝ) * k + aux_sym_7535 n k γ i ≤ auxDef_6463 n k := by exact_mod_cast d2
  have wt : Φ P ∈ submoduleDef_45 p _ _ (aux_sym_2376 n k τ) (aux_sym_7535 n k γ i) := by
    refine aux_le_lem_3160 ?_ ((phi P).2.2.1 _ _ h_step_43576.1.1 (aux_mem_lem_1096 (Nat.cast_nonneg (aux_sym_6686 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_step_32796 l).1) h_step_43576.1.2 h_step_43576.1.1)).1
    linarith
  have aux_sym_2935 := aux_le_lem_3160 h_step_21240 (dg (aux_sym_7535 n k γ i) (cof P h_step_43576.1.1).2)
  refine ⟨wt, ?_⟩
  rw [aux_lem_6107]
  refine Submodule.mem_sup_right ⟨⟨aux_le_lem_3160 (by linarith) aux_sym_2935, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : auxDef_260 p _ n k hn τ (aux_sym_7535 n k γ i) (Φ P) ∈ submoduleDef_45 p _ _ (aux_sym_2376 n k τ) (aux_sym_7535 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * aux_sym_7535 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ aux_sym_5167.E.AuxNs5223.auxDef_709 n k := by unfold aux_sym_5167.E.AuxNs5223.auxDef_709 aux_sym_5167.E.AuxNs5223.auxDef_6706; positivity
    refine aux_le_lem_3160 (by linarith) (aux_mem_lem_1096 (y := ∑ l, |auxDef_10361 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |auxDef_10361 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [auxDef_10361, aux_decl_585, aux_sym_2376, aux_sym_5167.E.AuxNs5223.aux_sym_1220]; ring)
    · exact le_of_eq (by simp only [auxDef_10361, aux_decl_585, aux_sym_2376, aux_sym_5167.E.AuxNs5223.aux_sym_1220]; ring)
    · simpa only [aux_sym_2376, aux_sym_5167.E.AuxNs5223.aux_sym_1220, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {auxDef_2733 p n (auxDef_11943 (ι := ι) s) g i f} ⊔
    aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) ⊔ null p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k)
      (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) (auxDef_10361 n k τ u) (auxDef_6641 k γ) (auxDef_2733 p n (auxDef_11943 s) g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {auxDef_2733 p n (auxDef_11943 (ι := ι) s) g i f} ⊔
    aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (aux_sym_1256.aux_sym_7932 p) n (aux_sym_1369 k) (wittMvpolyEvalDef_5 p n (auxDef_2074 n k τ E ρ u)) (auxDef_10361 n k τ u) (auxDef_6641 k γ)
    (auxDef_2733 p n (auxDef_11943 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ auxDef_260 p _ n k hn τ (auxDef_6463 n k) (Φ X) ∈ S * submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 n k : ℝ)) :=
    ⟨(S * submoduleDef_45 p _ _ 1 (2 * (auxDef_6463 n k : ℝ))).comap (({
      toFun := auxDef_260 p _ n k hn τ (auxDef_6463 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[aux_sym_1256.aux_sym_7932 p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  have aux_sym_3824 : g i ≤ k := (hγ i hi).1
  have aux_sym_6542 : ∀ j ≤ i, null p _ n k (wittMvpolyEvalDef_5 p n ρ) τ γ (auxDef_2733 p n u g) j * submoduleDef_45 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_step_37141 =>
      rw [aux_lem_6107, Submodule.sup_mul]
      refine sup_le (h_step_37141 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (aux_sym_5944 _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have aux_sym_7415 := aux_le_lem_2051 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, auxDef_6463 n k = aux_sym_7535 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * auxDef_6463 n k := by exact_mod_cast (show n * k + b ≤ 2 * auxDef_6463 n k by omega)
      have e := mul w (aux_le_lem_3160 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (of_prime_lem_147 p _ n _ _ _ _ _ hj hw)) (aux_le_lem_3160 hb' (dg b (cof A hA).2))
  have aux_sym_7269 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 h_step_43576.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (aux_sym_6542 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((aux_sym_5944 _).2 (mul_le_mul' s1 le_rfl (aux_sym_734 i hi aux_sym_3824 A hA).2))
    · exact (aux_sym_5944 _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, auxDef_6463 n k = aux_sym_7535 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ auxDef_6463 n k := Nat.cast_le.2 (by omega)
  have h_step_11730 : (g i : ℝ) ≤ k := Nat.cast_le.2 aux_sym_3824
  have e := mul wt (aux_mem_lem_2257 (Nat.cast_nonneg a))
  have e1 : auxDef_260 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k hn τ a 1 = auxDef_12315 p _ n hn ^ a := by
    rw [auxDef_12315, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [aux_sym_5944, e] at aux_sym_7269
  obtain ⟨α, β, γ', hα, hβ, hγ', aux_sym_3753⟩ := (aux_sym_5783 ⟨i, hi⟩).2 a (g i)
  have aux_sym_1384 : auxDef_2733 p n (auxDef_11943 (ι := ι) s) g i f = aux_sym_2528 p _ _ (X (aux_sym_1981 ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [auxDef_2733, auxDef_11943, aux_sym_5167.E.AuxNs5223.aux_sym_671, hi, dite_true]
  rw [← aux_sym_1384] at aux_sym_3753
  have hb := (aux_sym_5783 ⟨i, hi⟩).1
  generalize auxDef_260 p (aux_sym_1256.aux_sym_7932 p) n k hn τ (aux_sym_7535 n k γ i) (Φ P) = T at aux_sym_7269 aux_sym_2935 ⊢
  rw [← mul_one T, aux_sym_3753, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul aux_sym_7269 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (aux_le_lem_1800.trans (aux_le_lem_3160 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (aux_le_lem_3160 (by linarith) (aux_sym_3570 aux_sym_2935 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (aux_le_lem_3160 (by linarith) (aux_sym_3570 aux_sym_2935 hγ'))

end aux_sym_5167.aux_sym_10058.AuxNs5223
