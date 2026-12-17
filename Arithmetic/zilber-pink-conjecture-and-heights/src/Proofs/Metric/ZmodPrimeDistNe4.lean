module
public import Proofs.Metric.ZmodPrimeDist32
import Proofs.Metric.ZmodPrimeDistLe26
import Proofs.ZMod.ZmodPrimeNnrealEq17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {T aux_sym_1872 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ZmodPrimeNs5

def aux_decl_377 {I : Type} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit) ≃ I where
  toFun
    | none => i
    | some (.inl x) => x.1
    | some (.inr _) => j
  invFun x := if h : x = i then none else if h' : x = j then some (.inr ()) else some (.inl ⟨x, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨x, hx1, hx2⟩ | ⟨⟩))
    · simp
    · simp [hx1, hx2]
    · simp [Ne.symm hij]
  right_inv := by
    intro x
    by_cases h : x = i
    · subst h; simp
    · by_cases h' : x = j
      · subst h'; simp [h]
      · simp [h, h']

theorem aux_lem_11207 {κ I Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype Γ] (f : κ ≃ I) {E : I → aux_sym_1797 → Γ}
    (hE : AuxNs2909 fun ω α => E α ω) : AuxNs2909 fun ω α => E (f α) ω := by
  let g : (I → Γ) ≃ (κ → Γ) :=
    { toFun := fun h α => h (f α)
      invFun := fun h k => h (f.symm k)
      left_inv := fun h => by funext k; simp
      right_inv := fun h => by funext α; simp }
  exact aux_sym_1069.aux_lem_17925 hE g

theorem eq_of_zmod_lem_213 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → aux_sym_1797 → ZMod m) (i j : σ) (c : ZMod m)
    (k : σ) (ω : aux_sym_1797) :
    zmodDef_11 E i j c k ω = Function.update (fun α => E α ω) i (E i ω + c * E j ω) k := by
  by_cases h : k = i
  · subst h; simp [zmodDef_11]
  · simp [zmodDef_11, Function.update_of_ne h]

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D)
  {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) {i j : I}

theorem of_zmod_lem_164 (hij : i ≠ j) (hb : ∀ α, AuxNs5949 n (b α)) (E : I → aux_sym_1797 → ZMod (p ^ n))
    (hE : AuxNs2909 fun ω α => E α ω) :
    zmodNnrealDef_33 S n (fun α => b (aux_decl_377 hij α)) (fun α => E (aux_decl_377 hij α)) none (some (.inr ())) =
      zmodNnrealDef_33 S n b E i j := by
  funext s
  unfold zmodNnrealDef_33
  have hU : AuxNs2909 fun ω k => zmodDef_11 E i j (s : ZMod (p ^ n)) k ω := by
    have h := aux_sym_4249.aux_sym_1256.AuxNs4970.aux_lem_19530 hE hij 1 (s : ZMod (p ^ n))
    convert h using 2 with ω
    funext α
    rw [eq_of_zmod_lem_213]
    by_cases h' : α = i
    · subst h'; simp
    · simp [Function.update_of_ne h']
  rw [← Cone.eq_of_zmod_nnreal_lem_17 S (aux_decl_377 hij) hb hU]
  congr 1
  funext ω α
  rw [eq_of_zmod_lem_213, eq_of_zmod_lem_213]
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [aux_decl_377]
  · simp [aux_decl_377, hx1]
  · simp [aux_decl_377, Ne.symm hij]

theorem eq_of_option_lem_75 (hij : i ≠ j) (α : Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) :
    aux_decl_377 hij (Equiv.swap none (some (.inr ())) α) = Equiv.swap i j (aux_decl_377 hij α) := by
  rcases α with _ | (⟨x, hx1, hx2⟩ | ⟨⟩)
  · simp [aux_decl_377]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    exact (Equiv.swap_apply_of_ne_of_ne hx1 hx2).symm
  · simp [aux_decl_377]

theorem aux_ne_zero_lem_392 {aux_sym_1872 : ℝ} {k : ℕ} (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (aux_sym_3898 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) :
    ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      (min 1 aux_sym_1872 ≤ μ ∧ μ ≤ aux_sym_1872) ∧ 2 * μ / k ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ := by
  intro m μ h
  obtain ⟨h1, h2, h3⟩ := aux_sym_3898 m μ h
  refine ⟨⟨?_, h1⟩, h2, h3⟩
  by_cases aux_sym_8999 : b i m μ = 0
  · have hj0 : b j m μ ≠ 0 := by
      intro hj0
      apply h
      simp [aux_sym_8999, hj0]
    exact (min_le_left _ _).trans (hsupp j m μ hj0).1.le
  · exact (min_le_left _ _).trans (hsupp i m μ aux_sym_8999).1.le

end ZmodPrimeNs5

theorem of_zmod_log_lem_17 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_step_19939 : 0 < aux_sym_1872) (E : I → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) :
    let x := zmodNnrealDef_33 S n b E i j
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, aux_sym_2804 (x s) ^ 2 = sumDef_93 p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumDef_93 p n b - 2 * N.card * nnrealFinsetSumDef_4 p n (b i) (b j) ≤
      aux_sym_2804 (aux_sym_312 p N (auxDef_1360 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (aux_sym_312 p N (auxDef_1360 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * aux_sym_1872 * T := by
  have h_step_24792 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ZmodPrimeNs5.aux_decl_377 hij)]; exact hcard
  have h := of_zmod_log_lem_2 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 aux_sym_1872) (hi := aux_sym_1872) ()
    (fun α => b (ZmodPrimeNs5.aux_decl_377 hij α)) N hW hT hn h_step_24792 (fun α => hb _) (fun α => aux_sym_6184 _) (fun α => hsupp _)
    hint h_step_45899 hk (ZmodPrimeNs5.aux_ne_zero_lem_392 b hsupp aux_sym_3898) (lt_min one_pos h_step_19939) (min_le_right _ _) le_rfl
    (fun α => E (ZmodPrimeNs5.aux_decl_377 hij α)) (ZmodPrimeNs5.aux_lem_11207 _ hE)
  have hnorm : sumDef_93 p n (fun α => b (ZmodPrimeNs5.aux_decl_377 hij α)) = sumDef_93 p n b := by
    unfold sumDef_93
    exact Fintype.sum_equiv (ZmodPrimeNs5.aux_decl_377 hij) _ _ fun _ => rfl
  dsimp only at h ⊢
  rw [ZmodPrimeNs5.of_zmod_lem_164 S b hij hb E hE, hnorm] at h
  exact h

theorem dist_nnreal_le_of_zmod_lem_2 (hW : auxDef_5356) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, AuxNs5949 n (b α)) (aux_sym_6184 : ∀ α m μ, (b α m μ : ℝ) ≤ aux_sym_1872)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_45899 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ aux_sym_1872 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    (h_step_19939 : 0 < aux_sym_1872) (E : I → aux_sym_1797 → ZMod (p ^ n)) (hE : AuxNs2909 fun ω α => E α ω) :
    dist (aux_sym_312 p N (auxDef_1360 (zmodNnrealDef_33 S n b E i j)) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.aux_decl_413 S n b fun ω α => E (Equiv.swap i j α) ω) ≤ 2 * aux_sym_1872 * T := by
  have h_step_24792 : (Fintype.card (Option ({x : I // x ≠ i ∧ x ≠ j} ⊕ Unit)) : ℝ) ≤ T := by
    rw [Fintype.card_congr (ZmodPrimeNs5.aux_decl_377 hij)]; exact hcard
  have h := dist_nnreal_le_of_zmod_lem_6 S (σ₀ := {x : I // x ≠ i ∧ x ≠ j}) (σ₁ := Unit) (lo := min 1 aux_sym_1872) (hi := aux_sym_1872) ()
    (fun α => b (ZmodPrimeNs5.aux_decl_377 hij α)) N hW hT hn h_step_24792 (fun α => hb _) (fun α => aux_sym_6184 _) (fun α => hsupp _)
    hint h_step_45899 hk (ZmodPrimeNs5.aux_ne_zero_lem_392 b hsupp aux_sym_3898) (lt_min one_pos h_step_19939) (min_le_right _ _) le_rfl
    (fun α => E (ZmodPrimeNs5.aux_decl_377 hij α)) (ZmodPrimeNs5.aux_lem_11207 _ hE)
  have h_step_12413 : (Cone.aux_decl_413 S n (fun α => b (ZmodPrimeNs5.aux_decl_377 hij α)) fun ω α =>
      E (ZmodPrimeNs5.aux_decl_377 hij (Equiv.swap none (some (.inr ())) α)) ω) =
      Cone.aux_decl_413 S n b fun ω α => E (Equiv.swap i j α) ω := by
    rw [← Cone.eq_of_zmod_nnreal_lem_17 S (ZmodPrimeNs5.aux_decl_377 hij) hb
      (ZmodPrimeNs5.aux_lem_11207 (Equiv.swap i j) hE)]
    congr 1
    funext ω α
    rw [ZmodPrimeNs5.eq_of_option_lem_75]
  rw [ZmodPrimeNs5.of_zmod_lem_164 S b hij hb E hE, h_step_12413] at h
  exact h

end aux_sym_9833.Field
