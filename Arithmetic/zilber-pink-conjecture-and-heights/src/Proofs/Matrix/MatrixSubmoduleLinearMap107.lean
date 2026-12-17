import Proofs.NumberField.NumberFieldMatrixPrime3
import Proofs.MvPolynomial.MvpolyPolyPowerSeriesLe2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_5200
open Matrix MvPowerSeries aux_sym_4504 aux_sym_4504.aux_sym_6424 aux_sym_4504.aux_sym_5200
open W (aux_sym_1830)
open W.aux_sym_3091 (mono aux_sym_256 aux_sym_62 mul aux_sym_6061 aux_decl_100 aux_sym_378 aux_sym_6646 aux_sym_357)
open aux_sym_4729 (A aux_sym_6058)
open aux_sym_4729.AuxNs5718 (aux_lem_30738 aux_le_lem_3125 aux_mono_lem_137 aux_sym_373 aux_sym_1410 aux_sym_4 aux_sym_1134)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def aux_sym_5716 : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def aux_sym_2527 : ℕ := Fintype.card (Option α) * (aux_sym_5716 ρ (Option α) β + Fintype.card (Option α))
theorem matrix_complex_lem_42 : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, aux_sym_7169 B (M i j)) → (∀ i j, aux_sym_7169 B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, aux_sym_1830 (aux_sym_5716 ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [aux_sym_5716]
  set r := Fintype.card ρ with hr
  intro B M M' aux_sym_10729 h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_step_42966, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := aux_sym_6646 β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_step_42966, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, aux_sym_1830 (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v aux_sym_6589 => by
    induction aux_sym_6589 using Submodule.span_induction with
    | mem v aux_sym_6589 => exact h v aux_sym_6589
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => aux_sym_256⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, aux_sym_6589, e⟩ := row i
    have := aux_sym_378 (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (aux_sym_6589.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have aux_sym_6612 : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_10729 aux_sym_6612, mul_le_mul_of_nonneg_left aux_sym_10729 (mul_nonneg aux_sym_6612 aux_sym_6612)]
  · obtain ⟨v, aux_sym_6589, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, aux_sym_6589.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, h_step_7997, h_step_48764⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine h_step_7997 (sp S _ (fun v aux_sym_6589 => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, aux_sym_6589, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact h_step_48764.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem matrix_complex_iff_lem_3 : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, aux_sym_7169 B (M i j)) → (∀ i j, aux_sym_7169 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, aux_sym_7169 (aux_sym_2527 ρ α β * B) (x i) := by
  have h := matrix_complex_lem_42 ρ (Option α) β
  rw [aux_sym_2527]
  generalize aux_sym_5716 ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x aux_sym_10729 a b c i
  obtain ⟨L, l1, aux_sym_1247⟩ := h B M M' aux_sym_10729 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := aux_sym_357 (j := none) (aux_sym_6646 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((aux_sym_1247 _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine aux_lem_27985 ⟨_, v0, v2 none, (c v).1 ((aux_sym_1247 v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have aux_sym_6612 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_10729 (mul_nonneg aux_sym_6612 aux_sym_6612)]
variable {ρ α β}
theorem le_of_card_lem_27 {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : aux_sym_5716 ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [aux_sym_5716, Fintype.card_prod]
  nlinarith
end
theorem aux_le_lem_4993 (s : AuxStruct242) {d R : ℕ} (b : aux_sym_6058 R) (n : s.s.N ≤ R) (l : d ≤ R) :
    aux_sym_5716 (aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d) ≤ A 1 R ∧ aux_sym_2527 (aux_sym_4500 s d ⊕ aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, aux_sym_1252⟩ := aux_sym_4 b
  have c1 : Fintype.card (aux_sym_235 d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using aux_sym_1410 b (by omega) (by omega))
  have n1 := (aux_sym_373 b le_rfl (show 10 ≤ R ^ 3 by have := aux_sym_1134 b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans aux_sym_1252)
  clear aux_sym_1252
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (aux_sym_4500 s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have aux_sym_10146 : Fintype.card (Fin d × aux_sym_235 d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have aux_sym_10046 : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have aux_sym_4544 := le_of_card_lem_27 ((Fintype.card_sum (α := aux_sym_4500 s d) (β := aux_sym_4500 s d)).trans_le (by omega)) aux_sym_10046 aux_sym_10146
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((le_of_card_lem_27 c2 (by rw [Fintype.card_option] at aux_sym_10046; omega) aux_sym_10146).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul aux_sym_10046 (Nat.add_le_add aux_sym_4544 aux_sym_10046)).trans (by ring_nf; omega)).trans n1⟩
theorem aux_lem_5794 : aux_sym_4729.AuxNs5718.auxDef_13128 := fun s R b aux_sym_10448 hs => by
  have hc := fun d => aux_lem_30738 s d R b aux_sym_10448
  have hK := fun d => matrix_complex_lem_42 (aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d)
  have hK' := fun d => matrix_complex_iff_lem_3 (aux_sym_4500 s d ⊕ aux_sym_4500 s d) (Fin s.s.N) (Fin d × aux_sym_235 d)
  refine ⟨A 3 R, aux_mono_lem_137 R (by omega), fun X Λ q W Z aux_sym_5471 hq hW aux_sym_5944 h0 inj f hW' => ?_⟩
  have n1 := aux_le_lem_4993 s b aux_sym_10448.1 (d := aux_decl_102 s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans aux_sym_10448.1)
  have aux_sym_6544 : 2 * A 1 R ≤ A 3 R := (aux_le_lem_3125 1 R).trans (aux_mono_lem_137 R (by omega))
  have aux_sym_8729 : 1 ≤ X := by linarith
  have aux_sym_2926 : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [aux_sym_9569 aux_sym_5471 k (A 1 R), pow_le_pow_right₀ aux_sym_8729 h]
  have t1 := fun a c => aux_iff_lem_1665 (a := a) (c := c) hq hW (aux_lem_9001 aux_sym_5944) f
  have t2 := fun b => aux_iff_lem_346 (b := b) rfl aux_sym_5944 inj fun i => (h0 i).2
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := hc _ X W aux_sym_5471 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, aux_sym_1247⟩ := hK _ _ _ _ (one_le_pow₀ aux_sym_8729) aux_sym_3055 aux_sym_2416
    refine ⟨L, fun i j => aux_lem_8869 (mono (l1 i j) (aux_sym_2926 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← aux_sym_1247, ← aux_iff_lem_190, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_of_complex_lem_41 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := hc _ X Z aux_sym_5471 hZ'
  have q0 : aux_sym_7169 (X ^ A 1 R) 0 := aux_lem_8869 aux_sym_256 (by positivity)
  refine aux_lem_27985 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ aux_sym_8729) ?_ ?_ (fun u => ?_) i) (aux_sym_2926 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [aux_sym_3055 _ _, q0, q0, aux_sym_7014 _ _]
  · rintro (r | r) a
    exacts [aux_sym_2416 _ _, aux_sym_619 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← aux_iff_lem_190]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => aux_sym_597 rfl aux_sym_5944 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_of_complex_lem_41 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end aux_sym_6671.aux_sym_5162.aux_sym_5200
