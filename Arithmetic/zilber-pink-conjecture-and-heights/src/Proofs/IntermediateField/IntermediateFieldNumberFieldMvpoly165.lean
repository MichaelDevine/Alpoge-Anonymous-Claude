import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace106
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField

def AuxStruct21 (W : Finset ℕ → Prop) (n : ℕ) (b : ℝ) (𝒬 : Finset ℕ) : Prop :=
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ n ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ b ∧ ∀ s ∈ ℱ, W s
namespace AuxStruct21
variable {W W' : Finset ℕ → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : Finset ℕ}
theorem aux_sym_62 (h : W 𝒬) : AuxStruct21 W 1 0 𝒬 := ⟨{𝒬}, by simp, by simp, by simpa⟩
theorem aux_sym_256 (h : ∑ p ∈ 𝒬, Real.log p ≤ b) : AuxStruct21 W 0 b 𝒬 := ⟨∅, le_rfl, by simpa using h, by simp⟩
theorem mono (h : AuxStruct21 W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : AuxStruct21 W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, y.trans f, fun s a => w s (z s a)⟩
theorem aux_lem_9 {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (n : ι → ℕ) (b : ι → ℝ) (aux_sym_3389 : ∀ i, 0 ≤ b i) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → AuxStruct21 W (n i) (b i) s) : AuxStruct21 W (∑ i, n i) (∑ i, b i) 𝒬 := by
  classical
  choose F x y z using fun i => show AuxStruct21 W (n i) (b i) (𝒬.filter (R i)) from (𝒬.filter (R i)).eq_empty_or_nonempty.elim
    (fun e => (aux_sym_256 (by simpa [e] using aux_sym_3389 i)).mono (fun _ => id) (Nat.zero_le _) le_rfl)
    fun e => o i _ e fun p a => (Finset.mem_filter.1 a).2
  refine ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => x i),
    AuxNs334 (fun i p => p ∈ 𝒬.filter (R i) \ (F i).sup id) b _ (fun p a => ?_) fun i s a => (Finset.sum_le_sum_of_subset_of_nonneg a
      fun p _ _ => Real.log_natCast_nonneg p).trans (y i), fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
  obtain ⟨a, c⟩ := Finset.mem_sdiff.1 a
  exact (h p a).imp fun i d => Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, d⟩,
    fun e => c (Finset.sup_mono (f := id) (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) e)⟩
theorem card_of_finset_lem_3 {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (aux_sym_3389 : 0 ≤ b) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → AuxStruct21 W n b s) : AuxStruct21 W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  simpa using aux_lem_9 R (fun _ => n) (fun _ => b) (fun _ => aux_sym_3389) h o
theorem aux_lem_284 (R : ℕ → Prop) (aux_sym_3389 : 0 ≤ b) (aux_sym_8407 : 0 ≤ b') (o : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ 𝒬 ∧ R p) → ∑ p ∈ s, Real.log p ≤ b)
    (o' : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p ∈ 𝒬 ∧ ¬ R p) → AuxStruct21 W n b' s) : AuxStruct21 W n (b + b') 𝒬 := by
  simpa using aux_lem_9 (W := W) (𝒬 := 𝒬) (fun (t : Bool) p => cond t (p ∈ 𝒬 ∧ R p) (p ∈ 𝒬 ∧ ¬ R p)) (cond · 0 n) (cond · b b')
    (Bool.forall_bool.2 ⟨aux_sym_8407, aux_sym_3389⟩) (fun p a => (em (R p)).elim (fun r => ⟨true, a, r⟩) fun r => ⟨false, a, r⟩)
    (Bool.forall_bool.2 ⟨o', fun s _ a => aux_sym_256 (o s a)⟩)
theorem aux_lem_504 (h : AuxStruct21 W n b 𝒬) {B : ℝ} (aux_sym_9577 : 0 ≤ B) (w : ∀ s, W s → ∑ p ∈ s, Real.log p ≤ B) :
    ∑ p ∈ 𝒬, Real.log p ≤ b + n * B := by
  obtain ⟨F, x, y, z⟩ := h
  have l := fun {s t : Finset ℕ} (a : s ⊆ t) => Finset.sum_le_sum_of_subset_of_nonneg a fun p _ _ => Real.log_natCast_nonneg p
  have := AuxNs334 (ι := Option F) (fun i p => p ∈ i.elim (𝒬 \ F.sup id) (·.1)) (·.elim b fun _ => B) 𝒬 (fun p a => by
      by_cases c : p ∈ F.sup id
      exacts [let ⟨s, d, e⟩ := Finset.mem_sup.1 c; ⟨some ⟨s, d⟩, e⟩, ⟨none, Finset.mem_sdiff.2 ⟨a, c⟩⟩])
    (Option.forall.2 ⟨fun s a => (l a).trans y, fun t s a => (l a).trans (w _ (z _ t.2))⟩)
  simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 x) aux_sym_9577))
end AuxStruct21

variable {D : AuxStruct54} (C : D.AuxNs171) (ζ : ℂ) (m₀ m c : ℕ)
def aux_sym_995 (B : ℕ) (η : ℝ) (y : aux_sym_3583 D.n ℝ) (v : aux_sym_5046 D.n ℤ) (s : Finset ℕ) : Prop :=
  ∃ (I : AuxStruct7 C m) (x : _) (k' : AuxStruct297) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ aux_sym_6738 I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ B ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ B * (η + 1) ∧
    ∀ P', B ≤ P' → Is I P' y' ∧ algHomPrimeComplexDef I ζ m₀ c P' x y' v s w
variable {C ζ m₀ m c}
theorem aux_sym_995.mono {B B' c' : ℕ} {η : ℝ} {y v s} (h : aux_sym_995 C ζ m₀ m c B η y v s) (aux_sym_5940 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    aux_sym_995 C ζ m₀ m c' B' η y v s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, aux_sym_6438.trans e, aux_sym_6135.trans (by gcongr), fun P p => (aux_sym_1912 P (e.trans p)).imp_right fun g =>
    ⟨g.1, fun l Y Λ aux_sym_8407 aux_sym_6691 aux_sym_5404 => ?_⟩⟩
  obtain ⟨N, v', d1, d2, d3⟩ := g.2 l Y Λ aux_sym_8407 aux_sym_6691 aux_sym_5404
  exact ⟨N, v', d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
abbrev aux_sym_6957 (r : ℕ) (E : Type) := Bool ⊕ Bool ⊕ Bool × Fin r ⊕ Fin r ⊕ Finset (Fin r) ⊕ E
def auxDef_4425 {E : Type} (e : aux_sym_6957 (C.r 3) E ↪ Fin m) (c₀ : Fin (C.r 3)) (t : Bool) : AuxStruct7 C m :=
  ⟨e (.inl true), e (.inl false), fun j => e (.inr (.inl j)), fun j c => e (.inr (.inr (.inl (j, c)))),
    fun c => e (.inr (.inr (.inr (.inl c)))), fun T => e (.inr (.inr (.inr (.inr (.inl T))))), c₀, t⟩
theorem aux_sym_313 {E F : Type} [Zero F] (e : aux_sym_6957 (C.r 3) E ↪ Fin m) (c₀ t) (z ω : F) (χ : Bool → F) (u : Bool → Fin (C.r 3) → F)
    (ρ : Fin (C.r 3) → F) (μ : Finset (Fin (C.r 3)) → F) (ε : E → F) : ∃ y : Fin m → F, y (auxDef_4425 e c₀ t).z = z ∧ y (auxDef_4425 e c₀ t).ζ = ω ∧
    (∀ j, y ((auxDef_4425 e c₀ t).χ j) = χ j) ∧ (∀ j c, y ((auxDef_4425 e c₀ t).u j c) = u j c) ∧ (∀ c, y ((auxDef_4425 e c₀ t).ρ c) = ρ c) ∧
    (∀ T, y ((auxDef_4425 e c₀ t).μ T) = μ T) ∧ (∀ a, y (e (.inr (.inr (.inr (.inr (.inr a)))))) = ε a) ∧ ∀ W : F → Prop, W 0 → W z → W ω →
      (∀ j, W (χ j)) → (∀ j c, W (u j c)) → (∀ c, W (ρ c)) → (∀ T, W (μ T)) → (∀ a, W (ε a)) → ∀ i, W (y i) := by
  have h := e.injective.extend_apply (Sum.elim (cond · z ω) (Sum.elim χ (Sum.elim (fun p => u p.1 p.2) (Sum.elim ρ (Sum.elim μ ε))))) 0
  refine ⟨_, h _, h _, fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun W aux_sym_6643 aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648 h_step_39768 aux_sym_2875 aux_sym_4409 i => ?_⟩
  by_cases c : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := c
    rw [h]
    rcases j with (_ | _) | j | j | j | j | j
    exacts [aux_sym_2416, aux_sym_3055, aux_sym_9490 _, aux_sym_4648 _ _, h_step_39768 _, aux_sym_2875 _, aux_sym_4409 _]
  · rw [Function.extend_apply' _ _ _ c]; exact aux_sym_6643
theorem aux_lem_484 {k y η} (h : C.AuxNs211 k y η) {c₀} (n0 : C.θ 3 y c₀ ≠ 0) : ∃ s ∈ k, s ≠ 0 ∧ AuxNs677 η s ∧ ∀ c, AuxNs677 η (s * aux_sym_138 (C.θ 3) c₀ y c) := by
  obtain ⟨-, s, s0, h⟩ := h
  exact ⟨_, (h c₀).1, mul_ne_zero s0 n0, (h c₀).2, fun c => by rw [aux_sym_138, mul_assoc, mul_div_cancel₀ _ n0]; exact (h c).2⟩

theorem aux_lem_10727 : auxDef_3294 := by
  intro aux_sym_10256 aux_sym_5212 cls s1 s2 S aux_sym_1814 aux_sym_10448 aux_sym_6827 D
  obtain ⟨ζ, m₀, z, aux_sym_10448⟩ := aux_sym_10448 D
  choose m c sp using fun t => (show AuxNs2056 t by cases t; exacts [s2, s1]) D _ ζ z m₀ (aux_sym_1814 D)
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (aux_sym_6827 D) aux_sym_10448
  choose d hd using fun t => ((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow (c t)).add (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const 1)).add
    ((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow (c t)).mul ((((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow (c t)).mul (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6.pow (c t))).mul aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.aux_decl_6).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun aux_sym_1793 s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((aux_sym_10256 D U y (aux_sym_6671.L.aux_lem_4423 a1)).2.1 N).1 den
  have aux_sym_10678 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have aux_sym_7933 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have aux_sym_5940 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have aux_sym_3199 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := AuxNs334 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (aux_sym_9380 (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, AuxNs3849 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ AuxStruct27 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ aux_sym_9380 (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, aux_sym_1197, n⟩ := aux_sym_5212 k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, aux_sym_1197, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr aux_sym_3199 hk hq
    have hd := hd t P aux_sym_3199
    have aux_sym_4884 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd aux_sym_4884
    have aux_sym_3382 := Nat.mul_le_mul aux_sym_4884 aux_sym_4884
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P aux_sym_3382
    have aux_sym_8753 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos aux_sym_4884 (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have aux_sym_6486 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 aux_sym_4884
    have aux_sym_6643 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := AuxStruct21.aux_lem_504 (W := aux_sym_995 (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩
        refine ((he t I x k' y' U N _ v r w aux_sym_8407 (aux_sym_7089 _ aux_sym_8753).1 aux_sym_6691 ⟨a1, a2⟩ pr (aux_sym_3199.trans u1) (aux_sym_5404.trans aux_sym_8753)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (aux_sym_7089 _ aux_sym_8753).2).resolve_left fun h => aux_sym_1793 (aux_lem_9130 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have aux_sym_7858 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith

end aux_sym_6671.H.U
