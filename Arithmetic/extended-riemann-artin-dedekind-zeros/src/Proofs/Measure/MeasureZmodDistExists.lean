module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDist28
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasurePrimeFilterLe12
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Finset.NnrealFinsetListMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

section Lemmas

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem aux_exists_lem_71 {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : aux_sym_1797 → Box fun a : σ' => q (d (Sum.inl a))} (hX : AuxNs2909 X) :
    ∃ U : aux_sym_1797 → Box (fun b : σ'' => q (d (Sum.inr b))), AuxNs2909 (aux_sym_352 X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := aux_lem_9289 (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, aux_sym_3104.2 ⟨hX, hU, hind.symm⟩⟩

private theorem aux_lem_4300 {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : AuxStruct302 w (Box q)} {e : ℝ}
    (h : aux_sym_7087 y y' e) : aux_sym_7087 (auxDef_7435 d y) (auxDef_7435 d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := aux_exists_lem_71 d hX
  have hV : AuxNs2909 fun o => aux_sym_9653 d (aux_sym_352 X U o) := aux_lem_24513 (aux_lem_8170 d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [aux_eq_lem_14559 _ X U hU, aux_eq_lem_14559 _ X U hU]
  exact (AuxNs57.dist_le_lem_256 _ _ _).trans (h _ hV)

private theorem eq_of_zmod_lem_100 {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, AuxStruct302 w (ZMod (q α)))
    (X : aux_sym_1797 → Box fun a : σ' => q (d (Sum.inl a))) (hX : AuxNs2909 X) :
    (auxDef_7435 d (AuxStruct302.aux_decl_151 F)).Y X = (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := aux_exists_lem_71 d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have h_step_36681 := aux_sym_3104.1 hU
  set V : aux_sym_1797 → Box q := fun o => aux_sym_9653 d (aux_sym_352 X U o) with h_step_49860
  have hV : AuxNs2909 V := aux_lem_24513 (aux_lem_8170 d) _ hU
  obtain ⟨aux_sym_5944, h_step_23585⟩ := aux_iff_lem_1763.1 (show AuxNs2909 fun ω α => V ω α from hV)
  have h_step_55273 : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [h_step_49860, aux_sym_9653, aux_sym_352]
  have h_step_36264 : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [h_step_49860, aux_sym_9653, aux_sym_352]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with h_step_5469
  have h_step_14239 : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (fun o => V o α) (x α) := fun α =>
    ⟨aux_lem_25551 w.A.prod ((F α).mean _ (aux_sym_5944 α)), (F α).fix _ (aux_sym_5944 α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := aux_mem_lem_1470 h_step_23585 h_step_14239
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let aux_sym_1682 : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map aux_sym_1682 := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map aux_sym_1682) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : aux_sym_4518 Finset.univ x =
      aux_sym_4518 Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ aux_sym_4518 Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, eq_of_finset_lem_24 hK hdisj (fun i _ => hxK i), eq_of_finset_lem_402 hK eK _ (fun i _ => hxK i),
      eq_of_finset_lem_402 hK aux_sym_1682 _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [h_step_5469]; rw [h_step_55273 a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [h_step_5469]; rw [h_step_36264 b]
  have h_step_15481 : aux_sym_34 X (aux_sym_4518 Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (aux_lem_5172 X).1.aux_sym_4518 fun a _ => ?_
    have hu : AuxNs2909 fun o => X o a := by have := aux_sym_5944 (d (Sum.inl a)); rwa [h_step_55273 a] at this
    rw [hA a]
    exact aux_sym_34.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have h_step_34098 : aux_sym_34 U (aux_sym_4518 Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (aux_lem_5172 U).1.aux_sym_4518 fun b _ => ?_
    have hu : AuxNs2909 fun o => U o b := by have := aux_sym_5944 (d (Sum.inr b)); rwa [h_step_36264 b] at this
    rw [hB b]
    exact aux_sym_34.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : AuxNs3846 (aux_sym_4518 Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (mem_of_finset_lem_69 hK _ fun b _ => hxK _)
  have h_step_27571 : (auxDef_7435 d (AuxStruct302.aux_decl_151 F)).Y X = aux_decl_921 X (aux_sym_4518 Finset.univ x) := by
    show (push _).Y X = _
    rw [aux_eq_lem_14559 _ X U hU]
    rfl
  rw [h_step_27571, hsplit, aux_sym_7494, aux_eq_lem_2134 h_step_36681.2.2.symm (fun ω ω' he => he) hNB h_step_34098 h_step_15481,
    AuxNs1721.aux_eq_lem_14152 h_step_15481]
  show _ = aux_sym_4518 Finset.univ _
  exact aux_eq_lem_11186 fun a _ => hA a

private theorem of_zmod_lem_258 {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, AuxStruct302 w (ZMod (Q α)))
    {y : AuxStruct302 w (Box q)} {δ : ℝ} (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 F) y δ) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))) (auxDef_7435 d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let aux_sym_1855 : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := aux_sym_9653 d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [aux_sym_9653]
        · simp [aux_sym_9653]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [aux_sym_9653] }
  have h1 := aux_lem_28672 h (aux_lem_8170 d (q := q))
  have h2 := aux_lem_17874 h1 aux_sym_1855
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => zmodDef_292 a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [zmodDef_292] using this
    · funext α
      simp [zmodDef_292]
  have h3 := aux_lem_15562 (h_step_36240 := zmodDef_292) hb (fun p r => by
    funext a
    simp [aux_sym_1855, aux_sym_9653, zmodDef_292]) h2
  have hn : aux_sym_7087 (push (aux_sym_254 aux_sym_1855 (AuxNs207.aux_lem_18682 aux_sym_1855) (AuxStruct302.aux_decl_151 F))) (AuxStruct302.aux_decl_151 fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (aux_sym_254 aux_sym_1855 (AuxNs207.aux_lem_18682 aux_sym_1855) (AuxStruct302.aux_decl_151 F))).Y X = (auxDef_7435 d (AuxStruct302.aux_decl_151 F)).Y X from rfl,
      eq_of_zmod_lem_100 d F X hX, dist_self]
  have h4 := aux_lem_9056 h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem of_nnreal_lem_178 {sc : AuxStruct286} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : AuxStruct302 w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (h_step_27322 : ∀ b, Nonempty (w.AuxNs3805 sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.AuxNs3805 sc (Q α) (p α), Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) y δ)
    (aux_sym_4436 : σ' → ℕ) [∀ a, NeZero (aux_sym_4436 a)] (hQ : ∀ a, Q (d (Sum.inl a)) = aux_sym_4436 a)
    (J' : ∀ a, w.AuxNs3805 sc (aux_sym_4436 a) (p (d (Sum.inl a)))) :
    Le zmodDef_292 (AuxStruct302.aux_decl_151 fun a => (J' a).toAuxStruct96.toAuxStruct302) (auxDef_7435 d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = aux_sym_4436 := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.AuxNs3805 sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (h_step_27322 b)
  let J := Equiv.piCongrLeft (fun α => w.AuxNs3805 sc (Q α) (p α)) d G
  have aux_sym_5952 : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := of_zmod_lem_258 d (fun α => (J α).toAuxStruct96.toAuxStruct302) (hA J)
  simp only [aux_sym_5952] at h
  exact h

private theorem aux_lem_4358 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (h_step_51167 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast hq
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log aux_sym_2439, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have aux_sym_5187 : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have h_step_48250 : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have aux_sym_7333 : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have aux_sym_4153 : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 aux_sym_7333, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 aux_sym_7333
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one aux_sym_7333.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem log_le_lem_170 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (aux_sym_4436 : σ' → ℕ)
    (h_step_31677 : ∀ a, 0 < aux_sym_4436 a)
    (h_step_21179 : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ aux_sym_4436 a ∧ lo ≤ Real.log (aux_sym_4436 a) ∧ Real.log (aux_sym_4436 a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = aux_sym_4436 a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose aux_sym_3956 h_step_17269 using fun b : σ'' =>
    aux_lem_4358 hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (h_step_51167 (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim aux_sym_4436 aux_sym_3956 (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_step_31677 a
    · simpa using (h_step_17269 b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using h_step_21179 a
    · simpa using (h_step_17269 b).2

private theorem sqrt_le_lem_44 {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have aux_sym_8090 : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ aux_sym_8090.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he aux_sym_8090.le
  linarith

end Lemmas

theorem log_sqrt_le_lem_63 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + h_step_27043) (o + 2 * h_step_27043) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = auxDef_7435 d s.y ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 σ' σ'' _ _ _ _ d hT _ hSup h_step_1921 _ _ _ _ hr hR _
    hD h_step_51167 aux_sym_9839 _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using aux_sym_9839
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_46762 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have h_step_52280 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.fld_2679
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.fld_1307
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), auxDef_7435 d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact log_lem_6 hr hR' hD' (aux_lem_9576 _ s.rat)
  · intro X hX
    have h1 := aux_lem_4300 d s.aux_sym_3679 X hX
    rw [eq_of_zmod_lem_100 d (fun α => (s.ζ α).toAuxStruct302) X hX] at h1
    exact h1.trans (sqrt_le_lem_44 h_step_52280 h_step_46762 ho ε)
  · intro δ hA Q' _ hQ' aux_sym_5417 J'
    obtain ⟨Q, h_step_17208, h_step_21179, hQ⟩ := log_le_lem_170 d hT.1 h_step_51167 hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (aux_sym_5417 a).1, (aux_sym_5417 a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(h_step_17208 α).ne'⟩
    have h_step_27322 : ∀ b, Nonempty (w.AuxNs3805 sc (Q (d (Sum.inr b))) (aux_sym_9581 h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (h_step_1921 (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.AuxNs3805 sc (Q α) (aux_sym_9581 h η P α),
        Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact aux_lem_29511 (of_nnreal_lem_178 d Q h_step_27322 hA' Q' h_step_21179 J') (sqrt_le_lem_44 h_step_52280 h_step_46762 ho δ)

end aux_sym_10207.aux_sym_5838
