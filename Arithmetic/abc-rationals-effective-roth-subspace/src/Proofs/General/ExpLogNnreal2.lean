import Proofs.Metric.ZmodDistExpDefs2
import Proofs.General.TraceCardEq
import Proofs.Finset.FinsetCardListIff2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167 aux_sym_5167.E
open aux_sym_5167.G (aux_sym_788)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_le_lem_5951)

def aux_sym_4433 {ι V : Type} (q : ℕ) (aux_sym_9930 : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) :
    ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (aux_sym_9930 l - e v l)

private theorem sum_le_lem_390 {β : Type*} (f : β → ℕ) (l : List β) (hf : ∀ b ∈ l, 1 ≤ f b) :
    l.length ≤ (l.map f).sum := by
  simpa using List.sum_le_sum (l := l) (f := fun _ => 1) (g := f) hf

theorem aux_le_lem_787 {A : aux_sym_279} {d : AuxNs273 A} {T : aux_sym_5167.AuxNs4834} {K : AuxNs3387 d
    T.n}
    {s : AuxNs4096.AuxStruct286} {m : ℕ} (hyp : AuxNs2484.AuxNs756 T s m) (hQ : K.Q = 100 * m ^ 3) :
    NnrealCardStruct K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
      ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
        ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q := by
  have hk := hyp.fld_151.card
  have hm : 0 < m := hk.2.2.trans_le hyp.aux_sym_5500
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    nlinarith [Nat.mul_le_mul_left (m * m) hm]
  have h_step_39428 : T.k ≤ K.Q := hyp.aux_sym_5500.trans ((Nat.le_mul_of_pos_right m hm).trans hmm)
  refine ⟨⟨hyp.fld_151.dep, hyp.aux_sym_10950, ?_⟩, ?_, fun r hr => ?_⟩
  · calc Fintype.card (aux_sym_788 T.dep) ≤ Fintype.card T.ι * T.n :=
          AuxNs2484.card_le_lem_239 T.dep T.n fun l => (hyp.fld_151.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans hyp.aux_sym_5500) (hk.2.1.trans hyp.aux_sym_5500)
      _ ≤ K.Q := hmm
  · calc T.rules.length ≤ (T.rules.map fun r => aux_decl_877 (r.K T.o)).sum :=
          sum_le_lem_390 _ _ fun r _ => aux_le_lem_5951 _
      _ ≤ T.k := hyp.fld_151.size
      _ ≤ K.Q := h_step_39428
  · have h_step_39066 := hyp.fld_151.rule r hr
    have hK := h_step_39066.2.1
    unfold AuxNs441.K at hK
    rw [aux_sym_7815.aux_lem_4021] at hK
    have hc : (AuxNs4792.c r.ω r.γ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k :=
      ((aux_sym_7815.aux_iff_lem_1905 _ _).1 hK.1).1
    have hS : (AuxNs4792.t r.z r.T r.θ : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k :=
      (aux_sym_7815.aux_iff_lem_1905 _ _).1 (by simpa only [AuxNs441.S] using h_step_39066.1)
    simp only [AuxNs4792.AuxNs149] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have h_step_12597 := h_step_39066.2.2 f hf
    have ht : (AuxNs4792.t T.o {f.ϖ} (f.g + r.θ) : aux_sym_5167.AuxNs4792 T.ι T.V).AuxNs149 T.k :=
      ((AuxNs2484.aux_lem_15161 T hyp.fld_151 r hr).2 f hf).2
    simp only [AuxNs4792.AuxNs149] at ht
    have h_step_35526 : (T.k : ℝ) ≤ K.Q := by exact_mod_cast h_step_39428
    refine ⟨h_step_12597.1, mul_nonneg h_step_12597.2 s.aux_sym_2120.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left hyp.aux_sym_9794 h_step_12597.2
      _ ≤ K.Q := by linarith [hS.2.1, ht.2.2]

theorem aux_eq_zero_lem_456 {A : aux_sym_279} {d : AuxNs273 A} (T : aux_sym_5167.AuxNs4834) {K : AuxNs3387 d T.n}
    (a : AuxNs97 K T.dep T.τ) (Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
    (h : K.AuxNs6394) (hQ' : K.Q ^ 12 ≤ Q') (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) :
    (∀ v l, e v l ≤ a.fld_2222 l) ∧ (∀ v, a.AuxNs331 (aux_sym_4433 a.q a.fld_2222 y e v)) ∧
      aux_sym_4433 a.q a.fld_2222 y e T.o = 0 ∧
      ∀ v ∈ T.small, expDef_76 K a.q a.fld_2222 (aux_sym_4433 a.q a.fld_2222 y e v) := by
  set q : ℝ := ((a.q : ℕ) : ℝ)
  set c : ℝ := Real.exp (K.J / (K.Q : ℝ) ^ 12)
  have hq : 1 < q := Nat.one_lt_cast.2 a.q.2.one_lt
  have aux_sym_2439 : 0 < q := one_pos.trans hq
  have hQR : (K.Q : ℝ) ^ 12 ≤ Q' := by exact_mod_cast hQ'
  have h_step_54612 : (0 : ℝ) < Q' := (h.aux_lt_lem_170 12).trans_le hQR
  have hy : ∀ v l, |(y v l : ℝ)| ≤ q ^ e v l * c := by
    intro v l
    have h1 : aux_sym_5167.aux_sym_17 (y v l) - e v l * Real.log q ≤ K.J / Q' := by
      rw [le_div_iff₀ h_step_54612]
      linarith [(aux_sym_6589.adm v l).2]
    have h2 : K.J / Q' ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left h.aux_lt_lem_956.le (h.aux_lt_lem_170 12) hQR
    calc |(y v l : ℝ)| ≤ max 1 |(y v l : ℝ)| := le_max_right _ _
      _ = Real.exp (aux_sym_5167.aux_sym_17 (y v l)) := by
          rw [aux_sym_5167.aux_sym_17, Real.exp_log (one_pos.trans_le (le_max_left _ _))]
      _ ≤ Real.exp (e v l * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
          Real.exp_le_exp.2 (by linarith)
      _ = q ^ e v l * c := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log aux_sym_2439]
  have he : ∀ v l, e v l ≤ a.fld_2222 l := by
    intro v l
    have h1 : (e v l : ℝ) * Real.log q ≤ (T.τ l - 1 / (T.k : ℝ)) * K.J := (aux_sym_6589.adm v l).1
    have h2 : (T.τ l : ℝ) * K.J ≤ a.fld_2222 l * Real.log q := (a.log_fld_34 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) h.aux_lt_lem_956.le
    have h3 : (e v l : ℝ) * Real.log q ≤ a.fld_2222 l * Real.log q := by linarith
    exact_mod_cast le_of_mul_le_mul_right h3 (Real.log_pos hq)
  refine ⟨he, fun v l => ?_, funext fun l => by simp [aux_sym_4433, aux_sym_6589.zero], fun v hs => ?_⟩
  · calc |((aux_sym_4433 a.q a.fld_2222 y e v l : ℤ) : ℝ)|
        = |(y v l : ℝ)| * q ^ (a.fld_2222 l - e v l) := by
          simp [aux_sym_4433, q, abs_mul]
      _ ≤ q ^ e v l * c * q ^ (a.fld_2222 l - e v l) := by gcongr; exact hy v l
      _ = q ^ a.fld_2222 l * c := by rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  · have h0 : e v = 0 := aux_sym_6589.small v hs
    exact ⟨y v, fun l => by simpa [h0] using hy v l, funext fun l => by simp [aux_sym_4433, h0]⟩

end aux_sym_4781.AuxStruct286
