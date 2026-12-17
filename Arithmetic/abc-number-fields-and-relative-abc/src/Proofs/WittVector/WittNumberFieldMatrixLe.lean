import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020
open aux_sym_5167.E.AuxStruct286 (nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem dist_log_le_lem_10 {A : AuxStruct6} {c : ℝ} (hL : AuxNs263 A c) {q : Nat.Primes} {p : A.X q}
    (hp : (A.aux_sym_68 q).aux_sym_10069 p = 0) {T T' : A.M.Sub Unit} (aux_sym_8921 : A.aux_sym_377 T' = A.aux_sym_377 T) :
    A.AuxNs3026 q p T - Real.log (q : ℕ) * (√(AuxStruct315.aux_decl_247 T T') * dist p AuxNs423.o) ≤ A.AuxNs3026 q p T' := by
  have h := (hL.twist.aux_sym_10973 q p p hp hp).2.2 T T'
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 h).2 aux_sym_5417
  rw [mul_sub] at hb
  simp only [AuxStruct6.AuxNs3026, aux_sym_8921]
  linarith

private theorem log_le_lem_546 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hN : K.AuxNs2514) {q : Nat.Primes}
    {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.aux_sym_5656 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by have := hN.aux_lt_lem_883 15; positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hδ
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have h_step_21241 : (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q : ℝ) ^ 7 := by rw [← pow_add]
  have h_step_46257 := (hN.aux_lt_lem_883 8).ne'
  have h_step_21577 := (hN.aux_lt_lem_883 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lam * K.J) :=
        mul_le_mul hs hr (mul_nonneg aux_sym_5417 hr0) (by have := hN.aux_lt_lem_883 15; positivity)
    _ = K.aux_sym_5656 7 * K.J := by
        rw [aux_sym_190.aux_sym_5656, aux_sym_190.lam, h_step_21241]
        field_simp

private theorem le_of_nnreal_lem_20 (aux_sym_8248 : AuxNs6771) {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ) (hN : K.AuxNs2514)
    (hS : AuxNs38 K dep τ) {T T' : A.M.Sub Unit} {U : auxDef_1434 K dep}
    (h : a.AuxNs915 T U (1 / (K.Q : ℝ) ^ 32) 3) (h' : a.AuxNs915 T' U (1 / (K.Q : ℝ) ^ 32) 3) :
    AuxStruct315.aux_decl_247 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := hN.aux_le_lem_7539 (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hd := (aux_sym_8248 a hN hS).2 T T' U _ _ 3 3 h h' hc
  have h_step_14821 : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    div_le_div_of_nonneg_left zero_le_one (hN.aux_lt_lem_883 32) (hN.aux_le_lem_42 (by norm_num))
  have h31 : 100 * (1 / (K.Q : ℝ) ^ 32) ≤ 1 / (K.Q : ℝ) ^ 31 :=
    hN.aux_le_lem_17 zero_le_one (by norm_num)
  have h_step_38790 : 1 / (K.Q : ℝ) ^ 31 ≤ 1 / (K.Q : ℝ) ^ 30 :=
    div_le_div_of_nonneg_left zero_le_one (hN.aux_lt_lem_883 30) (hN.aux_le_lem_42 (by norm_num))
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := (one_div_pos.2 (hN.aux_lt_lem_883 32)).le
  linarith

private theorem aux_le_lem_5535 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hN : K.AuxNs2514) :
    K.aux_sym_5656 4 * K.J + K.aux_sym_5656 7 * K.J + K.aux_sym_5656 10 * K.J ≤ K.aux_sym_5656 2 * K.J := by
  have h1 := hN.aux_le_lem_9100 (i := 4) (j := 7) (by norm_num)
  have h2 := hN.aux_le_lem_9100 (i := 7) (j := 10) (by norm_num)
  have h3 := hN.aux_le_lem_760 (i := 2) (j := 4) (by norm_num)
  have h4 := hN.aux_lt_lem_457 4
  have h := mul_le_mul_of_nonneg_right (show K.aux_sym_5656 4 + K.aux_sym_5656 7 + K.aux_sym_5656 10 ≤ K.aux_sym_5656 2 by linarith)
    hN.aux_lt_lem_956.le
  rw [add_mul, add_mul] at h
  exact h

theorem aux_lem_18453 : auxDef_3333 := by
  intro _ aux_sym_8248 aux_sym_5955 A n ι _ _ K dep τ a hN hS V z x hz hx h_step_49023
  obtain ⟨hxa, hW⟩ := hx
  have hb : ∀ β, x.s β ≤ 1 ∧ x.t β ≤ 1 := hW.1
  have hL := K.S.aux_sym_8186
  set l := V.aux_sym_5807 x.s x.t x.β
  set T₀ := (V.x x.s x.t).step l
  have h_step_55425 : -(K.aux_sym_5656 4 * K.J) ≤ A.AuxNs3026 a.q a.Λ T₀ := V.aux_sym_10867 _ _ _ hb
  have hadm : ∀ w, a.aux_sym_7570 w → expDef_79 K a.q a.aux_sym_9930 2 w := fun w hw l I => by
    have h1 := hw l I
    have hX : 0 ≤ ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by positivity
    push_cast at h1 ⊢
    linarith
  have h_step_46447 : a.aux_sym_7570 0 := fun i I => by
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  obtain ⟨hv1, -⟩ := aux_sym_5955 a hN hS V
  have aux_sym_3753 : ∀ T, A.aux_decl_657 (a.mv 0) T = T := fun T => by
    rw [a.aux_sym_4690]
    exact A.aux_sym_47.one Unit T
  have h_step_33896 : A.AuxNs457 T₀ := by
    have := (hv1 (a.mv 0) 0 x.s x.t l hW (a.fld_1858 0 (hadm 0 h_step_46447))).1.1
    rwa [aux_sym_3753] at this
  have hinv : ∀ g : aux_sym_4202, A.AuxNs3026 a.q (g • a.Λ) (A.aux_decl_657 g T₀) = A.AuxNs3026 a.q a.Λ T₀ :=
    fun g => (hL.twist.inv a.q g a.Λ).1 T₀ h_step_33896
  have aux_sym_8921 : ∀ g : aux_sym_4202, A.aux_sym_377 (A.aux_decl_657 g T₀) = A.aux_sym_377 T₀ := fun g => A.aux_eq_lem_4328 g h_step_33896
  have hvol : ∀ g : aux_sym_4202, (A.aux_sym_68 a.q).aux_sym_10069 (g • a.Λ) = 0 :=
    fun g => (A.aux_eq_lem_12039 a.q g a.Λ).1.trans a.aux_sym_10069
  have hsum := aux_le_lem_5535 hN
  have aux_sym_5952 := hN.aux_lt_lem_956
  have h_step_40939 := hN.aux_lt_lem_457 7
  have h_step_28178 := hN.aux_lt_lem_457 10
  have h_step_27170 := mul_pos h_step_28178 aux_sym_5952
  change -(K.aux_sym_5656 2 * K.J) ≤ A.AuxNs3026 a.q (a.mv z • a.Λ) (A.aux_decl_657 (a.mv x.y) T₀)
  rcases h_step_49023 with hy | ⟨hy, hst⟩ | ⟨h_step_18726, aux_sym_4595⟩
  · rw [hy, hinv]
    nlinarith
  · rw [hy, aux_sym_3753]
    have aux_sym_9572 := (hv1 (a.mv z) z x.s x.t l hW (a.fld_1858 z (hadm z hz))).2 hst
    have aux_sym_4786 := (hv1 (a.mv 0) 0 x.s x.t l hW (a.fld_1858 0 (hadm 0 h_step_46447))).2 hst
    rw [aux_sym_3753] at aux_sym_4786
    have hd : AuxStruct315.aux_decl_247 (A.aux_decl_657 (a.mv z) T₀) T₀ ≤ 1 / (K.Q : ℝ) ^ 30 :=
      le_of_nnreal_lem_20 aux_sym_8248 a hN hS aux_sym_9572 aux_sym_4786
    have hc := dist_log_le_lem_10 hL (hvol (a.mv z)) (T := A.aux_decl_657 (a.mv z) T₀) (T' := T₀)
      (aux_sym_8921 (a.mv z)).symm
    rw [hinv] at hc
    have hdist : dist (a.mv z • a.Λ) AuxNs423.o = dist a.Λ AuxNs423.o := by
      calc dist (a.mv z • a.Λ) AuxNs423.o = dist (a.mv z • a.Λ) (a.mv z • (AuxNs423.o : A.X a.q)) := by
            rw [(A.aux_eq_lem_12039 a.q (a.mv z) AuxNs423.o).2]
        _ = dist a.Λ AuxNs423.o := dist_smul _ _ _
    have hlip : Real.log (a.q : ℕ) * dist (a.mv z • a.Λ) AuxNs423.o ≤
        (K.Q : ℝ) ^ 8 * K.lam * K.J := by
      rw [hdist]
      exact a.aux_sym_10973
    have hm : Real.log (a.q : ℕ) * (√(AuxStruct315.aux_decl_247 (A.aux_decl_657 (a.mv z) T₀) T₀) *
        dist (a.mv z • a.Λ) AuxNs423.o) ≤ K.aux_sym_5656 7 * K.J := log_le_lem_546 hN hd dist_nonneg hlip
    clear hv1 aux_sym_9572 aux_sym_4786 hlip hdist hinv aux_sym_8921 hvol aux_sym_3753 h_step_33896
    linarith
  · rw [h_step_18726, a.aux_sym_4690, one_smul]
    obtain ⟨h, h_step_3438, hoff⟩ := a.small x.y aux_sym_4595
    have h_step_6216 := (hv1 h x.y x.s x.t l hW hoff).1
    have h_step_7668 := (hv1 (a.mv x.y) x.y x.s x.t l hW (a.fld_1858 x.y (hadm _ hxa))).1
    have hd : AuxStruct315.aux_decl_247 (A.aux_decl_657 h T₀) (A.aux_decl_657 (a.mv x.y) T₀) ≤ 1 / (K.Q : ℝ) ^ 30 :=
      le_of_nnreal_lem_20 aux_sym_8248 a hN hS h_step_6216 h_step_7668
    have hc := dist_log_le_lem_10 hL a.aux_sym_10069 (T := A.aux_decl_657 h T₀) (T' := A.aux_decl_657 (a.mv x.y) T₀)
      ((aux_sym_8921 (a.mv x.y)).trans (aux_sym_8921 h).symm)
    have hm := log_le_lem_546 hN hd dist_nonneg a.aux_sym_10973
    have aux_sym_4717 := (hL.twist.aux_sym_10973 a.q a.Λ (h • a.Λ) a.aux_sym_10069 (hvol h)).1 (A.aux_decl_657 h T₀)
    rw [hinv, dist_comm] at aux_sym_4717
    have h_step_27897 := (abs_le.1 aux_sym_4717).1
    clear hv1 h_step_6216 h_step_7668 hoff hinv aux_sym_8921 hvol aux_sym_3753 h_step_33896 aux_sym_4717
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

namespace AuxNs1229

theorem aux_eq_lem_6666 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.AuxStruct4) * K.val f := by
  simp only [aux_sym_190.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem aux_sym_4968 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_step_54612 : (0 : ℝ) < (Q' : ℝ) := (hK.aux_lt_lem_883 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.aux_lt_lem_956 (hK.aux_lt_lem_883 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_step_54612).2 h).trans (div_le_div_of_nonneg_left hK.aux_lt_lem_956.le (hK.aux_lt_lem_883 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.aux_le_lem_17 hK.aux_lt_lem_956.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end AuxNs1229

theorem aux_lem_15679 : auxDef_886 := by
  classical
  intro A T K a Q' M aux_sym_2516 y e hK hQ h_step_18955 hι hV
  have hN := hK.num
  have aux_sym_2439 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have aux_sym_5417 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.fld_2961 (Fin aux_sym_2516.length × T.ι) (fun p => y (aux_sym_2516.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul h_step_18955 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ aux_sym_2516 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ aux_sym_2516, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + aux_sym_2211 (y v l)) := by
    intro v aux_sym_6589 l
    have hs := (List.mem_iff_get.1 aux_sym_6589).choose_spec
    have := hc' ((List.mem_iff_get.1 aux_sym_6589).choose, l)
    simp only [hs] at this
    simp only [d, aux_sym_6589, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := AuxNs1229.aux_sym_4968 hN hQ aux_sym_2439 (e v l) (hV.adm v l).2
    by_cases aux_sym_6589 : v ∈ aux_sym_2516
    · exact ((hd v aux_sym_6589 l).2.2 I).trans hx
    · simp only [d, aux_sym_6589, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.aux_sym_9930 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.aux_sym_4537 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.aux_lt_lem_956.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.aux_sym_9930 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 aux_sym_5417
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.aux_sym_9930 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v aux_sym_6589 => ?_, fun v aux_sym_6589 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.aux_sym_9930 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg aux_sym_2439.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg aux_sym_2439.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases aux_sym_6589 : v ∈ aux_sym_2516
      · exact (hd v aux_sym_6589 l).2.1 hy
      · funext I
        simp only [d, aux_sym_6589, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v aux_sym_6589
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v aux_sym_6589 l).1
    rw [AuxNs1229.aux_eq_lem_6666, ← h1]
    push_cast
    ring

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

namespace AuxNs1627

variable {ι : Type} {dep : ι → ℕ}

def auxDef_4976 {R : Type} [One R] (u : ι → R) : AuxStruct196 dep → R
  | (_, false) => 1
  | (β, true) => u (G.aux_sym_788.aux_sym_73 β)

theorem aux_lem_28705 {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : AuxStruct196 dep) :
    IsUnit (auxDef_4976 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrix_lem_107 {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (AuxNs265 p))
    (c : σ → AuxNs265 p) (hc : ∀ α, IsUnit (c α)) (hw : AuxNs564 w) :
    AuxNs564 (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold AuxNs564
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end AuxNs1627

open AuxNs1627 in
theorem aux_lem_26688 : auxDef_11592 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => auxDef_4976 u α * P.2 (K.aux_sym_6674 (AuxStruct196 dep) α l),
    matrix_lem_107 _ _ (aux_lem_28705 hu) (((hR K).1 (AuxStruct196 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.aux_sym_53 dep y fun α l => auxDef_4976 u α * P.2 (K.aux_sym_6674 (AuxStruct196 dep) α l)) =
      Matrix.of fun α l => auxDef_4976 u α * P.2 (auxDef_5215 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.aux_sym_53, auxDef_5215, auxDef_4976, ← hy]
      ring
    · rfl
  simp only [auxDef_2123, aux_sym_4865, AuxNs218.aux_sym_283, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).aux_sym_5969.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (aux_lem_28705 hu))

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

private theorem aux_le_lem_3381 {n Q V U p r : ℕ} (hQ : 100 ≤ Q) (hV : 1 ≤ V) (hn : 0 < n)
    (hc : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    10000 ≤ U ∧ V ≤ U ∧ Q ≤ U ∧ r + 1 ≤ U := by
  have h_step_8187 : 1 ≤ Q := by omega
  have hB : 0 < (p + 1) ^ n * (r + 1) ^ n := by positivity
  have hA : Q ^ 100 * V ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_right _ hB
  have h_step_40367 : 0 < Q ^ 100 := by positivity
  have h_step_17920 : V ≤ Q ^ 100 * V := Nat.le_mul_of_pos_left _ h_step_40367
  have h_step_31429 : Q ^ 100 ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  have h_step_53575 : Q ≤ Q ^ 100 := le_self_pow h_step_8187 (by norm_num)
  have h2 : 100 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have h2' : Q ^ 2 ≤ Q ^ 100 := Nat.pow_le_pow_right h_step_8187 (by norm_num)
  have hr : r + 1 ≤ (r + 1) ^ n := le_self_pow (by omega) hn.ne'
  have h_step_16523 : (r + 1) ^ n ≤ (p + 1) ^ n * (r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
  have hAB : (p + 1) ^ n * (r + 1) ^ n ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  norm_num at h2
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem aux_le_lem_4756 {J u v x z : ℝ} (hu : 0 < u) (aux_sym_6589 : v ≤ u ^ 4) (aux_sym_5952 : 0 ≤ J)
    (hx : x ≤ z) (hz : z * u ^ 4 ≤ v * J) : x ≤ z ∧ z ≤ 2 * J ∧ z ≤ v * J / u ^ 4 := by
  have h_step_14865 : 0 < u ^ 4 := by positivity
  have h1 : z ≤ v * J / u ^ 4 := (le_div_iff₀ h_step_14865).2 hz
  have h2 : v * J / u ^ 4 ≤ J := by
    rw [div_le_iff₀ h_step_14865, mul_comm J]
    exact mul_le_mul_of_nonneg_right aux_sym_6589 aux_sym_5952
  exact ⟨hx, by linarith, h1⟩

private theorem aux_le_lem_9200 {W u x z z' : ℝ} {p : ℕ} (hx : 0 ≤ x) (hp₁ : 4 * u ^ 4 ≤ 2 ^ p)
    (hp₂ : 2 ^ p ≤ 8 * u ^ 4) (h_step_24323 : 8 * x * u ^ 4 ≤ z) (h_step_52143 : z ≤ W)
    (hlo : z / 2 ^ p ≤ z') (hhi : z' ≤ z / 2 ^ p + 6 * x) :
    x ≤ z' ∧ z' * u ^ 4 ≤ W := by
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hap : z / 2 ^ p * 2 ^ p = z := div_mul_cancel₀ z h2p.ne'
  have h_step_18726 : 0 ≤ z := le_trans (by positivity) h_step_24323
  have ha0 : 0 ≤ z / 2 ^ p := div_nonneg h_step_18726 h2p.le
  constructor
  · have h1 : x * 2 ^ p ≤ x * (8 * u ^ 4) := mul_le_mul_of_nonneg_left hp₂ hx
    have h2 : x * 2 ^ p ≤ z / 2 ^ p * 2 ^ p := by linarith
    have : x ≤ z / 2 ^ p := le_of_mul_le_mul_right h2 h2p
    linarith
  · have h1 : z / 2 ^ p * (4 * u ^ 4) ≤ z / 2 ^ p * 2 ^ p := mul_le_mul_of_nonneg_left hp₁ ha0
    have h2 : z' * u ^ 4 ≤ (z / 2 ^ p + 6 * x) * u ^ 4 :=
      mul_le_mul_of_nonneg_right hhi (by positivity)
    linarith

theorem aux_lem_14347 : auxDef_6492 := by
  intro hL F _ _ n Q V U p j₀ J t G hP
  obtain ⟨hQ, hn, h_step_16473, hV, hUt⟩ := hP.fld_374
  obtain ⟨hp₁, hp₂, -⟩ := hP.depth
  obtain ⟨aux_sym_5952, -, -, -⟩ := hP.size
  obtain ⟨-, hKW, -⟩ := hP.level
  obtain ⟨hU, hVU, h_step_7095, h_step_11437⟩ := aux_le_lem_3381 hQ (by omega) hn (hP.count G.r G.r_le)
  obtain ⟨hℓ, h_step_16932⟩ := G.weight
  have hu : (10000 : ℝ) ≤ U := by exact_mod_cast hU
  have hu0 : (0 : ℝ) < U := by linarith
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have h_step_22935 : (V : ℝ) ≤ U := by exact_mod_cast hVU
  have h_step_7537 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_step_13830 : (n : ℝ) ≤ U := by exact_mod_cast h_step_16473.trans h_step_7095
  have h_step_36076 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_step_11437
  have hP₁ : 4 * (U : ℝ) ^ 4 ≤ 2 ^ p := by exact_mod_cast hp₁
  have hP₂ : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hp₂
  have aux_sym_799 : (1 : ℝ) ≤ t := (one_le_pow₀ hu1).trans hUt
  have aux_sym_9572 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ aux_sym_799
  have hV4 : (V : ℝ) ≤ (U : ℝ) ^ 4 := h_step_22935.trans (le_self_pow₀ hu1 (by norm_num))
  have hK : 4 ≤ E.AuxNs6720.auxDef_154 n * 530 := by
    unfold E.AuxNs6720.auxDef_154
    omega
  have aux_sym_10873 : t ^ 4 ≤ J := (pow_le_pow_right₀ aux_sym_799 hK).trans hKW
  have h_step_4066 : 100 * (U : ℝ) ^ 5 ≤ t :=
    calc 100 * (U : ℝ) ^ 5 ≤ U * (U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (U : ℝ) ^ 6 := by ring
      _ ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
      _ ≤ t := hUt
  have h_step_36891 : t ≤ t ^ 2 := le_self_pow₀ aux_sym_799 (by norm_num)
  have aux_sym_10182 : 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ J :=
    calc 100 * (U : ℝ) ^ 5 * t ^ 2 ≤ t ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right (h_step_4066.trans h_step_36891) (sq_nonneg t)
      _ = t ^ 4 := by ring
      _ ≤ J := aux_sym_10873
  have h_step_35628 : 0 ≤ J := le_trans (by positivity) aux_sym_10182
  have h_step_16585 : J ≤ V * J := le_mul_of_one_le_left h_step_35628 (by linarith)
  have h_step_4175 : (U : ℝ) * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_step_13809 : (U : ℝ) ^ 4 * t ^ 2 ≤ (U : ℝ) ^ 5 * t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu1 (by norm_num)) (sq_nonneg t)
  have h_step_42022 : 0 ≤ (U : ℝ) ^ 4 * t ^ 2 := by positivity
  have hW : 8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J := by linarith
  have hstart : ∀ i ∈ Finset.range (G.r + 1),
      8 * t ^ 2 * (U : ℝ) ^ 4 ≤ V * J - (G.ℓ + 4 * t ^ 2) * i ∧
        V * J - (G.ℓ + 4 * t ^ 2) * i ≤ V * J := by
    intro i hi
    have hi' : (i : ℝ) ≤ G.r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hc0 : 0 ≤ G.ℓ + 4 * t ^ 2 := by positivity
    have h1 : (G.ℓ + 4 * t ^ 2) * i ≤ (G.ℓ + 4 * t ^ 2) * G.r :=
      mul_le_mul_of_nonneg_left hi' hc0
    have h2 : t ^ 2 * G.r ≤ t ^ 2 * U := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
    have h3 : 0 ≤ (G.ℓ + 4 * t ^ 2) * i := by positivity
    constructor <;> nlinarith
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only [finsetIUnionDef_4, Finset.mem_insert, Finset.mem_biUnion] at hz
    rcases hz with rfl | rfl | ⟨i, hi, hz'⟩
    · exact aux_le_lem_4756 hu0 hV4 h_step_35628 le_rfl (by linarith)
    · exact aux_le_lem_4756 hu0 hV4 h_step_35628 (by linarith) (by linarith)
    · obtain ⟨hlo, hhi⟩ := (hL (t ^ 2) p _ aux_sym_9572 (by linarith [hstart i hi])).2 z hz'
      obtain ⟨h1, h2⟩ := aux_le_lem_9200 (sq_nonneg t) hP₁ hP₂ (hstart i hi).1
        (hstart i hi).2 hlo hhi
      exact aux_le_lem_4756 hu0 hV4 h_step_35628 h1 h2
  · have hcard : (finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card ≤ 2 + U * (8 * U ^ 4) := by
      unfold finsetIUnionDef_4
      refine (Finset.card_insert_le _ _).trans ?_
      refine (Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans ?_
      have hb := Finset.card_biUnion_le_card_mul (Finset.range (G.r + 1))
        (fun i : ℕ => aux_sym_1884.aux_sym_10276 (t ^ 2) p (V * J - (G.ℓ + 4 * t ^ 2) * i)) (2 ^ p)
        fun i hi =>
        (hL (t ^ 2) p _ aux_sym_9572 (by linarith [hstart i hi])).1
      rw [Finset.card_range] at hb
      have hm : (G.r + 1) * 2 ^ p ≤ U * (8 * U ^ 4) := Nat.mul_le_mul h_step_11437 hp₂
      omega
    have h_step_24792 : ((finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card : ℝ) ≤ 2 + U * (8 * (U : ℝ) ^ 4) := by
      exact_mod_cast hcard
    have aux_sym_8200 : 100 * (n : ℝ) * (finsetIUnionDef_4 p G.r (V * J) G.ℓ t).card ≤
        100 * U * (2 + U * (8 * (U : ℝ) ^ 4)) :=
      mul_le_mul (by linarith) h_step_24792 (Nat.cast_nonneg _) (by positivity)
    have aux_sym_10106 : (U : ℝ) ≤ (U : ℝ) ^ 6 := le_self_pow₀ hu1 (by norm_num)
    have h7 : 1000 * (U : ℝ) ^ 6 ≤ (U : ℝ) ^ 7 :=
      calc 1000 * (U : ℝ) ^ 6 ≤ U * (U : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (U : ℝ) ^ 7 := by ring
    have h_step_14821 : (U : ℝ) ^ 7 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hu1 (by norm_num)
    have aux_sym_393 : t ≤ t ^ 3 := le_self_pow₀ aux_sym_799 (by norm_num)
    have e : 100 * (U : ℝ) * (2 + U * (8 * (U : ℝ) ^ 4)) = 200 * U + 800 * (U : ℝ) ^ 6 := by ring
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end
