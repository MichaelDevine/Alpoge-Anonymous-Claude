import Proofs.General.ExpLogNnreal2
import Proofs.Metric.DistLogNnrealLe10
import Proofs.General.ExpLogNnrealEq2
import Proofs.Metric.ZmodDistExpLe2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_5167 aux_sym_5167.E
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem log_eq_lem_77 (x : ℤ) : aux_sym_5167.aux_sym_17 x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_5167.aux_sym_17]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [aux_sym_5167.aux_sym_17, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem list_sum_eq_lem_4 {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← list_sum_eq_lem_4 F l]
    simp

private theorem aux_le_lem_6099 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n} {m : ℕ}
    (h : K.AuxNs6394) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.auxDef_10380 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.auxDef_5095 * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.auxDef_5095 * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.fld_374
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.aux_le_lem_8645.1
  have aux_sym_6910 := h.aux_le_lem_4513
  have aux_sym_5952 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.aux_le_lem_5181 (by norm_num : 2 < 60)).trans h.aux_sym_1946
  have h_step_37700 : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have h_step_35628 := h.aux_lt_lem_956
  have h_step_21542 : 57 / 100 * (K.auxDef_482 * K.J) ≤ K.auxDef_5095 * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ h_step_35628.le
  rw [h_step_37700] at aux_sym_5952
  rw [AuxNs3387.aux_eq_lem_1283, h_step_37700, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.auxDef_482 / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.auxDef_482 * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem sum_le_lem_393 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_step_15726 E ε : ℝ}
    (hσ : 0 < σ) (aux_sym_5952 : 0 < J) (aux_sym_10106 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_step_15726 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_step_15726 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ aux_sym_5952
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at aux_sym_10106
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem AuxNs97.AuxNs117.eval_exists_lem {A : aux_sym_279} {d : AuxNs273 A} (T : aux_sym_5167.AuxNs4834)
    {K : AuxNs3387 d T.n} {a : AuxNs97 K T.dep T.τ} (V : a.AuxNs117) (s :
        AuxNs4096.AuxStruct286)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.AuxNs1447)
    (hyp : AuxNs2484.AuxNs756 T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (aux_sym_6589 : LogStruct3 T Q' K.J a.q y e) (h_step_2240 : ∀ r ∈ T.rules, a.distLogNnrealDef_6 r.ω) :
    ∃ L : AuxNs2484.AuxNs1676 T s m (fun v l => aux_sym_5167.aux_sym_17 (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : aux_sym_7815 (AuxNs2484.AuxNs1992 T), AuxStruct315.val (x.eval L.value) =
        AuxStruct315.val ((x.map (G.AuxNs470.map fun v : AuxNs2484.auxDef_2091 T =>
          aux_sym_4433 a.q a.fld_2222 y e v.1)).eval V.auxDef_2123) := by
  have hU := h.aux_sym_3841
  obtain ⟨hs, -, h_step_21135⟩ := aux_le_lem_787 (K := K) hyp hQ
  obtain ⟨-, hadm, hz, h_step_41736⟩ := aux_eq_zero_lem_456 T a Q' y e hU hQ' aux_sym_6589
  obtain ⟨h_step_1806, h_step_12180⟩ := aux_le_lem_6099 hU hQ
  have hc : 0 < K.auxDef_5095 * K.J := mul_pos hU.aux_lt_lem_815 hU.aux_lt_lem_956
  have hε : 0 ≤ K.auxDef_10380 2 * K.J := mul_nonneg (hU.aux_lt_lem_1327 2).le hU.aux_lt_lem_956.le
  set aux_sym_2072 : AuxNs2484.AuxNs1992 T → G.AuxNs470 T.dep (T.ι → ℤ) :=
    G.AuxNs470.map fun v : AuxNs2484.auxDef_2091 T => aux_sym_4433 a.q a.fld_2222 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (aux_sym_4433 a.q a.fld_2222 y e)
  have aux_sym_2202 : ∀ o, a.AuxNs331 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have h_step_33896 : ∀ x : aux_sym_7815 (AuxNs2484.AuxNs1992 T), A.AuxNs457 (x.eval
      fun b => V.auxDef_2123 (aux_sym_2072 b)) := by
    intro x
    induction x with
    | atom b => exact aux_sym_279.aux_lem_15512 _ ((V.fld_1060 _ _).2 _)
    | sup x x' ih ih' => exact aux_sym_279.aux_lem_28282 ih ih'
    | inf x x' ih ih' => exact aux_sym_279.aux_lem_2807 ih ih'
  have h_step_6258 : ∀ {b}, AuxNs2484.AuxNs1992.AuxNs331 T m b → a.auxDef_10619 (aux_sym_2072 b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have h_step_5102 : ∀ {x : aux_sym_7815 (AuxNs2484.AuxNs1992 T)}, x.AuxNs366 (AuxNs2484.AuxNs1992.AuxNs331 T m)
      → (x.map aux_sym_2072).AuxNs366 a.auxDef_10619 :=
    fun hx => aux_sym_7815.AuxNs366.aux_decl_5 (q' := a.auxDef_10619) (g := fun b => aux_sym_7815.atom (aux_sym_2072 b)) (fun _ hb => h_step_6258 hb) hx
  have aux_sym_6647 : ∀ s t β, aux_sym_2072 ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.AuxNs470.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.AuxNs470 T.dep (T.ι → ℤ))) hz
  have aux_sym_4200 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.auxDef_5095 := fun r hr f hf =>
    mul_nonneg ((h_step_21135 r hr).2 f hf).2.1 hU.aux_lt_lem_815.le
  have h_step_22107 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((aux_sym_6589.aux_sym_734 r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.auxDef_2123 (aux_sym_2072 b)
    slope := fun o S => a.auxDef_9464 (pt o) S / (K.auxDef_5095 * K.J)
    fld_1099 := fun S S' => AuxNs4466.logDef_102 A a.q S S' / (K.auxDef_5095 * K.J)
    fld_368 := fun r f S S' =>
      AuxNs4896.aux_sym_10995 A (y r.z f.ϖ).natAbs (f.g * s.N * K.auxDef_5095) S S' /
          (K.auxDef_5095 * K.J)
    eval_fld :=
        fun x x' => div_nonneg (AuxNs4466.aux_lem_27171.fld_2569 A d a.q a.Λ _ _ (h_step_33896 x)
          (h_step_33896 x')).1 hc.le
    fld_2342 := fun r hr f hf S S' => by
      have h1 := (AuxNs4896.aux_lem_22433.1 A (y r.z f.ϖ).natAbs _ S S' (aux_sym_4200 r hr f hf)).2
      rw [div_le_iff₀ hc, log_eq_lem_77]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.aux_lt_lem_956.ne']
    fld_1292 := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (AuxNs4896.aux_lem_22433.2.1 A _ _ S S' S'' (aux_sym_4200 r hr f hf))
          hc.le
    fld_2329 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((AuxNs4466.aux_lem_27171.aux_sym_10995 A d a.q _ _ (h_step_33896 x)
          (h_step_33896 x')).2.1 _ _ S
        (aux_sym_4200 r hr f hf) (h_step_22107 r hr f hf)).1 hc.le
    fld_1195 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((AuxNs4466.aux_lem_27171.aux_sym_10995 A d a.q _ _ (h_step_33896 x)
          (h_step_33896 x')).2.1 _ _ S
        (aux_sym_4200 r hr f hf) (h_step_22107 r hr f hf)).2 hc.le
    aux_sym_2127 := fun o x hx hw => by
      have h1 := V.eval_le_lem_3 hU hs (pt o) (x.map aux_sym_2072) (aux_sym_2202 o) (h_step_5102 hx)
        (by rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]; omega)
      rw [aux_sym_7815.eval_eq_lem_5] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    fld_1729 := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (AuxNs4466.aux_lem_27171.fld_2569 A d a.q (a.move (pt o) • a.Λ) _ _ (h_step_33896 x) (h_step_33896
            x')).2 hc.le
      have h4 : 4 / (K.auxDef_5095 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 h_step_12180
      simp only [add_div] at h1
      simp only [AuxNs97.auxDef_9464]
      linarith
    fld_1616 := fun o b hb hf => by
      have h_step_49023 : (aux_sym_2072 b).y = pt o ∨ ((aux_sym_2072 b).y = 0 ∧ (aux_sym_2072 b).s ≤ (aux_sym_2072 b).t) ∨
          (pt o = 0 ∧ expDef_76 K a.q a.fld_2222 (aux_sym_2072 b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, h_step_41736 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ AuxNs2484.AuxNs1992.AuxNs177 T b) with h1 | ⟨h0, hst⟩
          · left
            change aux_sym_4433 a.q a.fld_2222 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change aux_sym_4433 a.q a.fld_2222 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.aux_le_lem_8009 hU hs (pt o) (aux_sym_2072 b) (aux_sym_2202 o) (h_step_6258 hb) h_step_49023
      rw [le_div_iff₀ hc]
      linarith
    fld_1755 := fun r hr f hf => by
      obtain ⟨h_step_32633, hg0, h_step_16691⟩ := (h_step_21135 r hr).2 f hf
      have hpos := ((aux_sym_6589.aux_sym_734 r hr).1 f hf).1
      have h1 := V.aux_le_lem_8575 h hs (aux_sym_4433 a.q a.fld_2222 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.aux_sym_5 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) h_step_32633
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 h_step_16691
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : aux_sym_2072 (G.AuxStruct286.aux_sym_3679 T.dep s (0 : AuxNs2484.auxDef_2091 T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.aux_sym_5 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨aux_sym_4433 a.q a.fld_2222 y e T.o,
          fun β => if G.aux_sym_788.aux_sym_73 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.aux_sym_5 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.AuxNs470 T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ h_step_26491 => by
      obtain ⟨hω, -⟩ := h_step_21135 r hr
      have hw' : aux_decl_877 (x.map aux_sym_2072) + aux_decl_877 (x'.map aux_sym_2072) ≤ K.Q := by
        rw [AuxNs4096.AuxNs5507.aux_eq_lem_15621, AuxNs4096.AuxNs5507.aux_eq_lem_15621, hQ]
        omega
      have h_step_50155 : ∀ l, r.ω l ≠ T.τ l → aux_sym_4433 a.q a.fld_2222 y e r.z l = 0 :=
          fun l hl => by
        rcases aux_sym_6589.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [aux_sym_4433, h0, zero_mul]
      have hL := V.aux_le_lem_4832 hU hs (aux_sym_4433 a.q a.fld_2222 y e r.z) r.ω (r.γ * s.N)
          (x.map aux_sym_2072)
        (x'.map aux_sym_2072) (hadm r.z) (h_step_2240 r hr) hω h_step_50155 (h_step_5102 hx) (h_step_5102 hx') hw'
        (fun β => by rw [aux_sym_7815.eval_eq_lem_5, ← aux_sym_6647]; exact hβ β)
        (by rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5, ← aux_sym_6647]; exact h_step_26491)
      rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have h_step_38512 := (aux_sym_6589.aux_sym_734 r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_step_38512 i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_step_38512 j i j.2 i.2 h1))
      have aux_sym_10106 := (AuxNs4466.aux_lem_27171.aux_sym_10995 A d a.q _ _ (h_step_33896 x) (h_step_33896 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.auxDef_5095)
        (fun i => aux_sym_4200 r hr _ (List.getElem_mem i.2)) (fun i => h_step_22107 r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← log_eq_lem_77] at aux_sym_10106
      have key := sum_le_lem_393 (κ := Fin r.pl.length)
          (fun i => aux_sym_5167.aux_sym_17 (y r.z r.pl[i].ϖ))
        (fun i => AuxNs4896.aux_sym_10995 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.auxDef_5095)
          (x.eval fun b => V.auxDef_2123 (aux_sym_2072 b)) (x'.eval fun b => V.auxDef_2123 (aux_sym_2072 b)))
        (fun i => r.pl[i].g * s.N) hU.aux_lt_lem_815 hU.aux_lt_lem_956
        (R := AuxStruct315.rel (x.eval fun b => V.auxDef_2123 (aux_sym_2072 b))
          (x'.eval fun b => V.auxDef_2123 (aux_sym_2072 b)))
        aux_sym_10106 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [h_step_1806, hε])
      rw [← list_sum_eq_lem_4, ← list_sum_eq_lem_4]
      exact key }, fun x => congrArg AuxStruct315.val (aux_sym_7815.eval_eq_lem_5 V.auxDef_2123 aux_sym_2072 x).symm⟩

end aux_sym_4781.AuxStruct286
