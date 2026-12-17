module
public import Proofs.Measure.MeasurableMeasureTendstoLe4
public import Proofs.Measure.MeasureCoprimeTendstoDefs2
import Proofs.Measure.MeasurePrimeCoprime5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

private theorem aux_le_lem_5118 (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ auxDef_7463 n r ≤ 1 ∧ c * auxDef_7463 n r ≤ ε := by
  have hc : Tendsto (fun r => c * auxDef_7463 n r) atTop (𝓝 0) := by
    simpa using (tendsto_nhds_lem_172 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_nhds_lem_172 n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem aux_le_lem_5259 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, aux_sym_6589, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, aux_sym_6589, h₁, h₂⟩

private theorem aux_le_lem_4344 {m v T : ℝ} (hm : 0 ≤ m) (aux_sym_6589 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm aux_sym_6589.le, mul_assoc, ← Real.rpow_add aux_sym_6589]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm aux_sym_6589.le) h (by norm_num))
    (Real.rpow_nonneg aux_sym_6589.le _)

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
set_option linter.unusedVariables false in
theorem coprime_eventually_le_lem (hn : 0 < R.n) (d : aux_sym_2482 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.AuxNs408 (aux_sym_2745 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toAuxStruct239.AuxNs3, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.aux_sym_2064 d x - ε * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set S := ∑ k, aux_sym_2804 (AuxNs2171.aux_sym_165 W d k)
  set T := ∑ k, d.t k
  set q := √W.toAuxStruct239.aux_sym_619
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.aux_sym_2130 k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN aux_sym_6804 ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := aux_le_lem_5118 R.n (T * q) (half_pos hε)
  obtain ⟨v, aux_sym_6589, h_step_36671, h_step_3190⟩ := aux_le_lem_5259 S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, aux_sym_2510, h_step_9445⟩ := AuxNs2171.aux_lem_25526 W d hN aux_sym_6804 hr aux_sym_6589
  have he : 0 ≤ auxDef_7463 R.n r := by unfold auxDef_7463; positivity
  have h_step_27897 : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) aux_sym_6589.le
  have h_step_36126 : S + auxDef_7463 R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + auxDef_7463 R.n r * q) := by
          rw [AuxStruct239.AuxNs3.bound, aux_sym_2510]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (aux_le_lem_4344 (Nat.cast_nonneg _) aux_sym_6589 hm) (by norm_num))
            h_step_36126 (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg aux_sym_6589.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + auxDef_7463 R.n r * q) := by rw [aux_sym_2510]; ring
      _ ≤ T * (S + q) := mul_le_mul hm h_step_36126 (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (auxDef_7463 R.n r * q) ≤ ε := by
      have : T * (auxDef_7463 R.n r * q) = T * q * auxDef_7463 R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ aux_sym_2804 x)
    linarith [h_step_9445 x]

theorem aux_le_lem_779 (hn : 0 < R.n) (d : aux_sym_2482 R) (x : W.X) : W.aux_sym_2064 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.coprime_eventually_le_lem hn d
  have one : R.AuxNs408 (aux_sym_2745 fun _ => 1) := by
    have e : aux_sym_2745 (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact AuxNs6363.aux_lem_2524 1
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  have aux_sym_3679 : ∀ ε > 0, W.aux_sym_2064 d x ≤ W.D x + 2 * ε * aux_sym_2804 x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.fld_1070 τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * aux_sym_2804 x + 1 := by linarith
  have h := aux_sym_3679 (δ / (2 * aux_sym_2804 x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * aux_sym_2804 x + 1)) * aux_sym_2804 x ≤ δ := by
    rw [show 2 * (δ / (2 * aux_sym_2804 x + 1)) * aux_sym_2804 x = δ * (2 * aux_sym_2804 x) / (2 * aux_sym_2804 x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem sum_le_lem_107 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.AuxNs131 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.aux_decl_53 (z α)) (hu : R.aux_sym_3254 Z t) (x : W.X) :
    ∑ α, t α * aux_sym_6129 x (W.toAuxStruct239.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : aux_sym_2482 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, aux_sym_7739 := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, aux_sym_2130 := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      aux_sym_662 := fun k => by
        have aux_sym_5944 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.AuxNs212 (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [aux_sym_5944, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      aux_sym_9487 := fun α => α.2.trans_le (ht α.1).2
      aux_sym_4795 := fun Q hQ h_step_40429 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (h_step_40429 k).1)
          fun k => Or.inr (h_step_40429 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.toAuxStruct239.ζ 1 (Z k.1) := by
    intro k
    have aux_sym_5944 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [aux_sym_5944]
    exact W.toAuxStruct239.aux_eq_lem_7845 (AuxStruct239.AuxStruct302.aux_lem_28384 (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.aux_sym_2064 d x = ∑ α, t α * aux_sym_6129 x (W.toAuxStruct239.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ aux_sym_8036 =>
      lt_of_le_of_ne (ht α).1 fun h0 => aux_sym_8036 (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.aux_le_lem_779 hn d x

theorem sum_eq_of_nnreal_lem_15 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, aux_sym_127 R.n W.κ (fun j => w (α, j)) * R.aux_decl_53 (z α) := by
  refine le_antisymm (W.toAuxStruct239.sum_le_lem_60 h.aux_sym_10048 (AuxStruct239.AuxStruct302.aux_lem_28384 h).2 w) ?_
  have low := W.sum_le_lem_107 hn h.aux_sym_10048 (fun α => ⟨(h.2.1 α).aux_le_lem_8118.1, le_rfl⟩) h.aux_decl_215 (W.K Z w)
  calc ∑ α, aux_sym_127 R.n W.κ (fun j => w (α, j)) * R.aux_decl_53 (z α)
      = ∑ α, R.aux_decl_53 (z α) * aux_sym_6129 (W.K Z w) (W.toAuxStruct239.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.toAuxStruct239.aux_eq_lem_12457 (AuxStruct239.AuxStruct302.aux_lem_28384 h), mul_comm]
    _ ≤ _ := low

theorem aux_lem_26940 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) : W.toAuxStruct239.auxDef_6635 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := AuxStruct239.AuxStruct302.aux_lem_28384 hc
  refine W.toAuxStruct239.of_nnreal_lem_327 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.toAuxStruct239.eq_of_nnreal_lem_186 hF, ← W.toAuxStruct239.aux_eq_lem_10984 hF, W.sum_eq_of_nnreal_lem_15 hn hc, W.sum_eq_of_nnreal_lem_15 hn hc,
    W.sum_eq_of_nnreal_lem_15 hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [aux_sym_127, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end AuxNs2914

end aux_sym_4249.AuxNs1028
