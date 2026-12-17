module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureMatrixDetEqZero5
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Measure.MeasureMatrixDetLe10
public import Proofs.Measure.MeasureZmodNnrealLe9
public import Proofs.Measure.MeasureAlgHomZmodLe2
public import Proofs.Measure.MeasureZmodExp6
public import Proofs.Measure.MeasureDistNnreal16
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.ZMod.RingHomZmodCard
import Proofs.Measure.MeasureIntegralFilterMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.aux_sym_6449

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zmodDef_4 (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.aux_sym_4055 a Q)) : ZMod (e.aux_sym_4055 a Q (e.up ())) :=
  X' (e.up ())

theorem aux_lem_19488 (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) : AuxNs234 (e.zmodDef_4 (Q := Q) a) := by
  exact RingHomZmodNs5.aux_lem_12811 (Q := e.aux_sym_4055 a Q) (e.up ())

def zmodDef_274 (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.aux_sym_4055 a Q)) : ZMod (Q (e.lo ())) :=
  ((e.auxDef_2378 a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem aux_lem_32640 (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q) : AuxNs234 (e.zmodDef_274 (Q := Q) a) := by
  exact RingHomZmodNs5.aux_lem_18844 e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem zmod_dist_ne_zero_lem_6 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (e : aux_sym_6449 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (ha : e.AuxNs1035 a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (aux_sym_2169 : w.AuxNs3805 sc (e.aux_sym_4055 a Q (e.up ())) X) (h_step_42737 : w.AuxNs3805 sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.AuxNs6603 (1 / 8) (fun P =>
      ∀ E₁ E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (aux_sym_352 E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P)) → ((a : ℕ) : aux_sym_7243 P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : aux_sym_7243 P) ≠ 0) →
        ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
            t • (w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.aux_decl_194 P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • aux_sym_10283 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
              ((((wi : ℤ) : aux_sym_7243 P) + ((a : ℕ) : aux_sym_7243 P)⁻¹ : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
            (w.aux_decl_194 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.aux_decl_194 P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      aux_sym_7087 (aux_sym_254 (e.ex a wi) (e.aux_lem_5235 ha wi)
          (aux_sym_5632 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)))
        (add (aux_sym_254 (e.zmodDef_4 a) (e.aux_lem_19488 ha) aux_sym_2169.toAuxStruct96.toAuxStruct302)
          (aux_sym_254 (e.zmodDef_274 a) (e.aux_lem_32640 ha) h_step_42737.toAuxStruct96.toAuxStruct302))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha aux_sym_2090 k ν hν aux_sym_9068 h_step_33949 Hn h_step_11153 wi hw0 hwH hoff h_step_39491 hQ t ht hΛ R hR st J aux_sym_7779 sY aux_sym_2169 h_step_42737 δ₀
    hyp he X' hX'
  open AuxNs4733 in
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have aux_sym_799 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h_step_12154 : 0 < t := lt_of_lt_of_le one_pos ht
  have aux_sym_6142 : 0 < k := by omega
  have aux_sym_4153 : 1 ≤ a := ha.1
  have h_step_6656 : 1 ≤ Hn := le_trans (by exact_mod_cast (h_step_11153 ⟨0, aux_sym_6142⟩).1) (h_step_11153 ⟨0, aux_sym_6142⟩).2
  have h_step_51316 : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_5187 : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) h_step_51316)
  obtain ⟨h_step_12446, -, -, h_step_50202⟩ := aux_decl_373 hT h_step_41943 aux_sym_799 hΛ
  set aux_sym_3073 : aux_sym_1797 → Box Q := fun o => e.ex a wi (X' o) with h_step_50777
  have h_step_12402 : AuxNs2909 aux_sym_3073 := aux_lem_24513 (e.aux_lem_5235 ha wi) X' hX'
  obtain ⟨h_step_13527, aux_sym_8976, h_step_3873, h_step_49203⟩ := zmod_le_lem_39 e ha aux_sym_2090 hw0 h_step_6656 hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → AuxStruct302 w (Box Q) := fun v =>
    aux_sym_254 (e.aux_sym_4519 (ν v)) (e.aux_lem_9120 (ν v)) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) with h_step_4499
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_step_23029
  have aux_sym_2202 : auxDef_4804 ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [h_step_23029]; ring⟩,
      fun v h => hoff v (by simp only [h_step_23029] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have h_step_19468 : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos aux_sym_4786 2]
  have h_step_5785 : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have h_step_52368 : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with h_step_41229
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have h_step_34666 : ∀ {h_step_24266 h_step_1566 : ℕ} [NeZero h_step_24266] [NeZero h_step_1566] {a' c' : ℕ → ℝ → ℝ≥0} (aux_sym_6957 : w.AuxNs3805 sc h_step_24266 a')
      (aux_sym_3313 : w.AuxNs3805 sc h_step_1566 c') {B : aux_sym_1797 → ZMod h_step_24266} {V : aux_sym_1797 → ZMod h_step_1566}, AuxNs2909 B → AuxNs2909 V →
      w.aux_sym_49 (aux_sym_6957.Y B ⊞₂ aux_sym_3313.Y V) R₁ D₁ o := by
    intro h_step_24266 h_step_1566 _ _ a' c' aux_sym_6957 aux_sym_3313 B V hB hV
    exact log_lem_25 sc.ω h_step_5785 h_step_52368 h_step_52368 h_step_52368 h_step_52368 (h_step_12446.trans' (by rw [hS₁])) (aux_sym_6957.approx _ hB) (aux_sym_3313.approx _ hV)
  have aux_sym_9320 : ∀ X : aux_sym_1797 → Box Q, AuxNs2909 X → ∀ v, w.aux_sym_49 ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [h_step_4499, aux_lem_8906 e J (ν v) X]
    exact h_step_34666 (J _) (J _) (aux_lem_25377 (aux_lem_24513 (e.aux_lem_9120 (ν v)) X hX) _)
      (aux_lem_25377 hX _)
  have h_step_26796 : 0 < S₁ := by linarith
  have h_step_27490 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have h_step_56084 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have h_step_16619 : 0 ≤ 1 / S₁ := by positivity
  have h_step_6475 : 0 ≤ o := by rw [ho]; linarith
  have h_step_8059 : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have h_step_6791 : o ≤ 1 := by linarith
  have h_step_43757 : 1 ≤ R₁ := by rw [hR₁]; linarith
  have h_step_47383 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_step_46862 : 0 ≤ D₁ := by
    rw [h_step_41229]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) h_step_47383
    linarith
  have h_step_47436 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have h_step_27509 : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have h_step_1575 : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have h_step_44597 : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left h_step_47436 (by positivity)
    linarith
  have h_step_2299 : ∀ v, AuxNs5581 (z v) ((R₀ : ℝ) / t) o := by
    intro v Z aux_sym_5944
    obtain ⟨u, hu, hdu⟩ := aux_sym_9320 Z aux_sym_5944 v
    refine ⟨u, aux_sym_740.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) h_step_6475
    linarith
  have h_step_202 := of_nnreal_lem_19 hν aux_sym_2202 aux_sym_6142 h_step_12154 h_step_44597 z h_step_2299 aux_sym_3073 h_step_12402
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast aux_sym_9068) h_step_33949
  have h_step_47965 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_23408 : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have h_step_73 : 100 * u ≤ sc.T := by
    rw [← h_step_47965, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right h_step_23408 (by linarith : (0 : ℝ) ≤ u); linarith
  have h_step_42454 : (k : ℝ) ≤ sc.T := by linarith
  set aux_sym_5587 : ℝ := 3 * Hn with h_step_2822
  have h_step_10039 : 1 ≤ aux_sym_5587 := by rw [h_step_2822]; linarith
  have h_step_31597 : ∀ v, |(ν v : ℝ)| ≤ aux_sym_5587 := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(h_step_11153 v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, h_step_2822]; linarith [(h_step_11153 v).2]
  have h_step_17757 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h_step_23504 : Real.log aux_sym_5587 ≤ sc.T := by
    rw [h_step_2822, Real.log_mul (by norm_num) (by linarith)]; linarith
  have h_step_27701 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have h_step_24842 : (1 : ℝ) ≤ a := by exact_mod_cast aux_sym_4153
  have h_step_56034 : (a : ℝ) ≤ 2 := by exact_mod_cast aux_sym_2090
  have h_step_55626 : |(pt.1 : ℝ)| ≤ aux_sym_5587 ∧ |(pt.2 : ℝ)| ≤ aux_sym_5587 := by
    have h_step_19892 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) h_step_27701
    have h_step_6232 : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right h_step_56034 h_step_27701).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, h_step_48936, hr1, aux_sym_4352⟩ := dist_nnreal_le_of_log_lem (w := w) (sc := sc) (Γ := Box Q) aux_sym_6142 h_step_42454 hν h_step_10039 h_step_31597
    h_step_23504 aux_sym_2202 h_step_55626 ht h_step_43757 h_step_46862 h_step_6475 h_step_6791 h_step_27509 h_step_1575 (aux_decl_373 hT h_step_41943 aux_sym_799 hΛ).2.1 z aux_sym_3073 h_step_12402 (aux_sym_9320 aux_sym_3073 h_step_12402)
  have hUp : AuxNs2909 fun o => e.zmodDef_4 a (X' o) := aux_lem_24513 (e.aux_lem_19488 ha) X' hX'
  have h_step_16022 : AuxNs2909 fun o => e.zmodDef_274 a (X' o) := aux_lem_24513 (e.aux_lem_32640 ha) X' hX'
  set tgt := aux_sym_2169.Y (fun o => e.zmodDef_4 a (X' o)) ⊞₂ h_step_42737.Y (fun o => e.zmodDef_274 a (X' o)) with h_step_431
  have h_step_19989 : w.aux_sym_49 tgt R₁ D₁ o := h_step_34666 aux_sym_2169 h_step_42737 hUp h_step_16022
  have h_step_41100 : (fun o => e.zmodDef_274 a (X' o)) = fun o => aux_sym_3073 o (e.lo ()) := funext fun o => aux_sym_8976 o
  have hB : ∀ v, AuxNs2909 fun o => e.aux_sym_4519 (ν v) (aux_sym_3073 o) (e.up ()) := fun v =>
    aux_lem_25377 (aux_lem_24513 (e.aux_lem_9120 (ν v)) aux_sym_3073 h_step_12402) _
  have h_step_14890 : AuxNs2909 fun o => aux_sym_3073 o (e.lo ()) := aux_lem_25377 h_step_12402 _
  have h_step_54861 := sc.ω.mem_of_finset_lem_74 Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    zmod_dist_le_of_nnreal_lem_8 aux_sym_5187 (J (e.up ())) (J (e.lo ())) (hB v) h_step_14890)
  have h_step_13727 := zmod_dist_le_of_nnreal_lem_8 aux_sym_5187 aux_sym_2169 h_step_42737 hUp h_step_16022
  have h_step_28705 := log_lem_3 sc.ω hν h_step_6656 h_step_11153 aux_sym_4153 aux_sym_2090 hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have h_step_9922 : sc.e ≤ 1 / 2 := sc.aux_sym_2272.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ aux_sym_4786 (by positivity)]; nlinarith only [h_step_9922, aux_sym_4786]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.fld_2523
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have aux_sym_2708 : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, aux_sym_6142⟩⟩
  have h_step_49001 := AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω
      (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_4352 hyp) h_step_54861) h_step_13727) h_step_28705) le_rfl (Q' := fun P =>
      dist (w.A.auxDef_6224 P r) (w.A.auxDef_6224 P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P h_step_32314 ⟨⟨⟨⟨hP1, hP2⟩, h_step_9506⟩, h_step_20804⟩, hinj, h_step_42067, h_step_21932⟩
    obtain ⟨E₁, E₂, hE, h_step_20940, h_step_26162⟩ := zmod_le_of_nnreal_lem e J h_step_12402 h_step_32314
    have h_step_17275 : AuxNs2909 E₂ := aux_sym_10511 hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.aux_decl_194 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.aux_decl_194 P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.auxDef_6224 P ((z v).Y aux_sym_3073)) (y v) ≤ 5 / sc.T := by
      intro v
      have h_step_10034 := aux_lem_8906 e J (ν v) aux_sym_3073
      rw [show (z v).Y aux_sym_3073 = _ from h_step_10034]
      refine h_step_9506 v (Finset.mem_univ _) _ E₂ ?_ h_step_17275 ?_ (h_step_26162.trans (by linarith))
      · have := aux_lem_12961 hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := zmod_le_lem_28 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := aux_sym_1850 fun o => aux_sym_3073 o (e.up ()))
          (V₂ := aux_sym_1850 fun o => aux_sym_3073 o (e.lo ())) (W := aux_sym_1850 fun o => e.aux_sym_4519 (ν v) (aux_sym_3073 o) (e.up ())) 1 (ν v)
        have h3 : aux_sym_297 (fun o => aux_sym_1850 (fun o => e.aux_sym_4519 (ν v) (aux_sym_3073 o) (e.up ())) o ≠
            1 * aux_sym_1850 (fun o => aux_sym_3073 o (e.up ())) o + ν v * aux_sym_1850 (fun o => aux_sym_3073 o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact h_step_49203 (ν v) (by linarith [(h_step_11153 v).1]) (h_step_11153 v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have h_step_47938 : ∀ v, |(y v).aux_sym_181| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.auxDef_6224 P ((z v).Y aux_sym_3073)).aux_sym_181 = 0 := by
        rw [RingHomZmodNs5.aux_eq_lem_4887]; exact (z v).mean aux_sym_3073 h_step_12402
      have := aux_sym_6440.dist_le_lem_339 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.auxDef_6224 P ((z v).Y aux_sym_3073)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have h_step_21209 : Function.Injective fun v : Fin k => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) p) with hz'
    have h_step_18667 : ∀ v, z' (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun h_step_21209 v)
    set s : aux_sym_7243 P := ((wi : ℤ) : aux_sym_7243 P) + ((a : ℕ) : aux_sym_7243 P)⁻¹ with hs
    have h_step_6090 : ∀ v, s ≠ ((ν v : ℤ) : aux_sym_7243 P) := by
      intro v h
      apply h_step_21932 v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have h_step_10950 : s * (pt.2 : aux_sym_7243 P) = (pt.1 : aux_sym_7243 P) := by
      rw [h_step_23029, hs]; push_cast; field_simp
    have hA := hP1 hinj s h_step_6090 h_step_10950 y z' h_step_18667
    have hH := hP2 E₁ E₂ hE hinj h_step_42067 h_step_21932 z' h_step_18667
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => h_step_42067 ((CharP.cast_eq_zero_iff (aux_sym_7243 P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have h_step_37732 : AuxNs2909 fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := aux_lem_12961 hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have h_step_27347 : aux_sym_297 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          aux_sym_4713 _ (aux_sym_1850 fun o => e.zmodDef_4 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := zmod_le_lem_28 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := aux_sym_1850 fun o => aux_sym_3073 o (e.up ()))
        (V₂ := aux_sym_1850 fun o => aux_sym_3073 o (e.lo ())) (W := aux_sym_1850 fun o => e.zmodDef_4 a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : aux_sym_297 (fun o => aux_sym_1850 (fun o => e.zmodDef_4 a (X' o)) o ≠ (a : ℤ) * aux_sym_1850 (fun o => aux_sym_3073 o (e.up ())) o +
          ((a : ℤ) * wi + 1) * aux_sym_1850 (fun o => aux_sym_3073 o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ h_step_3873
        congr 1; funext o; congr 1; simp only [aux_sym_1850, aux_sym_6449.zmodDef_4]; ring
      have h2 : aux_sym_297 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => e.zmodDef_4 a (X' o)) o) =
          aux_sym_297 (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => e.zmodDef_4 a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have h_step_25131 : aux_sym_297 (fun o => E₂ o ≠ aux_sym_4713 _ (aux_sym_1850 fun o => e.zmodDef_274 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [h_step_41100]; linarith
    have hT' := h_step_20804 _ E₂ h_step_37732 h_step_17275 h_step_27347 h_step_25131
    have hsum : (∑ v, (dist (w.A.auxDef_6224 P ((z v).Y aux_sym_3073)) (y v) + |(y v).aux_sym_181|)) / k ≤ 10 / sc.T := by
      have h_step_2061 : (0 : ℝ) < k := by exact_mod_cast aux_sym_6142
      rw [div_le_iff₀ h_step_2061]
      calc (∑ v, (dist (w.A.auxDef_6224 P ((z v).Y aux_sym_3073)) (y v) + |(y v).aux_sym_181|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (h_step_47938 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.auxDef_6224 P r) (w.A.auxDef_6224 P tgt)
        ≤ dist (w.A.auxDef_6224 P r) (((k : ℝ≥0) * t)⁻¹ • aux_sym_10283 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z' (s : OnePoint (aux_sym_7243 P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • aux_sym_10283 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z' (s : OnePoint (aux_sym_7243 P)))
              (w.aux_decl_194 P sc.n aux_sym_7779 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.aux_decl_194 P sc.n sY E₂) +
            dist (w.aux_decl_194 P sc.n aux_sym_7779 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.aux_decl_194 P sc.n sY E₂)
              (w.A.auxDef_6224 P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.auxDef_6224 P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have h_step_24673 : 0 < sc.ω.Λ := by have aux_sym_10106 := pow_pos aux_sym_4786 6; linarith
  have h_step_29987 : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have h_step_20723 : (k : ℝ) * 100 ≤ sc.T := by linarith only [h_step_33949, h_step_73]
      rw [mul_div_assoc', div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith only [h_step_20723]
    have h_step_7659 : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [h_step_6656])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), h_step_39491, h_step_73, hu3]
    have h_step_33788 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [h_step_6656])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have aux_sym_6640 : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [h_step_33949, h_step_73, hT, hu3]) 2
      have h_step_53731 : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have aux_sym_9278 : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right h_step_53731 (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := aux_sym_9278.trans h_step_50202
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_step_24673]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ aux_sym_4786 (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have h_step_34500 : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [h_step_27490, h_step_56084]
    have h2 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, h_step_41943]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [h_step_34500, h_step_6475]
  have hfin := aux_sym_9833.AuxNs1686.dist_sqrt_le_lem_4 (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, h_step_48936, (dist_self r).le⟩ h_step_19989
    (one_div_pos.2 aux_sym_4786) h_step_34500 hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, h_step_41943])) (pow_pos aux_sym_4786 2)))
    sc.ω h_step_49001 ((add_le_add h_step_29987 (aux_decl_373 hT h_step_41943 aux_sym_799 hΛ).2.2.1).trans_lt (by norm_num))
  have h_step_42222 : sc.G ≠ 0 := by linarith only [hT, h_step_41943]
  have h_step_9666 : sc.T ≠ 0 := aux_sym_4786.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 aux_sym_4786).le
  rw [hsq] at hfin
  have h_step_41736 := aux_le_lem_6633 hT
  have h_step_16583 : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) aux_sym_4786.le)
    have aux_sym_10106 : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [h_step_8059, h4, aux_sym_10106]
  have h_step_11284 : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((aux_sym_5632 hν pt t R z).Y aux_sym_3073) tgt ≤ _
  calc dist ((aux_sym_5632 hν pt t R z).Y aux_sym_3073) tgt
      ≤ dist ((aux_sym_5632 hν pt t R z).Y aux_sym_3073) ((aux_sym_5632 hν pt t R₀ z).Y aux_sym_3073) + dist ((aux_sym_5632 hν pt t R₀ z).Y aux_sym_3073) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [h_step_16583, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, h_step_41736, h_step_11284]

end aux_sym_10207.aux_sym_5838.aux_sym_6449
