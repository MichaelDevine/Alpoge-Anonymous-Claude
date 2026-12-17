module
public import Proofs.ZMod.ZmodPrimeNnreal49
import all Proofs.Measure.MeasureIntegrableIntegralEq79
import all Proofs.Measure.MeasureZmodPrime159

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
open _root_.aux_sym_4249
open aux_sym_10020 AuxNs355 aux_sym_1256 AuxNs1557
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
  [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : aux_sym_6687 W (j + 1)}

abbrev aux_sym_4936 (p j : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0)
abbrev aux_sym_7699 (p j : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1)

theorem zmod_eq_lem_214 (X Y : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    aux_sym_4010 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  funext; simp [aux_sym_4010]

theorem zmod_eq_lem_164 (X Y : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    aux_sym_4010 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  funext; simp [aux_sym_4010, ZMod.val_one]

theorem aux_lem_15152 : aux_sym_6275 j ((0 : ZMod p) : OnePoint (ZMod p)) = zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 0) := by
  show zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 0) + (0 : ZMod p) • zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 1) = _
  rw [zero_smul, add_zero]

include h hG
theorem aux_lem_17179 (hq : O.Lift c γ q) {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    let z := aux_sym_8347 (q (aux_sym_4936 p j)) (q (fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω) ⊞₂ c • G.up (j + 1) (aux_sym_7699 p j))
      (q (aux_sym_7699 p j))
    aux_sym_10283 p (auxDef_8627 p) z s ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) z s) = zmodNnrealDef_12 O γ s ⊞₂ (c + c) • V' O 1 := by
  have hP : AuxNs1909 (1 : aux_sym_2902 p j) := rfl
  have h₀ := aux_lem_3043 h hG hq 1
  rw [← aux_lem_15152] at h₀
  have h₁ := aux_lem_15283 h hG hq hP ((1 : ZMod p) : OnePoint (ZMod p))
  simp only [zmodDef_68, aux_sym_5829, zmod_eq_lem_164] at h₁
  exact aux_sym_5632 h hG hq.aux_sym_8338 hP h₀ h₁ (aux_lem_6191 h hG hq 1) (add_zero _) (by rw [zero_add]) hs

theorem aux_lem_16114 (hq : O.Lift c γ q) {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    let z := aux_sym_8347 (q (aux_sym_4936 p j) ⊞₂ c • G.up (j + 1) (aux_sym_7699 p j)) (q fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω)
      (q (aux_sym_7699 p j))
    aux_sym_10283 p (auxDef_8627 p) z s ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) z s) = zmodNnrealDef_12 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, e₀, e₁, b₀, b₁, hP⟩ := aux_lem_7841 (1 : aux_sym_2902 p j) ((1 : ZMod p) : OnePoint (ZMod p))
  have h₀ := aux_lem_15283 h hG hq hP ((0 : ZMod p) : OnePoint (ZMod p))
  simp only [zmodDef_68, aux_sym_5829, zmod_eq_lem_214] at h₀
  have h₁ := aux_lem_3043 h hG hq g
  rw [b₀, e₀, zmod_eq_lem_164] at h₁
  have h₂ := aux_lem_6191 h hG hq g
  rw [b₁, e₁] at h₂
  exact aux_sym_5632 h hG hq.aux_sym_8338 hP h₀ h₁ h₂ (add_zero _) (by rw [add_zero]) hs

theorem of_zmod_lem_175 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j)) ⊞₂ zmodDef_68 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 u = O.Z.F (γ + γ) (aux_sym_6275 j s) ⊞₂ O.Z.F γ (aux_sym_6275 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  intro u
  obtain ⟨h_step_54936, h_step_16412, ind⟩ := aux_sym_3104.1 (aux_lem_14401 (aux_lem_18254 (1 : aux_sym_2902 p j))
    (s : OnePoint (ZMod p))).1
  have aux_sym_4071 := O.of_nnreal_lem_43 h hG c
  have h_step_55426 := hq.box h hG hq
  have shift := Le.aux_lem_143 hq.aux_sym_2841.eqv hq.aux_sym_2841.eqv (hq.mono h hG hq le_rfl fun _ _ => le_rfl) s.val
    (aux_lem_18254 1)
  simp only [nsmul_eq_mul] at shift
  have swap := (dist_eq_lem_155 ind (hq.aux_sym_2841.aux_sym_3123 _ h_step_54936) (hq.aux_sym_2841.aux_sym_3123 _ h_step_54936) (h_step_55426.aux_sym_2841.aux_sym_3123 _ h_step_54936)
    (hq.aux_sym_2841.eqv.aux_sym_35 h_step_54936) (hq.aux_sym_2841.eqv.aux_sym_35 h_step_54936) (hq.aux_sym_2841.eqv.aux_sym_35 h_step_16412) (aux_sym_4071.aux_sym_2841.eqv.aux_sym_35 h_step_16412)).2.2
  have e : u = zmodDef_68 (fun E => q E ⊞₂ q E) (fun E => q E ⊞₂ c • G.up (j + 1) E) 1 s := by
    show (q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j)) ⊞₂ _ = _
    rw [← shift]
    exact swap
  obtain ⟨hu, hgr⟩ := aux_eq_lem_14942 h hG h_step_55426 (hq.box h hG aux_sym_4071) 1 s
  rw [e, hgr, add_zero]
  exact ⟨AuxNs2796.aux_mem_lem_1884 hu, rfl⟩

theorem aux_lem_21164 (s : ZMod p) :
    let γ := (lo η l).toNNReal • aux_sym_6937 η l
    dist (aux_sym_4076 O γ 1 (zmodPrimeFinsetDef_3 p) s) (O.Z.F (γ + γ) (aux_sym_6275 j s) ⊞₂ O.Z.F γ (aux_sym_6275 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * aux_sym_197 η := by
  intro γ
  have aux_sym_5940 := h.aux_sym_5940
  have aux_sym_2271 := h.aux_sym_2271
  have aux_sym_1247 := h.aux_decl_269
  have hγ : aux_sym_5666 p γ := (aux_sym_9561 η l).smul _
  have ratio : 1 ≤ (1 + η / 2) / (1 - η / 4) := by rw [le_div_iff₀ (by linarith)]; linarith
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := Real.log_nonneg ratio
  have hk : 2 * Real.exp (aux_sym_197 η) ≤ ((zmodPrimeFinsetDef_3 p).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    rw [card_eq_lem_22, aux_sym_197, Real.exp_log (by linarith), NNReal.coe_one, mul_one, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * aux_sym_6937 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (aux_sym_10720 h).le]
  have pa := fun μ => eq_zero_of_exp_nnreal_lem_2 h le_rfl hk e μ
  have bound : ∀ {a a' d}, d ≠ 0 → aux_sym_5666 p a → aux_sym_5666 p a' →
      (∀ μ, |(a μ : ℝ) - a' μ| = |(μ - lo η l) * (aux_sym_6937 η l μ : ℝ)|) →
      dist (O.Z.F a d) (O.Z.F a' d) ^ 2 ≤ (η * l) ^ 2 * aux_sym_197 η := fun hd ha ha' eq => by
    have b := dist_le_lem_59 O.Z (O.aux_decl_3 h hG) h hd ha ha' (c := η * l)
      (mul_pos aux_sym_5940 (by linarith)).le fun μ _ => (eq μ).trans_le <| by
      by_cases hw : μ ∈ aux_sym_3054 η l
      · rw [aux_eq_lem_8295 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (by linarith [hw.1])]
        linarith [hw.2, mul_pos aux_sym_5940 (by linarith : (0 : ℝ) < l),
          show aux_sym_231 η l - lo η l = 3 * η * l / 4 by simp only [aux_sym_231, lo]; ring]
      · simp [aux_eq_zero_lem_2121 hw]
    simpa [mul_pow, Real.sq_sqrt aux_sym_6643] using pow_le_pow_left₀ dist_nonneg b 2
  have hd := lin_indep_zmod_lem_4 (aux_lem_21082 (1 : aux_sym_2902 p j)) (s : OnePoint (ZMod p))
  rw [aux_sym_3310 (O := O) hγ 1 (zmodPrimeFinsetDef_3 p) (fun μ _ => (pa μ).1) (s : OnePoint (ZMod p))]
  have aux_sym_3472 := dist_of_lin_indep_zmod_lem O.Z hd (aux_lem_5305 hγ (zmodPrimeFinsetDef_3 p).card) (aux_lem_11750 hγ)
    (hγ.add hγ) hγ
  refine (le_of_eq aux_sym_3472).trans
    ((add_le_add (bound (hd.ne_zero 0) (aux_lem_5305 hγ _) (hγ.add hγ) fun μ => ?_)
      (bound (hd.ne_zero 1) (aux_lem_11750 hγ) hγ fun μ => ?_)).trans (le_of_eq (by ring)))
  · rw [(pa μ).2.1, Pi.add_apply, NNReal.coe_add, e μ, card_eq_lem_22, ← abs_neg]
    congr 1
    push_cast
    ring
  · rw [(pa μ).2.2, e μ]
    congr 1
    push_cast
    ring

theorem of_zmod_lem_38 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • aux_sym_6937 η l) q) (s : ZMod p) :
    let y : aux_sym_6687 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (aux_sym_10283 p (auxDef_8627 p)
        (aux_sym_8347 (q (aux_sym_4936 p j)) (q (fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω) ⊞₂ y (aux_sym_7699 p j)) (q (aux_sym_7699 p j))) (aux_sym_138 p s))
      ((q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j)) ⊞₂ zmodDef_68 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * aux_sym_197 η := by
  intro y
  have hγ : aux_sym_5666 p ((lo η l).toNNReal • aux_sym_6937 η l) := (aux_sym_9561 η l).smul _
  obtain ⟨m₁, g₁⟩ := aux_lem_17179 h hG hq (s := aux_sym_138 p (s : OnePoint (ZMod p))) (Or.inr ⟨_, rfl⟩)
  obtain ⟨m₂, g₂⟩ := of_zmod_lem_175 h hG hq s
  rw [← O.dist_eq_lem_31 h hG m₁ m₂, g₁, g₂, eq_of_zmod_lem_329]
  have T := AuxNs1557.aux_sym_105 O h hG 1
  rw [T.dist_lem_19 (aux_lem_1096 (O := O) h hG hγ 1 (zmodPrimeFinsetDef_3 p) s) (T.aux_lem_12636
    (aux_lem_31246 O h hG 1 (hγ.add hγ) (aux_ne_zero_lem_724 1 (s : OnePoint (ZMod p))))
    (aux_lem_31246 O h hG 1 hγ (aux_ne_zero_lem_724 1 OnePoint.infty)))]
  exact aux_lem_21164 h hG s

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs396
