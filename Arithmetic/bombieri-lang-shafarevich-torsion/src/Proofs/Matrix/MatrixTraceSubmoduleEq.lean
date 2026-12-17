import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixTraceFinrank7
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixTraceSubmoduleMem
import Proofs.Matrix.MatrixTraceSubmodule8
import Proofs.Matrix.MatrixDetTraceNeZero

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace aux_sym_9716.P.MatrixTraceNs4

variable {g : ℕ}

theorem aux_eq_lem_4133 (a b : aux_sym_9078.AuxNs196 g ℚ) : aux_sym_9078.toR (a * b) = aux_sym_9078.toR a * aux_sym_9078.toR b := by
  ext i j; simp [aux_sym_9078.toR, Matrix.mul_apply]

theorem trace_eq_lem_14 (a : aux_sym_9078.AuxNs196 g ℚ) : (aux_sym_9078.toR a).trace = (a.trace : ℝ) := by
  simp [aux_sym_9078.toR, Matrix.trace]

theorem aux_eq_lem_1742 (a b : aux_sym_9078.AuxNs196 g ℚ) : aux_sym_9078.toR (a + b) = aux_sym_9078.toR a + aux_sym_9078.toR b := by
  ext i j; simp [aux_sym_9078.toR]

theorem aux_eq_lem_5416 (r : ℚ) (a : aux_sym_9078.AuxNs196 g ℚ) : aux_sym_9078.toR (r • a) = (r : ℝ) • aux_sym_9078.toR a := by
  ext i j; simp [aux_sym_9078.toR]

theorem aux_eq_zero_lem_1625 : aux_sym_9078.toR (0 : aux_sym_9078.AuxNs196 g ℚ) = 0 := by
  ext i j; simp [aux_sym_9078.toR]

theorem aux_sym_8686 (S : Set (aux_sym_9078.AuxNs196 g ℚ)) (w : aux_sym_9078.AuxNs196 g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ aux_sym_9078.submoduleDef_92 S, (aux_sym_9078.toR w * Z).trace = 0 := by
  intro Z aux_sym_5944
  induction aux_sym_5944 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (aux_sym_9078.toR w * aux_sym_9078.toR a).trace = 0
    rw [← aux_eq_lem_4133, trace_eq_lem_14, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem aux_lem_290 (S : Set (aux_sym_9078.AuxNs196 g ℚ)) (z : aux_sym_9078.AuxNs196 g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ aux_sym_9078.submoduleDef_92 S, Y * aux_sym_9078.toR z = aux_sym_9078.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change aux_sym_9078.toR b * aux_sym_9078.toR z = aux_sym_9078.toR z * aux_sym_9078.toR b
    rw [← aux_eq_lem_4133, ← aux_eq_lem_4133, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem aux_sym_9307 {𝔩 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hs : τ ∈ aux_sym_9078.aux_sym_5808 g) (aux_sym_2720 : aux_sym_9078.auxDef_7669 𝔩)
    (hc : aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 𝔩) : aux_sym_9078.aux_sym_5787 𝔩 τ :=
  ⟨hs, aux_sym_2720, fun A hA => ((aux_sym_9078.aux_lem_17026 g).2.2 𝔩).2.2.1 _ hc _ ((((aux_sym_9078.aux_lem_17026 g).2.2 𝔩).2.1 A).2 hA)⟩

theorem aux_sym_5360 {𝔩 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hN : aux_sym_9078.aux_sym_5787 𝔩 τ) {w : aux_sym_9078.AuxNs196 g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (aux_sym_9078.aux_lem_3471 g 𝔩 τ hN).2.1 (aux_sym_9078.toR w) ((((aux_sym_9078.aux_lem_17026 g).2.2 𝔩).2.1 w).2 hw)
    (aux_sym_8686 (𝔩 : Set (aux_sym_9078.AuxNs196 g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [aux_sym_9078.toR] using this

theorem aux_sym_226 {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem aux_decl_456 {τ : aux_sym_9078.aux_sym_3628 g} (hN : aux_sym_9078.aux_sym_5787 (aux_sym_9078.aux_decl_364 τ) τ) (a : aux_sym_9078.AuxNs196 g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ aux_sym_9078.aux_decl_364 τ, ∀ y ∈ aux_sym_9078.aux_decl_364 τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := aux_sym_9078.aux_lem_3471 g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := aux_sym_226 a
  have hA' : (d : ℚ) • a = aux_sym_9078.aux_sym_345 A := hA
  obtain ⟨h1, h2⟩ := aux_sym_6589 A
  refine ⟨N * d, Nat.mul_pos aux_sym_10642 hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def aux_sym_7755 (𝔥 : aux_sym_9078.Lie g) : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem submodule_lem_2 (𝔥 : aux_sym_9078.Lie g) : (aux_sym_7755 𝔥 : Set (aux_sym_9078.AuxNs196 g ℚ)) =
    aux_sym_2859.aux_sym_6519 (𝔥.toSubmodule : Set (aux_sym_9078.AuxNs196 g ℚ)) ((⊥ : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ)) : Set (aux_sym_9078.AuxNs196 g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (aux_sym_9078.AuxNs196 g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ)) : Set (aux_sym_9078.AuxNs196 g ℚ))
  simp [sub_eq_zero]

def aux_sym_5619 (𝔥 : aux_sym_9078.Lie g) : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ) := 𝔥.toSubmodule ⊓ aux_sym_7755 𝔥

def aux_sym_5578 (𝔥 : aux_sym_9078.Lie g) (τ : aux_sym_9078.aux_sym_3628 g) : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ) where
  carrier := {z | z ∈ aux_sym_5619 𝔥 ∧ (aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [aux_eq_lem_1742, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [aux_eq_zero_lem_1625, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [aux_eq_lem_5416, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem aux_lem_9168 {𝔥 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} {z : aux_sym_9078.AuxNs196 g ℚ} (h : z ∈ aux_sym_5578 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ)) : Submodule ℚ (aux_sym_9078.AuxNs196 g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def aux_sym_23 (𝔥 : aux_sym_9078.Lie g) (z : aux_sym_9078.AuxNs196 g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : aux_sym_9078.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem mem_of_trace_lem_2 {𝔥 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hc : aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 𝔥) {z : aux_sym_9078.AuxNs196 g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR z).trace = 0) :
    aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 (aux_sym_23 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((aux_sym_9078.aux_lem_17026 g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (aux_sym_9078.AuxNs196 g ℚ)) = {A | ∀ B ∈ (T : Set (aux_sym_9078.AuxNs196 g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((aux_sym_23 𝔥 z hz : aux_sym_9078.Lie g) : Set (aux_sym_9078.AuxNs196 g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (aux_sym_9078.AuxNs196 g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (aux_sym_9078.AuxNs196 g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.submoduleDef_92 {A | ∀ B ∈ (T : Set (aux_sym_9078.AuxNs196 g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(aux_sym_9078.aux_lem_17026 g).2.1] at h1
  show aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.submoduleDef_92 ((aux_sym_23 𝔥 z hz : aux_sym_9078.Lie g) : Set (aux_sym_9078.AuxNs196 g ℚ))
  rw [e2, (aux_sym_9078.aux_lem_17026 g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem aux_lem_20811 {𝔥 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hs : τ ∈ aux_sym_9078.aux_sym_5808 g) (hc : aux_sym_9078.aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 𝔥) :
    ∀ x ∈ aux_sym_9078.aux_decl_364 τ, ∀ z ∈ aux_sym_5578 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, aux_sym_1439, ht⟩ := aux_lem_9168 hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((aux_sym_9078.aux_lem_29848 g).2.2.2.2 τ hs).2 _ (mem_of_trace_lem_2 hc aux_sym_1439 ht) hx).2

theorem aux_lem_19925 {𝔥 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hA : aux_sym_9078.aux_sym_7320.auxDef_751 𝔥 τ) {a : aux_sym_9078.AuxNs196 g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ aux_sym_9078.aux_decl_364 τ, (n : ℚ) • a - m ∈ aux_sym_5578 𝔥 τ := by
  have hs := hA.1.1
  have aux_sym_2948 := (aux_sym_9078.aux_lem_29848 g).2.2.2.2 τ hs
  have h_step_10881 := aux_sym_9307 hs aux_sym_2948.1.2.1 aux_sym_2948.1.2.2
  have h_step_45501 := aux_sym_9307 hs hA.1.2.1 hA.1.2.2
  have le := aux_sym_2948.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := aux_decl_456 h_step_10881 a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with h_step_40688
  clear_value w
  have hw : w ∈ 𝔥 := by rw [h_step_40688]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (aux_sym_5360 h_step_45501 hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have aux_sym_6778 : (aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact aux_sym_8686 (aux_sym_9078.aux_decl_364 τ : Set (aux_sym_9078.AuxNs196 g ℚ)) w ho _ aux_sym_2948.1.2.2
  show w ∈ aux_sym_5619 𝔥 ∧ (aux_sym_9078.aux_sym_822 τ * aux_sym_9078.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, aux_sym_6778⟩

theorem aux_eq_lem_10634 {𝔥 : aux_sym_9078.Lie g} {τ : aux_sym_9078.aux_sym_3628 g} (hA : aux_sym_9078.aux_sym_7320.auxDef_751 𝔥 τ) :
    aux_sym_9078.aux_sym_7320.aux_sym_212 (aux_sym_9078.aux_decl_364 τ) = (𝔥.toSubmodule : Set (aux_sym_9078.AuxNs196 g ℚ)) ∩ (pp (aux_sym_5578 𝔥 τ) : Set (aux_sym_9078.AuxNs196 g ℚ)) := by
  have hs := hA.1.1
  have le := ((aux_sym_9078.aux_lem_29848 g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := aux_lem_20811 (𝔥 := 𝔥) hs hA.1.2.2
  have h_step_45501 := aux_sym_9307 hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ aux_sym_5578 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := aux_lem_19925 hA hx'
    have wp : ∀ y ∈ aux_sym_5578 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have aux_sym_6643 : (n : ℚ) • x - m = 0 := by
      refine aux_sym_5360 h_step_45501 (aux_lem_9168 hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := aux_lem_19925 hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ aux_sym_9078.aux_decl_364 τ := by rw [sub_eq_zero.1 aux_sym_6643]; exact hm
    have := (aux_sym_9078.aux_decl_364 τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end aux_sym_9716.P.MatrixTraceNs4

namespace aux_sym_9716.P
open aux_sym_9716.P.MatrixTraceNs4

theorem aux_sym_1716 (rel : auxDef_3761) (num : AuxNs1720) : auxDef_2683 := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, aux_sym_7014⟩ := aux_sym_2859.Z.aux_lem_9389 (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, aux_sym_514, aux_sym_619⟩ := aux_sym_2859.Z.aux_lem_2048 aux_sym_2859.aux_decl_167 (Fin h ⊕ Fin h) R hR hκ
  have aux_sym_9981 : ∀ (k c Y : ℕ), c ≤ aux_sym_3620.E k R → ((Y : ℝ) + 2) ^ c ≤ (aux_sym_9569 k R Y : ℝ) := fun k c Y hc => by
    simp only [aux_sym_9716.aux_sym_9569, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ aux_sym_9569 b R Z → (aux_sym_9569 a R Y : ℝ) ≤ (aux_sym_9569 c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have h_step_44886 : ∀ a Y : ℕ, (Y : ℝ) ≤ (aux_sym_9569 a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (aux_sym_9078.AuxNs196 h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → aux_sym_2859.aux_sym_270 U Y → aux_sym_2859.aux_sym_270 U Z :=
    fun U Y Z h0 h1 hs => (aux_sym_619 Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have h_step_38592 : aux_sym_2859.aux_sym_270 ((⊥ : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : aux_sym_2859.aux_sym_270 ((𝔥.toSubmodule : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (X : ℝ) := hX
  have h_step_40659 : aux_sym_2859.aux_sym_270 ((aux_sym_7755 𝔥 : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (aux_sym_9569 2 R X : ℝ) := by
    rw [submodule_lem_2]
    exact mono _ _ _ (by positivity) (aux_sym_9981 2 c2 X aux_sym_514) ((aux_sym_619 X (by positivity)).2.2 _ _ sh h_step_38592).2.2
  have h_step_20503 : aux_sym_2859.aux_sym_270 ((aux_sym_5619 𝔥 : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (aux_sym_9569 3 R X : ℝ) := by
    have := ((aux_sym_619 (aux_sym_9569 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_step_44886 2 X) sh) h_step_40659).2.1
    exact mono _ _ _ (by positivity)
      ((aux_sym_9981 2 c2 _ aux_sym_514).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have h_step_13231 : aux_sym_2859.aux_sym_270 ((aux_sym_5578 𝔥 τ : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (aux_sym_9569 6 R X : ℝ) := by
    have := rel h R (aux_sym_9569 3 R X) τ (aux_sym_5619 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      aux_lem_290 (𝔥 : Set (aux_sym_9078.AuxNs196 h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) h_step_20503
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have h_step_5990 : aux_sym_2859.aux_sym_270 ((pp (aux_sym_5578 𝔥 τ) : Submodule ℚ (aux_sym_9078.AuxNs196 h ℚ)) : Set (aux_sym_9078.AuxNs196 h ℚ)) (aux_sym_9569 7 R X : ℝ) := by
    have := (aux_sym_7014 (aux_sym_5578 𝔥 τ) (aux_sym_9569 6 R X) (by positivity) h_step_13231).1
    exact mono _ _ _ (by positivity)
      ((aux_sym_9981 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((aux_sym_619 (aux_sym_9569 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (h_step_44886 7 X) sh) h_step_5990).2.1
  rw [aux_eq_lem_10634 hA]
  exact mono _ _ _ (by positivity)
    ((aux_sym_9981 2 c2 _ aux_sym_514).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end aux_sym_9716.P
