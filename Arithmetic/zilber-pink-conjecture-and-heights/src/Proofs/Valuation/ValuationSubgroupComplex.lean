import Proofs.Matrix.MatrixSubgroupDefs
import Proofs.IntermediateField.IntermediateFieldMatrixIdealMem

set_option autoImplicit false
namespace aux_sym_6671.AuxNs693
open aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {x y z : T.X} {g : T.G}

theorem aux_lem_4726 (h : m.aux_sym_2711 V A x y) : m.aux_sym_2711 V A y x := ⟨h.2.1, h.1, fun f a => (Valuation.map_sub_swap _ _ _).trans_lt (h.2.2 f a)⟩
theorem aux_lem_30736 (h : m.aux_sym_2711 V A x y) (k : m.aux_sym_2711 V A y z) : m.aux_sym_2711 V A x z := ⟨h.1, k.2.1, fun f a =>
  sub_add_sub_cancel (T.ev x f) (T.ev y f) _ ▸ Valuation.map_add_lt _ (h.2.2 f a) (k.2.2 f a)⟩
theorem aux_lem_2589 {f : T.R} (a : g ∈ A) (b : f ∈ T.aux_sym_35 A) : T.ev (g • x) f = T.ev x f := by rw [← T.aux_sym_2867 g f x, b g a]
theorem aux_lem_15743 (l : g ∈ m.Γ) (a : g ∈ A) (h : m.aux_sym_2711 V A x y) : m.aux_sym_2711 V A (g • x) y := ⟨h.1.smul l, h.2.1, fun f b => by
  rw [aux_lem_2589 a (m.aux_sym_7997.1 b).1]; exact h.2.2 f b⟩
theorem aux_lem_26826 (i : m.AuxNs199 V m g) (l : ∀ a ∈ A', g * a * g⁻¹ ∈ A) (h : m.aux_sym_2711 V A' x y) : m.aux_sym_2711 V A (g • x) (g • y) :=
  ⟨(i.2 x).2 h.1, (i.2 y).2 h.2.1, fun f b => by
    rw [← inv_inv g, ← aux_eq_lem_303, ← aux_eq_lem_303]
    refine h.2.2 _ (m.aux_sym_7997.2 ⟨fun a c => ?_, (m.aux_sym_7997.1 ((i.1 _).1 ((aux_eq_lem_28 g f).symm ▸ m.aux_sym_7997.2
      ⟨fun a c => (m.aux_sym_7997.1 b).1 a (bot_le (a := A) c), (m.aux_sym_7997.1 b).2⟩))).2⟩)
    rw [← aux_eq_lem_12397, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, aux_eq_lem_12397, (m.aux_sym_7997.1 b).1 _ (l a c)]⟩
theorem aux_lem_31831 (h : m.AuxNs243 aux_sym_4014 x) (g : T.G) : m.AuxNs243 aux_sym_4014 (g • x) := fun i => by
  rw [← inv_inv g, ← aux_eq_lem_303]; exact mem_algebraicClosure_iff.2 (aux_sym_6412.aux_lem_29301 h _)
theorem aux_sym_1262 {s : ℂˣ} (h : s • g • x = x) (η : T.G) : s • g • η • x = (g * η * g⁻¹) • x := by
  conv_rhs => rw [← h, T.aux_sym_1126, ← mul_smul, inv_mul_cancel_right, mul_smul]

theorem den (aux_sym_3431 : auxDef_10466) (wd : aux_sym_3200) : auxDef_4243 := by
  intro T m m' V p κ κ' _ _ r r' g1 g2 r1 r2 cp x s δ Φ φ Δ 𝒦 𝒥 aux_sym_4243 aux_sym_638 aux_sym_4428 gp aux_sym_9982 lv
  have le : m.Γ ≤ Δ := gp.inf.ge.trans inf_le_left
  have le' : m.Γ ≤ 𝒦 := gp.inf.ge.trans inf_le_right
  obtain ⟨aux_sym_5420, aux_sym_10648⟩ := gp.aux_sym_9307
  refine (aux_sym_3431 T m m' V p κ κ' r r' g1 g2 r1 r2 x s δ Φ φ Δ aux_sym_4243 aux_sym_638 aux_sym_4428 le fun i η a =>
    ⟨((gp.aux_sym_1032 i η a).1 0).imp fun _ b => ⟨b.1.1, b.2⟩, (gp.aux_sym_1032 i η a).2⟩).resolve_right fun ⟨i, N, n0, h⟩ => ?_
  obtain ⟨η, a, b⟩ := gp.aux_sym_7269 i N n0
  choose! c c1 c2 using fun η a => (gp.aux_sym_1032 i η a).1 0
  obtain ⟨e, e0, e1⟩ : ∃ e : ℕ → T.G, e 0 = η ∧ ∀ k, e (k + 1) = δ i * (c (e k) * e k) * (δ i)⁻¹ :=
    ⟨fun k => (fun η => δ i * (c η * η) * (δ i)⁻¹)^[k] η, rfl, fun k => Function.iterate_succ_apply' _ k η⟩
  have e2 : ∀ k, e k ∈ Δ ∧ e k * δ i ^ k * η⁻¹ ∈ 𝒦 := fun k => by
    induction k with
    | zero => exact ⟨e0 ▸ a, by simp [e0]⟩
    | succ k ih => exact ⟨e1 k ▸ c2 _ ih.1, by
        rw [e1, show δ i * (c (e k) * e k) * (δ i)⁻¹ * δ i ^ (k + 1) * η⁻¹ = δ i * c (e k) * (e k * δ i ^ k * η⁻¹) by rw [pow_succ']; group]
        exact mul_mem (mul_mem (gp.mem i) (le' (c1 _ ih.1).1)) ih.2⟩
  have h := h e (fun k => c (e k)) fun k => ⟨(e2 k).1, (c1 _ (e2 k).1).1, e1 k⟩
  obtain ⟨a', b'⟩ := e2 N
  rw [e0] at h
  generalize e N = η' at h a' b'
  obtain ⟨j₁, s1⟩ := gp.aux_sym_6009 _ (inv_mem a') 0
  obtain ⟨j₂, s2⟩ := gp.aux_sym_6009 _ a j₁
  obtain ⟨M, m0, aux_sym_7098⟩ := gp.fin j₂
  obtain ⟨j₃, aux_sym_9858⟩ := gp.int _ a _ (inv_mem a') M m0
  obtain ⟨j₄, aux_sym_4813⟩ := gp.aux_sym_6009 _ (inv_mem a') (max j₃ j₂)
  obtain ⟨K, π, w, -, aux_sym_1573⟩ := g1.2
  obtain ⟨γ, t1, t2⟩ := aux_sym_1573.aux_mem_lem_1923 ⟨(lv j₄).1.1, (lv j₄).1.2.1, (lv j₄).1.2.2⟩ (aux_lem_4726 h)
  have aux_sym_9222 := aux_lem_26826 (A := m.Γ ⊓ 𝒥 (max j₃ j₂)) (A' := m.Γ ⊓ 𝒥 j₄) (aux_sym_4428 _ (inv_mem a')).1 (fun d q => ⟨gp.inf.le
    ⟨Δ.mul_mem (Δ.mul_mem (inv_mem a') (le q.1)) (inv_mem (inv_mem a')), (aux_sym_10648 _).1 (aux_sym_4813 d q.2)⟩, aux_sym_4813 d q.2⟩) t2
  rw [inv_smul_smul, ← mul_smul, ← mul_smul] at aux_sym_9222
  have aux_sym_8421 := Δ.mul_mem (Δ.mul_mem (inv_mem a') (le t1)) a
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = η'⁻¹ * γ * η := ⟨_, rfl⟩
  rw [← hσ] at aux_sym_9222 aux_sym_8421
  obtain ⟨l1, aux_sym_1247⟩ := lv (max j₃ j₂)
  obtain ⟨n1, aux_sym_6544⟩ := aux_sym_10648 (max j₃ j₂)
  have fr := fun g y (a : g ∈ m.Γ) c => (aux_sym_1573.aux_decl_202 (x := y) g1.1 l1.1 l1.2.1 aux_sym_1247 a c).2
  have u : η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ ∈ 𝒦 := by
    rw [show η * ((δ i ^ N)⁻¹ * σ) * η⁻¹ = (η' * δ i ^ N * η⁻¹)⁻¹ * γ by rw [hσ]; group]
    exact mul_mem (inv_mem b') (le' t1)
  have := aux_sym_9858 γ t1 σ hσ (fun i => aux_sym_5420 (le_max_left j₃ j₂) ?_) i N u
  · refine b ?_
    rw [show η * δ i ^ N * η⁻¹ = η * σ * η⁻¹ * (η * ((δ i ^ N)⁻¹ * σ) * η⁻¹)⁻¹ by group]
    exact mul_mem ((aux_sym_10648 _).1 (s2 _ (aux_sym_5420 (le_max_right j₃ j₂) (fr _ _ (gp.inf.le ⟨aux_sym_8421, this⟩) aux_sym_9222)))) (inv_mem u)
  have k : ∀ n : ℕ, ∃ τ ∈ Δ, m.aux_sym_2711 V (m.Γ ⊓ 𝒥 (max j₃ j₂)) (τ • x) x ∧ τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹ ∈ 𝒥 (max j₃ j₂) := fun n => by
    induction n with
    | zero => exact ⟨σ, aux_sym_8421, aux_sym_9222, by simp⟩
    | succ n ih =>
      obtain ⟨τ, v1, v2, v3⟩ := ih
      obtain ⟨d, d1, d2⟩ := (gp.aux_sym_1032 i τ v1).1 (max j₃ j₂)
      have f := (aux_sym_4243.fix.2 i).1
      have := wd T m m' V p κ κ' r r' g1 g2 r1 r2 cp _ _ _ _ _ ((d * τ) • x) x (aux_sym_4243.pf i) (aux_sym_9982 i) l1 aux_sym_1247
        (fun a q o => ⟨o, aux_sym_6544 _ (gp.mem i) a q.2⟩) (aux_lem_31831 aux_sym_638 _) aux_sym_638 (mul_smul d τ x ▸ aux_lem_15743 d1.1 d1 v2)
        (aux_sym_1262 f _ ▸ ((aux_sym_4428 _ d2).1.2 x).2 aux_sym_4243.fix.1) (f.symm ▸ aux_sym_4243.fix.1)
      rw [aux_sym_1262 f, f] at this
      refine ⟨_, d2, this, ?_⟩
      rw [show δ i * (d * τ) * (δ i)⁻¹ * (δ i ^ (n + 1) * σ * (δ i ^ (n + 1))⁻¹)⁻¹ =
        δ i * (d * (τ * (δ i ^ n * σ * (δ i ^ n)⁻¹)⁻¹)) * (δ i)⁻¹ by rw [pow_succ']; group]
      exact aux_sym_6544 _ (gp.mem i) _ (mul_mem d1.2 v3)
  obtain ⟨τ, v1, v2, v3⟩ := k M
  have := fr (τ * σ⁻¹) (σ • x) (gp.inf.le ⟨Δ.mul_mem v1 (inv_mem aux_sym_8421), by
    rw [show τ * σ⁻¹ = τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹ * δ i ^ M * (η'⁻¹ * (γ * (η * (δ i ^ M)⁻¹ * η⁻¹) * γ⁻¹) * η'⁻¹⁻¹) by
      rw [hσ]; group]
    exact 𝒦.mul_mem (𝒦.mul_mem (n1 v3) (pow_mem (gp.mem i) M)) ((aux_sym_10648 0).1 (s1 _ ((aux_sym_10648 _).2 _ (le' t1) _ (s2 _ (inv_mem (aux_sym_7098 i))))))⟩)
    (by rw [← mul_smul, inv_mul_cancel_right]; exact aux_lem_30736 v2 (aux_lem_4726 aux_sym_9222))
  rw [show δ i ^ M * σ * (δ i ^ M)⁻¹ * σ⁻¹ = (τ * (δ i ^ M * σ * (δ i ^ M)⁻¹)⁻¹)⁻¹ * (τ * σ⁻¹) by group]
  exact mul_mem (inv_mem v3) this

end aux_sym_6671.AuxNs693
