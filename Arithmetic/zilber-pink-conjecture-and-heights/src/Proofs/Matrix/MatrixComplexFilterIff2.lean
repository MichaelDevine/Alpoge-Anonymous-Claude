import Proofs.Derivation.DerivationMatrixDet48

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open aux_sym_298.aux_sym_9507 (aux_mem_lem_2691)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n : ℕ} (c : AuxNs165 μ n) {y : aux_sym_3583 D.n ℝ} {ι : Type}

theorem complex_iff_lem_25 (D : AuxStruct54) : ∃ e : aux_sym_5046 D.n ℂ, ∀ x, (aux_sym_2312 D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, aux_sym_1889⟩ := aux_sym_2962.AuxNs4467.ex D
  refine ⟨_, fun x => ⟨⟨fun h => aux_sym_2962.AuxNs4467.aux_sym_407 aux_sym_1889 aux_sym_10665.P.aux_sym_4150 (neg_ne_zero.2 I_ne_zero) aux_sym_2962.AuxNs4467.complex_mem_lem_40
    (fun w m => m.self_of_nhdsWithin aux_sym_10665.P.aux_sym_4150) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (aux_sym_135 z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889).2.1 x⟩⟩
  rw [AuxStruct54.aux_sym_905, ← aux_sym_2962.AuxNs4467.aux_eq_lem_1708 aux_sym_1889 hy, ← ((aux_sym_2962.AuxNs4467.aux_sym_8116 D e aux_sym_1889).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem aux_eq_lem_7572 [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.aux_sym_8954 y → (∀ i, a i ∈ μ.O y) → ∃ z, aux_sym_9184 μ y u z ∧ aux_sym_9184 μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := aux_lem_15671 (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact aux_eq_lem_10933 m (((eventually_nhds_lem_2 (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (mem_of_complex_lem_68 m o _)⟩⟩).and (eventually_nhds_mem_lem_5 m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem eq_zero_of_complex_list_lem (aux_sym_7230 : auxDef_1437) (r : c.aux_sym_8954 y) {x : aux_sym_3583 D.n ℂ} (h : aux_sym_2312 D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (of_complex_list_lem r w b _).2.symm.trans
  ((congrArg _ ((aux_eq_lem_12431 c _ _ _).symm.trans ((aux_sym_7230 D K μ n c).1 _ h _ _))).trans (aux_sym_9184.aux_sym_256 r.1).2)
theorem AuxNs3395.ad (hy : y ∈ D.X) {ζ : aux_sym_3583 D.n μ.M} {z} (h : ∀ i, aux_sym_9184 μ y (ζ i) (z i)) : AuxNs3395 μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  AuxNs3395.aux_decl_296 hy (fun _ _ _ => aux_sym_9184.int hy _) h
theorem complex_lem_144 (hy : y ∈ D.X) {p : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ p = I • p) (z : aux_sym_3583 D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • aux_sym_135 y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change aux_sym_298.MatrixDetNs28.aux_decl_12 D _ _ = 0
      rw [aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, aux_sym_298.MatrixDetNs28.complex_eq_lem_383, mulVec_mulVec, aux_sym_10665.P.aux_sym_1303 hy e, zero_mulVec]
      simp)))
  rw [aux_sym_5935, add_mulVec, add_right_comm, mulVec_add, a, add_zero, aux_sym_8511, smul_mulVec, aux_sym_298.aux_sym_9507.aux_eq_lem_4368]
  simp only [AuxStruct54.aux_sym_905, mulVec_add, mulVec_smul, aux_sym_298.aux_sym_9507.aux_sym_8728 (aux_mem_lem_2691 hy)]
  match_scalars <;> ring_nf <;> simp

theorem aux_sym_10594 (aux_sym_1524 : N.auxDef_11238) (aux_sym_7230 : auxDef_1437) {ζ : aux_sym_3583 D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := complex_iff_lem_25 D
  have aux_sym_8154 := fun y (r : c.aux_sym_8954 y) u e k => (⟨aux_sym_7001 r u e k, rfl⟩ : aux_sym_9184 μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.aux_sym_8954 y → (∀ i, ζ i ∈ μ.O y) → AuxNs3395 μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.aux_sym_905 y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • aux_sym_135 y + p) ^ 3 = ad D.L ℂ (-I • aux_sym_135 y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • aux_sym_135 y + p) :=
    fun y r o => by
      have d := fun u e => (aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_2202 aux_sym_1524 aux_sym_7230 r (fun b => (d _ b).trans (h0 b ▸ (aux_sym_9184.aux_sym_256 r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((aux_sym_9184.aux_sym_62 r.1).aux_sym_191 r.1).2, (aux_sym_9184.aux_sym_256 r.1).2])
      refine ⟨AuxNs3395.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 aux_sym_838.1).mul_right_cancel ?_, ?_⟩
      · rw [← aux_sym_2364, ← (SemiconjBy.pow_right (aux_sym_838.2 _) 3).eq, ← aux_sym_838.2, aux_sym_8511, _root_.smul_pow, complex_eq_lem_155 (aux_mem_lem_2691 r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, aux_sym_298.aux_sym_9507.aux_sym_1400]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at aux_sym_7726
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ aux_sym_7726
  have kl : ∀ y, c.aux_sym_8954 y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (eq_zero_of_complex_list_lem aux_sym_7230 r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => aux_eq_lem_7572 c ζ fun y r o => ?_, fun e => funext fun j => aux_eq_lem_7572 c ζ fun y r o => ?_,
    fun v h u e => aux_eq_lem_7572 c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, aux_sym_838⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (aux_sym_9184 μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) fun k => a k j)⟩
    rw [← mul_assoc, aux_sym_838, cm, mul_assoc, ← mul_assoc ε, aux_sym_838, cm, mul_assoc, aux_sym_838, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, aux_sym_838⟩ := pt y r o
    refine ⟨_, aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r [] e) fun k => a k j, (congrArg (aux_sym_9184 μ y _) ?_).mp (aux_sym_9184.aux_sym_191 r.1 (aux_sym_8154 y r [] e j))⟩
    have := (((aux_sym_7230 D K μ n c).2 y r).1 _).1.2 (complex_lem_144 r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun aux_sym_838.symm k) j))
  · obtain ⟨a, p, p1, -, aux_sym_838⟩ := pt y r fun i => o (.inl i)
    have aux_sym_7136 := fun i => (⟨o (.inr i), rfl⟩ : aux_sym_9184 μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) fun k => aux_sym_9184.aux_decl_262 r.1 (a k) aux_sym_7136, (congrArg (aux_sym_9184 μ y _) (kl y r u e _ _ ?_)).mp
      (aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) aux_sym_7136)⟩
    have := (hε _).1.1 ((((aux_sym_7230 D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (aux_sym_9184.aux_decl_262 r.1 (aux_sym_8154 y r u e) aux_sym_7136).2.symm.trans (h u e l ▸ (aux_sym_9184.aux_sym_256 r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, aux_sym_838, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, aux_sym_5935, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), aux_sym_10665.P.aux_sym_1303 r.1 p1, zero_mulVec, add_zero, aux_sym_8511, smul_mulVec,
      show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = _ from aux_sym_298.aux_sym_9507.eq_of_complex_lem_411 (aux_mem_lem_2691 r.1) _, smul_smul]
    simp

end aux_sym_6671.aux_sym_7961.P
