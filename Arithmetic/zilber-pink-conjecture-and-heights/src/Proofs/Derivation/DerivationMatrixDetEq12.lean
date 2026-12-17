import Proofs.Derivation.DerivationMatrixDet48
import Proofs.Matrix.MatrixTraceLinearMapEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.aux_sym_8303
open Matrix Finset Complex Filter Topology aux_sym_6671.aux_sym_7961.P
open aux_sym_2962 (AuxStruct76)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {T : aux_sym_6157} {o : AuxNs895 T D} {C : D.AuxNs171} {m : T.aux_sym_6412} {ψ : T.F →+* μ.M}

theorem aux_decl_24 {F M : Type} [Field F] [Field M] [Algebra ℂ M] (ψ : F →+* M) {n : ℕ} {t : Fin n → F} {d : Fin n → Derivation ℤ F F}
    (h : ∀ (e : Derivation ℤ F F) a, e a = ∑ j, e (t j) * d j a) (δ : Derivation ℂ M M) (a : F) :
    δ (ψ a) = ∑ j, δ (ψ (t j)) * ψ (d j a) := by
  let _ := ψ.toAlgebra
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff F _).1 fun l => ?_)
  have := h (Derivation.mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => l (δ (ψ a))) fun a b => by simp)) fun a b => by
    show l (δ (ψ (a * b))) = a • l (δ (ψ b)) + b • l (δ (ψ a))
    rw [map_mul, Derivation.leibniz, map_add, ← map_smul l, ← map_smul l]; rfl) a
  rw [map_sub, sub_eq_zero, map_sum]
  exact this.trans (sum_congr rfl fun j _ => by
    rw [mul_comm, mul_comm (δ _)]; exact (map_smul l (d j a) (δ (ψ (t j)))).symm)
theorem aux_sym_3244 {M ι : Type} [Field M] [Algebra ℂ M] (s : Finset ι) (d : ι → Derivation ℂ M M) (a : M) :
    (∑ i ∈ s, d i) a = ∑ i ∈ s, d i a := by
  induction s using Finset.cons_induction <;> simp_all
theorem aux_eq_lem_1632 (K : AuxStruct76 D) : K.N = aux_sym_3558 D.L D.y₀ := by
  have := (trace_eq_lem_43 D).2
  rw [(trace_eq_lem_43 D).1, ← K.aux_sym_1303.2, trace_mul_comm, K.aux_sym_1303.1, trace_one, Fintype.card_fin] at this
  exact_mod_cast this
theorem aux_mem_lem_2199 (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem sum_eq_of_complex_lem_21 (w : Fin K.N → ℂ) (a : μ.M) : μ.ξ (K.B *ᵥ w) a = ∑ p, w p • μ.ξ (K.Bᵀ p) a := by
  have : K.B *ᵥ w = ∑ p, w p • K.Bᵀ p := by ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [this, map_sum, aux_sym_3244]; simp

variable (hm : Is o 1 C 3 m) (aux_sym_2124 : ∀ x a z, Val ⊥ x a z → aux_sym_9184 μ (o.pr x) (ψ a) z)
include hm aux_sym_2124
theorem aux_sym_8220 (wz : aux_sym_2902.auxDef_628) (x : T.X) (w : Fin K.N → ℂ) (h : ∀ f z, Val m.Γ x f z → aux_sym_9184 μ (o.pr x) (μ.ξ (K.B *ᵥ w) (ψ f)) 0) :
    w = 0 := by
  have b := (C.base 3 three_pos dvd_rfl).1
  have hy := aux_mem_lem_2199 (o := o) x
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl b K.toAuxStruct68 _ hy).2
  obtain ⟨a, e, v, -⟩ := hm.aux_sym_7313
  have tr : ∀ y, AuxNs6498.aux_sym_79 (D := D) (D' := D) 1 y = y := fun y => by simp [AuxNs6498.aux_sym_79]
  simp only [tr] at v
  choose s hs using v
  have nz : ∀ x, ∃ i, s x * ∏ j, C.θ 3 (o.pr x) (e i j) ≠ 0 := fun x =>
    let ⟨I, p, _⟩ := m.aux_sym_8220 x; ⟨I 0, hs x _ ▸ left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne p)⟩
  obtain ⟨j, hj⟩ : ∃ j, C.θ 3 (o.pr x) j ≠ 0 := let ⟨i, p⟩ := nz x; ⟨_, prod_ne_zero_iff.1 (right_ne_zero_of_mul p) 0 (mem_univ _)⟩
  choose Θ hΘ using fun i => μ.aux_sym_10745 _ (b.aux_sym_5811 i) 1 ⟨⟨1, differentiableOn_const _, fun _ _ => rfl⟩, 1, 0, by simp⟩
  replace hΘ : ∀ i, ∀ y ∈ D.X, aux_sym_9184 μ y (Θ i) (C.θ 3 y i) := fun i y p => by simpa [aux_sym_9184] using hΘ i y p
  let k : Fin (C.r 3) → m.κ := fun i => e.symm (Fin.cons i fun _ => j)
  have hk : ∀ x i, T.ev x (m.z (k i)) = s x * (C.θ 3 (o.pr x) i * C.θ 3 (o.pr x) j ^ a) := fun x i => by
    simp [k, hs, Fin.prod_univ_succ]
  choose f hf using fun i => (T.aux_sym_1453 _).2 ⟨1, m.z (k i), m.z (k j), m.aux_sym_7014 _, m.aux_sym_7014 _, rfl⟩
  have aux_sym_6865 : ∀ x i, C.θ 3 (o.pr x) j ≠ 0 → Val m.Γ x (f i) (C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j) := fun x i p => by
    have z0 : T.ev x (m.z (k j)) ≠ 0 := by
      obtain ⟨_, q⟩ := nz x
      rw [hk]; exact mul_ne_zero (left_ne_zero_of_mul q) (mul_ne_zero p (pow_ne_zero _ p))
    refine ⟨1, _, aux_sym_961 (k i), _, aux_sym_961 (k j), m.aux_sym_7014 _, m.aux_sym_7014 _, z0, ?_, by rw [hk, hk]; field_simp⟩
    rw [hf, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 fun z => z0 (by rw [z, map_zero]))]
  have aux_sym_3336 : Θ j ≠ 0 := fun z => hj ((hΘ j _ hy).2.symm.trans (z ▸ (aux_sym_9184.aux_sym_256 hy).2))
  have eq : ∀ i, Θ i = ψ (f i) * Θ j := fun i => aux_eq_lem_10933 hy ((((μ.hom _ hy).2.2.2 _ (((μ.hom _ hy).2.2.2 _ (hΘ j _ hy).1).1
    ((hΘ j _ hy).2.trans_ne hj))).2.2.1.and self_mem_nhdsWithin).mono fun y ⟨p, q⟩ => by
      obtain ⟨x, rfl⟩ := o.im.1.ge q
      have u := (hΘ j _ q).mul q ⟨p, rfl⟩
      rw [mul_inv_cancel₀ aux_sym_3336] at u
      have z := left_ne_zero_of_mul_eq_one (u.2.symm.trans (aux_sym_9184.aux_sym_62 q).2)
      exact ⟨_, hΘ i _ q, div_mul_cancel₀ (C.θ 3 (o.pr x) i) z ▸ (aux_sym_2124 _ _ _ (aux_lem_360 (aux_sym_6865 x i z))).mul q (hΘ j _ q)⟩)
  have fd : ∀ i, fderiv ℂ (fun u => C.θ 3 (K.pt u) i) (K.cd (o.pr x)) w =
      C.θ 3 (o.pr x) i / C.θ 3 (o.pr x) j * μ.val (o.pr x) (μ.ξ (K.B *ᵥ w) (Θ j)) := fun i => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun u => μ.val (K.pt u) (Θ i)) (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ hy).1)
      fun u p => (hΘ i _ (K.bij.1 u p).1).2.symm), ((μ.hom _ hy).2.2.2 _ (hΘ i _ hy).1).2.2.2.2.2, eq i, Derivation.leibniz]
    simpa using (((aux_sym_2124 _ _ _ (aux_lem_360 (aux_sym_6865 x i hj))).mul hy ⟨mem_of_complex_lem_68 hy (hΘ j _ hy).1 (K.B *ᵥ w), rfl⟩).add hy
      ((hΘ j _ hy).mul hy (h _ _ (aux_sym_6865 x i hj)))).2
  have := eq_zero_of_mulVec_eq_zero hI (v := Fin.cons (-(μ.val (o.pr x) (μ.ξ (K.B *ᵥ w) (Θ j)) / C.θ 3 (o.pr x) j)) w)
    (funext fun i => by
      have := fd (I i)
      rw [show fderiv ℂ (fun u => C.θ 3 (K.pt u) (I i)) (K.cd (o.pr x)) w = _ from
        (congrArg _ (pi_eq_sum_univ' w)).trans (map_sum _ _ _)] at this
      simp only [map_smul, smul_eq_mul, mul_comm (w _)] at this
      simp only [mulVec, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_zero, Fin.cons_succ, this, Pi.zero_apply]
      ring)
  exact funext fun p => congrFun this p.succ

theorem co (va : auxDef_663) (wz : aux_sym_2902.auxDef_628) (n : ℕ) (a : AuxStruct245 m n) :
    ∃ c : AuxNs165 μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.AuxStruct101 x → c.aux_sym_8954 (o.pr x) := by
  obtain rfl : n = K.N := a.hn.trans (o.can.2.trans (aux_eq_lem_1632 K).symm)
  obtain ⟨c1, c2⟩ := ((va T).2.2 m _).2 a
  let W : aux_sym_5046 K.N μ.M := of fun p b => μ.ξ (K.Bᵀ p) (ψ (a.t b))
  have u : IsUnit W.det := Ne.isUnit fun d => by
    obtain ⟨w, aux_sym_6643, hw⟩ := exists_vecMul_eq_zero_iff.2 d
    obtain ⟨q, hq⟩ := Function.ne_iff.1 aux_sym_6643
    obtain ⟨y, hy, r⟩ := aux_lem_15671 fun p => (w q)⁻¹ * w p
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    have := congrFun (aux_sym_8220 hm aux_sym_2124 wz x (fun p => μ.val (o.pr x) ((w q)⁻¹ * w p)) fun f z v => by
      have k := fun p => mem_of_complex_lem_68 hy (aux_sym_2124 _ _ _ (aux_lem_360 v)).1 (K.Bᵀ p)
      have s := aux_sym_9184.aux_sym_39 hy (fun p => aux_sym_9184.mul hy ⟨r p, rfl⟩ ⟨k p, rfl⟩) univ
      have z : ∑ p, (w q)⁻¹ * w p * μ.ξ (K.Bᵀ p) (ψ f) = 0 := by
        simp only [aux_decl_24 ψ c1 _ f, mul_assoc, ← mul_sum]
        simp only [mul_sum, ← mul_assoc (w _)]
        rw [sum_comm]
        refine sum_eq_zero fun j _ => ?_
        rw [← mul_sum, ← sum_mul, show ∑ p, w p * μ.ξ (K.Bᵀ p) (ψ (a.t j)) = 0 from congrFun hw j, zero_mul, mul_zero]
      rw [z] at s
      rw [sum_eq_of_complex_lem_21, (aux_sym_9184.aux_sym_256 hy).2.symm.trans s.2]
      exact aux_sym_9184.aux_sym_39 hy (fun p => aux_sym_9184.smul hy _ ⟨k p, rfl⟩) univ) q
    rw [inv_mul_cancel₀ hq, (aux_sym_9184.aux_sym_62 hy).2] at this
    exact one_ne_zero this
  let δ : Fin K.N → Derivation ℂ μ.M μ.M := fun b => ∑ p, W⁻¹ b p • μ.ξ (K.Bᵀ p)
  have hδ : ∀ b f, δ b f = ∑ p, W⁻¹ b p * μ.ξ (K.Bᵀ p) f := fun b f => by
    simp [δ, aux_sym_3244]
  have dt : ∀ i j, δ i (ψ (a.t j)) = if i = j then 1 else 0 := fun i j =>
    (hδ _ _).trans (congrFun (congrFun (nonsing_inv_mul W u) i) j)
  have aux_sym_3055 : ∀ p f, μ.ξ (K.Bᵀ p) f = ∑ b, W p b * δ b f := fun p f => by
    have := congrFun (mulVec_mulVec (fun p => μ.ξ (K.Bᵀ p) f) W W⁻¹) p
    rw [mul_nonsing_inv W u, one_mulVec] at this
    simp only [hδ]; exact this.symm
  refine ⟨⟨fun b => ψ (a.t b), δ, dt, fun x f => ?_, fun b f => ?_⟩, fun b => ⟨rfl, fun f => ?_⟩, fun x h => ?_⟩
  · rw [μ.ch x f]
    simp only [μ.ch x (ψ _), aux_sym_3055 _ f, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  · simp only [hδ, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => by rw [μ.ch _ f, mul_sum]; simp only [mul_assoc]
  · show _ = δ b (ψ f)
    simp [aux_decl_24 ψ c1 _ f, dt]
  · have hy := aux_mem_lem_2199 (o := o) x
    have t : ∀ b, ψ (a.t b) ∈ μ.O (o.pr x) := fun b => let ⟨_, v⟩ := aux_exists_lem_87 a h b; (aux_sym_2124 _ _ _ (aux_lem_360 v)).1
    have e : AuxNs3395 μ (o.pr x) W (W.map (μ.val (o.pr x))) := fun p b => ⟨mem_of_complex_lem_68 hy (t b) _, rfl⟩
    have := (e.aux_decl_130 hy fun d => by
      obtain ⟨w, aux_sym_6643, hw⟩ := exists_vecMul_eq_zero_iff.2 d
      refine aux_sym_6643 (aux_sym_8220 hm aux_sym_2124 wz x w fun f z v => ?_)
      rw [aux_decl_24 ψ c1 _ f]
      simp only [mul_comm (μ.ξ _ _)]
      refine aux_sym_9184.sum_lem_43 hy fun j => ⟨let ⟨_, v⟩ := c2 x h j f z v; (aux_sym_2124 _ _ _ (aux_lem_360 v)).1, ?_⟩
      rw [sum_eq_of_complex_lem_21, ← show _ = (0 : ℂ) from congrFun hw j]
      exact aux_sym_9184.aux_sym_39 hy (fun p => aux_sym_9184.smul hy _ (e p j)) univ).2
    refine ⟨hy, fun b => ⟨t b, fun f k => ?_⟩⟩
    show δ b f ∈ _
    rw [hδ]
    exact sum_mem fun p _ => mul_mem (this b p).1 (mem_of_complex_lem_68 hy k _)

end aux_sym_6671.aux_sym_7961.aux_sym_8303
