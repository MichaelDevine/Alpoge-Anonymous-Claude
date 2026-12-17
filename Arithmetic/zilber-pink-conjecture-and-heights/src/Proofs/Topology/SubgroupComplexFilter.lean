import Proofs.Complex.ComplexMod15
import Proofs.Matrix.MatrixFinrankSubmodule54

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3591
open Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open aux_sym_6671.aux_sym_10665 (aux_sym_5701)

variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {k l : ℕ} {f g : aux_sym_3583 D.n ℝ → ℂ}
variable (Γ k f) in
def aux_sym_4950 : Prop := f ∈ aux_sym_5355 D ∧ aux_sym_4778 D Γ k f ∧ aux_sym_5701 D k f
theorem aux_sym_4950.mul (a : aux_sym_4950 Γ k f) (b : aux_sym_4950 Γ l g) : aux_sym_4950 Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := aux_iff_lem_1129.1 a.2.2
  obtain ⟨C', c'⟩ := aux_iff_lem_1129.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, aux_iff_lem_1129.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem aux_sym_4950.pow (a : aux_sym_4950 Γ k f) (n : ℕ) : aux_sym_4950 Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure AuxStruct302 where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → aux_sym_3583 D.n ℝ → ℂ
  pos : 0 < k
  aux_sym_6762 : ∀ i, aux_sym_4950 Γ k (u i)
attribute [instance] AuxStruct302.fin
def AuxStruct302.auxDef_2 (F : AuxStruct302 Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem aux_decl_202 (v : aux_sym_6649) (s : auxDef_13823) (ar : AuxNs326 D.L D.y₀ Γ) : ∃ F : AuxStruct302 Γ, F.auxDef_2 := by
  have h := aux_sym_5190 v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : AuxStruct302 Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.aux_sym_6762 i).1.1, (F.aux_sym_6762 i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := b _ (mem_of_complex_lem_118 1)
  obtain ⟨j, aux_sym_3336, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((aux_sym_6691 one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ aux_sym_8407)))).exists
  have w := mul_pos e0 aux_sym_3336
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ aux_sym_4950.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.aux_sym_6762 _).pow _]

theorem aux_sym_1184 : auxDef_3240 := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := aux_decl_266 D D
  obtain ⟨Δ, g, h_step_21207⟩ := aux_exists_lem_158 h v ar ar
  have b := aux_sym_5190 v h_step_21207
  have g1 := (aux_sym_5190 v ar).g1
  let Z : AuxStruct302 Γ → Set (aux_sym_3583 E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = aux_sym_5035 e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, aux_sym_5035 e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (aux_sym_3611 (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.auxDef_2}) (Nonempty.image Z (aux_decl_202 v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨AuxNs383.aux_sym_5238.aux_sym_9434.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (aux_iff_lem_1557 h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      of_subgroup_lem_10.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := aux_sym_1815 e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((aux_iff_lem_1557 h x y).1 t).1, y, ((aux_iff_lem_1557 h x y).1 t).2, rfl, z⟩
      refine ⟨_, (aux_sym_5355 E).sub_mem ((aux_sym_5355 E).mul_mem (mem_of_complex_lem_82 h v.ch (F.aux_sym_6762 i).1) (mem_of_complex_lem_200 h v.ch (F.aux_sym_6762 j).1))
        ((aux_sym_5355 E).mul_mem (mem_of_complex_lem_82 h v.ch (F.aux_sym_6762 j).1) (mem_of_complex_lem_200 h v.ch (F.aux_sym_6762 i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, aux_eq_lem_4363, aux_eq_lem_14707, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, aux_eq_lem_4363, aux_eq_lem_14707, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, aux_sym_9938 v.lv (g1 i) s, _, aux_sym_9938 v.lv (g1 j) t, k ▸ aux_eq_lem_1239 _ _ _ _, fun p q => ?_⟩
    rw [(F.aux_sym_6762 p).2.1 α i x s, (F.aux_sym_6762 q).2.1 α i x s, (F.aux_sym_6762 p).2.1 β j y t, (F.aux_sym_6762 q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.aux_sym_6762 _).1, (F.aux_sym_6762 _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.aux_sym_6762 _).2.2⟩
  obtain ⟨f, aux_sym_1305, f1, f2⟩ := (v.aux_sym_6886 D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, aux_sym_2616⟩ := id aux_sym_1305
  let G : AuxStruct302 Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => aux_sym_4950.mul (by
      cases o
      exacts [mul_comm F.k l ▸ aux_sym_4950.pow ⟨(v.aux_sym_6886 D Γ g1).1 aux_sym_1305, aux_sym_2616.2⟩ _, (F.aux_sym_6762 _).pow _]) (F.aux_sym_6762 j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, aux_sym_3389⟩ := ne y t
    have aux_sym_3055 : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have aux_sym_2416 : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (aux_sym_3055 ▸ mul_ne_zero (nz a0) (nz aux_sym_3389))))) ?_
    rw [mul_mul_mul_comm, aux_sym_2416, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, aux_sym_3336⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) aux_sym_3336) w

end aux_sym_6671.AuxNs165.AuxNs3591
