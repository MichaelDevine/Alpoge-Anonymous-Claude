module
public import Proofs.Matrix.MatrixSubmoduleFilterEq3
public import Proofs.Topology.TendstoEventuallyNhdsLe11

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem aux_eq_lem_17 [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) :=
  aux_eq_lem_16641 fun y => by simp [smul, Sub.map, aux_eq_lem_12521]
theorem aux_lem_607 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp [smul, Sub.map, aux_eq_lem_12521]
theorem aux_lem_75 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := aux_lem_607.1 hy; exact S.1.smul_mem q hx
theorem aux_eq_lem_66 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q :=
  Subtype.ext (Submodule.map_sup S.1 S'.1 _)
theorem aux_eq_lem_138 (S : M.Sub ι) : S.smul 1 = S := aux_eq_lem_16641 fun y => by simp [aux_lem_607]
theorem aux_eq_lem_164 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p :=
  aux_eq_lem_16641 fun y => by simp [aux_lem_607, mul_smul]
theorem eq_of_matrix_lem_712 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t :=
  aux_eq_lem_16641 fun y => by simp [aux_lem_607]
theorem aux_eq_lem_15557 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.aux_sym_6126 B).smul q = (S.smul q).aux_sym_6126 (B.smul q) := by
  refine aux_eq_lem_16641 fun y => ⟨fun hy => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨x, ⟨h₁, h₂⟩, rfl⟩ := aux_lem_607.1 hy
    exact ⟨aux_lem_607.2 ⟨_, h₁, rfl⟩, aux_lem_607.2 ⟨_, h₂, rfl⟩⟩
  · obtain ⟨a, ha, aux_sym_10896⟩ := aux_lem_607.1 h₁
    obtain ⟨b, hb, aux_sym_8738⟩ := aux_lem_607.1 h₂
    exact aux_lem_607.2 ⟨Sum.elim a b, ⟨ha, hb⟩, funext (Sum.rec (congrFun aux_sym_10896) (congrFun aux_sym_8738))⟩
theorem aux_eq_lem_57 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine aux_eq_lem_16641 fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := aux_lem_607.1 hy
    exact aux_lem_614.2 fun i => aux_lem_607.2 ⟨_, aux_lem_614.1 hx i, rfl⟩
  · choose a ha e using fun i => aux_lem_607.1 (aux_lem_614.1 hy i)
    exact aux_lem_607.2 ⟨fun i => a i (), aux_lem_614.2 ha, funext fun i => congrFun (e i) ()⟩
theorem eq_of_matrix_lem_874 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ aux_sym_254 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.aux_sym_254 t).smul q = S.smul q ⊓ (B.smul q).aux_sym_254 t := by
  refine aux_eq_lem_16641 fun y => ⟨fun hy => ?_, fun ⟨hy, hy'⟩ => ?_⟩
  · obtain ⟨x, ⟨hx, hx'⟩, rfl⟩ := aux_lem_607.1 hy
    exact ⟨aux_lem_607.2 ⟨x, hx, rfl⟩, aux_lem_607.2 ⟨_, hx', (map_smul _ q x).symm⟩⟩
  obtain ⟨x, hx, rfl⟩ := aux_lem_607.1 hy
  obtain ⟨b, hb, aux_sym_8738⟩ := aux_lem_607.1 hy'
  have hz : aux_sym_47 M.W t x - b ∈ (⊥ : M.Sub κ).1 :=
    h ▸ ⟨sub_mem (Submodule.mem_sup_left ⟨x, hx, rfl⟩) (Submodule.mem_sup_right hb), by simp [aux_eq_lem_12521, smul_sub, aux_sym_8738]⟩
  exact aux_lem_607.2 ⟨x, ⟨hx, show aux_sym_47 M.W t x ∈ B.1 from sub_eq_zero.1 (aux_sym_334.1 hz) ▸ hb⟩, rfl⟩
theorem aux_le_lem_4978 {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => aux_iff_lem_4.2 ⟨_, aux_lem_607.2 ⟨a • x, S.1.smul_mem a hx, rfl⟩, _,
    aux_lem_607.2 ⟨b • x, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end AuxStruct26.Sub

namespace aux_sym_223
open AuxStruct26.Sub
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem aux_mem_lem_2283 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_fld_28 _ _ hS
theorem aux_eq_lem_11501 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.aux_sym_9569 t (S.smul q) = (T.aux_sym_9569 t S).smul q := aux_sym_10593 t _ hS
private theorem aux_le_lem_430 (q : ℤ) (X Y : T.Sub ι) : T.rel (X.smul q) (Y.smul q) ≤ T.rel X Y := by
  classical
  rw [aux_eq_lem_17, aux_eq_lem_17, T.toAuxStruct318.eq_of_matrix_lem_384]; exact T.toAuxStruct318.aux_le_lem_9646 _ le_sup_left

variable (T q t) in
structure AuxNs4561 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.aux_sym_9569 t S

namespace AuxNs4561
theorem aux_sym_9569 (h : T.AuxNs4561 q t S) (s : ℝ) : T.AuxNs4561 q t (T.aux_sym_9569 s S) :=
  ⟨T.aux_sym_7336 s S h.mem, by rw [← aux_eq_lem_11501 s q h.mem, h.eq, ← aux_lem_19528 _ _ h.mem, ← aux_lem_19528 _ _ h.mem, add_comm]⟩
theorem aux_decl_213 (h : T.AuxNs4561 q t S) (h' : T.AuxNs4561 q t S') : T.AuxNs4561 q t (S ⊔ S') :=
  ⟨(T.C ι).supClosed h.mem h'.mem, by rw [aux_eq_lem_66, h.eq, h'.eq, aux_eq_lem_4766 t h.mem h'.mem]⟩
theorem map (h : T.AuxNs4561 q t S) (g : Matrix κ ι ℤ) : T.AuxNs4561 q t (S.map g) :=
  ⟨T.matrix_fld_28 g S h.mem, by rw [eq_of_matrix_lem_712, h.eq, aux_sym_10593 t g h.mem]⟩
theorem aux_sym_6126 (h : T.AuxNs4561 q t S) {B : T.Sub κ} (h' : T.AuxNs4561 q t B) : T.AuxNs4561 q t (S.aux_sym_6126 B) :=
  ⟨T.fld_1739 S h.mem B h'.mem, by rw [aux_eq_lem_15557, h.eq, h'.eq, aux_eq_lem_5407 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.AuxNs4561 q t U) (ι : Type) [Fintype ι] : T.AuxNs4561 q t (U.pow ι) :=
  ⟨aux_sym_223.aux_lem_26 h.mem, by rw [AuxStruct26.Sub.aux_eq_lem_57, h.eq, aux_lem_31648 t h.mem]⟩

variable (ho : T.AuxNs4561 q t T.o)
include ho
theorem matrix_eq_lem_74 [DecidableEq ι] (h : T.AuxNs4561 q t S) : S ⊓ aux_sym_254 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (aux_le_lem_7928 (T.aux_sym_1331 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hP := (ho.pow ι).aux_sym_9569 φ
  have hA := h.aux_decl_213 hP
  have e := T.toAuxStruct318.eq_of_matrix_lem_835 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← aux_eq_lem_17, ← aux_eq_lem_17, hA.eq, hP.eq, aux_eq_lem_9031 t hA.mem hP.mem] at e
  have fin := aux_ne_lem_256 (aux_mem_lem_2583 φ h.mem) (aux_mem_lem_1060 φ (T.aux_sym_2712 ι))
  have z := (ENNReal.add_right_inj fin).1 (e.symm.trans (add_zero _).symm)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict z).trans le_sup_right)
theorem aux_sym_1331 (h : T.AuxNs4561 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.AuxNs4561 q t B) :
    T.AuxNs4561 q t (S ⊓ B.aux_sym_254 g) := by
  classical
  refine ⟨T.aux_sym_1331 g S h.mem B h'.mem, ?_⟩
  rw [eq_of_matrix_lem_874 g (matrix_eq_lem_74 ho ((h.map g).aux_decl_213 h')), h.eq, h'.eq, eq_of_matrix_lem_327 t g h.mem h'.mem]
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.AuxNs4561 q t (U a)) (e : aux_sym_8988 ℤ A ι) :
    T.AuxNs4561 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | aux_sym_6126 e e' ih ih' => exact ih.aux_sym_6126 ih'
  | map g _ e ih => exact ih.map g
  | aux_sym_7234 g e e' ih ih' => exact aux_sym_1331 ho ih g ih'
theorem aux_lem_21771 {A : Type} {U : A → T.Sub Unit} (gen : T.toAuxStruct262.AuxStruct27 U) (hU : ∀ a, T.AuxNs4561 q t (U a))
    (hS : S ∈ T.L ι) : T.AuxNs4561 q t S := by
  have hC := T.fld_1412 ι hS
  refine ⟨hC, le_antisymm (T.toAuxStruct328.aux_le_lem_2134 fun ε hε => ?_)
    (T.toAuxStruct328.aux_le_lem_2134 fun ε hε => ?_)⟩ <;> obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
  · have hE := eval ho hU e
    refine (T.aux_le_lem_7259 _ ((e.eval U).smul q) _).trans ((add_le_add (aux_le_lem_430 q S _) ?_).trans he.le)
    rw [hE.eq, aux_eq_lem_9031 t hE.mem hC]
  · have hE := eval ho hU e
    refine (T.aux_le_lem_7259 _ ((e.eval U).smul q) _).trans ((add_le_add ?_ (aux_le_lem_430 q _ S)).trans he.le)
    rw [hE.eq, aux_eq_lem_9031 t hC hE.mem]
theorem aux_lem_8700 {A : Type} {U : A → T.Sub Unit} (gen : T.toAuxStruct262.AuxStruct27 U) (hU : ∀ a, T.AuxNs4561 q t (U a))
    (hS : S ∈ T.C ι) : T.AuxNs4561 q t S := by
  have hW : ∀ ψ : ℝ, T.aux_sym_3054 ψ (S.smul q) = T.aux_sym_3054 ψ (T.aux_sym_9569 t S) := fun ψ => by
    have hP := (ho.pow ι).aux_sym_9569 (ψ - t)
    have hw := (aux_lem_21771 ho gen hU (aux_mem_lem_2583 (ψ - t) hS)).eq
    unfold aux_sym_3054 at hw ⊢
    rwa [aux_eq_lem_66, hP.eq, aux_eq_lem_4766 t hS hP.mem, ← aux_lem_19528 _ _ aux_mem_lem_2553, add_sub_cancel] at hw
  exact ⟨hS, le_antisymm (aux_le_lem_7928 (aux_mem_lem_2283 q hS) (T.aux_sym_7336 t S hS) fun φ => hW φ ▸ aux_le_lem_5036 _ _)
    (aux_le_lem_7928 (T.aux_sym_7336 t S hS) (aux_mem_lem_2283 q hS) fun φ => hW φ ▸ aux_le_lem_5036 _ _)⟩
end AuxNs4561

theorem tendsto_nhds_lem_147 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.aux_sym_9569 k S) (T.aux_sym_9569 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have aux_sym_4070 := T.tails _ (aux_mem_lem_2583 0 hS)
  have tl' : Tendsto (fun ψ : ℝ => T.rel (T.aux_sym_3054 0 S) (T.aux_sym_9569 (-ψ) (T.o.pow ι))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds aux_sym_4070 (fun _ => zero_le) fun _ => le_self_add
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tl'.comp (tendsto_atTop_add_const_right _ (-φ) tendsto_natCast_atTop_atTop)) (fun _ => zero_le) fun k => ?_
  have e : T.aux_sym_9569 φ (T.o.pow ι) = T.aux_sym_9569 k (T.aux_sym_9569 (-((k : ℝ) + -φ)) (T.o.pow ι)) := by
    rw [← aux_lem_19528 _ _ aux_mem_lem_2553]; congr 1; ring
  show _ ≤ T.rel (T.aux_sym_3054 0 S) (T.aux_sym_9569 (-((k : ℝ) + -φ)) (T.o.pow ι))
  rw [e, aux_eq_lem_9031 _ hS (T.aux_sym_7336 _ _ aux_mem_lem_2553)]
  exact T.toAuxStruct318.aux_le_lem_5168 (aux_le_lem_5036 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.aux_sym_9569 1 S)
include h
theorem aux_eq_lem_7906 (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.aux_sym_9569 k S := by
  induction k with
  | zero => simp [AuxStruct26.Sub.aux_eq_lem_138, aux_eq_lem_845 hS]
  | succ k ih =>
    rw [pow_succ', AuxStruct26.Sub.aux_eq_lem_164, ih, h _ (T.aux_sym_7336 _ _ hS), ← aux_lem_19528 _ _ hS]
    congr 1; push_cast; ring
theorem aux_eq_lem_8414 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (aux_lem_75 q S) (aux_le_lem_7928 hS (aux_mem_lem_2283 q hS) fun φ => T.strict ?_)
  refine le_antisymm (ge_of_tendsto' (tendsto_nhds_lem_147 hS φ) fun k => ?_) zero_le
  calc T.rel S (T.aux_sym_3054 φ (S.smul q)) ≤ T.rel (S.smul q ⊔ T.aux_sym_9569 k S) (S.smul q ⊔ T.aux_sym_9569 φ (T.o.pow ι)) :=
        T.toAuxStruct318.aux_le_lem_5168 (by rw [← aux_eq_lem_7906 h hS k]; exact aux_le_lem_4978 hq.pow_right S) _
    _ ≤ T.rel (S.smul q) (S.smul q) + T.rel (T.aux_sym_9569 k S) (T.aux_sym_9569 φ (T.o.pow ι)) := T.toAuxStruct318.aux_le_lem_1911 _ _ _ _
    _ = _ := by rw [T.toAuxStruct318.aux_eq_zero_lem_1373, zero_add]
theorem of_prime_lem_144 (hℓ : ℓ.Prime) : T.AuxNs4 ℓ := by
  intro ι _ _ S hS q hq
  have hp := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨r, hr, hnd⟩ := (FiniteMultiplicity.of_prime_left hp hq).exists_eq_pow_mul_and_not_dvd
  rw [← aux_eq_lem_17, padicValInt.of_ne_one_ne_zero, ← aux_eq_lem_7906 h hS]
  nth_rw 1 [hr]
  rw [AuxStruct26.Sub.aux_eq_lem_164, aux_eq_lem_8414 h (hp.coprime_iff_not_dvd.2 hnd).symm hS]
end Prime
end aux_sym_223

end aux_sym_4249
