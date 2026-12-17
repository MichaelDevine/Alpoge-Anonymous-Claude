module

public import Proofs.Matrix.MatrixSubmoduleFilterEq
public import Proofs.Topology.TendstoEventuallyNhdsLe4

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace AuxStruct26.Sub
variable {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem aux_eq_lem_17 [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem aux_lem_607 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, aux_sym_206, aux_eq_lem_12521, aux_sym_324]
theorem aux_lem_75 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := aux_lem_607.1 hy
  e ▸ S.1.smul_mem q hx
theorem aux_eq_lem_66 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := of_matrix_lem_4 _ S S'
theorem aux_eq_lem_138 (S : M.Sub ι) : S.smul 1 = S := by classical rw [aux_eq_lem_17, one_smul, aux_lem_78]
theorem aux_eq_lem_164 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [aux_eq_lem_17, aux_eq_lem_195, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem eq_of_matrix_lem_712 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [aux_eq_lem_17, aux_eq_lem_195, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem aux_eq_lem_15557 (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.aux_sym_6126 B).smul q = (S.smul q).aux_sym_6126 (B.smul q) := by
  classical
  rw [aux_eq_lem_17, aux_eq_lem_17, aux_eq_lem_17, ← matrix_eq_lem_95, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem aux_eq_lem_57 (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_lem_607, aux_lem_614]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem eq_of_matrix_lem_874 [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ aux_sym_254 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.aux_sym_254 t).smul q = S.smul q ⊓ (B.smul q).aux_sym_254 t := by
  refine aux_eq_lem_16641 fun y => ?_
  simp only [aux_lem_607, aux_iff_lem_49, iff_of_matrix_lem]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : aux_sym_47 M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ aux_iff_lem_49.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, iff_of_matrix_lem.2 (aux_sym_334.2 (by
        rw [aux_eq_lem_12521, aux_sym_324, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (aux_sym_334.1 this) ▸ hb⟩, rfl⟩
theorem aux_le_lem_4978 {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => aux_iff_lem_4.2
    ⟨_, aux_lem_607.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, aux_lem_607.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end AuxStruct26.Sub

namespace aux_sym_223
open AuxStruct26.Sub
variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem aux_mem_lem_2283 (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.matrix_fld_28 _ S hS
theorem aux_eq_lem_11501 (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.aux_sym_9569 t (S.smul q) = (T.aux_sym_9569 t S).smul q := aux_sym_10593 t _ hS

variable (T q t) in
structure AuxNs4561 (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.aux_sym_9569 t S

namespace AuxNs4561
theorem aux_sym_9569 (h : T.AuxNs4561 q t S) (s : ℝ) : T.AuxNs4561 q t (T.aux_sym_9569 s S) :=
  ⟨T.aux_sym_7336 s S h.mem, by rw [← aux_eq_lem_11501 s q h.mem, h.eq, ← aux_lem_19528 _ _ h.mem, ← aux_lem_19528 _ _ h.mem, add_comm]⟩
theorem aux_decl_213 (h : T.AuxNs4561 q t S) (h' : T.AuxNs4561 q t S') : T.AuxNs4561 q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [aux_eq_lem_66, h.eq, h'.eq, aux_eq_lem_4766 t h.mem h'.mem]⟩
theorem map (h : T.AuxNs4561 q t S) (g : Matrix κ ι ℤ) : T.AuxNs4561 q t (S.map g) :=
  ⟨T.matrix_fld_28 g S h.mem, by rw [eq_of_matrix_lem_712, h.eq, aux_sym_10593 t g h.mem]⟩
theorem aux_sym_6126 (h : T.AuxNs4561 q t S) {B : T.Sub κ} (h' : T.AuxNs4561 q t B) : T.AuxNs4561 q t (S.aux_sym_6126 B) :=
  ⟨T.fld_1739 S h.mem B h'.mem, by rw [aux_eq_lem_15557, h.eq, h'.eq, aux_eq_lem_5407 t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.AuxNs4561 q t U) (ι : Type) [Fintype ι] : T.AuxNs4561 q t (U.pow ι) :=
  ⟨aux_lem_26 h.mem, by rw [AuxStruct26.Sub.aux_eq_lem_57, h.eq, aux_lem_31648 t h.mem]⟩

variable (ho : T.AuxNs4561 q t T.o)
include ho
theorem matrix_eq_lem_74 [DecidableEq ι] (h : T.AuxNs4561 q t S) : S ⊓ aux_sym_254 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (aux_le_lem_7928 (T.aux_sym_1331 _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).aux_sym_9569 φ
  have hS := h.aux_decl_213 hB
  have e := T.eq_of_matrix_lem_835 (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.aux_sym_9569 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← aux_eq_lem_17, ← aux_eq_lem_17, hB.eq, hS.eq, aux_eq_lem_9031 t hS.mem hB.mem] at e
  have fin := aux_ne_lem_256 (aux_mem_lem_2583 φ h.mem) (aux_mem_lem_1060 φ (T.aux_sym_2712 ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem aux_sym_1331 (h : T.AuxNs4561 q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.AuxNs4561 q t B) :
    T.AuxNs4561 q t (S ⊓ B.aux_sym_254 g) := by
  classical
  exact ⟨T.aux_sym_1331 g S h.mem B h'.mem, by
    rw [eq_of_matrix_lem_874 g (ho.matrix_eq_lem_74 ((h.map g).aux_decl_213 h')), h.eq, h'.eq, eq_of_matrix_lem_327 t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.AuxNs4561 q t (U a)) (e : aux_sym_8988 ℤ A ι) :
    T.AuxNs4561 q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | aux_sym_6126 _ _ ih ih' => exact ih.aux_sym_6126 ih'
  | map g _ _ ih => exact ih.map g
  | aux_sym_7234 g _ _ ih ih' => exact ho.aux_sym_1331 ih g ih'
theorem aux_lem_21771 {A : Type} {U : A → T.Sub Unit} (gen : T.toAuxStruct262.AuxStruct27 U) (hU : ∀ a, T.AuxNs4561 q t (U a))
    (hS : S ∈ T.L ι) : T.AuxNs4561 q t S := by
  have hC := T.fld_1412 ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.aux_le_lem_2134 fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.aux_le_lem_7259 _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.aux_le_lem_1306 _ _ _
  · rw [hE.eq, aux_eq_lem_9031 t hE.mem hC]
  · rw [hE.eq, aux_eq_lem_9031 t hC hE.mem]
  · exact T.aux_le_lem_1306 _ _ _
theorem aux_lem_8700 {A : Type} {U : A → T.Sub Unit} (gen : T.toAuxStruct262.AuxStruct27 U) (hU : ∀ a, T.AuxNs4561 q t (U a))
    (hS : S ∈ T.C ι) : T.AuxNs4561 q t S := by
  have hw : ∀ φ, (T.aux_sym_3054 φ S).smul q = T.aux_sym_9569 t (T.aux_sym_3054 φ S) := fun φ => (ho.aux_lem_21771 gen hU (aux_mem_lem_2583 φ hS)).eq
  have hq := aux_mem_lem_2283 q hS
  have ht := T.aux_sym_7336 t S hS
  refine ⟨hS, le_antisymm (aux_le_lem_7928 hq ht fun φ => ?_) (aux_le_lem_7928 ht hq fun φ => ?_)⟩
  · rw [aux_sym_3054, T.aux_sym_8679 t φ S hS, ← aux_sym_3054, ← hw]
    exact aux_lem_91 _ (aux_le_lem_5036 _ S)
  · refine ((aux_sym_4375 t hS (aux_mem_lem_850 φ hS)).2 (aux_le_lem_5036 φ S)).trans ?_
    rw [← hw, aux_sym_3054, aux_eq_lem_66]
    exact sup_le_sup_left (aux_lem_75 _ _) _
end AuxNs4561

theorem tendsto_nhds_lem_147 (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.aux_sym_9569 k S) (T.aux_sym_9569 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (aux_mem_lem_2583 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, aux_lem_19528 _ _ aux_mem_lem_2553, aux_eq_lem_9031 _ hS (T.aux_sym_7336 _ _ aux_mem_lem_2553)]
  simpa using T.aux_le_lem_5168 (aux_le_lem_5036 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.aux_sym_9569 1 S)
include h
theorem aux_eq_lem_7906 (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.aux_sym_9569 k S := by
  induction k with
  | zero => rw [pow_zero, AuxStruct26.Sub.aux_eq_lem_138, Nat.cast_zero, aux_eq_lem_845 hS]
  | succ k ih => rw [pow_succ', AuxStruct26.Sub.aux_eq_lem_164, ih, h _ (T.aux_sym_7336 _ S hS), ← aux_lem_19528 _ _ hS, Nat.cast_succ, add_comm]
theorem aux_eq_lem_8414 (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (aux_lem_75 q S) (aux_le_lem_7928 hS (aux_mem_lem_2283 q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_nhds_lem_147 hS φ) fun k => ?_
  have e := aux_le_lem_4978 (hq.pow_right (n := k)) S
  rw [aux_eq_lem_7906 h hS] at e
  refine (T.aux_le_lem_5168 e _).trans ((T.aux_le_lem_1911 _ _ _ _).trans ?_)
  rw [T.aux_eq_zero_lem_1373, zero_add]
theorem of_prime_lem_144 (hℓ : ℓ.Prime) : T.AuxNs4 ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← aux_eq_lem_17, ← aux_eq_lem_7906 h hS]
  nth_rw 1 [e]
  rw [AuxStruct26.Sub.aux_eq_lem_164, aux_eq_lem_8414 h hq' hS]
end Prime
end aux_sym_223

end aux_sym_4249
