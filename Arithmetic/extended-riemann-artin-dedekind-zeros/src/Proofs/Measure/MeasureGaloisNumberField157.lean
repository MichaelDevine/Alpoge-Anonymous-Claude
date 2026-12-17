module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Finset.NnrealFinsetOptionEq
public import Proofs.Galois.GaloisNumberFieldRingHom3
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2857
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def auxDef_13164 {D : Type} {n n' : ℕ} (h : n = n') (X : aux_sym_1797 → aux_sym_8728 D n) : aux_sym_1797 → aux_sym_8728 D n' :=
  fun ω => cast (congrArg (aux_sym_8728 D) h) (X ω)

theorem aux_eq_lem_4564 (E : AuxNs3964 L) {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (a : aux_sym_4209 L)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D n) : E.ℛ.aux_sym_3555 a n X = E.ℛ.aux_sym_3555 a n' (auxDef_13164 h X) := by
  subst h
  rfl

theorem aux_eq_lem_15650 (E : AuxNs3964 L) {n n' : ℕ} (h : n = n') (X : aux_sym_1797 → aux_sym_8728 E.w.D n) :
    E.S.aux_sym_7528 X = E.S.aux_sym_7528 (auxDef_13164 h X) := by
  subst h
  rfl

theorem aux_eq_lem_10065 (E : AuxNs3964 L) {n n' k k' : ℕ} (h : n = n') (h' : k = k') (X : aux_sym_1797 → aux_sym_8728 E.w.D n)
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D k) : E.aux_sym_10502 (auxDef_13164 h X) (auxDef_13164 h' Y) = auxDef_13164 h (E.aux_sym_10502 X Y) := by
  subst h
  subst h'
  rfl

theorem aux_eq_lem_13283 (E : AuxNs3964 L) {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (Y : aux_sym_1797 → aux_sym_8728 E.w.D q') :
    E.w.auxDef_6287 1 X (fun o => (1 : 𝓞 L) * E.w.algHomDef_175 1 Y o) = E.aux_sym_10502 X Y := by
  funext o j
  simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.auxDef_6287, aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, AuxNs3964.aux_sym_10502, auxDef_3892, zmodDef_268, aux_sym_9833.Field.aux_sym_1850, one_mul,
    Pi.add_apply]
  congr 1
  rw [Module.Basis.repr_sum_self]
  simp

def auxDef_6047 {ι : Type} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) : Option (Option (auxDef_2800 x y)) ≃ ι where
  toFun o := match o with
    | none => x
    | some none => y
    | some (some z) => z.1
  invFun i := if h : i = x then none else if h' : i = y then some none else some (some ⟨i, h, h'⟩)
  left_inv o := by
    rcases o with _ | _ | z
    · simp
    · simp [hxy.symm]
    · simp [z.2.1, z.2.2]
  right_inv i := by
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']

def auxDef_1021 (D : Type) {ι : Type} [DecidableEq ι] (q : ι → ℕ) {x y : ι} (hxy : x ≠ y) {n₁ n₂ : ℕ}
    (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) :
    (∀ i, aux_sym_8728 D (q i)) ≃ aux_sym_8728 D n₁ × aux_sym_8728 D n₂ × (auxDef_2800 x y → aux_sym_8728 D n₂) where
  toFun c := (cast (congrArg (aux_sym_8728 D) hx) (c x), cast (congrArg (aux_sym_8728 D) (hz y hxy.symm)) (c y),
    fun z => cast (congrArg (aux_sym_8728 D) (hz z.1 z.2.1)) (c z.1))
  invFun p i := if h : i = x then cast (congrArg (aux_sym_8728 D) ((congrArg q h).trans hx)).symm p.1
    else if h' : i = y then cast (congrArg (aux_sym_8728 D) (hz i h)).symm p.2.1
    else cast (congrArg (aux_sym_8728 D) (hz i h)).symm (p.2.2 ⟨i, h, h'⟩)
  left_inv c := by
    funext i
    by_cases h : i = x
    · subst h
      simp
    · by_cases h' : i = y
      · subst h'
        simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨a, b, f⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp [hxy.symm]
    · funext z
      simp [z.2.1, z.2.2]

theorem aux_lem_9246 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (q : ι → ℕ)
    [∀ z, NeZero (q z)] {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (hx : q x = n₁)
    (hz : ∀ z, z ≠ x → q z = n₂) (aux_sym_5952 : E.auxDef_4480 X) :
    AuxNs2909 fun ω => (auxDef_13164 hx (X x) ω, auxDef_13164 (hz y hxy.symm) (X y) ω,
      fun z : auxDef_2800 x y => auxDef_13164 (hz z.1 z.2.1) (X z.1) ω) :=
  aux_sym_1069.aux_lem_17925 aux_sym_5952 (auxDef_1021 E.w.D q hxy hx hz)

theorem aux_lem_25914 (E : AuxNs3964 L) {ν : Type} [Fintype ν] [DecidableEq ν] {n n' : ℕ} [NeZero n] [NeZero n']
    (X : aux_sym_1797 → aux_sym_8728 E.w.D n) (Y : aux_sym_1797 → aux_sym_8728 E.w.D n') (T : ν → aux_sym_1797 → aux_sym_8728 E.w.D n')
    (h : AuxNs2909 fun ω => (X ω, Y ω, fun z => T z ω)) : AuxNs2909 fun ω => (E.aux_sym_10502 X Y ω, Y ω, fun z => T z ω) :=
  aux_sym_1069.aux_lem_17925 h
    { toFun := fun p => (fun j => p.1 j + (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      invFun := fun p => (fun j => p.1 j - (((p.2.1 j).val : ℕ) : ZMod n), p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

theorem aux_lem_19382 (E : AuxNs3964 L) {f f' : AuxNs3964.AuxNs2220 L} (h : ∀ τ j, f τ j ≤ f' τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.aux_sym_205 f τ k μ ≤ E.aux_sym_205 f' τ k μ := by
  unfold AuxNs3964.aux_sym_205
  apply Finset.sum_le_sum
  intro j _
  have := h τ j
  split_ifs <;> first | exact le_rfl | positivity | (exfalso; omega)

theorem aux_lem_10468 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    (a : ι → aux_sym_4209 L) (m : ℕ) {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X X' : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)) (hx : q x = n₁) (hz : ∀ z, z ≠ x → q z = n₂) (aux_sym_5952 : E.auxDef_4480 X)
    (hF : ∀ z, E.AuxNs2627 m (a z) (q z)) (h_step_30824 : X' x = E.aux_sym_10502 (X x) (X y)) (h_step_22172 : ∀ z, z ≠ x → X' z = X z) :
    E.finsetDef_88 a q X' = E.ℛ.aux_sym_3555 (a x) n₁ (E.aux_sym_10502 (auxDef_13164 hx (X x)) (auxDef_13164 (hz y hxy.symm) (X y))) ⊞₂
      E.ℛ.aux_sym_3555 (a y) n₂ (auxDef_13164 (hz y hxy.symm) (X y)) ⊞₂
      E.finsetDef_88 (fun z : auxDef_2800 x y => a z.1) (fun _ => n₂) (fun z => auxDef_13164 (hz z.1 z.2.1) (X z.1)) := by
  let U := E.aux_sym_10502 (auxDef_13164 hx (X x)) (auxDef_13164 (hz y hxy.symm) (X y))
  let Y₀ := auxDef_13164 (hz y hxy.symm) (X y)
  let T₀ : auxDef_2800 x y → aux_sym_1797 → aux_sym_8728 E.w.D n₂ := fun z => auxDef_13164 (hz z.1 z.2.1) (X z.1)
  let a' : Option (Option (auxDef_2800 x y)) → aux_sym_4209 L := fun o => match o with
    | none => a x
    | some none => a y
    | some (some z) => a z.1
  let qq := AuxNs1393.optionDef_42 (ι := auxDef_2800 x y) n₁ n₂ n₂
  let aux_sym_7814 : ∀ o, aux_sym_1797 → aux_sym_8728 E.w.D (qq o) := AuxNs1393.optionDef_43 U Y₀ T₀
  have aux_sym_9446 : AuxNs2909 fun ω => (U ω, Y₀ ω, fun z => T₀ z ω) := aux_lem_25914 E _ _ _ (aux_lem_9246 E hxy q X hx hz aux_sym_5952)
  have hJX : E.auxDef_4480 aux_sym_7814 := AuxNs1393.aux_lem_23623 _ _ _ aux_sym_9446
  have h_step_34073 : ∀ o, E.AuxNs2627 m (a' o) (qq o) := by
    intro o
    rcases o with _ | _ | z
    · show E.AuxNs2627 m (a x) n₁
      rw [← hx]
      exact hF x
    · show E.AuxNs2627 m (a y) n₂
      rw [← hz y hxy.symm]
      exact hF y
    · show E.AuxNs2627 m (a z.1) n₂
      rw [← hz z.1 z.2.1]
      exact hF z.1
  have hX' := aux_iff_lem_1763.1 hJX
  have hxo : ∀ o, AuxNs3846 (E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) ∧ aux_sym_34 (aux_sym_7814 o) (E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) := by
    intro o
    have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (a' o) :=
      ⟨(h_step_34073 o).1, (h_step_34073 o).2.1, E.g, E.aux_sym_7415, E.fld_2971, (h_step_34073 o).2.2.2.1⟩
    exact ⟨E.ℛ.aux_sym_3123 (aux_sym_7814 o) hT (h_step_34073 o).2.2.2.2 (hX'.1 o), E.ℛ.fix (aux_sym_7814 o) hT (h_step_34073 o).2.2.2.2 (hX'.1 o)⟩
  have hD : E.w.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hX'.2 hxo
  let e : Option (Option (auxDef_2800 x y)) ≃ ι := auxDef_6047 hxy
  have aux_sym_2202 : ∀ o, E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X' (e o)) = E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o) := by
    intro o
    rcases o with _ | _ | z
    · show E.ℛ.aux_sym_3555 (a x) (q x) (X' x) = E.ℛ.aux_sym_3555 (a x) n₁ (E.aux_sym_10502 (auxDef_13164 hx (X x)) (auxDef_13164 (hz y hxy.symm) (X y)))
      rw [h_step_30824, aux_eq_lem_10065]
      exact aux_eq_lem_4564 E hx (a x) _
    · show E.ℛ.aux_sym_3555 (a y) (q y) (X' y) = E.ℛ.aux_sym_3555 (a y) n₂ Y₀
      rw [h_step_22172 y hxy.symm]
      exact aux_eq_lem_4564 E _ (a y) _
    · show E.ℛ.aux_sym_3555 (a z.1) (q z.1) (X' z.1) = E.ℛ.aux_sym_3555 (a z.1) n₂ (T₀ z)
      rw [h_step_22172 z.1 z.2.1]
      exact aux_eq_lem_4564 E _ (a z.1) _
  calc E.finsetDef_88 a q X' = aux_sym_4518 Finset.univ (fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X' i)) := rfl
    _ = aux_sym_4518 (Finset.univ.map e.toEmbedding) (fun i => E.ℛ.aux_sym_3555 (a i) (q i) (X' i)) := by
      rw [Finset.map_univ_equiv]
    _ = aux_sym_4518 Finset.univ (fun o => E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X' (e o))) :=
      aux_sym_4366.eq_of_finset_lem_98 h_step_11735 e.toEmbedding (fun o _ => by
        show E.ℛ.aux_sym_3555 (a (e o)) (q (e o)) (X' (e o)) ∈ 𝒦
        rw [aux_sym_2202 o]
        exact hmem o)
    _ = aux_sym_4518 Finset.univ (fun o => E.ℛ.aux_sym_3555 (a' o) (qq o) (aux_sym_7814 o)) := by
      congr 1
      funext o
      exact aux_sym_2202 o
    _ = _ := AuxNs1393.finset_eq_of_option_lem_3 h_step_11735 _ hmem

end aux_sym_10207.AuxNs3964.AuxNs2857

end
